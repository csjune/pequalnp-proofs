import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125295__k15_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 4106408566

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (4106408566 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem classifyRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (classify : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      RootFree M (l.map W.tt) K (l.map W.tt) ∨
      !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rcases classify l hl_root with noCircuit | noSearch
  · apply noCircuit zs S hzs_le
    · intro x hx
      have proper := (Finset.mem_filter.mp (hS_sub hx)).2
      have hx' : x ∈ l.map W.tt := List.mem_toFinset.mp (hl_fs.symm ▸ hx)
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx'
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨w.tt,List.mem_map.mpr ⟨w,hw,rfl⟩,(hwf_l _ hw).sub⟩),proper⟩
    · intro x hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      rw [(hwf_l _ hw).sub,← hl_fs]
      exact List.mem_toFinset.mpr hx
    · rwa [← ht_eq]
  · have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
      (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
    rw [← hngoal, ← hm60, ← hguard] at h1
    rw [h1] at noSearch
    exact Bool.noConfusion noSearch

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  apply classifyRoots hchk hL
  intro l hl
  exact Or.inr (List.all_eq_true.mp hRoots ⟨0,binit-sumC l,l⟩ (List.mem_map.mpr ⟨l,hl,rfl⟩))

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

end CircP

def separationBits (M : ℕ) : ℕ :=
  2 ^ (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length - 1

def geometryCorrect (M cap : ℕ) (cuts : List (ℕ × ℕ)) : Bool :=
  let goal := TARGET_FULL &&& M
  checkNodeS M goal (M ^^^ goal) (separationBits M)
    (packedGuard cuts.length) (packedBInit cap cuts) cap cuts

theorem separateInitial {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (allListed : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      RootFree M (l.map W.tt) K (l.map W.tt)) :
    RootFree M A K req := by
  apply classifyRoots hchk hL
  intro l hl
  exact Or.inl (allListed l hl)

def allPools (M cap : ℕ) (A : List ℕ) : List (List ℕ) :=
  (((mkInpwA M (TARGET_FULL &&& M) [] A).sublists.filter
    (fun l => reqIn M [] l && okRoot (separationBits M) 0 0 cap l)).map (List.map W.tt))

theorem handlesAll {M cap : ℕ} {A : List ℕ}
    (shape : geometryCorrect M cap [] = true)
    (handles : ∀ l ∈ allPools M cap A, RootFree M l cap l) : SubRefuteFrom M A cap := by
  apply subRefuteFrom_of_rootFree
  apply separateInitial (checkNodeA_mk (A := A) shape) (by simp)
  intro l hl
  exact handles _ (List.mem_map.mpr ⟨l,hl,rfl⟩)

theorem matchMasks {M cap : ℕ} {A : List ℕ} {masks : List ℕ}
    (covered : (allPools M cap A).all (fun l => masks.any (fun m => l == inpA m)) = true)
    (refutes : ∀ m ∈ masks, RootFree M (inpA m) cap (inpA m)) :
    ∀ l ∈ allPools M cap A, RootFree M l cap l := by
  intro l hl
  obtain ⟨m,hm,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered l hl)
  exact (beq_iff_eq.mp he) ▸ refutes m hm

def startingStates (M t s g b k : ℕ) (cuts : List (ℕ × ℕ)) (A : List ℕ) : List St :=
  ((mkInpwA M t cuts A).sublists.filter (okRoot s g b k)).map
    (fun l => (⟨0, b-sumC l, l⟩ : St))

def withRequired (M t s g b k : ℕ) (cuts : List (ℕ × ℕ)) (A req : List ℕ) : List St :=
  ((mkInpwA M t cuts A).sublists.filter
    (fun l => reqIn M req l && okRoot s g b k l)).map
    (fun l => (⟨0, b-sumC l, l⟩ : St))

def excludedState (M t nt cmp guard cap : ℕ) (s : St) : Bool :=
  !noptF M t nt cmp guard cap s.ls s.pz s.ws

theorem checkedInitial {M t nt s g b cap : ℕ} {cuts : List (ℕ × ℕ)} {A : List ℕ}
    (valid : checkNodeS M t nt s g b cap cuts = true)
    (claims : ∀ p ∈ cuts, SubRefuteFrom p.1 A (p.2-1))
    (tests : (startingStates M t s g b cap cuts A).all (excludedState M t nt s g cap) = true) :
    SubRefuteFrom M A cap := prove_submatAS valid claims tests

theorem checkedRequired {M t nt s g b cap : ℕ} {cuts : List (ℕ × ℕ)} {A req : List ℕ}
    (valid : checkNodeS M t nt s g b cap cuts = true)
    (claims : ∀ p ∈ cuts, SubRefuteFrom p.1 A (p.2-1))
    (tests : (withRequired M t s g b cap cuts A req).all (excludedState M t nt s g cap) = true) :
    RootFree M A cap req := prove_rootFreeS valid claims tests

theorem smallerPool {M k k' : ℕ} {A B : List ℕ} (other : SubRefuteFrom M B k')
    (usable : avMA M A ⊆ avMA M B) (space : k ≤ k') : SubRefuteFrom M A k :=
  fun run => other (build_mono (build_subset run usable) space)

def cutFits (M D cap bound : ℕ) (A : List ℕ) : Bool :=
  decide (D &&& M = D ∧ TARGET_FULL &&& D ≠ 0 ∧ TARGET_FULL &&& D ≠ D ∧
    cap ≤ bound + ((avMA M A).filter (fun w => isFlatOn D w = true)).card)

theorem removeFlat {M D cap k : ℕ} {A : List ℕ}
    (small : SubRefuteFrom D A k) (shape : cutFits M D cap k A = true) : RootFree M A cap A := by
  obtain ⟨inside,nonzero,nonfull,budget⟩ := of_decide_eq_true shape
  intro zs S hlen hsub hreq trace
  have equal : S = avMA M A := by
    apply Finset.Subset.antisymm hsub
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    exact hreq _ hw
  subst S
  have restrictWord (w : ℕ) : (w &&& M) &&& D = w &&& D := by
    rw [Nat.and_assoc,Nat.and_comm M D,inside]
  have usable : ∀ w ∈ avMA M A, inAvailM D (avMA D A) (w &&& D) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    rw [restrictWord]
    by_cases h0 : w &&& D = 0
    · exact Or.inl h0
    by_cases h1 : w &&& D = D
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),h0,h1⟩))
  obtain ⟨j,cost,works⟩ := liveTrace_proj_submat inside (by rwa [restrictWord]) (by rwa [restrictWord])
    _ _ _ (livePor_to_trace trace) usable
  rw [restrictWord] at works
  exact small (build_mono works (by omega))

def clipped (M : ℕ) (A : List ℕ) : List ℕ := A.map (fun w => w &&& M)

theorem clipRoot {M cap : ℕ} {A : List ℕ} (h : RootFree M A cap A) :
    RootFree M (clipped M A) cap (clipped M A) := by
  have same (w : ℕ) : (w &&& M) &&& M = w &&& M := by rw [Nat.and_assoc,Nat.and_self]
  have pools : avMA M (clipped M A) = avMA M A := by
    simp [avMA,clipped,List.map_map,Function.comp_def,same]
  intro zs S hlen sub used
  apply h zs S hlen (pools ▸ sub)
  intro w hw
  have hh := used (w &&& M) (List.mem_map.mpr ⟨w,hw,rfl⟩)
  rwa [same] at hh

def maskListCovers (M cap : ℕ) (A masks : List ℕ) : Bool :=
  (allPools M cap A).all (fun l => masks.any (fun h => l == clipped M (inpA h)))

theorem partitionInputs {M cap : ℕ} {A : List ℕ} {masks : List ℕ}
    (shape : geometryCorrect M cap [] = true) (covered : maskListCovers M cap A masks = true)
    (every : ∀ h ∈ masks, RootFree M (inpA h) cap (inpA h)) : SubRefuteFrom M A cap := by
  apply handlesAll shape
  intro l hl
  obtain ⟨h,hh,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered l hl)
  exact (beq_iff_eq.mp e) ▸ clipRoot (every h hh)

def swapRows (v : ℕ) : List (ℕ × ℕ) := (List.range 6).map (fun j => (6*(v/6)+j,6*(v%6)+j))
def swapColumns (v : ℕ) : List (ℕ × ℕ) := (List.range 6).map (fun i => (6*i+v/6,6*i+v%6))
def transposeCells : List (ℕ × ℕ) := (List.range 6).flatMap
  (fun i => (List.range i).map (fun j => (6*i+j,6*j+i)))
def gridMoves (trans : Bool) (rows cols : List ℕ) :=
  cols.flatMap swapColumns ++ rows.flatMap swapRows ++ (if trans then transposeCells else [])

def renames (M D : ℕ) (A B : List ℕ) (trans : Bool) (rows cols : List ℕ) : Bool :=
  let f := permGateWord (gridMoves trans rows cols)
  decide (f M = D ∧ f (TARGET_FULL &&& M) = TARGET_FULL &&& D ∧ (avMA M A).image f = avMA D B)

theorem switchGrid {M D k : ℕ} {A B : List ℕ} (trans : Bool) (rows cols : List ℕ)
    (other : SubRefuteFrom D B k) (rule : renames M D A B trans rows cols = true) : SubRefuteFrom M A k := by
  obtain ⟨hm,ht,ha⟩ := of_decide_eq_true rule
  exact transportA (gridMoves trans rows cols) hm ht ha other

def exactStart (M t s g b cap : ℕ) (cuts : List (ℕ × ℕ)) (A : List ℕ) : List St :=
  let pool := mkInpwA M t cuts A
  if okRoot s g b cap pool then [⟨0,b-sumC pool,pool⟩] else []

theorem checkedExact {M t nt s g b cap : ℕ} {cuts : List (ℕ × ℕ)} {A : List ℕ}
    (valid : checkNodeS M t nt s g b cap cuts = true)
    (claims : ∀ p ∈ cuts, SubRefuteFrom p.1 A (p.2-1))
    (test : (exactStart M t s g b cap cuts A).all (excludedState M t nt s g cap) = true) :
    RootFree M A cap A := by
  apply checkedRequired valid claims
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  obtain ⟨hl,allowed⟩ := List.mem_filter.mp hl
  obtain ⟨used,starts⟩ := Bool.and_eq_true_iff.mp allowed
  have allInputs : (mkInpwA M t cuts A).map W.tt ⊆ l.map W.tt := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨x,hx,rfl,_,_⟩ := mem_mkInpwA hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp used x hx)
  have distinct : ((mkInpwA M t cuts A).map W.tt).Nodup := by
    rw [mkInpwA_tt]
    exact dedupNat_nodup _ _ List.nodup_nil
  have equal := (List.mem_sublists.mp hl).eq_of_length_le (by simpa using distinct.length_le_of_subset allInputs)
  subst l
  exact List.all_eq_true.mp test _ (by simp [exactStart,starts])

def passWord (w : W) (f : W → Bool) : Bool :=
  st w.tt fun t => st w.lo fun lo => st w.hi fun hi =>
  st w.s0 fun s0 => st w.s1 fun s1 => st w.a fun a =>
  st w.b fun b => st w.c fun c => f ⟨t,lo,hi,s0,s1,a,b,c⟩

theorem passWord_eq (w : W) (f : W → Bool) : passWord w f = f w := by
  cases w
  simp [passWord,st_eq]

def passList : List W → (List W → Bool) → Bool
  | [], f => f []
  | w :: xs, f => passWord w (fun v => passList xs (fun s => f (v :: s)))

theorem passList_eq (xs : List W) (f : List W → Bool) : passList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons w xs ih => simp only [passList,passWord_eq,ih]

def strictStop (m t nt s g k : ℕ) (root : St) : Bool :=
  st root.ls fun ls => st root.pz fun p =>
  passList root.ws (fun ws => !noptF m t nt s g k ls p ws)

theorem strictStop_eq (m t nt s g k : ℕ) : strictStop m t nt s g k = excludedState m t nt s g k := by
  funext r
  simp only [strictStop,st_eq,passList_eq,excludedState]

structure GridQuery where
  domain : Nat
  goal : Nat
  other : Nat
  pairs : Nat
  guard : Nat
  bank : Nat
  fuel : Nat
  cuts : List (Nat × Nat)

def GridQuery.valid (q : GridQuery) :=
  checkNodeS q.domain q.goal q.other q.pairs q.guard q.bank q.fuel q.cuts

def GridQuery.stops (q : GridQuery) (fuel : Nat) := strictStop q.domain q.goal q.other q.pairs q.guard fuel

def GridQuery.seeds (q : GridQuery) (a : List Nat) (exactly : Bool) : List St :=
  if exactly then exactStart q.domain q.goal q.pairs q.guard q.bank q.fuel q.cuts a
  else startingStates q.domain q.goal q.pairs q.guard q.bank q.fuel q.cuts a

def GridQuery.descend (q : GridQuery) (fuel : Nat) (states : List St) : List St :=
  states.flatMap (kidsL q.domain q.pairs q.guard fuel)

def GridQuery.noGoal (q : GridQuery) (states : List St) := states.all (fun s => !isGoalW q.goal s.ws)

theorem deeper (q : GridQuery) (n : Nat) (states : List St)
    (no : q.noGoal states = true)
    (below : (q.descend (n+2) states).all (q.stops (n+2)) = true) :
    states.all (q.stops (n+3)) = true := by
  simp only [GridQuery.stops,strictStop_eq] at below ⊢
  exact expand_refute _ _ _ _ _ n states no below

theorem queryRoot (q : GridQuery) {a : List Nat} (valid : q.valid = true)
    (claims : ∀ p ∈ q.cuts, SubRefuteFrom p.1 a (p.2-1))
    (test : (q.seeds a true).all (q.stops q.fuel) = true) :
    RootFree q.domain a q.fuel a := by
  simp only [GridQuery.stops,strictStop_eq] at test
  exact checkedExact valid claims test

theorem queryInitial (q : GridQuery) {a : List Nat} (valid : q.valid = true)
    (claims : ∀ p ∈ q.cuts, SubRefuteFrom p.1 a (p.2-1))
    (test : (q.seeds a false).all (q.stops q.fuel) = true) :
    SubRefuteFrom q.domain a q.fuel := by
  simp only [GridQuery.stops,strictStop_eq] at test
  exact checkedInitial valid claims test

abbrev Lower (m h k : Nat) := SubRefuteFrom m (inpA h) k
abbrev FullLower (m k : Nat) := SubRefuteFrom m INP_ALL k
abbrev ExactInputs (m h k : Nat) := RootFree m (inpA h) k (inpA h)

def query0 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test0d0 : (query0.seeds (inpA 331) false).all (query0.stops 8) = true := by
  decide +kernel
lemma bound0 : Lower 5592405 331 8 :=
  queryInitial query0 (by decide +kernel) (ball_nil) test0d0

lemma bound1 : Lower 20406076627 715 8 :=
  switchGrid false [17,16] [8] bound0 (by decide +kernel)

def query2 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test2d0 : (query2.seeds (inpA 1101) false).all (query2.stops 8) = true := by
  decide +kernel
lemma bound2 : Lower 5592405 1101 8 :=
  queryInitial query2 (by decide +kernel) (ball_nil) test2d0

lemma bound3 : Lower 28991031003 715 8 :=
  switchGrid true [10,8] [17,13,10] bound2 (by decide +kernel)

def query4 : GridQuery := ⟨28998108864,3225420352,25772688512,34359738367,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test4d0 : (query4.seeds (inpA 746) false).all (query4.stops 8) = true := by
  decide +kernel
lemma bound4 : Lower 28998108864 746 8 :=
  queryInitial query4 (by decide +kernel) (ball_nil) test4d0

lemma bound5 : Lower 28998108864 715 8 :=
  smallerPool bound4 (by decide +kernel) (by decide)

def query6 : GridQuery := ⟨29127,20550,8577,1048575,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test6d0 : (query6.seeds INP_ALL false).all (query6.stops 5) = true := by
  decide +kernel
lemma bound6 : FullLower 29127 5 :=
  queryInitial query6 (by decide +kernel) (ball_nil) test6d0

lemma bound7 : FullLower 20406075411 5 :=
  switchGrid true [4,3,2,1] [5,4,9,2] bound6 (by decide +kernel)

def query9 : GridQuery := ⟨4981971,4194386,787585,1048575,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test9d0 : (query9.seeds INP_ALL false).all (query9.stops 5) = true := by
  decide +kernel
lemma bound9 : FullLower 4981971 5 :=
  queryInitial query9 (by decide +kernel) (ball_nil) test9d0

lemma bound10 : FullLower 26850100800 5 :=
  switchGrid false [23,19,10,6,2] [9,8,4] bound9 (by decide +kernel)

lemma bound12 : FullLower 27917289114 5 :=
  switchGrid false [23,22] [3,10,2] bound9 (by decide +kernel)

def query14 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,34905131040,39268259937,10,[(20406076627,9),(28991031003,9),(28998108864,9),(20406075411,6),(26850100800,6),(27917289114,6)]⟩
def seeds14 := (query14.seeds (inpA 715) true)
def forest14d1 := query14.descend 9 seeds14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test14d1 : forest14d1.all (query14.stops 9) = true := by
  change (forest14d1.drop 0).all (query14.stops 9) = true
  iterate 5
    refine all_next forest14d1 (query14.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test14d0 : seeds14.all (query14.stops 10) = true :=
  deeper query14 7 seeds14 (by decide +kernel) test14d1
lemma bound14 : ExactInputs 28998108891 715 10 :=
  queryRoot query14 (by decide +kernel) (bc bound1 (bc bound3 (bc bound5 (bc (subRefuteFrom_of_full 715 bound7) (bc (subRefuteFrom_of_full 715 bound10) (bc (subRefuteFrom_of_full 715 bound12) (ball_nil))))))) test14d0

def masks15 : List ℕ := [715]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover15 : maskListCovers 28998108891 10 (inpA 715) masks15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound15 : Lower 28998108891 715 10 :=
  partitionInputs (by decide +kernel) cover15 (bc bound14 (ball_nil))

lemma bound16 : Lower 46182173419 2015 10 :=
  switchGrid false [] [29] bound15 (by decide +kernel)

lemma bound17 : ExactInputs 68719476735 2015 14 :=
  removeFlat bound16 (by decide +kernel)

lemma bound18 : FullLower 40812306432 5 :=
  switchGrid false [11,10,2] [29,6,2] bound9 (by decide +kernel)

def query20 : GridQuery := ⟨455,70,385,511,0,0,3,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test20d0 : (query20.seeds INP_ALL false).all (query20.stops 3) = true := by
  decide +kernel
lemma bound20 : FullLower 455 3 :=
  queryInitial query20 (by decide +kernel) (ball_nil) test20d0

lemma bound21 : FullLower 52626194432 3 :=
  switchGrid false [11,6,4,9,2] [13,11,16,9] bound20 (by decide +kernel)

lemma bound23 : FullLower 52626395136 5 :=
  switchGrid false [11,10,3] [13,11,16,9] bound6 (by decide +kernel)

def query25 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test25d0 : (query25.seeds INP_ALL false).all (query25.stops 7) = true := by
  decide +kernel
lemma bound25 : FullLower 5592405 7 :=
  queryInitial query25 (by decide +kernel) (ball_nil) test25d0

lemma bound26 : FullLower 54774411264 7 :=
  switchGrid true [13,11,16,9] [29,3,1] bound25 (by decide +kernel)

lemma bound28 : FullLower 53700403200 5 :=
  switchGrid true [3,23,4,2] [5,4,1,9,2] bound9 (by decide +kernel)

lemma bound30 : FullLower 37590282240 5 :=
  switchGrid true [5,4,3,2] [5,1,10,3] bound6 (by decide +kernel)

lemma bound32 : FullLower 53700198400 3 :=
  switchGrid false [11,6,4,9,2] [13,11,16,6,3] bound20 (by decide +kernel)

lemma bound34 : FullLower 36516274176 3 :=
  switchGrid true [5,4,3,2] [5,2,13,10,3] bound20 (by decide +kernel)

def query36 : GridQuery := ⟨59070443520,3233959936,55836483584,72057594037927935,142971416741920,169776375286180,10,[(40812306432,6),(52626194432,4),(52626395136,6),(54774411264,8),(53700403200,6),(37590282240,6),(53700198400,4),(36516274176,4)]⟩
def seeds36 := (query36.seeds (inpA 1508) true)
def forest36d1 := query36.descend 9 seeds36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test36d1 : forest36d1.all (query36.stops 9) = true := by
  change (forest36d1.drop 0).all (query36.stops 9) = true
  iterate 13
    refine all_next forest36d1 (query36.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test36d0 : seeds36.all (query36.stops 10) = true :=
  deeper query36 7 seeds36 (by decide +kernel) test36d1
lemma bound36 : ExactInputs 59070443520 1508 10 :=
  queryRoot query36 (by decide +kernel) (bc (subRefuteFrom_of_full 1508 bound18) (bc (subRefuteFrom_of_full 1508 bound21) (bc (subRefuteFrom_of_full 1508 bound23) (bc (subRefuteFrom_of_full 1508 bound26) (bc (subRefuteFrom_of_full 1508 bound28) (bc (subRefuteFrom_of_full 1508 bound30) (bc (subRefuteFrom_of_full 1508 bound32) (bc (subRefuteFrom_of_full 1508 bound34) (ball_nil))))))))) test36d0

def masks37 : List ℕ := [1508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover37 : maskListCovers 59070443520 10 (inpA 1508) masks37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound37 : Lower 59070443520 1508 10 :=
  partitionInputs (by decide +kernel) cover37 (bc bound36 (ball_nil))

lemma bound38 : Lower 64340865024 2031 10 :=
  switchGrid false [22] [15] bound37 (by decide +kernel)

lemma bound39 : ExactInputs 68719476735 2031 14 :=
  removeFlat bound38 (by decide +kernel)

def query40 : GridQuery := ⟨16106188815,3221278726,12884910089,34359738367,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test40d0 : (query40.seeds INP_ALL false).all (query40.stops 6) = true := by
  decide +kernel
lemma bound40 : FullLower 16106188815 6 :=
  queryInitial query40 (by decide +kernel) (ball_nil) test40d0

lemma bound41 : FullLower 37590282275 6 :=
  switchGrid true [13,11] [11,10] bound40 (by decide +kernel)

def query43 : GridQuery := ⟨13578291,12718130,860161,34359738367,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test43d0 : (query43.seeds INP_ALL false).all (query43.stops 6) = true := by
  decide +kernel
lemma bound43 : FullLower 13578291 6 :=
  queryInitial query43 (by decide +kernel) (ball_nil) test43d0

lemma bound44 : FullLower 39738298405 6 :=
  switchGrid true [5,4,3,2] [3,19,11,8,4] bound43 (by decide +kernel)

lemma bound46 : FullLower 40812306470 6 :=
  switchGrid true [5,4,3,2,1] [19,10,8,5] bound43 (by decide +kernel)

def query48 : GridQuery := ⟨6123543,4214806,1908737,68719476735,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test48d0 : (query48.seeds INP_ALL false).all (query48.stops 6) = true := by
  decide +kernel
lemma bound48 : FullLower 6123543 6 :=
  queryInitial query48 (by decide +kernel) (ball_nil) test48d0

lemma bound49 : FullLower 41886154791 6 :=
  switchGrid false [17,16] [29,8] bound48 (by decide +kernel)

lemma bound51 : FullLower 41886314496 6 :=
  switchGrid false [17,12,4,1] [29,6,2] bound48 (by decide +kernel)

lemma bound53 : FullLower 37590138915 5 :=
  switchGrid true [5,4,3,2,1] [5,4,9,2] bound6 (by decide +kernel)

lemma bound56 : FullLower 39738146853 5 :=
  switchGrid false [11,10,8] [29,8] bound9 (by decide +kernel)

def query59 : GridQuery := ⟨7518056455,3221245958,4296810497,68719476735,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test59d0 : (query59.seeds INP_ALL false).all (query59.stops 6) = true := by
  decide +kernel
lemma bound59 : FullLower 7518056455 6 :=
  queryInitial query59 (by decide +kernel) (ball_nil) test59d0

def query61 : GridQuery := ⟨10383399,8540198,1843201,34359738367,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test61d0 : (query61.seeds INP_ALL false).all (query61.stops 5) = true := by
  decide +kernel
lemma bound61 : FullLower 10383399 5 :=
  queryInitial query61 (by decide +kernel) (ball_nil) test61d0

def query63 : GridQuery := ⟨7516221447,3221245958,4294975489,262143,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test63d0 : (query63.seeds INP_ALL false).all (query63.stops 5) = true := by
  decide +kernel
lemma bound63 : FullLower 7516221447 5 :=
  queryInitial query63 (by decide +kernel) (ball_nil) test63d0

lemma bound64 : FullLower 37581107235 5 :=
  switchGrid false [] [17,16,15] bound63 (by decide +kernel)

def query66 : GridQuery := ⟨61455,53254,8201,32767,0,0,4,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test66d0 : (query66.seeds INP_ALL false).all (query66.stops 4) = true := by
  decide +kernel
lemma bound66 : FullLower 61455 4 :=
  queryInitial query66 (by decide +kernel) (ball_nil) test66d0

lemma bound67 : FullLower 35442266145 4 :=
  switchGrid true [17,16,15] [11,10] bound66 (by decide +kernel)

lemma bound69 : FullLower 36516274210 4 :=
  switchGrid true [17,16,15,1] [11,10,2] bound66 (by decide +kernel)

lemma bound71 : FullLower 35442130977 3 :=
  switchGrid true [5,4,3,2,1] [5,2,16,3,1] bound20 (by decide +kernel)

def query73 : GridQuery := ⟨41886314535,3229765670,38656548865,9223372036854775807,(((545392672) <<< 60) + 585610922974906400),(((647387428) <<< 60) + 640797889820244195),10,[(37590282275,7),(39738298405,7),(40812306470,7),(41886154791,7),(41886314496,7),(37590138915,6),(37590282240,6),(39738146853,6),(40812306432,6),(7518056455,7),(10383399,6),(37581107235,6),(35442266145,5),(36516274210,5),(35442130977,4)]⟩
def seeds73 := (query73.seeds (inpA 485) false)
def forest73d1 := query73.descend 9 seeds73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test73d1 : forest73d1.all (query73.stops 9) = true := by
  change (forest73d1.drop 0).all (query73.stops 9) = true
  iterate 14
    refine all_next forest73d1 (query73.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test73d0 : seeds73.all (query73.stops 10) = true :=
  deeper query73 7 seeds73 (by decide +kernel) test73d1
lemma bound73 : Lower 41886314535 485 10 :=
  queryInitial query73 (by decide +kernel) (bc (subRefuteFrom_of_full 485 bound41) (bc (subRefuteFrom_of_full 485 bound44) (bc (subRefuteFrom_of_full 485 bound46) (bc (subRefuteFrom_of_full 485 bound49) (bc (subRefuteFrom_of_full 485 bound51) (bc (subRefuteFrom_of_full 485 bound53) (bc (subRefuteFrom_of_full 485 bound30) (bc (subRefuteFrom_of_full 485 bound56) (bc (subRefuteFrom_of_full 485 bound18) (bc (subRefuteFrom_of_full 485 bound59) (bc (subRefuteFrom_of_full 485 bound61) (bc (subRefuteFrom_of_full 485 bound64) (bc (subRefuteFrom_of_full 485 bound67) (bc (subRefuteFrom_of_full 485 bound69) (bc (subRefuteFrom_of_full 485 bound71) (ball_nil)))))))))))))))) test73d0

lemma bound74 : Lower 41886314535 2039 10 :=
  smallerPool bound73 (by decide +kernel) (by decide)

lemma bound75 : ExactInputs 68719476735 2039 14 :=
  removeFlat bound74 (by decide +kernel)

def query76 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test76d0 : (query76.seeds (inpA 1102) false).all (query76.stops 8) = true := by
  decide +kernel
lemma bound76 : Lower 5592405 1102 8 :=
  queryInitial query76 (by decide +kernel) (ball_nil) test76d0

lemma bound77 : Lower 15032443790 739 8 :=
  switchGrid false [11,10,9,2] [22,1] bound76 (by decide +kernel)

def query78 : GridQuery := ⟨16106188815,3221278726,12884910089,34359738367,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test78d0 : (query78.seeds (inpA 993) false).all (query78.stops 8) = true := by
  decide +kernel
lemma bound78 : Lower 16106188815 993 8 :=
  queryInitial query78 (by decide +kernel) (ball_nil) test78d0

lemma bound79 : Lower 16106188815 739 8 :=
  smallerPool bound78 (by decide +kernel) (by decide)

lemma bound81 : FullLower 15032443776 5 :=
  switchGrid true [3,2] [5,4,2] bound9 (by decide +kernel)

lemma bound83 : FullLower 13958697805 6 :=
  switchGrid true [] [9,20,17,10] bound43 (by decide +kernel)

def query86 : GridQuery := ⟨16106189775,3221279302,12884910473,9223372036854775807,34905131040,39251495009,10,[(15032443790,9),(16106188815,9),(29127,6),(15032443776,6),(13958697805,7),(7516221447,6)]⟩
def seeds86 := (query86.seeds (inpA 739) true)
def forest86d1 := query86.descend 9 seeds86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test86d1 : forest86d1.all (query86.stops 9) = true := by
  change (forest86d1.drop 0).all (query86.stops 9) = true
  iterate 7
    refine all_next forest86d1 (query86.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test86d0 : seeds86.all (query86.stops 10) = true :=
  deeper query86 7 seeds86 (by decide +kernel) test86d1
lemma bound86 : ExactInputs 16106189775 739 10 :=
  queryRoot query86 (by decide +kernel) (bc bound77 (bc bound79 (bc (subRefuteFrom_of_full 739 bound6) (bc (subRefuteFrom_of_full 739 bound81) (bc (subRefuteFrom_of_full 739 bound83) (bc (subRefuteFrom_of_full 739 bound63) (ball_nil))))))) test86d0

def masks87 : List ℕ := [739]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover87 : maskListCovers 16106189775 10 (inpA 739) masks87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound87 : Lower 16106189775 739 10 :=
  partitionInputs (by decide +kernel) cover87 (bc bound86 (ball_nil))

lemma bound88 : Lower 46171077355 2043 10 :=
  switchGrid false [] [17,16] bound87 (by decide +kernel)

lemma bound89 : ExactInputs 68719476735 2043 14 :=
  removeFlat bound88 (by decide +kernel)

lemma bound90 : Lower 28998108864 714 8 :=
  smallerPool bound4 (by decide +kernel) (by decide)

lemma bound91 : Lower 27924104858 745 8 :=
  switchGrid true [29] [23,19,10] bound90 (by decide +kernel)

lemma bound92 : Lower 28998108864 745 8 :=
  smallerPool bound4 (by decide +kernel) (by decide)

lemma bound93 : FullLower 26843547225 5 :=
  switchGrid false [23,22,1] [9,8,4] bound9 (by decide +kernel)

lemma bound96 : FullLower 20406076627 7 :=
  switchGrid false [17,16] [8] bound25 (by decide +kernel)

lemma bound98 : FullLower 28991031003 7 :=
  switchGrid true [10,8] [17,13,10] bound25 (by decide +kernel)

lemma bound100 : FullLower 1235 3 :=
  switchGrid false [] [16,15] bound20 (by decide +kernel)

lemma bound102 : FullLower 20401095891 5 :=
  switchGrid false [17,16,15] [10,9,8] bound6 (by decide +kernel)

lemma bound104 : FullLower 18253612113 3 :=
  switchGrid true [10,9,8] [17,16,15] bound20 (by decide +kernel)

def query106 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,9150170671482912,10857027216754785,10,[(27924104858,9),(28998108864,9),(26843547225,6),(4981971,6),(20406076627,8),(28991031003,8),(1235,4),(20401095891,6),(18253612113,4)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test106d0 : (query106.seeds (inpA 745) true).all (query106.stops 10) = true := by
  decide +kernel
lemma bound106 : ExactInputs 28998108891 745 10 :=
  queryRoot query106 (by decide +kernel) (bc bound91 (bc bound92 (bc (subRefuteFrom_of_full 745 bound93) (bc (subRefuteFrom_of_full 745 bound9) (bc (subRefuteFrom_of_full 745 bound96) (bc (subRefuteFrom_of_full 745 bound98) (bc (subRefuteFrom_of_full 745 bound100) (bc (subRefuteFrom_of_full 745 bound102) (bc (subRefuteFrom_of_full 745 bound104) (ball_nil)))))))))) test106d0

def masks107 : List ℕ := [745]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover107 : maskListCovers 28998108891 10 (inpA 745) masks107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound107 : Lower 28998108891 745 10 :=
  partitionInputs (by decide +kernel) cover107 (bc bound106 (ball_nil))

lemma bound108 : Lower 46182173419 2045 10 :=
  switchGrid false [] [29] bound107 (by decide +kernel)

lemma bound109 : ExactInputs 68719476735 2045 14 :=
  removeFlat bound108 (by decide +kernel)

def query110 : GridQuery := ⟨16106188815,3221278726,12884910089,34359738367,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test110d0 : (query110.seeds (inpA 869) false).all (query110.stops 8) = true := by
  decide +kernel
lemma bound110 : Lower 16106188815 869 8 :=
  queryInitial query110 (by decide +kernel) (ball_nil) test110d0

lemma bound111 : Lower 16106188815 837 8 :=
  smallerPool bound110 (by decide +kernel) (by decide)

lemma bound112 : Lower 7516221895 742 8 :=
  switchGrid true [27,19,11,6,2] [17,16,12,3,1] bound111 (by decide +kernel)

def query113 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test113d0 : (query113.seeds (inpA 1293) false).all (query113.stops 8) = true := by
  decide +kernel
lemma bound113 : Lower 5592405 1293 8 :=
  queryInitial query113 (by decide +kernel) (ball_nil) test113d0

lemma bound114 : Lower 16106128335 742 8 :=
  switchGrid true [8] [17,13,10] bound113 (by decide +kernel)

def query115 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test115d0 : (query115.seeds (inpA 1099) false).all (query115.stops 8) = true := by
  decide +kernel
lemma bound115 : Lower 5592405 1099 8 :=
  queryInitial query115 (by decide +kernel) (ball_nil) test115d0

lemma bound116 : Lower 15032443790 742 8 :=
  switchGrid false [11,10,9,2] [22,1] bound115 (by decide +kernel)

lemma bound117 : FullLower 13958644557 5 :=
  switchGrid false [23,22,1] [19,6,8,4] bound9 (by decide +kernel)

lemma bound120 : FullLower 15032442894 5 :=
  switchGrid false [11,10,9,2] [6,3] bound6 (by decide +kernel)

def query122 : GridQuery := ⟨16106189775,3221279302,12884910473,9223372036854775807,34905131040,39268259937,10,[(7516221895,9),(16106128335,9),(15032443790,9),(13958644557,6),(29127,6),(15032442894,6)]⟩
def seeds122 := (query122.seeds (inpA 742) true)
def forest122d1 := query122.descend 9 seeds122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test122d1 : forest122d1.all (query122.stops 9) = true := by
  change (forest122d1.drop 0).all (query122.stops 9) = true
  iterate 5
    refine all_next forest122d1 (query122.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test122d0 : seeds122.all (query122.stops 10) = true :=
  deeper query122 7 seeds122 (by decide +kernel) test122d1
lemma bound122 : ExactInputs 16106189775 742 10 :=
  queryRoot query122 (by decide +kernel) (bc bound112 (bc bound114 (bc bound116 (bc (subRefuteFrom_of_full 742 bound117) (bc (subRefuteFrom_of_full 742 bound6) (bc (subRefuteFrom_of_full 742 bound120) (ball_nil))))))) test122d0

def masks123 : List ℕ := [742]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover123 : maskListCovers 16106189775 10 (inpA 742) masks123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound123 : Lower 16106189775 742 10 :=
  partitionInputs (by decide +kernel) cover123 (bc bound122 (ball_nil))

lemma bound124 : Lower 46171077355 2046 10 :=
  switchGrid false [] [17,16] bound123 (by decide +kernel)

lemma bound125 : ExactInputs 68719476735 2046 14 :=
  removeFlat bound124 (by decide +kernel)

lemma bound126 : Lower 37590282275 2047 8 :=
  switchGrid true [13,11] [11,10] bound78 (by decide +kernel)

lemma bound127 : Lower 46892321472 2047 8 :=
  switchGrid false [22] [29] bound4 (by decide +kernel)

def query128 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,0,0,9,[]⟩
def seeds128 := (query128.seeds (inpA 1351) false)
def forest128d1 := query128.descend 8 seeds128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test128d1 : forest128d1.all (query128.stops 8) = true := by
  change (forest128d1.drop 0).all (query128.stops 8) = true
  iterate 15
    refine all_next forest128d1 (query128.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test128d0 : seeds128.all (query128.stops 9) = true :=
  deeper query128 6 seeds128 (by decide +kernel) test128d1
lemma bound128 : Lower 14114165 1351 9 :=
  queryInitial query128 (by decide +kernel) (ball_nil) test128d0

lemma bound129 : Lower 14114165 1479 9 :=
  smallerPool bound128 (by decide +kernel) (by decide)

lemma bound130 : ExactInputs 14646775 1479 10 :=
  removeFlat bound129 (by decide +kernel)

def query131 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,0,0,9,[]⟩
def seeds131 := (query131.seeds (inpA 1355) false)
def forest131d1 := query131.descend 8 seeds131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test131d1 : forest131d1.all (query131.stops 8) = true := by
  change (forest131d1.drop 0).all (query131.stops 8) = true
  iterate 14
    refine all_next forest131d1 (query131.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test131d0 : seeds131.all (query131.stops 9) = true :=
  deeper query131 6 seeds131 (by decide +kernel) test131d1
lemma bound131 : Lower 14114165 1355 9 :=
  queryInitial query131 (by decide +kernel) (ball_nil) test131d0

lemma bound132 : Lower 14114165 1483 9 :=
  smallerPool bound131 (by decide +kernel) (by decide)

lemma bound133 : ExactInputs 14646775 1483 10 :=
  removeFlat bound132 (by decide +kernel)

lemma bound134 : FullLower 9320675 6 :=
  switchGrid true [5,4,1,9,2] [19,6,4] bound48 (by decide +kernel)

def query136 : GridQuery := ⟨62415,53830,8585,34359738367,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test136d0 : (query136.seeds INP_ALL false).all (query136.stops 6) = true := by
  decide +kernel
lemma bound136 : FullLower 62415 6 :=
  queryInitial query136 (by decide +kernel) (ball_nil) test136d0

lemma bound137 : FullLower 13048945 6 :=
  switchGrid true [13,11,16,9] [] bound136 (by decide +kernel)

def query139 : GridQuery := ⟨13581504,12718144,863360,34359738367,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test139d0 : (query139.seeds INP_ALL false).all (query139.stops 6) = true := by
  decide +kernel
lemma bound139 : FullLower 13581504 6 :=
  queryInitial query139 (by decide +kernel) (ball_nil) test139d0

lemma bound141 : FullLower 145635 5 :=
  switchGrid false [] [17,16,15] bound6 (by decide +kernel)

def query143 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),8521760,9316514,9,[(9320675,7),(13048945,7),(13581504,7),(145635,6)]⟩
def seeds143 := (query143.seeds (inpA 1229) false)
def forest143d1 := query143.descend 8 seeds143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test143d1 : forest143d1.all (query143.stops 8) = true := by
  change (forest143d1.drop 0).all (query143.stops 8) = true
  iterate 11
    refine all_next forest143d1 (query143.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test143d0 : seeds143.all (query143.stops 9) = true :=
  deeper query143 6 seeds143 (by decide +kernel) test143d1
lemma bound143 : Lower 13581555 1229 9 :=
  queryInitial query143 (by decide +kernel) (bc (subRefuteFrom_of_full 1229 bound134) (bc (subRefuteFrom_of_full 1229 bound137) (bc (subRefuteFrom_of_full 1229 bound139) (bc (subRefuteFrom_of_full 1229 bound141) (ball_nil))))) test143d0

lemma bound144 : Lower 13581555 1485 9 :=
  smallerPool bound143 (by decide +kernel) (by decide)

lemma bound145 : ExactInputs 14646775 1485 10 :=
  removeFlat bound144 (by decide +kernel)

def query150 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),8521760,9316514,9,[(9320675,7),(13048945,7),(13578291,7),(145635,6)]⟩
def seeds150 := (query150.seeds (inpA 1230) false)
def forest150d1 := query150.descend 8 seeds150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test150d1 : forest150d1.all (query150.stops 8) = true := by
  change (forest150d1.drop 0).all (query150.stops 8) = true
  iterate 10
    refine all_next forest150d1 (query150.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test150d0 : seeds150.all (query150.stops 9) = true :=
  deeper query150 6 seeds150 (by decide +kernel) test150d1
lemma bound150 : Lower 13581555 1230 9 :=
  queryInitial query150 (by decide +kernel) (bc (subRefuteFrom_of_full 1230 bound134) (bc (subRefuteFrom_of_full 1230 bound137) (bc (subRefuteFrom_of_full 1230 bound43) (bc (subRefuteFrom_of_full 1230 bound141) (ball_nil))))) test150d0

lemma bound151 : Lower 13581555 1486 9 :=
  smallerPool bound150 (by decide +kernel) (by decide)

lemma bound152 : ExactInputs 14646775 1486 10 :=
  removeFlat bound151 (by decide +kernel)

def query153 : GridQuery := ⟨7079643,4194898,2884745,34359738367,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test153d0 : (query153.seeds INP_ALL false).all (query153.stops 6) = true := by
  decide +kernel
lemma bound153 : FullLower 7079643 6 :=
  queryInitial query153 (by decide +kernel) (ball_nil) test153d0

lemma bound154 : FullLower 5059795 6 :=
  switchGrid true [4,3,1] [13,15,6,4] bound153 (by decide +kernel)

def query155 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),8521760,8788065,8,[(5059795,7),(9320675,7),(13048945,7),(13578291,7)]⟩
def seeds155 := (query155.seeds INP_ALL false)
def forest155d1 := query155.descend 7 seeds155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test155d1 : forest155d1.all (query155.stops 7) = true := by
  change (forest155d1.drop 0).all (query155.stops 7) = true
  iterate 75
    refine all_next forest155d1 (query155.stops 7) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test155d0 : seeds155.all (query155.stops 8) = true :=
  deeper query155 5 seeds155 (by decide +kernel) test155d1
lemma bound155 : FullLower 13581555 8 :=
  queryInitial query155 (by decide +kernel) (bc bound154 (bc bound134 (bc bound137 (bc bound43 (ball_nil))))) test155d0

def query157 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,32,32,8,[(5592405,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test157d0 : (query157.seeds INP_ALL false).all (query157.stops 8) = true := by
  decide +kernel
lemma bound157 : FullLower 14114165 8 :=
  queryInitial query157 (by decide +kernel) (bc bound25 (ball_nil)) test157d0

lemma bound160 : FullLower 9177315 5 :=
  switchGrid false [] [29] bound9 (by decide +kernel)

def query162 : GridQuery := ⟨1863687,20486,1843201,1048575,0,0,4,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test162d0 : (query162.seeds INP_ALL false).all (query162.stops 4) = true := by
  decide +kernel
lemma bound162 : FullLower 1863687 4 :=
  queryInitial query162 (by decide +kernel) (ball_nil) test162d0

lemma bound163 : FullLower 13847808 4 :=
  switchGrid false [3,1] [17,12,10,3] bound162 (by decide +kernel)

lemma bound166 : FullLower 13048896 5 :=
  switchGrid true [13,11,16,9] [3] bound6 (by decide +kernel)

def query168 : GridQuery := ⟨14110773,12734516,1376257,4294967295,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test168d0 : (query168.seeds INP_ALL false).all (query168.stops 6) = true := by
  decide +kernel
lemma bound168 : FullLower 14110773 6 :=
  queryInitial query168 (by decide +kernel) (ball_nil) test168d0

lemma bound170 : FullLower 9853285 6 :=
  switchGrid true [5,4,3,2] [20,19,17,6,4] bound43 (by decide +kernel)

def query172 : GridQuery := ⟨14646775,12734582,1912193,(2^100-1),9150170671482912,10008067925231713,10,[(13581555,9),(14114165,9),(145635,6),(9177315,6),(13847808,5),(13578291,7),(13048896,6),(14110773,7),(9853285,7)]⟩
def seeds172 := (query172.seeds (inpA 1487) true)
def forest172d1 := query172.descend 9 seeds172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test172d1 : forest172d1.all (query172.stops 9) = true := by
  change (forest172d1.drop 0).all (query172.stops 9) = true
  iterate 15
    refine all_next forest172d1 (query172.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test172d0 : seeds172.all (query172.stops 10) = true :=
  deeper query172 7 seeds172 (by decide +kernel) test172d1
lemma bound172 : ExactInputs 14646775 1487 10 :=
  queryRoot query172 (by decide +kernel) (bc (subRefuteFrom_of_full 1487 bound155) (bc (subRefuteFrom_of_full 1487 bound157) (bc (subRefuteFrom_of_full 1487 bound141) (bc (subRefuteFrom_of_full 1487 bound160) (bc (subRefuteFrom_of_full 1487 bound163) (bc (subRefuteFrom_of_full 1487 bound43) (bc (subRefuteFrom_of_full 1487 bound166) (bc (subRefuteFrom_of_full 1487 bound168) (bc (subRefuteFrom_of_full 1487 bound170) (ball_nil)))))))))) test172d0

def query173 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test173d0 : (query173.seeds (inpA 327) false).all (query173.stops 8) = true := by
  decide +kernel
lemma bound173 : Lower 5592405 327 8 :=
  queryInitial query173 (by decide +kernel) (ball_nil) test173d0

lemma bound174 : Lower 5592405 2503 8 :=
  smallerPool bound173 (by decide +kernel) (by decide)

lemma bound175 : ExactInputs 14646775 2503 10 :=
  removeFlat bound174 (by decide +kernel)

lemma bound176 : Lower 5592405 2507 8 :=
  smallerPool bound0 (by decide +kernel) (by decide)

lemma bound177 : ExactInputs 14646775 2507 10 :=
  removeFlat bound176 (by decide +kernel)

def query178 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test178d0 : (query178.seeds (inpA 2381) false).all (query178.stops 9) = true := by
  decide +kernel
lemma bound178 : Lower 14114165 2381 9 :=
  queryInitial query178 (by decide +kernel) (ball_nil) test178d0

lemma bound179 : Lower 14114165 2509 9 :=
  smallerPool bound178 (by decide +kernel) (by decide)

lemma bound180 : ExactInputs 14646775 2509 10 :=
  removeFlat bound179 (by decide +kernel)

def query181 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test181d0 : (query181.seeds (inpA 462) false).all (query181.stops 9) = true := by
  decide +kernel
lemma bound181 : Lower 6125015 462 9 :=
  queryInitial query181 (by decide +kernel) (ball_nil) test181d0

lemma bound182 : Lower 6125015 2510 9 :=
  smallerPool bound181 (by decide +kernel) (by decide)

lemma bound183 : ExactInputs 14646775 2510 10 :=
  removeFlat bound182 (by decide +kernel)

lemma bound187 : FullLower 87381 5 :=
  switchGrid false [] [10,9] bound6 (by decide +kernel)

def query189 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,8521760,9316513,9,[(5592405,8),(5059795,7),(6123543,7),(87381,6)]⟩
def seeds189 := (query189.seeds (inpA 463) false)
def forest189d1 := query189.descend 8 seeds189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test189d1 : forest189d1.all (query189.stops 8) = true := by
  change (forest189d1.drop 0).all (query189.stops 8) = true
  iterate 47
    refine all_next forest189d1 (query189.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test189d0 : seeds189.all (query189.stops 9) = true :=
  deeper query189 6 seeds189 (by decide +kernel) test189d1
lemma bound189 : Lower 6125015 463 9 :=
  queryInitial query189 (by decide +kernel) (bc (subRefuteFrom_of_full 463 bound25) (bc (subRefuteFrom_of_full 463 bound154) (bc (subRefuteFrom_of_full 463 bound48) (bc (subRefuteFrom_of_full 463 bound187) (ball_nil))))) test189d0

lemma bound190 : Lower 6125015 2511 9 :=
  smallerPool bound189 (by decide +kernel) (by decide)

lemma bound191 : ExactInputs 14646775 2511 10 :=
  removeFlat bound190 (by decide +kernel)

def query192 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test192d0 : (query192.seeds (inpA 1095) false).all (query192.stops 8) = true := by
  decide +kernel
lemma bound192 : Lower 5592405 1095 8 :=
  queryInitial query192 (by decide +kernel) (ball_nil) test192d0

lemma bound193 : Lower 5592405 3271 8 :=
  smallerPool bound192 (by decide +kernel) (by decide)

lemma bound194 : ExactInputs 14646775 3271 10 :=
  removeFlat bound193 (by decide +kernel)

lemma bound195 : Lower 5592405 3275 8 :=
  smallerPool bound115 (by decide +kernel) (by decide)

lemma bound196 : ExactInputs 14646775 3275 10 :=
  removeFlat bound195 (by decide +kernel)

lemma bound197 : Lower 5592405 3277 8 :=
  smallerPool bound2 (by decide +kernel) (by decide)

lemma bound198 : ExactInputs 14646775 3277 10 :=
  removeFlat bound197 (by decide +kernel)

lemma bound199 : Lower 5592405 3278 8 :=
  smallerPool bound76 (by decide +kernel) (by decide)

lemma bound200 : ExactInputs 14646775 3278 10 :=
  removeFlat bound199 (by decide +kernel)

lemma bound202 : FullLower 9701733 5 :=
  switchGrid false [] [29,8] bound9 (by decide +kernel)

lemma bound204 : FullLower 5592384 5 :=
  switchGrid true [10,9,8] [18,4,2] bound9 (by decide +kernel)

lemma bound206 : FullLower 5591061 5 :=
  switchGrid false [9,2] [4,3,1] bound6 (by decide +kernel)

lemma bound209 : FullLower 5506389 5 :=
  switchGrid false [] [8] bound9 (by decide +kernel)

lemma bound213 : FullLower 1864135 6 :=
  switchGrid true [3] [20,19,17,10] bound139 (by decide +kernel)

def query215 : GridQuery := ⟨14646775,12734582,1912193,(2^100-1),9150170671482912,10008068982196514,10,[(5592405,8),(9701733,6),(5592384,6),(5591061,6),(87381,6),(5506389,6),(29127,6),(9853285,7),(1864135,7)]⟩
def seeds215 := (query215.seeds (inpA 3279) true)
def forest215d1 := query215.descend 9 seeds215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test215d1 : forest215d1.all (query215.stops 9) = true := by
  change (forest215d1.drop 0).all (query215.stops 9) = true
  iterate 14
    refine all_next forest215d1 (query215.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test215d0 : seeds215.all (query215.stops 10) = true :=
  deeper query215 7 seeds215 (by decide +kernel) test215d1
lemma bound215 : ExactInputs 14646775 3279 10 :=
  queryRoot query215 (by decide +kernel) (bc (subRefuteFrom_of_full 3279 bound25) (bc (subRefuteFrom_of_full 3279 bound202) (bc (subRefuteFrom_of_full 3279 bound204) (bc (subRefuteFrom_of_full 3279 bound206) (bc (subRefuteFrom_of_full 3279 bound187) (bc (subRefuteFrom_of_full 3279 bound209) (bc (subRefuteFrom_of_full 3279 bound6) (bc (subRefuteFrom_of_full 3279 bound170) (bc (subRefuteFrom_of_full 3279 bound213) (ball_nil)))))))))) test215d0

def query220 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),8521760,9054370,9,[(5059795,7),(9320675,7),(13578291,7),(13581504,7)]⟩
def seeds220 := (query220.seeds (inpA 3143) false)
def forest220d1 := query220.descend 8 seeds220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test220d1 : forest220d1.all (query220.stops 8) = true := by
  change (forest220d1.drop 0).all (query220.stops 8) = true
  iterate 11
    refine all_next forest220d1 (query220.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test220d0 : seeds220.all (query220.stops 9) = true :=
  deeper query220 6 seeds220 (by decide +kernel) test220d1
lemma bound220 : Lower 13581555 3143 9 :=
  queryInitial query220 (by decide +kernel) (bc (subRefuteFrom_of_full 3143 bound154) (bc (subRefuteFrom_of_full 3143 bound134) (bc (subRefuteFrom_of_full 3143 bound43) (bc (subRefuteFrom_of_full 3143 bound139) (ball_nil))))) test220d0

lemma bound221 : Lower 13581555 3399 9 :=
  smallerPool bound220 (by decide +kernel) (by decide)

lemma bound222 : ExactInputs 14646775 3399 10 :=
  removeFlat bound221 (by decide +kernel)

def query228 : GridQuery := ⟨162279,151654,10625,34359738367,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test228d0 : (query228.seeds INP_ALL false).all (query228.stops 5) = true := by
  decide +kernel
lemma bound228 : FullLower 162279 5 :=
  queryInitial query228 (by decide +kernel) (ball_nil) test228d0

def query232 : GridQuery := ⟨10385856,8540224,1845632,34359738367,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test232d0 : (query232.seeds INP_ALL false).all (query232.stops 5) = true := by
  decide +kernel
lemma bound232 : FullLower 10385856 5 :=
  queryInitial query232 (by decide +kernel) (ball_nil) test232d0

lemma bound235 : FullLower 9320640 4 :=
  switchGrid true [5,4,1,9,2] [6,3] bound162 (by decide +kernel)

lemma bound237 : FullLower 12483 3 :=
  switchGrid true [] [] bound20 (by decide +kernel)

def query239 : GridQuery := ⟨28679,20486,8193,255,0,0,3,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test239d0 : (query239.seeds INP_ALL false).all (query239.stops 3) = true := by
  decide +kernel
lemma bound239 : FullLower 28679 3 :=
  queryInitial query239 (by decide +kernel) (ball_nil) test239d0

def query241 : GridQuery := ⟨10385895,8540262,1845633,(2^64-1),(((133152) <<< 60) + 585610922974906400),(((153956) <<< 60) + 658526345496508578),9,[(1864135,7),(9320675,7),(29127,6),(145635,6),(9853285,7),(162279,6),(9177315,6),(10383399,6),(10385856,6),(1863687,5),(9320640,5),(12483,4),(28679,4)]⟩
def seeds241 := (query241.seeds (inpA 2379) false)
def forest241d1 := query241.descend 8 seeds241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test241d1 : forest241d1.all (query241.stops 8) = true := by
  change (forest241d1.drop 0).all (query241.stops 8) = true
  iterate 11
    refine all_next forest241d1 (query241.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test241d0 : seeds241.all (query241.stops 9) = true :=
  deeper query241 6 seeds241 (by decide +kernel) test241d1
lemma bound241 : Lower 10385895 2379 9 :=
  queryInitial query241 (by decide +kernel) (bc (subRefuteFrom_of_full 2379 bound213) (bc (subRefuteFrom_of_full 2379 bound134) (bc (subRefuteFrom_of_full 2379 bound6) (bc (subRefuteFrom_of_full 2379 bound141) (bc (subRefuteFrom_of_full 2379 bound170) (bc (subRefuteFrom_of_full 2379 bound228) (bc (subRefuteFrom_of_full 2379 bound160) (bc (subRefuteFrom_of_full 2379 bound61) (bc (subRefuteFrom_of_full 2379 bound232) (bc (subRefuteFrom_of_full 2379 bound162) (bc (subRefuteFrom_of_full 2379 bound235) (bc (subRefuteFrom_of_full 2379 bound237) (bc (subRefuteFrom_of_full 2379 bound239) (ball_nil)))))))))))))) test241d0

lemma bound242 : Lower 10385895 3403 9 :=
  smallerPool bound241 (by decide +kernel) (by decide)

lemma bound243 : ExactInputs 14646775 3403 10 :=
  removeFlat bound242 (by decide +kernel)

def query248 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),8521760,9316514,9,[(5059795,7),(9320675,7),(13581504,7),(145635,6)]⟩
def seeds248 := (query248.seeds (inpA 3149) false)
def forest248d1 := query248.descend 8 seeds248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test248d1 : forest248d1.all (query248.stops 8) = true := by
  change (forest248d1.drop 0).all (query248.stops 8) = true
  iterate 10
    refine all_next forest248d1 (query248.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test248d0 : seeds248.all (query248.stops 9) = true :=
  deeper query248 6 seeds248 (by decide +kernel) test248d1
lemma bound248 : Lower 13581555 3149 9 :=
  queryInitial query248 (by decide +kernel) (bc (subRefuteFrom_of_full 3149 bound154) (bc (subRefuteFrom_of_full 3149 bound134) (bc (subRefuteFrom_of_full 3149 bound139) (bc (subRefuteFrom_of_full 3149 bound141) (ball_nil))))) test248d0

lemma bound249 : Lower 13581555 3405 9 :=
  smallerPool bound248 (by decide +kernel) (by decide)

lemma bound250 : ExactInputs 14646775 3405 10 :=
  removeFlat bound249 (by decide +kernel)

def query255 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),8521760,9316514,9,[(5059795,7),(9320675,7),(13578291,7),(145635,6)]⟩
def seeds255 := (query255.seeds (inpA 3150) false)
def forest255d1 := query255.descend 8 seeds255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test255d1 : forest255d1.all (query255.stops 8) = true := by
  change (forest255d1.drop 0).all (query255.stops 8) = true
  iterate 11
    refine all_next forest255d1 (query255.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test255d0 : seeds255.all (query255.stops 9) = true :=
  deeper query255 6 seeds255 (by decide +kernel) test255d1
lemma bound255 : Lower 13581555 3150 9 :=
  queryInitial query255 (by decide +kernel) (bc (subRefuteFrom_of_full 3150 bound154) (bc (subRefuteFrom_of_full 3150 bound134) (bc (subRefuteFrom_of_full 3150 bound43) (bc (subRefuteFrom_of_full 3150 bound141) (ball_nil))))) test255d0

lemma bound256 : Lower 13581555 3406 9 :=
  smallerPool bound255 (by decide +kernel) (by decide)

lemma bound257 : ExactInputs 14646775 3406 10 :=
  removeFlat bound256 (by decide +kernel)

def query258 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,32,32,8,[(5592405,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test258d0 : (query258.seeds INP_ALL false).all (query258.stops 8) = true := by
  decide +kernel
lemma bound258 : FullLower 6125015 8 :=
  queryInitial query258 (by decide +kernel) (bc bound25 (ball_nil)) test258d0

def query263 : GridQuery := ⟨1864128,20544,1843584,262143,0,0,3,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test263d0 : (query263.seeds INP_ALL false).all (query263.stops 3) = true := by
  decide +kernel
lemma bound263 : FullLower 1864128 3 :=
  queryInitial query263 (by decide +kernel) (ball_nil) test263d0

lemma bound264 : FullLower 10119552 3 :=
  switchGrid true [17,16,13,9] [12,3] bound263 (by decide +kernel)

lemma bound267 : FullLower 5058579 5 :=
  switchGrid false [8] [] bound9 (by decide +kernel)

def query270 : GridQuery := ⟨14646775,12734582,1912193,(2^100-1),142971416741920,156444830615649,10,[(6125015,9),(13581555,9),(9177315,6),(13581504,7),(10119552,4),(145635,6),(5058579,6),(1864135,7)]⟩
def seeds270 := (query270.seeds (inpA 3407) true)
def forest270d1 := query270.descend 9 seeds270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test270d1 : forest270d1.all (query270.stops 9) = true := by
  change (forest270d1.drop 0).all (query270.stops 9) = true
  iterate 15
    refine all_next forest270d1 (query270.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test270d0 : seeds270.all (query270.stops 10) = true :=
  deeper query270 7 seeds270 (by decide +kernel) test270d1
lemma bound270 : ExactInputs 14646775 3407 10 :=
  queryRoot query270 (by decide +kernel) (bc (subRefuteFrom_of_full 3407 bound258) (bc (subRefuteFrom_of_full 3407 bound155) (bc (subRefuteFrom_of_full 3407 bound160) (bc (subRefuteFrom_of_full 3407 bound139) (bc (subRefuteFrom_of_full 3407 bound264) (bc (subRefuteFrom_of_full 3407 bound141) (bc (subRefuteFrom_of_full 3407 bound267) (bc (subRefuteFrom_of_full 3407 bound213) (ball_nil))))))))) test270d0

def query271 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test271d0 : (query271.seeds (inpA 1415) false).all (query271.stops 9) = true := by
  decide +kernel
lemma bound271 : Lower 6125015 1415 9 :=
  queryInitial query271 (by decide +kernel) (ball_nil) test271d0

lemma bound272 : Lower 6125015 3463 9 :=
  smallerPool bound271 (by decide +kernel) (by decide)

lemma bound273 : ExactInputs 14646775 3463 10 :=
  removeFlat bound272 (by decide +kernel)

def query274 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test274d0 : (query274.seeds (inpA 3339) false).all (query274.stops 9) = true := by
  decide +kernel
lemma bound274 : Lower 14114165 3339 9 :=
  queryInitial query274 (by decide +kernel) (ball_nil) test274d0

lemma bound275 : Lower 14114165 3467 9 :=
  smallerPool bound274 (by decide +kernel) (by decide)

lemma bound276 : ExactInputs 14646775 3467 10 :=
  removeFlat bound275 (by decide +kernel)

lemma bound277 : Lower 5592405 3469 8 :=
  smallerPool bound113 (by decide +kernel) (by decide)

lemma bound278 : ExactInputs 14646775 3469 10 :=
  removeFlat bound277 (by decide +kernel)

def query279 : GridQuery := ⟨5592405,4214868,1377537,68719476735,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test279d0 : (query279.seeds (inpA 1294) false).all (query279.stops 8) = true := by
  decide +kernel
lemma bound279 : Lower 5592405 1294 8 :=
  queryInitial query279 (by decide +kernel) (ball_nil) test279d0

lemma bound280 : Lower 5592405 3470 8 :=
  smallerPool bound279 (by decide +kernel) (by decide)

lemma bound281 : ExactInputs 14646775 3470 10 :=
  removeFlat bound280 (by decide +kernel)

def query286 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,8521760,9054369,9,[(5592405,8),(9853285,7),(13048945,7),(14110773,7)]⟩
def seeds286 := (query286.seeds (inpA 3343) false)
def forest286d1 := query286.descend 8 seeds286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test286d1 : forest286d1.all (query286.stops 8) = true := by
  change (forest286d1.drop 0).all (query286.stops 8) = true
  iterate 41
    refine all_next forest286d1 (query286.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test286d0 : seeds286.all (query286.stops 9) = true :=
  deeper query286 6 seeds286 (by decide +kernel) test286d1
lemma bound286 : Lower 14114165 3343 9 :=
  queryInitial query286 (by decide +kernel) (bc (subRefuteFrom_of_full 3343 bound25) (bc (subRefuteFrom_of_full 3343 bound170) (bc (subRefuteFrom_of_full 3343 bound137) (bc (subRefuteFrom_of_full 3343 bound168) (ball_nil))))) test286d0

lemma bound287 : Lower 14114165 3471 9 :=
  smallerPool bound286 (by decide +kernel) (by decide)

lemma bound288 : ExactInputs 14646775 3471 10 :=
  removeFlat bound287 (by decide +kernel)

lemma bound291 : FullLower 14114112 6 :=
  switchGrid false [12,3,1] [17,13,9,4] bound48 (by decide +kernel)

def query294 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,8521760,9054369,9,[(5592405,8),(14110773,7),(14114112,7),(9853285,7)]⟩
def seeds294 := (query294.seeds (inpA 3399) false)
def forest294d1 := query294.descend 8 seeds294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test294d1 : forest294d1.all (query294.stops 8) = true := by
  change (forest294d1.drop 0).all (query294.stops 8) = true
  iterate 52
    refine all_next forest294d1 (query294.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test294d0 : seeds294.all (query294.stops 9) = true :=
  deeper query294 6 seeds294 (by decide +kernel) test294d1
lemma bound294 : Lower 14114165 3399 9 :=
  queryInitial query294 (by decide +kernel) (bc (subRefuteFrom_of_full 3399 bound25) (bc (subRefuteFrom_of_full 3399 bound168) (bc (subRefuteFrom_of_full 3399 bound291) (bc (subRefuteFrom_of_full 3399 bound170) (ball_nil))))) test294d0

lemma bound295 : Lower 14114165 3527 9 :=
  smallerPool bound294 (by decide +kernel) (by decide)

lemma bound296 : ExactInputs 14646775 3527 10 :=
  removeFlat bound295 (by decide +kernel)

def query301 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,8521760,9054369,9,[(5592405,8),(14110773,7),(14114112,7),(9853285,7)]⟩
def seeds301 := (query301.seeds (inpA 3403) false)
def forest301d1 := query301.descend 8 seeds301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test301d1 : forest301d1.all (query301.stops 8) = true := by
  change (forest301d1.drop 0).all (query301.stops 8) = true
  iterate 50
    refine all_next forest301d1 (query301.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test301d0 : seeds301.all (query301.stops 9) = true :=
  deeper query301 6 seeds301 (by decide +kernel) test301d1
lemma bound301 : Lower 14114165 3403 9 :=
  queryInitial query301 (by decide +kernel) (bc (subRefuteFrom_of_full 3403 bound25) (bc (subRefuteFrom_of_full 3403 bound168) (bc (subRefuteFrom_of_full 3403 bound291) (bc (subRefuteFrom_of_full 3403 bound170) (ball_nil))))) test301d0

lemma bound302 : Lower 14114165 3531 9 :=
  smallerPool bound301 (by decide +kernel) (by decide)

lemma bound303 : ExactInputs 14646775 3531 10 :=
  removeFlat bound302 (by decide +kernel)

lemma bound306 : FullLower 203889 5 :=
  switchGrid false [] [13,11,16,9] bound6 (by decide +kernel)

def query312 : GridQuery := ⟨14646775,12734582,1912193,(2^100-1),2233928386592,2513169434722,10,[(5592405,8),(13581555,9),(203889,6),(5506389,6),(9177315,6),(29127,6),(13048896,6)]⟩
def seeds312 := (query312.seeds (inpA 3533) true)
def forest312d1 := query312.descend 9 seeds312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test312d1 : forest312d1.all (query312.stops 9) = true := by
  change (forest312d1.drop 0).all (query312.stops 9) = true
  iterate 10
    refine all_next forest312d1 (query312.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test312d0 : seeds312.all (query312.stops 10) = true :=
  deeper query312 7 seeds312 (by decide +kernel) test312d1
lemma bound312 : ExactInputs 14646775 3533 10 :=
  queryRoot query312 (by decide +kernel) (bc (subRefuteFrom_of_full 3533 bound25) (bc (subRefuteFrom_of_full 3533 bound155) (bc (subRefuteFrom_of_full 3533 bound306) (bc (subRefuteFrom_of_full 3533 bound209) (bc (subRefuteFrom_of_full 3533 bound160) (bc (subRefuteFrom_of_full 3533 bound6) (bc (subRefuteFrom_of_full 3533 bound166) (ball_nil)))))))) test312d0

def query321 : GridQuery := ⟨14646775,12734582,1912193,(2^100-1),142971416741920,160842843834466,10,[(5592405,8),(13581555,9),(87381,6),(5506389,6),(145635,6),(9177315,6),(5591061,6),(4981971,6)]⟩
def seeds321 := (query321.seeds (inpA 3534) true)
def forest321d1 := query321.descend 9 seeds321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test321d1 : forest321d1.all (query321.stops 9) = true := by
  change (forest321d1.drop 0).all (query321.stops 9) = true
  iterate 10
    refine all_next forest321d1 (query321.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test321d0 : seeds321.all (query321.stops 10) = true :=
  deeper query321 7 seeds321 (by decide +kernel) test321d1
lemma bound321 : ExactInputs 14646775 3534 10 :=
  queryRoot query321 (by decide +kernel) (bc (subRefuteFrom_of_full 3534 bound25) (bc (subRefuteFrom_of_full 3534 bound155) (bc (subRefuteFrom_of_full 3534 bound187) (bc (subRefuteFrom_of_full 3534 bound209) (bc (subRefuteFrom_of_full 3534 bound141) (bc (subRefuteFrom_of_full 3534 bound160) (bc (subRefuteFrom_of_full 3534 bound206) (bc (subRefuteFrom_of_full 3534 bound9) (ball_nil))))))))) test321d0

def query331 : GridQuery := ⟨14646775,12734582,1912193,(2^100-1),9150170671482912,10289611604641890,10,[(5592405,8),(13581555,9),(9701733,6),(5591061,6),(145635,6),(13581504,7),(13847808,5),(13578291,7),(87381,6)]⟩
def seeds331 := (query331.seeds (inpA 3535) true)
def forest331d1 := query331.descend 9 seeds331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test331d1 : forest331d1.all (query331.stops 9) = true := by
  change (forest331d1.drop 0).all (query331.stops 9) = true
  iterate 20
    refine all_next forest331d1 (query331.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test331d0 : seeds331.all (query331.stops 10) = true :=
  deeper query331 7 seeds331 (by decide +kernel) test331d1
lemma bound331 : ExactInputs 14646775 3535 10 :=
  queryRoot query331 (by decide +kernel) (bc (subRefuteFrom_of_full 3535 bound25) (bc (subRefuteFrom_of_full 3535 bound155) (bc (subRefuteFrom_of_full 3535 bound202) (bc (subRefuteFrom_of_full 3535 bound206) (bc (subRefuteFrom_of_full 3535 bound141) (bc (subRefuteFrom_of_full 3535 bound139) (bc (subRefuteFrom_of_full 3535 bound163) (bc (subRefuteFrom_of_full 3535 bound43) (bc (subRefuteFrom_of_full 3535 bound187) (ball_nil)))))))))) test331d0

def masks332 : List ℕ := [1479,1483,1485,1486,1487,2503,2507,2509,2510,2511,3271,3275,3277,3278,3279,3399,3403,3405,3406,3407,3463,3467,3469,3470,3471,3527,3531,3533,3534,3535]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover332 : maskListCovers 14646775 10 INP_ALL masks332 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound332 : FullLower 14646775 10 :=
  partitionInputs (by decide +kernel) cover332 (bc bound130 (bc bound133 (bc bound145 (bc bound152 (bc bound172 (bc bound175 (bc bound177 (bc bound180 (bc bound183 (bc bound191 (bc bound194 (bc bound196 (bc bound198 (bc bound200 (bc bound215 (bc bound222 (bc bound243 (bc bound250 (bc bound257 (bc bound270 (bc bound273 (bc bound276 (bc bound278 (bc bound281 (bc bound288 (bc bound296 (bc bound303 (bc bound312 (bc bound321 (bc bound331 (ball_nil)))))))))))))))))))))))))))))))

lemma bound333 : FullLower 16510910 10 :=
  switchGrid false [] [3] bound332 (by decide +kernel)

def query335 : GridQuery := ⟨31146116957,1077936724,30068180233,1152921504606846975,0,0,9,[]⟩
def seeds335 := (query335.seeds (inpA 843) false)
def forest335d1 := query335.descend 8 seeds335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test335d1 : forest335d1.all (query335.stops 8) = true := by
  change (forest335d1.drop 0).all (query335.stops 8) = true
  iterate 14
    refine all_next forest335d1 (query335.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test335d0 : seeds335.all (query335.stops 9) = true :=
  deeper query335 6 seeds335 (by decide +kernel) test335d1
lemma bound335 : Lower 31146116957 843 9 :=
  queryInitial query335 (by decide +kernel) (ball_nil) test335d0

lemma bound336 : Lower 48330181485 1871 9 :=
  switchGrid false [] [29] bound335 (by decide +kernel)

lemma bound337 : ExactInputs 65514495869 1871 11 :=
  removeFlat bound336 (by decide +kernel)

lemma bound338 : Lower 5059795 3211 6 :=
  subRefuteFrom_of_full 3211 bound154

lemma bound339 : Lower 9320675 3211 6 :=
  subRefuteFrom_of_full 3211 bound134

lemma bound340 : Lower 13048945 3211 6 :=
  subRefuteFrom_of_full 3211 bound137

lemma bound341 : Lower 13578291 3211 6 :=
  subRefuteFrom_of_full 3211 bound43

def query342 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),8521760,9054370,9,[(5059795,7),(9320675,7),(13048945,7),(13578291,7)]⟩
def seeds342 := (query342.seeds (inpA 3211) false)
def forest342d1 := query342.descend 8 seeds342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test342d1 : forest342d1.all (query342.stops 8) = true := by
  change (forest342d1.drop 0).all (query342.stops 8) = true
  iterate 10
    refine all_next forest342d1 (query342.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test342d0 : seeds342.all (query342.stops 9) = true :=
  deeper query342 6 seeds342 (by decide +kernel) test342d1
lemma bound342 : Lower 13581555 3211 9 :=
  queryInitial query342 (by decide +kernel) (bc bound338 (bc bound339 (bc bound340 (bc bound341 (ball_nil))))) test342d0

lemma bound343 : Lower 61218463296 1895 9 :=
  switchGrid true [17,10] [9,18,5,10,2] bound342 (by decide +kernel)

lemma bound344 : ExactInputs 65514495869 1895 11 :=
  removeFlat bound343 (by decide +kernel)

lemma bound345 : Lower 14114165 1899 9 :=
  smallerPool bound131 (by decide +kernel) (by decide)

lemma bound346 : ExactInputs 65514495869 1899 11 :=
  removeFlat bound345 (by decide +kernel)

def query347 : GridQuery := ⟨31146116957,1077936724,30068180233,1152921504606846975,0,0,9,[]⟩
def seeds347 := (query347.seeds (inpA 873) false)
def forest347d1 := query347.descend 8 seeds347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test347d1 : forest347d1.all (query347.stops 8) = true := by
  change (forest347d1.drop 0).all (query347.stops 8) = true
  iterate 14
    refine all_next forest347d1 (query347.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test347d0 : seeds347.all (query347.stops 9) = true :=
  deeper query347 6 seeds347 (by decide +kernel) test347d1
lemma bound347 : Lower 31146116957 873 9 :=
  queryInitial query347 (by decide +kernel) (ball_nil) test347d0

lemma bound348 : Lower 48330181485 1901 9 :=
  switchGrid false [] [29] bound347 (by decide +kernel)

lemma bound349 : ExactInputs 65514495869 1901 11 :=
  removeFlat bound348 (by decide +kernel)

lemma bound350 : Lower 61203521145 1902 9 :=
  switchGrid true [17,10] [9,20,17,10] bound342 (by decide +kernel)

lemma bound351 : ExactInputs 65514495869 1902 11 :=
  removeFlat bound350 (by decide +kernel)

lemma bound352 : FullLower 22554084693 6 :=
  switchGrid true [4,3,2,1] [23,19,6,4] bound153 (by decide +kernel)

lemma bound354 : FullLower 26850100825 6 :=
  switchGrid true [10,8] [11,10] bound153 (by decide +kernel)

lemma bound356 : FullLower 7604061 6 :=
  switchGrid false [] [8] bound153 (by decide +kernel)

lemma bound358 : FullLower 31138514781 6 :=
  switchGrid false [23,22,1] [19,6,8,4] bound153 (by decide +kernel)

def query360 : GridQuery := ⟨31146116957,1077936724,30068180233,1152921504606846975,8521760,9054370,9,[(22554084693,7),(26850100825,7),(7604061,7),(31138514781,7)]⟩
def seeds360 := (query360.seeds (inpA 875) false)
def forest360d1 := query360.descend 8 seeds360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test360d1 : forest360d1.all (query360.stops 8) = true := by
  change (forest360d1.drop 0).all (query360.stops 8) = true
  iterate 58
    refine all_next forest360d1 (query360.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test360d0 : seeds360.all (query360.stops 9) = true :=
  deeper query360 6 seeds360 (by decide +kernel) test360d1
lemma bound360 : Lower 31146116957 875 9 :=
  queryInitial query360 (by decide +kernel) (bc (subRefuteFrom_of_full 875 bound352) (bc (subRefuteFrom_of_full 875 bound354) (bc (subRefuteFrom_of_full 875 bound356) (bc (subRefuteFrom_of_full 875 bound358) (ball_nil))))) test360d0

lemma bound361 : Lower 48330181485 1903 9 :=
  switchGrid false [] [29] bound360 (by decide +kernel)

lemma bound362 : ExactInputs 65514495869 1903 11 :=
  removeFlat bound361 (by decide +kernel)

lemma bound363 : Lower 31146233885 2895 9 :=
  switchGrid false [23,19,10,2] [9,4] bound271 (by decide +kernel)

lemma bound364 : ExactInputs 65514495869 2895 11 :=
  removeFlat bound363 (by decide +kernel)

lemma bound365 : Lower 5592405 2919 8 :=
  smallerPool bound173 (by decide +kernel) (by decide)

lemma bound366 : ExactInputs 65514495869 2919 11 :=
  removeFlat bound365 (by decide +kernel)

lemma bound367 : Lower 5592405 2923 8 :=
  smallerPool bound0 (by decide +kernel) (by decide)

lemma bound368 : ExactInputs 65514495869 2923 11 :=
  removeFlat bound367 (by decide +kernel)

lemma bound369 : Lower 14114165 2925 9 :=
  smallerPool bound178 (by decide +kernel) (by decide)

lemma bound370 : ExactInputs 65514495869 2925 11 :=
  removeFlat bound369 (by decide +kernel)

def query371 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test371d0 : (query371.seeds (inpA 1419) false).all (query371.stops 9) = true := by
  decide +kernel
lemma bound371 : Lower 6125015 1419 9 :=
  queryInitial query371 (by decide +kernel) (ball_nil) test371d0

lemma bound372 : Lower 31146233885 2926 9 :=
  switchGrid false [23,19,10,2] [9,4] bound371 (by decide +kernel)

lemma bound373 : ExactInputs 65514495869 2926 11 :=
  removeFlat bound372 (by decide +kernel)

def query378 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,8521760,9054369,9,[(5592405,8),(1864135,7),(5059795,7),(6123543,7)]⟩
def seeds378 := (query378.seeds (inpA 1423) false)
def forest378d1 := query378.descend 8 seeds378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test378d1 : forest378d1.all (query378.stops 8) = true := by
  change (forest378d1.drop 0).all (query378.stops 8) = true
  iterate 41
    refine all_next forest378d1 (query378.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test378d0 : seeds378.all (query378.stops 9) = true :=
  deeper query378 6 seeds378 (by decide +kernel) test378d1
lemma bound378 : Lower 6125015 1423 9 :=
  queryInitial query378 (by decide +kernel) (bc (subRefuteFrom_of_full 1423 bound25) (bc (subRefuteFrom_of_full 1423 bound213) (bc (subRefuteFrom_of_full 1423 bound154) (bc (subRefuteFrom_of_full 1423 bound48) (ball_nil))))) test378d0

lemma bound379 : Lower 31146233885 2927 9 :=
  switchGrid false [23,19,10,2] [9,4] bound378 (by decide +kernel)

lemma bound380 : ExactInputs 65514495869 2927 11 :=
  removeFlat bound379 (by decide +kernel)

lemma bound381 : Lower 31138633565 3407 9 :=
  switchGrid true [10] [9,20,17,10] bound220 (by decide +kernel)

lemma bound382 : ExactInputs 65514495869 3407 11 :=
  removeFlat bound381 (by decide +kernel)

def query383 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test383d0 : (query383.seeds (inpA 3335) false).all (query383.stops 9) = true := by
  decide +kernel
lemma bound383 : Lower 14114165 3335 9 :=
  queryInitial query383 (by decide +kernel) (ball_nil) test383d0

lemma bound384 : Lower 15978300 3431 9 :=
  switchGrid false [] [3,1] bound383 (by decide +kernel)

lemma bound385 : ExactInputs 65514495869 3431 11 :=
  removeFlat bound384 (by decide +kernel)

lemma bound386 : Lower 15978300 3435 9 :=
  switchGrid false [] [3,1] bound274 (by decide +kernel)

lemma bound387 : ExactInputs 65514495869 3435 11 :=
  removeFlat bound386 (by decide +kernel)

lemma bound388 : Lower 7456540 3437 8 :=
  switchGrid false [] [3,1] bound113 (by decide +kernel)

lemma bound389 : ExactInputs 65514495869 3437 11 :=
  removeFlat bound388 (by decide +kernel)

lemma bound390 : Lower 7456540 3438 8 :=
  switchGrid false [] [3,1] bound279 (by decide +kernel)

lemma bound391 : ExactInputs 65514495869 3438 11 :=
  removeFlat bound390 (by decide +kernel)

lemma bound392 : Lower 15978300 3439 9 :=
  switchGrid false [] [3,1] bound286 (by decide +kernel)

lemma bound393 : ExactInputs 65514495869 3439 11 :=
  removeFlat bound392 (by decide +kernel)

lemma bound394 : Lower 22554169365 3663 8 :=
  switchGrid false [11,10] [] bound2 (by decide +kernel)

lemma bound395 : ExactInputs 65514495869 3663 11 :=
  removeFlat bound394 (by decide +kernel)

lemma bound396 : Lower 5592405 3687 8 :=
  smallerPool bound192 (by decide +kernel) (by decide)

lemma bound397 : ExactInputs 65514495869 3687 11 :=
  removeFlat bound396 (by decide +kernel)

lemma bound398 : Lower 5592405 3691 8 :=
  smallerPool bound115 (by decide +kernel) (by decide)

lemma bound399 : ExactInputs 65514495869 3691 11 :=
  removeFlat bound398 (by decide +kernel)

lemma bound400 : Lower 5592405 3693 8 :=
  smallerPool bound2 (by decide +kernel) (by decide)

lemma bound401 : ExactInputs 65514495869 3693 11 :=
  removeFlat bound400 (by decide +kernel)

lemma bound402 : Lower 5592405 3694 8 :=
  smallerPool bound76 (by decide +kernel) (by decide)

lemma bound403 : ExactInputs 65514495869 3694 11 :=
  removeFlat bound402 (by decide +kernel)

lemma bound404 : FullLower 31138633565 8 :=
  switchGrid true [10] [9,20,17,10] bound155 (by decide +kernel)

lemma bound406 : FullLower 31146233885 8 :=
  switchGrid false [23,19,10,2] [9,4] bound258 (by decide +kernel)

lemma bound409 : FullLower 7456540 7 :=
  switchGrid false [] [3,1] bound25 (by decide +kernel)

lemma bound411 : FullLower 22554169365 7 :=
  switchGrid false [11,10] [] bound25 (by decide +kernel)

def query413 : GridQuery := ⟨33285998559,3221226070,30064772489,72057594037927935,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test413d0 : (query413.seeds INP_ALL false).all (query413.stops 7) = true := by
  decide +kernel
lemma bound413 : FullLower 33285998559 7 :=
  queryInitial query413 (by decide +kernel) (ball_nil) test413d0

lemma bound414 : FullLower 22554170709 7 :=
  switchGrid true [25,11,8] [29,8] bound413 (by decide +kernel)

def query416 : GridQuery := ⟨15036113806,2147533318,12888580488,18014398509481983,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test416d0 : (query416.seeds INP_ALL false).all (query416.stops 7) = true := by
  decide +kernel
lemma bound416 : FullLower 15036113806 7 :=
  queryInitial query416 (by decide +kernel) (ball_nil) test416d0

lemma bound417 : FullLower 30072227612 7 :=
  switchGrid false [19,11,2] [19,10] bound416 (by decide +kernel)

def query419 : GridQuery := ⟨7722845,4248148,3474697,(2^64-1),32,31,7,[(5592405,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test419d0 : (query419.seeds INP_ALL false).all (query419.stops 7) = true := by
  decide +kernel
lemma bound419 : FullLower 7722845 7 :=
  queryInitial query419 (by decide +kernel) (bc bound25 (ball_nil)) test419d0

def query421 : GridQuery := ⟨31146116957,1077936724,30068180233,1152921504606846975,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test421d0 : (query421.seeds INP_ALL false).all (query421.stops 7) = true := by
  decide +kernel
lemma bound421 : FullLower 31146116957 7 :=
  queryInitial query421 (by decide +kernel) (ball_nil) test421d0

def query423 : GridQuery := ⟨391906775,339738710,52168065,9223372036854775807,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test423d0 : (query423.seeds INP_ALL false).all (query423.stops 7) = true := by
  decide +kernel
lemma bound423 : FullLower 391906775 7 :=
  queryInitial query423 (by decide +kernel) (ball_nil) test423d0

lemma bound424 : FullLower 31146235712 7 :=
  switchGrid false [23,19,10,2] [13,9,4] bound423 (by decide +kernel)

lemma bound428 : FullLower 30064887580 6 :=
  switchGrid true [10] [9,20,17,10] bound139 (by decide +kernel)

def query430 : GridQuery := ⟨31146235741,1077989972,30068245769,(2^99-1),(((133152) <<< 60) + 585610922974906400),(((145635) <<< 60) + 622211605660837985),10,[(31138633565,9),(31146233885,9),(5592405,8),(7456540,8),(22554169365,8),(22554170709,8),(30072227612,8),(7722845,8),(31146116957,8),(31146235712,8),(13958697805,7),(22554084693,7),(30064887580,7)]⟩
def seeds430 := (query430.seeds (inpA 1647) false)
def forest430d1 := query430.descend 9 seeds430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test430d1 : forest430d1.all (query430.stops 9) = true := by
  change (forest430d1.drop 0).all (query430.stops 9) = true
  iterate 32
    refine all_next forest430d1 (query430.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test430d0 : seeds430.all (query430.stops 10) = true :=
  deeper query430 7 seeds430 (by decide +kernel) test430d1
lemma bound430 : Lower 31146235741 1647 10 :=
  queryInitial query430 (by decide +kernel) (bc (subRefuteFrom_of_full 1647 bound404) (bc (subRefuteFrom_of_full 1647 bound406) (bc (subRefuteFrom_of_full 1647 bound25) (bc (subRefuteFrom_of_full 1647 bound409) (bc (subRefuteFrom_of_full 1647 bound411) (bc (subRefuteFrom_of_full 1647 bound414) (bc (subRefuteFrom_of_full 1647 bound417) (bc (subRefuteFrom_of_full 1647 bound419) (bc (subRefuteFrom_of_full 1647 bound421) (bc (subRefuteFrom_of_full 1647 bound424) (bc (subRefuteFrom_of_full 1647 bound83) (bc (subRefuteFrom_of_full 1647 bound352) (bc (subRefuteFrom_of_full 1647 bound428) (ball_nil)))))))))))))) test430d0

lemma bound431 : Lower 31146235741 3695 10 :=
  smallerPool bound430 (by decide +kernel) (by decide)

lemma bound432 : ExactInputs 65514495869 3695 11 :=
  removeFlat bound431 (by decide +kernel)

lemma bound433 : Lower 22554169365 3855 8 :=
  switchGrid false [11,10] [] bound113 (by decide +kernel)

lemma bound434 : ExactInputs 65514495869 3855 11 :=
  removeFlat bound433 (by decide +kernel)

lemma bound435 : Lower 14114165 3879 9 :=
  smallerPool bound383 (by decide +kernel) (by decide)

lemma bound436 : ExactInputs 65514495869 3879 11 :=
  removeFlat bound435 (by decide +kernel)

lemma bound437 : Lower 14114165 3883 9 :=
  smallerPool bound274 (by decide +kernel) (by decide)

lemma bound438 : ExactInputs 65514495869 3883 11 :=
  removeFlat bound437 (by decide +kernel)

lemma bound439 : Lower 5592405 3885 8 :=
  smallerPool bound113 (by decide +kernel) (by decide)

lemma bound440 : ExactInputs 65514495869 3885 11 :=
  removeFlat bound439 (by decide +kernel)

lemma bound441 : Lower 5592405 3886 8 :=
  smallerPool bound279 (by decide +kernel) (by decide)

lemma bound442 : ExactInputs 65514495869 3886 11 :=
  removeFlat bound441 (by decide +kernel)

lemma bound443 : Lower 14114165 3887 9 :=
  smallerPool bound286 (by decide +kernel) (by decide)

lemma bound444 : ExactInputs 65514495869 3887 11 :=
  removeFlat bound443 (by decide +kernel)

lemma bound451 : FullLower 31138631709 6 :=
  switchGrid false [23,22,2] [9,4] bound48 (by decide +kernel)

def query459 : GridQuery := ⟨31146235741,1077989972,30068245769,(2^99-1),(((133152) <<< 60) + 585610922974906400),(((145634) <<< 60) + 622211675454056545),10,[(31138633565,9),(31146233885,9),(22554169365,8),(31146116957,8),(31146235712,8),(31138514781,7),(31138631709,7),(5592405,8),(7456540,8),(22554170709,8),(30072227612,8),(13958697805,7),(22554084693,7)]⟩
def seeds459 := (query459.seeds (inpA 1871) false)
def forest459d1 := query459.descend 9 seeds459
def forest459d2 := query459.descend 8 forest459d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test459d2 : forest459d2.all (query459.stops 8) = true := by
  change (forest459d2.drop 0).all (query459.stops 8) = true
  iterate 148
    refine all_next forest459d2 (query459.stops 8) _ 12 (by decide +kernel) ?_
  decide +kernel
lemma test459d1 : forest459d1.all (query459.stops 9) = true :=
  deeper query459 6 forest459d1 (by decide +kernel) test459d2
lemma test459d0 : seeds459.all (query459.stops 10) = true :=
  deeper query459 7 seeds459 (by decide +kernel) test459d1
lemma bound459 : Lower 31146235741 1871 10 :=
  queryInitial query459 (by decide +kernel) (bc (subRefuteFrom_of_full 1871 bound404) (bc (subRefuteFrom_of_full 1871 bound406) (bc (subRefuteFrom_of_full 1871 bound411) (bc (subRefuteFrom_of_full 1871 bound421) (bc (subRefuteFrom_of_full 1871 bound424) (bc (subRefuteFrom_of_full 1871 bound358) (bc (subRefuteFrom_of_full 1871 bound451) (bc (subRefuteFrom_of_full 1871 bound25) (bc (subRefuteFrom_of_full 1871 bound409) (bc (subRefuteFrom_of_full 1871 bound414) (bc (subRefuteFrom_of_full 1871 bound417) (bc (subRefuteFrom_of_full 1871 bound83) (bc (subRefuteFrom_of_full 1871 bound352) (ball_nil)))))))))))))) test459d0

lemma bound460 : Lower 31146235741 3919 10 :=
  smallerPool bound459 (by decide +kernel) (by decide)

lemma bound461 : ExactInputs 65514495869 3919 11 :=
  removeFlat bound460 (by decide +kernel)

def query473 : GridQuery := ⟨975,582,393,65535,0,0,4,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test473d0 : (query473.seeds INP_ALL false).all (query473.stops 4) = true := by
  decide +kernel
lemma bound473 : FullLower 975 4 :=
  queryInitial query473 (by decide +kernel) (ball_nil) test473d0

lemma bound474 : FullLower 4527185 4 :=
  switchGrid true [10,9,8] [] bound473 (by decide +kernel)

lemma bound476 : FullLower 8788065 4 :=
  switchGrid true [17,16,15] [] bound66 (by decide +kernel)

def query478 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),(((133152) <<< 60) + 585610922974906400),(((149795) <<< 60) + 640511946986760354),9,[(5059795,7),(9320675,7),(13048945,7),(13578291,7),(13581504,7),(145635,6),(203889,6),(4981971,6),(5058579,6),(9177315,6),(13048896,6),(4527185,5),(8788065,5)]⟩
def seeds478 := (query478.seeds (inpA 3215) false)
def forest478d1 := query478.descend 8 seeds478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test478d1 : forest478d1.all (query478.stops 8) = true := by
  change (forest478d1.drop 0).all (query478.stops 8) = true
  iterate 45
    refine all_next forest478d1 (query478.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test478d0 : seeds478.all (query478.stops 9) = true :=
  deeper query478 6 seeds478 (by decide +kernel) test478d1
lemma bound478 : Lower 13581555 3215 9 :=
  queryInitial query478 (by decide +kernel) (bc (subRefuteFrom_of_full 3215 bound154) (bc (subRefuteFrom_of_full 3215 bound134) (bc (subRefuteFrom_of_full 3215 bound137) (bc (subRefuteFrom_of_full 3215 bound43) (bc (subRefuteFrom_of_full 3215 bound139) (bc (subRefuteFrom_of_full 3215 bound141) (bc (subRefuteFrom_of_full 3215 bound306) (bc (subRefuteFrom_of_full 3215 bound9) (bc (subRefuteFrom_of_full 3215 bound267) (bc (subRefuteFrom_of_full 3215 bound160) (bc (subRefuteFrom_of_full 3215 bound166) (bc (subRefuteFrom_of_full 3215 bound474) (bc (subRefuteFrom_of_full 3215 bound476) (ball_nil)))))))))))))) test478d0

lemma bound479 : Lower 61218463296 3943 9 :=
  switchGrid true [17,10] [9,18,5,10,2] bound478 (by decide +kernel)

lemma bound480 : ExactInputs 65514495869 3943 11 :=
  removeFlat bound479 (by decide +kernel)

lemma bound481 : Lower 14114165 3947 9 :=
  smallerPool bound301 (by decide +kernel) (by decide)

lemma bound482 : ExactInputs 65514495869 3947 11 :=
  removeFlat bound481 (by decide +kernel)

def query487 : GridQuery := ⟨31146116957,1077936724,30068180233,1152921504606846975,8521760,9054370,9,[(7604061,7),(31138514781,7),(22554084693,7),(26850100825,7)]⟩
def seeds487 := (query487.seeds (inpA 1897) false)
def forest487d1 := query487.descend 8 seeds487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test487d1 : forest487d1.all (query487.stops 8) = true := by
  change (forest487d1.drop 0).all (query487.stops 8) = true
  iterate 58
    refine all_next forest487d1 (query487.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test487d0 : seeds487.all (query487.stops 9) = true :=
  deeper query487 6 seeds487 (by decide +kernel) test487d1
lemma bound487 : Lower 31146116957 1897 9 :=
  queryInitial query487 (by decide +kernel) (bc (subRefuteFrom_of_full 1897 bound356) (bc (subRefuteFrom_of_full 1897 bound358) (bc (subRefuteFrom_of_full 1897 bound352) (bc (subRefuteFrom_of_full 1897 bound354) (ball_nil))))) test487d0

lemma bound488 : Lower 31146116957 3949 9 :=
  smallerPool bound487 (by decide +kernel) (by decide)

lemma bound489 : ExactInputs 65514495869 3949 11 :=
  removeFlat bound488 (by decide +kernel)

lemma bound490 : Lower 31138633565 3950 9 :=
  switchGrid true [10] [9,20,17,10] bound478 (by decide +kernel)

lemma bound491 : ExactInputs 65514495869 3950 11 :=
  removeFlat bound490 (by decide +kernel)

lemma bound493 : FullLower 44023417449 5 :=
  switchGrid false [23,22,1] [5,9,8,4] bound9 (by decide +kernel)

lemma bound496 : FullLower 61218463296 8 :=
  switchGrid true [17,10] [9,18,5,10,2] bound155 (by decide +kernel)

lemma bound502 : FullLower 14913024 5 :=
  switchGrid true [17,10,3] [3] bound6 (by decide +kernel)

lemma bound506 : FullLower 116508 5 :=
  switchGrid false [] [10,3] bound6 (by decide +kernel)

lemma bound508 : FullLower 44034333248 6 :=
  switchGrid true [17,16] [9,18,5,10,2] bound43 (by decide +kernel)

lemma bound511 : FullLower 61203521145 8 :=
  switchGrid true [17,10] [9,20,17,10] bound155 (by decide +kernel)

def query513 : GridQuery := ⟨65514495869,1086509684,64427986185,(2^156-1),(((545392672) <<< 60) + 585610922974906400),(((580012389) <<< 60) + 677112626434160995),11,[(5592405,8),(44023417449,6),(22554169365,8),(61218463296,9),(7456540,8),(31138633565,9),(39738146853,6),(9701733,6),(14913024,6),(52626395136,6),(203889,6),(116508,6),(44034333248,7),(13958697805,7),(61203521145,9)]⟩
def seeds513 := (query513.seeds (inpA 3951) true)
def forest513d1 := query513.descend 10 seeds513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test513d1 : forest513d1.all (query513.stops 10) = true := by
  change (forest513d1.drop 0).all (query513.stops 10) = true
  iterate 10
    refine all_next forest513d1 (query513.stops 10) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test513d0 : seeds513.all (query513.stops 11) = true :=
  deeper query513 8 seeds513 (by decide +kernel) test513d1
lemma bound513 : ExactInputs 65514495869 3951 11 :=
  queryRoot query513 (by decide +kernel) (bc (subRefuteFrom_of_full 3951 bound25) (bc (subRefuteFrom_of_full 3951 bound493) (bc (subRefuteFrom_of_full 3951 bound411) (bc (subRefuteFrom_of_full 3951 bound496) (bc (subRefuteFrom_of_full 3951 bound409) (bc (subRefuteFrom_of_full 3951 bound404) (bc (subRefuteFrom_of_full 3951 bound56) (bc (subRefuteFrom_of_full 3951 bound202) (bc (subRefuteFrom_of_full 3951 bound502) (bc (subRefuteFrom_of_full 3951 bound23) (bc (subRefuteFrom_of_full 3951 bound306) (bc (subRefuteFrom_of_full 3951 bound506) (bc (subRefuteFrom_of_full 3951 bound508) (bc (subRefuteFrom_of_full 3951 bound83) (bc (subRefuteFrom_of_full 3951 bound511) (ball_nil)))))))))))))))) test513d0

def masks514 : List ℕ := [1871,1895,1899,1901,1902,1903,2895,2919,2923,2925,2926,2927,3407,3431,3435,3437,3438,3439,3663,3687,3691,3693,3694,3695,3855,3879,3883,3885,3886,3887,3919,3943,3947,3949,3950,3951]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover514 : maskListCovers 65514495869 11 INP_ALL masks514 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound514 : FullLower 65514495869 11 :=
  partitionInputs (by decide +kernel) cover514 (bc bound337 (bc bound344 (bc bound346 (bc bound349 (bc bound351 (bc bound362 (bc bound364 (bc bound366 (bc bound368 (bc bound370 (bc bound373 (bc bound380 (bc bound382 (bc bound385 (bc bound387 (bc bound389 (bc bound391 (bc bound393 (bc bound395 (bc bound397 (bc bound399 (bc bound401 (bc bound403 (bc bound432 (bc bound434 (bc bound436 (bc bound438 (bc bound440 (bc bound442 (bc bound444 (bc bound461 (bc bound480 (bc bound482 (bc bound489 (bc bound491 (bc bound513 (ball_nil)))))))))))))))))))))))))))))))))))))

lemma bound515 : FullLower 66537905984 11 :=
  switchGrid false [4] [] bound514 (by decide +kernel)

lemma bound518 : Lower 41886157287 2047 9 :=
  switchGrid false [17,16] [29,8] bound189 (by decide +kernel)

lemma bound519 : FullLower 56922427445 8 :=
  switchGrid false [11,10] [] bound157 (by decide +kernel)

def query522 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),142971416741920,165309592516965,14,[(37590282275,9),(46892321472,9),(16510910,11),(66537905984,12),(14646775,11),(41886157287,10),(56922427445,9),(13581555,9)]⟩
def seeds522 := (query522.seeds (inpA 2047) true)
def forest522d1 := query522.descend 13 seeds522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test522d1 : forest522d1.all (query522.stops 13) = true := by
  change (forest522d1.drop 0).all (query522.stops 13) = true
  iterate 3
    refine all_next forest522d1 (query522.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test522d0 : seeds522.all (query522.stops 14) = true :=
  deeper query522 11 seeds522 (by decide +kernel) test522d1
lemma bound522 : ExactInputs 68719476735 2047 14 :=
  queryRoot query522 (by decide +kernel) (bc bound126 (bc bound127 (bc (subRefuteFrom_of_full 2047 bound333) (bc (subRefuteFrom_of_full 2047 bound515) (bc (subRefuteFrom_of_full 2047 bound332) (bc bound518 (bc (subRefuteFrom_of_full 2047 bound519) (bc (subRefuteFrom_of_full 2047 bound155) (ball_nil))))))))) test522d0

lemma bound523 : Lower 25088061440 3039 10 :=
  switchGrid true [25,8,17,9] [24,1,11,2] bound107 (by decide +kernel)

lemma bound524 : ExactInputs 68719476735 3039 14 :=
  removeFlat bound523 (by decide +kernel)

lemma bound529 : FullLower 70737 3 :=
  switchGrid true [10,9,8] [] bound20 (by decide +kernel)

lemma bound533 : FullLower 4527168 3 :=
  switchGrid true [10,9,8] [3] bound20 (by decide +kernel)

def query536 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),9150170671482912,10021400594237732,10,[(9177315,6),(203889,6),(4981971,6),(13048896,6),(70737,4),(145635,6),(12483,4),(4527168,4),(5059795,7)]⟩
def seeds536 := (query536.seeds (inpA 3213) true)
def forest536d1 := query536.descend 9 seeds536
def forest536d2 := query536.descend 8 forest536d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test536d2 : forest536d2.all (query536.stops 8) = true := by
  change (forest536d2.drop 0).all (query536.stops 8) = true
  iterate 91
    refine all_next forest536d2 (query536.stops 8) _ 12 (by decide +kernel) ?_
  decide +kernel
lemma test536d1 : forest536d1.all (query536.stops 9) = true :=
  deeper query536 6 forest536d1 (by decide +kernel) test536d2
lemma test536d0 : seeds536.all (query536.stops 10) = true :=
  deeper query536 7 seeds536 (by decide +kernel) test536d1
lemma bound536 : ExactInputs 13581555 3213 10 :=
  queryRoot query536 (by decide +kernel) (bc (subRefuteFrom_of_full 3213 bound160) (bc (subRefuteFrom_of_full 3213 bound306) (bc (subRefuteFrom_of_full 3213 bound9) (bc (subRefuteFrom_of_full 3213 bound166) (bc (subRefuteFrom_of_full 3213 bound529) (bc (subRefuteFrom_of_full 3213 bound141) (bc (subRefuteFrom_of_full 3213 bound237) (bc (subRefuteFrom_of_full 3213 bound533) (bc (subRefuteFrom_of_full 3213 bound154) (ball_nil)))))))))) test536d0

def masks537 : List ℕ := [3213]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover537 : maskListCovers 13581555 10 (inpA 3213) masks537 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound537 : Lower 13581555 3213 10 :=
  partitionInputs (by decide +kernel) cover537 (bc bound536 (ball_nil))

lemma bound538 : Lower 31625172800 3055 10 :=
  switchGrid true [10] [6,5,10,2] bound537 (by decide +kernel)

lemma bound539 : ExactInputs 68719476735 3055 14 :=
  removeFlat bound538 (by decide +kernel)

lemma bound542 : FullLower 117440967 5 :=
  switchGrid false [22] [20,16] bound9 (by decide +kernel)

lemma bound544 : FullLower 318768339 5 :=
  switchGrid false [22] [] bound9 (by decide +kernel)

lemma bound546 : FullLower 357827904 5 :=
  switchGrid true [4,3,2,1] [9,6,2] bound9 (by decide +kernel)

def query548 : GridQuery := ⟨6030807,4194390,1836417,34359738367,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test548d0 : (query548.seeds INP_ALL false).all (query548.stops 5) = true := by
  decide +kernel
lemma bound548 : FullLower 6030807 5 :=
  queryInitial query548 (by decide +kernel) (ball_nil) test548d0

def query550 : GridQuery := ⟨6124992,4214848,1910144,4294967295,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test550d0 : (query550.seeds INP_ALL false).all (query550.stops 5) = true := by
  decide +kernel
lemma bound550 : FullLower 6124992 5 :=
  queryInitial query550 (by decide +kernel) (ball_nil) test550d0

lemma bound551 : FullLower 119275975 5 :=
  switchGrid true [3] [13,15,10] bound550 (by decide +kernel)

lemma bound553 : FullLower 323749075 5 :=
  switchGrid true [4,3,1] [13,15,6,4] bound548 (by decide +kernel)

def query555 : GridQuery := ⟨13372659,12583026,789633,68719476735,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test555d0 : (query555.seeds INP_ALL false).all (query555.stops 5) = true := by
  decide +kernel
lemma bound555 : FullLower 13372659 5 :=
  queryInitial query555 (by decide +kernel) (ball_nil) test555d0

lemma bound556 : FullLower 357827925 5 :=
  switchGrid true [4,3,2,1] [23,19,6,4] bound555 (by decide +kernel)

lemma bound558 : FullLower 385877463 5 :=
  switchGrid false [22] [23,20,16] bound555 (by decide +kernel)

lemma bound560 : FullLower 391906752 5 :=
  switchGrid false [16,9] [4] bound550 (by decide +kernel)

lemma bound564 : FullLower 1365 3 :=
  switchGrid false [] [16,13,9] bound20 (by decide +kernel)

lemma bound566 : FullLower 4457553 3 :=
  switchGrid true [4,3,2,1] [15,1] bound20 (by decide +kernel)

def query568 : GridQuery := ⟨391906775,339738710,52168065,9223372036854775807,(((545392672) <<< 60) + 585610922974906400),(((647653796) <<< 60) + 658812288346769700),10,[(4981971,6),(5506389,6),(117440967,6),(318768339,6),(357827904,6),(6030807,6),(119275975,6),(323749075,6),(357827925,6),(385877463,6),(391906752,6),(455,4),(1235,4),(1365,4),(4457553,4)]⟩
def seeds568 := (query568.seeds (inpA 1433) false)
def forest568d1 := query568.descend 9 seeds568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test568d1 : forest568d1.all (query568.stops 9) = true := by
  change (forest568d1.drop 0).all (query568.stops 9) = true
  iterate 14
    refine all_next forest568d1 (query568.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test568d0 : seeds568.all (query568.stops 10) = true :=
  deeper query568 7 seeds568 (by decide +kernel) test568d1
lemma bound568 : Lower 391906775 1433 10 :=
  queryInitial query568 (by decide +kernel) (bc (subRefuteFrom_of_full 1433 bound9) (bc (subRefuteFrom_of_full 1433 bound209) (bc (subRefuteFrom_of_full 1433 bound542) (bc (subRefuteFrom_of_full 1433 bound544) (bc (subRefuteFrom_of_full 1433 bound546) (bc (subRefuteFrom_of_full 1433 bound548) (bc (subRefuteFrom_of_full 1433 bound551) (bc (subRefuteFrom_of_full 1433 bound553) (bc (subRefuteFrom_of_full 1433 bound556) (bc (subRefuteFrom_of_full 1433 bound558) (bc (subRefuteFrom_of_full 1433 bound560) (bc (subRefuteFrom_of_full 1433 bound20) (bc (subRefuteFrom_of_full 1433 bound100) (bc (subRefuteFrom_of_full 1433 bound564) (bc (subRefuteFrom_of_full 1433 bound566) (ball_nil)))))))))))))))) test568d0

lemma bound569 : Lower 31146235712 3063 10 :=
  switchGrid false [23,19,10,2] [13,9,4] bound568 (by decide +kernel)

lemma bound570 : ExactInputs 68719476735 3063 14 :=
  removeFlat bound569 (by decide +kernel)

lemma bound571 : Lower 28998217755 3067 10 :=
  switchGrid false [8] [] bound107 (by decide +kernel)

lemma bound572 : ExactInputs 68719476735 3067 14 :=
  removeFlat bound571 (by decide +kernel)

lemma bound573 : Lower 28998108891 3069 10 :=
  smallerPool bound107 (by decide +kernel) (by decide)

lemma bound574 : ExactInputs 68719476735 3069 14 :=
  removeFlat bound573 (by decide +kernel)

lemma bound575 : FullLower 20406153235 7 :=
  switchGrid false [17,13,10] [8] bound25 (by decide +kernel)

lemma bound579 : FullLower 24696156183 6 :=
  switchGrid false [2] [22,1] bound40 (by decide +kernel)

lemma bound581 : FullLower 24702091287 6 :=
  switchGrid false [17,16] [8] bound48 (by decide +kernel)

lemma bound585 : FullLower 20401172499 5 :=
  switchGrid false [17,16,13,9] [10,9,8] bound6 (by decide +kernel)

lemma bound588 : FullLower 22548664341 5 :=
  switchGrid false [11,10,9] [10,9] bound6 (by decide +kernel)

lemma bound590 : FullLower 22554083349 5 :=
  switchGrid false [11,10,8] [8] bound9 (by decide +kernel)

def query593 : GridQuery := ⟨28998108864,3225420352,25772688512,34359738367,0,0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test593d0 : (query593.seeds INP_ALL false).all (query593.stops 6) = true := by
  decide +kernel
lemma bound593 : FullLower 28998108864 6 :=
  queryInitial query593 (by decide +kernel) (ball_nil) test593d0

lemma bound594 : FullLower 24702185472 6 :=
  switchGrid false [8] [15] bound593 (by decide +kernel)

lemma bound597 : FullLower 20406153216 5 :=
  switchGrid true [10,9] [29,1,9,2] bound9 (by decide +kernel)

def query599 : GridQuery := ⟨24702185495,3225440278,21476745217,(2^64-1),(((545392672) <<< 60) + 585610922974906400),(((613562596) <<< 60) + 658812288329726114),10,[(20406153235,8),(22554169365,8),(6123543,7),(24696156183,7),(24702091287,7),(5058579,6),(5591061,6),(20401172499,6),(20406075411,6),(22548664341,6),(22554083349,6),(7518056455,7),(24702185472,7),(7516221447,6),(20406153216,6)]⟩
def seeds599 := (query599.seeds (inpA 492) false)
def forest599d1 := query599.descend 9 seeds599
def forest599d2 := query599.descend 8 forest599d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test599d2 : forest599d2.all (query599.stops 8) = true := by
  change (forest599d2.drop 0).all (query599.stops 8) = true
  iterate 75
    refine all_next forest599d2 (query599.stops 8) _ 12 (by decide +kernel) ?_
  decide +kernel
lemma test599d1 : forest599d1.all (query599.stops 9) = true :=
  deeper query599 6 forest599d1 (by decide +kernel) test599d2
lemma test599d0 : seeds599.all (query599.stops 10) = true :=
  deeper query599 7 seeds599 (by decide +kernel) test599d1
lemma bound599 : Lower 24702185495 492 10 :=
  queryInitial query599 (by decide +kernel) (bc (subRefuteFrom_of_full 492 bound575) (bc (subRefuteFrom_of_full 492 bound411) (bc (subRefuteFrom_of_full 492 bound48) (bc (subRefuteFrom_of_full 492 bound579) (bc (subRefuteFrom_of_full 492 bound581) (bc (subRefuteFrom_of_full 492 bound267) (bc (subRefuteFrom_of_full 492 bound206) (bc (subRefuteFrom_of_full 492 bound585) (bc (subRefuteFrom_of_full 492 bound7) (bc (subRefuteFrom_of_full 492 bound588) (bc (subRefuteFrom_of_full 492 bound590) (bc (subRefuteFrom_of_full 492 bound59) (bc (subRefuteFrom_of_full 492 bound594) (bc (subRefuteFrom_of_full 492 bound63) (bc (subRefuteFrom_of_full 492 bound597) (ball_nil)))))))))))))))) test599d0

lemma bound600 : Lower 24702185495 3070 10 :=
  smallerPool bound599 (by decide +kernel) (by decide)

lemma bound601 : ExactInputs 68719476735 3070 14 :=
  removeFlat bound600 (by decide +kernel)

lemma bound602 : Lower 28998217728 3071 8 :=
  switchGrid false [8] [] bound4 (by decide +kernel)

lemma bound603 : Lower 6125015 3071 9 :=
  smallerPool bound189 (by decide +kernel) (by decide)

lemma bound604 : Lower 29444015808 3071 8 :=
  switchGrid false [22] [] bound4 (by decide +kernel)

lemma bound605 : Lower 7989150 3071 9 :=
  switchGrid false [] [3] bound189 (by decide +kernel)

lemma bound606 : Lower 31632773120 3071 9 :=
  switchGrid false [19,12,11,4] [9,4] bound378 (by decide +kernel)

lemma bound607 : Lower 31146116957 3071 9 :=
  smallerPool bound360 (by decide +kernel) (by decide)

def query609 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),2233928386592,2581888915749,14,[(28998217728,9),(6125015,10),(29444015808,9),(7989150,10),(31632773120,10),(31146116957,10),(13581555,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test609d0 : (query609.seeds (inpA 3071) true).all (query609.stops 14) = true := by
  decide +kernel
lemma bound609 : ExactInputs 68719476735 3071 14 :=
  queryRoot query609 (by decide +kernel) (bc bound602 (bc bound603 (bc bound604 (bc bound605 (bc bound606 (bc bound607 (bc (subRefuteFrom_of_full 3071 bound155) (ball_nil)))))))) test609d0

lemma bound610 : Lower 28991031003 1227 8 :=
  switchGrid true [10,8] [17,13,10] bound192 (by decide +kernel)

def query612 : GridQuery := ⟨28998108864,3225420352,25772688512,34359738367,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test612d0 : (query612.seeds (inpA 1762) false).all (query612.stops 8) = true := by
  decide +kernel
lemma bound612 : Lower 28998108864 1762 8 :=
  queryInitial query612 (by decide +kernel) (ball_nil) test612d0

lemma bound613 : Lower 28998108864 1250 8 :=
  smallerPool bound612 (by decide +kernel) (by decide)

lemma bound614 : Lower 27924104858 1227 8 :=
  switchGrid true [29] [23,19,10] bound613 (by decide +kernel)

def query615 : GridQuery := ⟨13581504,12718144,863360,34359738367,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test615d0 : (query615.seeds (inpA 3142) false).all (query615.stops 7) = true := by
  decide +kernel
lemma bound615 : Lower 13581504 3142 7 :=
  queryInitial query615 (by decide +kernel) (ball_nil) test615d0

lemma bound616 : Lower 28998107163 1227 7 :=
  switchGrid false [23,19,10,6,2] [19,11,4] bound615 (by decide +kernel)

lemma bound617 : FullLower 11811160779 5 :=
  switchGrid true [9,6,2] [17,16,15,1] bound6 (by decide +kernel)

lemma bound619 : FullLower 10737418890 3 :=
  switchGrid true [9,6,2] [17,16,15,1] bound20 (by decide +kernel)

def query622 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,2233928386592,2515316381985,10,[(28991031003,9),(26850100800,6),(27924104858,9),(28998107163,8),(11811160779,6),(10737418890,4),(26843547225,6)]⟩
def seeds622 := (query622.seeds (inpA 1227) true)
def forest622d1 := query622.descend 9 seeds622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test622d1 : forest622d1.all (query622.stops 9) = true := by
  change (forest622d1.drop 0).all (query622.stops 9) = true
  iterate 6
    refine all_next forest622d1 (query622.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test622d0 : seeds622.all (query622.stops 10) = true :=
  deeper query622 7 seeds622 (by decide +kernel) test622d1
lemma bound622 : ExactInputs 28998108891 1227 10 :=
  queryRoot query622 (by decide +kernel) (bc bound610 (bc (subRefuteFrom_of_full 1227 bound10) (bc bound614 (bc bound616 (bc (subRefuteFrom_of_full 1227 bound617) (bc (subRefuteFrom_of_full 1227 bound619) (bc (subRefuteFrom_of_full 1227 bound93) (ball_nil)))))))) test622d0

def masks623 : List ℕ := [1227]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover623 : maskListCovers 28998108891 10 (inpA 1227) masks623 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound623 : Lower 28998108891 1227 10 :=
  partitionInputs (by decide +kernel) cover623 (bc bound622 (ball_nil))

lemma bound624 : Lower 16357786575 3551 10 :=
  switchGrid false [22] [16] bound623 (by decide +kernel)

lemma bound625 : ExactInputs 68719476735 3551 14 :=
  removeFlat bound624 (by decide +kernel)

lemma bound627 : FullLower 45108338688 5 :=
  switchGrid false [11,10,2] [29,9,6,2] bound9 (by decide +kernel)

def query629 : GridQuery := ⟨62292471424,2160230912,60132240512,1152921504606846975,2080,2340,10,[(14913024,6),(45108338688,6)]⟩
def seeds629 := (query629.seeds (inpA 3238) true)
def forest629d1 := query629.descend 9 seeds629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test629d1 : forest629d1.all (query629.stops 9) = true := by
  change (forest629d1.drop 0).all (query629.stops 9) = true
  iterate 13
    refine all_next forest629d1 (query629.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test629d0 : seeds629.all (query629.stops 10) = true :=
  deeper query629 7 seeds629 (by decide +kernel) test629d1
lemma bound629 : ExactInputs 62292471424 3238 10 :=
  queryRoot query629 (by decide +kernel) (bc (subRefuteFrom_of_full 3238 bound502) (bc (subRefuteFrom_of_full 3238 bound627) (ball_nil))) test629d0

def masks630 : List ℕ := [3238]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover630 : maskListCovers 62292471424 10 (inpA 3238) masks630 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound630 : Lower 62292471424 3238 10 :=
  partitionInputs (by decide +kernel) cover630 (bc bound629 (ball_nil))

lemma bound631 : Lower 32715696000 3567 10 :=
  switchGrid false [22] [17] bound630 (by decide +kernel)

lemma bound632 : ExactInputs 68719476735 3567 14 :=
  removeFlat bound631 (by decide +kernel)

lemma bound633 : Lower 62292471424 3575 10 :=
  smallerPool bound630 (by decide +kernel) (by decide)

lemma bound634 : ExactInputs 68719476735 3575 14 :=
  removeFlat bound633 (by decide +kernel)

def query640 : GridQuery := ⟨95703,20566,75137,68719476735,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test640d0 : (query640.seeds INP_ALL false).all (query640.stops 5) = true := by
  decide +kernel
lemma bound640 : FullLower 95703 5 :=
  queryInitial query640 (by decide +kernel) (ball_nil) test640d0

lemma bound641 : FullLower 212211 5 :=
  switchGrid false [] [17,15] bound640 (by decide +kernel)

lemma bound645 : FullLower 208947 4 :=
  switchGrid false [2] [15,23,16,1] bound66 (by decide +kernel)

def query647 : GridQuery := ⟨13581555,12718194,863361,(2^64-1),(((133152) <<< 60) + 585610922974906400),(((153892) <<< 60) + 658812288329726179),10,[(5059795,7),(9320675,7),(13048945,7),(13578291,7),(13581504,7),(145635,6),(203889,6),(5058579,6),(13048896,6),(212211,6),(4981971,6),(9177315,6),(208947,5)]⟩
def seeds647 := (query647.seeds (inpA 3211) false)
def forest647d1 := query647.descend 9 seeds647
def forest647d2 := query647.descend 8 forest647d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test647d2 : forest647d2.all (query647.stops 8) = true := by
  change (forest647d2.drop 0).all (query647.stops 8) = true
  iterate 102
    refine all_next forest647d2 (query647.stops 8) _ 12 (by decide +kernel) ?_
  decide +kernel
lemma test647d1 : forest647d1.all (query647.stops 9) = true :=
  deeper query647 6 forest647d1 (by decide +kernel) test647d2
lemma test647d0 : seeds647.all (query647.stops 10) = true :=
  deeper query647 7 seeds647 (by decide +kernel) test647d1
lemma bound647 : Lower 13581555 3211 10 :=
  queryInitial query647 (by decide +kernel) (bc bound338 (bc bound339 (bc bound340 (bc bound341 (bc (subRefuteFrom_of_full 3211 bound139) (bc (subRefuteFrom_of_full 3211 bound141) (bc (subRefuteFrom_of_full 3211 bound306) (bc (subRefuteFrom_of_full 3211 bound267) (bc (subRefuteFrom_of_full 3211 bound166) (bc (subRefuteFrom_of_full 3211 bound641) (bc (subRefuteFrom_of_full 3211 bound9) (bc (subRefuteFrom_of_full 3211 bound160) (bc (subRefuteFrom_of_full 3211 bound645) (ball_nil)))))))))))))) test647d0

lemma bound648 : Lower 15445690 3579 10 :=
  switchGrid false [] [3,2] bound647 (by decide +kernel)

lemma bound649 : ExactInputs 68719476735 3579 14 :=
  removeFlat bound648 (by decide +kernel)

lemma bound661 : FullLower 220533 5 :=
  switchGrid false [] [10,9] bound228 (by decide +kernel)

lemma bound664 : FullLower 13897077 5 :=
  switchGrid false [] [8] bound555 (by decide +kernel)

def query666 : GridQuery := ⟨54093,53828,265,262143,0,0,4,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test666d0 : (query666.seeds INP_ALL false).all (query666.stops 4) = true := by
  decide +kernel
lemma bound666 : FullLower 54093 4 :=
  queryInitial query666 (by decide +kernel) (ball_nil) test666d0

lemma bound667 : FullLower 153957 4 :=
  switchGrid false [1] [23,22,2] bound666 (by decide +kernel)

def query669 : GridQuery := ⟨14114165,12734580,1379585,9223372036854775807,(((545392672) <<< 60) + 585610922974906400),(((630343971) <<< 60) + 658812288346503394),10,[(5592405,8),(9853285,7),(13048945,7),(14114112,7),(87381,6),(203889,6),(5506389,6),(5592384,6),(9701733,6),(13048896,6),(14110773,7),(220533,6),(5591061,6),(13897077,6),(153957,5)]⟩
def seeds669 := (query669.seeds (inpA 3341) false)
def forest669d1 := query669.descend 9 seeds669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test669d1 : forest669d1.all (query669.stops 9) = true := by
  change (forest669d1.drop 0).all (query669.stops 9) = true
  iterate 12
    refine all_next forest669d1 (query669.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test669d0 : seeds669.all (query669.stops 10) = true :=
  deeper query669 7 seeds669 (by decide +kernel) test669d1
lemma bound669 : Lower 14114165 3341 10 :=
  queryInitial query669 (by decide +kernel) (bc (subRefuteFrom_of_full 3341 bound25) (bc (subRefuteFrom_of_full 3341 bound170) (bc (subRefuteFrom_of_full 3341 bound137) (bc (subRefuteFrom_of_full 3341 bound291) (bc (subRefuteFrom_of_full 3341 bound187) (bc (subRefuteFrom_of_full 3341 bound306) (bc (subRefuteFrom_of_full 3341 bound209) (bc (subRefuteFrom_of_full 3341 bound204) (bc (subRefuteFrom_of_full 3341 bound202) (bc (subRefuteFrom_of_full 3341 bound166) (bc (subRefuteFrom_of_full 3341 bound168) (bc (subRefuteFrom_of_full 3341 bound661) (bc (subRefuteFrom_of_full 3341 bound206) (bc (subRefuteFrom_of_full 3341 bound664) (bc (subRefuteFrom_of_full 3341 bound667) (ball_nil)))))))))))))))) test669d0

lemma bound670 : Lower 15978300 3581 10 :=
  switchGrid false [] [3,1] bound669 (by decide +kernel)

lemma bound671 : ExactInputs 68719476735 3581 14 :=
  removeFlat bound670 (by decide +kernel)

lemma bound673 : Lower 5592405 1422 8 :=
  smallerPool bound279 (by decide +kernel) (by decide)

lemma bound677 : FullLower 4526097 3 :=
  switchGrid true [4,3,2,1] [12,3,1] bound20 (by decide +kernel)

def query682 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,9150170671482912,10302740245923940,10,[(29127,6),(5592405,9),(4981971,6),(5058579,6),(87381,6),(4526097,4),(5591061,6),(4457553,4),(5506389,6)]⟩
def seeds682 := (query682.seeds (inpA 1422) true)
def forest682d1 := query682.descend 9 seeds682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test682d1 : forest682d1.all (query682.stops 9) = true := by
  change (forest682d1.drop 0).all (query682.stops 9) = true
  iterate 10
    refine all_next forest682d1 (query682.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test682d0 : seeds682.all (query682.stops 10) = true :=
  deeper query682 7 seeds682 (by decide +kernel) test682d1
lemma bound682 : ExactInputs 6125015 1422 10 :=
  queryRoot query682 (by decide +kernel) (bc (subRefuteFrom_of_full 1422 bound6) (bc bound673 (bc (subRefuteFrom_of_full 1422 bound9) (bc (subRefuteFrom_of_full 1422 bound267) (bc (subRefuteFrom_of_full 1422 bound187) (bc (subRefuteFrom_of_full 1422 bound677) (bc (subRefuteFrom_of_full 1422 bound206) (bc (subRefuteFrom_of_full 1422 bound566) (bc (subRefuteFrom_of_full 1422 bound209) (ball_nil)))))))))) test682d0

def masks683 : List ℕ := [1422]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover683 : maskListCovers 6125015 10 (inpA 1422) masks683 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound683 : Lower 6125015 1422 10 :=
  partitionInputs (by decide +kernel) cover683 (bc bound682 (ball_nil))

lemma bound684 : Lower 7989150 3582 10 :=
  switchGrid false [] [3] bound683 (by decide +kernel)

lemma bound685 : ExactInputs 68719476735 3582 14 :=
  removeFlat bound684 (by decide +kernel)

lemma bound686 : Lower 28353496730 3583 8 :=
  switchGrid true [29] [23,10] bound612 (by decide +kernel)

lemma bound687 : Lower 15978300 3583 9 :=
  switchGrid false [] [3,1] bound286 (by decide +kernel)

lemma bound688 : Lower 45108169386 3583 8 :=
  switchGrid true [] [23,19,10] bound612 (by decide +kernel)

lemma bound689 : Lower 1022611200 3583 9 :=
  switchGrid false [4] [3,1] bound286 (by decide +kernel)

lemma bound690 : Lower 27924209690 3583 8 :=
  switchGrid true [29] [23,19,10,8] bound612 (by decide +kernel)

lemma bound691 : Lower 7989150 3583 9 :=
  switchGrid false [] [3] bound378 (by decide +kernel)

lemma bound693 : Lower 15445690 3583 9 :=
  switchGrid false [] [3,2] bound478 (by decide +kernel)

def query694 : GridQuery := ⟨3994575,53830,3940745,9223372036854775807,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test694d0 : (query694.seeds INP_ALL false).all (query694.stops 7) = true := by
  decide +kernel
lemma bound694 : FullLower 3994575 7 :=
  queryInitial query694 (by decide +kernel) (ball_nil) test694d0

lemma bound695 : FullLower 178923 6 :=
  switchGrid false [] [17,16] bound136 (by decide +kernel)

lemma bound696 : FullLower 11274987 6 :=
  switchGrid false [] [29] bound153 (by decide +kernel)

def query697 : GridQuery := ⟨11451115,8557154,2893961,(2^64-1),2080,2080,7,[(178923,7),(11274987,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test697d0 : (query697.seeds INP_ALL false).all (query697.stops 7) = true := by
  decide +kernel
lemma bound697 : FullLower 11451115 7 :=
  queryInitial query697 (by decide +kernel) (bc bound695 (bc bound696 (ball_nil))) test697d0

lemma bound698 : FullLower 251720655 7 :=
  switchGrid false [22] [26,17] bound697 (by decide +kernel)

def query699 : GridQuery := ⟨255652815,67162694,188490121,(2^96-1),2080,2080,8,[(3994575,8),(251720655,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test699d0 : (query699.seeds INP_ALL false).all (query699.stops 8) = true := by
  decide +kernel
lemma bound699 : FullLower 255652815 8 :=
  queryInitial query699 (by decide +kernel) (bc bound694 (bc bound698 (ball_nil))) test699d0

lemma bound701 : FullLower 31625172800 8 :=
  switchGrid true [10] [6,5,10,2] bound155 (by decide +kernel)

def query703 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),585610922974906400,677108230569220389,14,[(28353496730,9),(15978300,10),(45108169386,9),(1022611200,10),(27924209690,9),(7989150,10),(61203521145,9),(15445690,10),(255652815,9),(31625172800,9)]⟩
def seeds703 := (query703.seeds (inpA 3583) true)
def forest703d1 := query703.descend 13 seeds703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test703d1 : forest703d1.all (query703.stops 13) = true := by
  change (forest703d1.drop 0).all (query703.stops 13) = true
  iterate 3
    refine all_next forest703d1 (query703.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test703d0 : seeds703.all (query703.stops 14) = true :=
  deeper query703 11 seeds703 (by decide +kernel) test703d1
lemma bound703 : ExactInputs 68719476735 3583 14 :=
  queryRoot query703 (by decide +kernel) (bc bound686 (bc bound687 (bc bound688 (bc bound689 (bc bound690 (bc bound691 (bc (subRefuteFrom_of_full 3583 bound511) (bc bound693 (bc (subRefuteFrom_of_full 3583 bound699) (bc (subRefuteFrom_of_full 3583 bound701) (ball_nil))))))))))) test703d0

lemma bound704 : Lower 16357786575 3807 10 :=
  switchGrid false [22] [16] bound15 (by decide +kernel)

lemma bound705 : ExactInputs 68719476735 3807 14 :=
  removeFlat bound704 (by decide +kernel)

lemma bound706 : Lower 33806217216 3823 10 :=
  switchGrid false [22] [20,17] bound37 (by decide +kernel)

lemma bound707 : ExactInputs 68719476735 3823 14 :=
  removeFlat bound706 (by decide +kernel)

lemma bound708 : Lower 25088061440 3831 10 :=
  switchGrid true [25,8,17,9] [24,1,11,2] bound623 (by decide +kernel)

lemma bound709 : ExactInputs 68719476735 3831 14 :=
  removeFlat bound708 (by decide +kernel)

lemma bound710 : Lower 16106189775 3835 10 :=
  smallerPool bound87 (by decide +kernel) (by decide)

lemma bound711 : ExactInputs 68719476735 3835 14 :=
  removeFlat bound710 (by decide +kernel)

lemma bound712 : Lower 16357786575 3837 10 :=
  switchGrid false [22] [16] bound107 (by decide +kernel)

lemma bound713 : ExactInputs 68719476735 3837 14 :=
  removeFlat bound712 (by decide +kernel)

lemma bound714 : Lower 16106189775 3838 10 :=
  smallerPool bound123 (by decide +kernel) (by decide)

lemma bound715 : ExactInputs 68719476735 3838 14 :=
  removeFlat bound714 (by decide +kernel)

lemma bound716 : Lower 7633661959 3839 8 :=
  switchGrid true [27,19,11] [9,23,10] bound78 (by decide +kernel)

lemma bound718 : Lower 16357786560 3839 8 :=
  switchGrid false [22] [16] bound4 (by decide +kernel)

lemma bound719 : Lower 31632774976 3839 10 :=
  switchGrid false [4] [] bound430 (by decide +kernel)

lemma bound721 : FullLower 15032443790 7 :=
  switchGrid false [11,10,9,2] [22,1] bound25 (by decide +kernel)

lemma bound723 : FullLower 16106128335 7 :=
  switchGrid true [8] [17,13,10] bound25 (by decide +kernel)

lemma bound725 : FullLower 7516221895 6 :=
  switchGrid true [27,19,11,6,2] [17,16,12,3,1] bound40 (by decide +kernel)

def query728 : GridQuery := ⟨16106189775,3221279302,12884910473,9223372036854775807,8521760,9054305,9,[(15032443790,8),(16106128335,8),(7516221895,7),(13958697805,7)]⟩
def seeds728 := (query728.seeds (inpA 743) false)
def forest728d1 := query728.descend 8 seeds728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test728d1 : forest728d1.all (query728.stops 8) = true := by
  change (forest728d1.drop 0).all (query728.stops 8) = true
  iterate 36
    refine all_next forest728d1 (query728.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test728d0 : seeds728.all (query728.stops 9) = true :=
  deeper query728 6 seeds728 (by decide +kernel) test728d1
lemma bound728 : Lower 16106189775 743 9 :=
  queryInitial query728 (by decide +kernel) (bc (subRefuteFrom_of_full 743 bound721) (bc (subRefuteFrom_of_full 743 bound723) (bc (subRefuteFrom_of_full 743 bound725) (bc (subRefuteFrom_of_full 743 bound83) (ball_nil))))) test728d0

lemma bound729 : Lower 16106189775 3839 9 :=
  smallerPool bound728 (by decide +kernel) (by decide)

lemma bound730 : FullLower 503441310 8 :=
  switchGrid false [22] [18,5,2] bound155 (by decide +kernel)

lemma bound734 : FullLower 25087967255 8 :=
  switchGrid true [4,3,2,1] [9,8,5] bound155 (by decide +kernel)

lemma bound736 : FullLower 783813550 7 :=
  switchGrid false [] [29,3] bound423 (by decide +kernel)

def query738 : GridQuery := ⟨62292471424,2160230912,60132240512,1152921504606846975,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test738d0 : (query738.seeds INP_ALL false).all (query738.stops 8) = true := by
  decide +kernel
lemma bound738 : FullLower 62292471424 8 :=
  queryInitial query738 (by decide +kernel) (ball_nil) test738d0

lemma bound739 : FullLower 32715696000 8 :=
  switchGrid false [22] [17] bound738 (by decide +kernel)

lemma bound742 : FullLower 15032386446 5 :=
  switchGrid false [23,22] [18,1,10,2] bound9 (by decide +kernel)

def query746 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),(((34905131040) <<< 60) + 585610922974906400),(((43597850982) <<< 60) + 677117026628425957),14,[(7633661959,9),(16510910,11),(16357786560,9),(31632774976,11),(14646775,11),(16106189775,10),(503441310,9),(22554169365,8),(31138633565,9),(25087967255,9),(783813550,8),(32715696000,9),(5592405,8),(15032386446,6),(15032443790,8),(29127,6)]⟩
def seeds746 := (query746.seeds (inpA 3839) true)
def forest746d1 := query746.descend 13 seeds746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test746d1 : forest746d1.all (query746.stops 13) = true := by
  change (forest746d1.drop 0).all (query746.stops 13) = true
  iterate 4
    refine all_next forest746d1 (query746.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test746d0 : seeds746.all (query746.stops 14) = true :=
  deeper query746 11 seeds746 (by decide +kernel) test746d1
lemma bound746 : ExactInputs 68719476735 3839 14 :=
  queryRoot query746 (by decide +kernel) (bc bound716 (bc (subRefuteFrom_of_full 3839 bound333) (bc bound718 (bc bound719 (bc (subRefuteFrom_of_full 3839 bound332) (bc bound729 (bc (subRefuteFrom_of_full 3839 bound730) (bc (subRefuteFrom_of_full 3839 bound411) (bc (subRefuteFrom_of_full 3839 bound404) (bc (subRefuteFrom_of_full 3839 bound734) (bc (subRefuteFrom_of_full 3839 bound736) (bc (subRefuteFrom_of_full 3839 bound739) (bc (subRefuteFrom_of_full 3839 bound25) (bc (subRefuteFrom_of_full 3839 bound742) (bc (subRefuteFrom_of_full 3839 bound721) (bc (subRefuteFrom_of_full 3839 bound6) (ball_nil))))))))))))))))) test746d0

lemma bound747 : Lower 25082032151 3935 10 :=
  switchGrid false [10,5,9,2] [22,2,1] bound123 (by decide +kernel)

lemma bound748 : ExactInputs 68719476735 3935 14 :=
  removeFlat bound747 (by decide +kernel)

lemma bound749 : Lower 20406076627 1635 8 :=
  switchGrid false [17,16] [8] bound192 (by decide +kernel)

lemma bound750 : Lower 28998108864 1635 8 :=
  smallerPool bound612 (by decide +kernel) (by decide)

lemma bound751 : FullLower 6817434 5 :=
  switchGrid false [] [3,2] bound9 (by decide +kernel)

lemma bound753 : Lower 11814044363 1635 7 :=
  switchGrid true [9,2] [19,6,4] bound615 (by decide +kernel)

def query755 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,545392672,613042273,10,[(20406076627,9),(28998108864,9),(6817434,6),(11814044363,8),(20406075411,6)]⟩
def seeds755 := (query755.seeds (inpA 1635) true)
def forest755d1 := query755.descend 9 seeds755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test755d1 : forest755d1.all (query755.stops 9) = true := by
  change (forest755d1.drop 0).all (query755.stops 9) = true
  iterate 6
    refine all_next forest755d1 (query755.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test755d0 : seeds755.all (query755.stops 10) = true :=
  deeper query755 7 seeds755 (by decide +kernel) test755d1
lemma bound755 : ExactInputs 28998108891 1635 10 :=
  queryRoot query755 (by decide +kernel) (bc bound749 (bc bound750 (bc (subRefuteFrom_of_full 1635 bound751) (bc bound753 (bc (subRefuteFrom_of_full 1635 bound7) (ball_nil)))))) test755d0

def masks756 : List ℕ := [1635]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover756 : maskListCovers 28998108891 10 (inpA 1635) masks756 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound756 : Lower 28998108891 1635 10 :=
  partitionInputs (by decide +kernel) cover756 (bc bound755 (ball_nil))

lemma bound757 : Lower 16357786575 3951 10 :=
  switchGrid false [22] [16] bound756 (by decide +kernel)

lemma bound758 : ExactInputs 68719476735 3951 14 :=
  removeFlat bound757 (by decide +kernel)

lemma bound759 : Lower 28998108891 3959 10 :=
  smallerPool bound756 (by decide +kernel) (by decide)

lemma bound760 : ExactInputs 68719476735 3959 14 :=
  removeFlat bound759 (by decide +kernel)

lemma bound761 : Lower 28998108864 744 8 :=
  smallerPool bound4 (by decide +kernel) (by decide)

lemma bound762 : Lower 27924104858 1641 8 :=
  switchGrid true [29] [23,19,10] bound761 (by decide +kernel)

lemma bound763 : Lower 28991031003 1641 8 :=
  switchGrid true [10,8] [17,13,10] bound0 (by decide +kernel)

lemma bound764 : Lower 20406076627 1641 8 :=
  switchGrid false [17,16] [8] bound2 (by decide +kernel)

lemma bound767 : FullLower 20406076608 5 :=
  switchGrid true [10,9] [29,3,2] bound9 (by decide +kernel)

def query769 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,34905131040,39268259937,10,[(27924104858,9),(28991031003,9),(20406076627,9),(11811160779,6),(6817434,6),(20406076608,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test769d0 : (query769.seeds (inpA 1641) true).all (query769.stops 10) = true := by
  decide +kernel
lemma bound769 : ExactInputs 28998108891 1641 10 :=
  queryRoot query769 (by decide +kernel) (bc bound762 (bc bound763 (bc bound764 (bc (subRefuteFrom_of_full 1641 bound617) (bc (subRefuteFrom_of_full 1641 bound751) (bc (subRefuteFrom_of_full 1641 bound767) (ball_nil))))))) test769d0

def masks770 : List ℕ := [1641]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover770 : maskListCovers 28998108891 10 (inpA 1641) masks770 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound770 : Lower 28998108891 1641 10 :=
  partitionInputs (by decide +kernel) cover770 (bc bound769 (ball_nil))

lemma bound771 : Lower 28998217755 3963 10 :=
  switchGrid false [8] [] bound770 (by decide +kernel)

lemma bound772 : ExactInputs 68719476735 3963 14 :=
  removeFlat bound771 (by decide +kernel)

lemma bound773 : Lower 16357786575 3965 10 :=
  switchGrid false [22] [16] bound770 (by decide +kernel)

lemma bound774 : ExactInputs 68719476735 3965 14 :=
  removeFlat bound773 (by decide +kernel)

lemma bound775 : Lower 25082032151 3966 10 :=
  switchGrid false [10,5,9,2] [22,2,1] bound87 (by decide +kernel)

lemma bound776 : ExactInputs 68719476735 3966 14 :=
  removeFlat bound775 (by decide +kernel)

lemma bound777 : Lower 15267324800 3967 8 :=
  switchGrid true [26,17,13,9] [27,23,2] bound612 (by decide +kernel)

lemma bound778 : Lower 54774411315 3967 9 :=
  switchGrid false [5,9,2] [3,23,4,2,1] bound728 (by decide +kernel)

lemma bound782 : FullLower 11814044363 6 :=
  switchGrid true [9,2] [19,6,4] bound139 (by decide +kernel)

lemma bound784 : FullLower 27924104858 6 :=
  switchGrid true [29] [23,19,10] bound593 (by decide +kernel)

def query786 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,8521760,9054305,9,[(20406076627,8),(28991031003,8),(11814044363,7),(27924104858,7)]⟩
def seeds786 := (query786.seeds (inpA 1643) false)
def forest786d1 := query786.descend 8 seeds786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test786d1 : forest786d1.all (query786.stops 8) = true := by
  change (forest786d1.drop 0).all (query786.stops 8) = true
  iterate 36
    refine all_next forest786d1 (query786.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test786d0 : seeds786.all (query786.stops 9) = true :=
  deeper query786 6 seeds786 (by decide +kernel) test786d1
lemma bound786 : Lower 28998108891 1643 9 :=
  queryInitial query786 (by decide +kernel) (bc (subRefuteFrom_of_full 1643 bound96) (bc (subRefuteFrom_of_full 1643 bound98) (bc (subRefuteFrom_of_full 1643 bound782) (bc (subRefuteFrom_of_full 1643 bound784) (ball_nil))))) test786d0

lemma bound787 : Lower 46892321515 3967 9 :=
  switchGrid false [22] [29] bound786 (by decide +kernel)

lemma bound788 : Lower 25082032151 3967 9 :=
  switchGrid false [10,5,9,2] [22,2,1] bound728 (by decide +kernel)

lemma bound789 : Lower 62292467712 3967 8 :=
  switchGrid false [23,8] [5,10,2] bound4 (by decide +kernel)

lemma bound790 : Lower 16106188815 3967 8 :=
  smallerPool bound110 (by decide +kernel) (by decide)

def query791 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),2233928386592,2582962649381,14,[(15267324800,9),(54774411315,10),(16510910,11),(46892321515,10),(25082032151,10),(62292467712,9),(16106188815,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test791d0 : (query791.seeds (inpA 3967) true).all (query791.stops 14) = true := by
  decide +kernel
lemma bound791 : ExactInputs 68719476735 3967 14 :=
  queryRoot query791 (by decide +kernel) (bc bound777 (bc bound778 (bc (subRefuteFrom_of_full 3967 bound333) (bc bound787 (bc bound788 (bc bound789 (bc bound790 (ball_nil)))))))) test791d0

lemma bound792 : Lower 56922427445 3999 10 :=
  switchGrid false [11,10] [] bound669 (by decide +kernel)

lemma bound793 : ExactInputs 68719476735 3999 14 :=
  removeFlat bound792 (by decide +kernel)

lemma bound794 : Lower 25082033600 4015 10 :=
  switchGrid true [10,9] [24,5,3] bound683 (by decide +kernel)

lemma bound795 : ExactInputs 68719476735 4015 14 :=
  removeFlat bound794 (by decide +kernel)

lemma bound796 : Lower 54774414528 4023 10 :=
  switchGrid true [13,11,16,9] [29,3] bound683 (by decide +kernel)

lemma bound797 : ExactInputs 68719476735 4023 14 :=
  removeFlat bound796 (by decide +kernel)

lemma bound798 : Lower 15032443790 839 8 :=
  switchGrid false [11,10,9,2] [22,1] bound113 (by decide +kernel)

lemma bound799 : Lower 16106128335 839 8 :=
  switchGrid true [8] [17,13,10] bound115 (by decide +kernel)

lemma bound800 : Lower 16106188815 839 8 :=
  smallerPool bound110 (by decide +kernel) (by decide)

lemma bound802 : FullLower 11811205131 5 :=
  switchGrid true [9,6,2] [17,16,12,3,1] bound6 (by decide +kernel)

lemma bound804 : FullLower 7516193223 5 :=
  switchGrid false [17,16,15] [8] bound6 (by decide +kernel)

def query806 : GridQuery := ⟨16106189775,3221279302,12884910473,9223372036854775807,34905131040,39268259937,10,[(15032443790,9),(16106128335,9),(16106188815,9),(15032443776,6),(11811205131,6),(7516193223,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test806d0 : (query806.seeds (inpA 839) true).all (query806.stops 10) = true := by
  decide +kernel
lemma bound806 : ExactInputs 16106189775 839 10 :=
  queryRoot query806 (by decide +kernel) (bc bound798 (bc bound799 (bc bound800 (bc (subRefuteFrom_of_full 839 bound81) (bc (subRefuteFrom_of_full 839 bound802) (bc (subRefuteFrom_of_full 839 bound804) (ball_nil))))))) test806d0

def masks807 : List ℕ := [839]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover807 : maskListCovers 16106189775 10 (inpA 839) masks807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound807 : Lower 16106189775 839 10 :=
  partitionInputs (by decide +kernel) cover807 (bc bound806 (ball_nil))

lemma bound808 : Lower 25082032151 4027 10 :=
  switchGrid false [10,5,9,2] [22,2,1] bound807 (by decide +kernel)

lemma bound809 : ExactInputs 68719476735 4027 14 :=
  removeFlat bound808 (by decide +kernel)

lemma bound810 : Lower 14114165 4029 10 :=
  smallerPool bound669 (by decide +kernel) (by decide)

lemma bound811 : ExactInputs 68719476735 4029 14 :=
  removeFlat bound810 (by decide +kernel)

lemma bound812 : Lower 6125015 4030 10 :=
  smallerPool bound683 (by decide +kernel) (by decide)

lemma bound813 : ExactInputs 68719476735 4030 14 :=
  removeFlat bound812 (by decide +kernel)

lemma bound814 : Lower 7516221895 4031 8 :=
  switchGrid true [27,19,11,6,2] [17,16,12,3,1] bound78 (by decide +kernel)

lemma bound815 : Lower 903306560 4031 9 :=
  switchGrid false [4] [] bound286 (by decide +kernel)

def query820 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,8521760,9054305,9,[(20406076627,8),(28991031003,8),(11814044363,7),(26850100825,7)]⟩
def seeds820 := (query820.seeds (inpA 1707) false)
def forest820d1 := query820.descend 8 seeds820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test820d1 : forest820d1.all (query820.stops 8) = true := by
  change (forest820d1.drop 0).all (query820.stops 8) = true
  iterate 36
    refine all_next forest820d1 (query820.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test820d0 : seeds820.all (query820.stops 9) = true :=
  deeper query820 6 seeds820 (by decide +kernel) test820d1
lemma bound820 : Lower 28998108891 1707 9 :=
  queryInitial query820 (by decide +kernel) (bc (subRefuteFrom_of_full 1707 bound96) (bc (subRefuteFrom_of_full 1707 bound98) (bc (subRefuteFrom_of_full 1707 bound782) (bc (subRefuteFrom_of_full 1707 bound354) (ball_nil))))) test820d0

lemma bound821 : Lower 29444015835 4031 9 :=
  switchGrid false [22] [] bound820 (by decide +kernel)

lemma bound822 : Lower 56922427445 4031 9 :=
  switchGrid false [11,10] [] bound286 (by decide +kernel)

lemma bound824 : Lower 24702092759 4031 9 :=
  switchGrid false [17,16] [8] bound378 (by decide +kernel)

def query826 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),2233928386592,2581905688869,14,[(7516221895,9),(903306560,10),(29444015835,10),(56922427445,10),(61203521145,9),(24702092759,10),(31625172800,9)]⟩
def seeds826 := (query826.seeds (inpA 4031) true)
def forest826d1 := query826.descend 13 seeds826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test826d1 : forest826d1.all (query826.stops 13) = true := by
  change (forest826d1.drop 0).all (query826.stops 13) = true
  iterate 2
    refine all_next forest826d1 (query826.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test826d0 : seeds826.all (query826.stops 14) = true :=
  deeper query826 11 seeds826 (by decide +kernel) test826d1
lemma bound826 : ExactInputs 68719476735 4031 14 :=
  queryRoot query826 (by decide +kernel) (bc bound814 (bc bound815 (bc bound821 (bc bound822 (bc (subRefuteFrom_of_full 4031 bound511) (bc bound824 (bc (subRefuteFrom_of_full 4031 bound701) (ball_nil)))))))) test826d0

lemma bound827 : Lower 7633661959 4063 8 :=
  switchGrid true [27,19,11] [9,23,10] bound110 (by decide +kernel)

lemma bound828 : Lower 62292467712 4063 8 :=
  switchGrid false [23,8] [5,10,2] bound612 (by decide +kernel)

lemma bound831 : FullLower 28998107163 6 :=
  switchGrid false [23,19,10,6,2] [19,11,4] bound139 (by decide +kernel)

def query834 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,8521760,9054305,9,[(28991031003,8),(20406076627,8),(28998107163,7),(28998108864,7)]⟩
def seeds834 := (query834.seeds (inpA 1739) false)
def forest834d1 := query834.descend 8 seeds834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test834d1 : forest834d1.all (query834.stops 8) = true := by
  change (forest834d1.drop 0).all (query834.stops 8) = true
  iterate 36
    refine all_next forest834d1 (query834.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test834d0 : seeds834.all (query834.stops 9) = true :=
  deeper query834 6 seeds834 (by decide +kernel) test834d1
lemma bound834 : Lower 28998108891 1739 9 :=
  queryInitial query834 (by decide +kernel) (bc (subRefuteFrom_of_full 1739 bound98) (bc (subRefuteFrom_of_full 1739 bound96) (bc (subRefuteFrom_of_full 1739 bound831) (bc (subRefuteFrom_of_full 1739 bound593) (ball_nil))))) test834d0

lemma bound835 : Lower 46892321515 4063 9 :=
  switchGrid false [22] [29] bound834 (by decide +kernel)

lemma bound836 : Lower 31632774976 4063 10 :=
  switchGrid false [4] [] bound459 (by decide +kernel)

lemma bound837 : Lower 54774414528 4063 9 :=
  switchGrid true [13,11,16,9] [29,3] bound189 (by decide +kernel)

lemma bound839 : FullLower 32212379520 5 :=
  switchGrid false [23,22] [10,3] bound550 (by decide +kernel)

def query841 : GridQuery := ⟨62292233856,2160067072,60132166784,4294967295,0,0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test841d0 : (query841.seeds INP_ALL false).all (query841.stops 5) = true := by
  decide +kernel
lemma bound841 : FullLower 62292233856 5 :=
  queryInitial query841 (by decide +kernel) (ball_nil) test841d0

lemma bound842 : FullLower 32220241920 5 :=
  switchGrid false [9,8] [15,23,16] bound841 (by decide +kernel)

lemma bound844 : FullLower 7456512 5 :=
  switchGrid true [3,10,2] [18,4,2] bound9 (by decide +kernel)

def query846 : GridQuery := ⟨32220243840,2151727616,30068516224,36028797018963967,8521760,9320675,9,[(15032443776,6),(32212379520,6),(32220241920,6),(7456512,6)]⟩
def seeds846 := (query846.seeds (inpA 1934) false)
def forest846d1 := query846.descend 8 seeds846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test846d1 : forest846d1.all (query846.stops 8) = true := by
  change (forest846d1.drop 0).all (query846.stops 8) = true
  iterate 66
    refine all_next forest846d1 (query846.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test846d0 : seeds846.all (query846.stops 9) = true :=
  deeper query846 6 seeds846 (by decide +kernel) test846d1
lemma bound846 : Lower 32220243840 1934 9 :=
  queryInitial query846 (by decide +kernel) (bc (subRefuteFrom_of_full 1934 bound81) (bc (subRefuteFrom_of_full 1934 bound839) (bc (subRefuteFrom_of_full 1934 bound842) (bc (subRefuteFrom_of_full 1934 bound844) (ball_nil))))) test846d0

lemma bound847 : Lower 32723437440 4063 9 :=
  switchGrid false [16,9] [22] bound846 (by decide +kernel)

def query848 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),34905131040,39268010341,14,[(7633661959,9),(62292467712,9),(46892321515,10),(31632774976,11),(54774414528,10),(32723437440,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test848d0 : (query848.seeds (inpA 4063) true).all (query848.stops 14) = true := by
  decide +kernel
lemma bound848 : ExactInputs 68719476735 4063 14 :=
  queryRoot query848 (by decide +kernel) (bc bound827 (bc bound828 (bc bound835 (bc bound836 (bc bound837 (bc bound847 (ball_nil))))))) test848d0

lemma bound849 : Lower 16357786560 4079 8 :=
  switchGrid false [22] [16] bound612 (by decide +kernel)

lemma bound853 : FullLower 16106189760 6 :=
  switchGrid false [17,16,12,3,1] [20,22,13,6,5] bound43 (by decide +kernel)

def query855 : GridQuery := ⟨16106189775,3221279302,12884910473,9223372036854775807,8521760,9054305,9,[(16106128335,8),(15032443790,8),(62415,7),(16106189760,7)]⟩
def seeds855 := (query855.seeds (inpA 997) false)
def forest855d1 := query855.descend 8 seeds855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test855d1 : forest855d1.all (query855.stops 8) = true := by
  change (forest855d1.drop 0).all (query855.stops 8) = true
  iterate 36
    refine all_next forest855d1 (query855.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test855d0 : seeds855.all (query855.stops 9) = true :=
  deeper query855 6 seeds855 (by decide +kernel) test855d1
lemma bound855 : Lower 16106189775 997 9 :=
  queryInitial query855 (by decide +kernel) (bc (subRefuteFrom_of_full 997 bound723) (bc (subRefuteFrom_of_full 997 bound721) (bc (subRefuteFrom_of_full 997 bound136) (bc (subRefuteFrom_of_full 997 bound853) (ball_nil))))) test855d0

lemma bound856 : Lower 55616679987 4079 9 :=
  switchGrid false [10,5,9,2] [3,23,4,2,1] bound855 (by decide +kernel)

lemma bound857 : FullLower 477218560 7 :=
  switchGrid false [4] [3,1] bound25 (by decide +kernel)

lemma bound859 : Lower 62159822400 4079 9 :=
  switchGrid true [17,10] [6,5,10,2] bound478 (by decide +kernel)

lemma bound860 : FullLower 973319866 8 :=
  switchGrid false [22] [3,2] bound155 (by decide +kernel)

lemma bound862 : FullLower 357913920 7 :=
  switchGrid false [4] [] bound25 (by decide +kernel)

lemma bound864 : Lower 29444015808 4079 8 :=
  switchGrid false [22] [] bound612 (by decide +kernel)

lemma bound865 : Lower 31632656192 4079 9 :=
  switchGrid false [23,10,6,2] [15,4] bound487 (by decide +kernel)

lemma bound866 : Lower 25082033600 4079 9 :=
  switchGrid true [10,9] [24,5,3] bound378 (by decide +kernel)

lemma bound867 : FullLower 22906490880 7 :=
  switchGrid false [11,4] [] bound25 (by decide +kernel)

def query869 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),585610922974906400,694841156249479461,14,[(16357786560,9),(55616679987,10),(477218560,8),(62159822400,10),(973319866,9),(357913920,8),(29444015808,9),(31632656192,10),(25082033600,10),(22906490880,8)]⟩
def seeds869 := (query869.seeds (inpA 4079) true)
def forest869d1 := query869.descend 13 seeds869
def forest869d2 := query869.descend 12 forest869d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test869d2 : forest869d2.all (query869.stops 12) = true := by
  change (forest869d2.drop 0).all (query869.stops 12) = true
  iterate 34
    refine all_next forest869d2 (query869.stops 12) _ 12 (by decide +kernel) ?_
  decide +kernel
lemma test869d1 : forest869d1.all (query869.stops 13) = true :=
  deeper query869 10 forest869d1 (by decide +kernel) test869d2
lemma test869d0 : seeds869.all (query869.stops 14) = true :=
  deeper query869 11 seeds869 (by decide +kernel) test869d1
lemma bound869 : ExactInputs 68719476735 4079 14 :=
  queryRoot query869 (by decide +kernel) (bc bound849 (bc bound856 (bc (subRefuteFrom_of_full 4079 bound857) (bc bound859 (bc (subRefuteFrom_of_full 4079 bound860) (bc (subRefuteFrom_of_full 4079 bound862) (bc bound864 (bc bound865 (bc bound866 (bc (subRefuteFrom_of_full 4079 bound867) (ball_nil))))))))))) test869d0

lemma bound870 : Lower 24702185472 4087 8 :=
  switchGrid false [8] [15] bound612 (by decide +kernel)

lemma bound871 : Lower 15978300 4087 9 :=
  switchGrid false [] [3,1] bound294 (by decide +kernel)

lemma bound872 : Lower 46182173376 4087 8 :=
  switchGrid false [] [29] bound612 (by decide +kernel)

lemma bound873 : Lower 56922427445 4087 9 :=
  switchGrid false [11,10] [] bound294 (by decide +kernel)

lemma bound874 : Lower 14114165 4087 9 :=
  smallerPool bound294 (by decide +kernel) (by decide)

lemma bound875 : Lower 28998108864 4087 8 :=
  smallerPool bound612 (by decide +kernel) (by decide)

lemma bound876 : Lower 54774411315 4087 9 :=
  switchGrid false [5,9,2] [3,23,4,2,1] bound855 (by decide +kernel)

lemma bound877 : Lower 1022611200 4087 9 :=
  switchGrid false [4] [3,1] bound294 (by decide +kernel)

def query879 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),9150170671482912,10575418055874853,14,[(24702185472,9),(15978300,10),(46182173376,9),(56922427445,10),(14114165,10),(28998108864,9),(54774411315,10),(1022611200,10),(13581555,9)]⟩
def seeds879 := (query879.seeds (inpA 4087) true)
def forest879d1 := query879.descend 13 seeds879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test879d1 : forest879d1.all (query879.stops 13) = true := by
  change (forest879d1.drop 0).all (query879.stops 13) = true
  iterate 3
    refine all_next forest879d1 (query879.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test879d0 : seeds879.all (query879.stops 14) = true :=
  deeper query879 11 seeds879 (by decide +kernel) test879d1
lemma bound879 : ExactInputs 68719476735 4087 14 :=
  queryRoot query879 (by decide +kernel) (bc bound870 (bc bound871 (bc bound872 (bc bound873 (bc bound874 (bc bound875 (bc bound876 (bc bound877 (bc (subRefuteFrom_of_full 4087 bound155) (ball_nil)))))))))) test879d0

lemma bound880 : Lower 16106188815 4091 8 :=
  smallerPool bound78 (by decide +kernel) (by decide)

lemma bound881 : Lower 1022611200 4091 9 :=
  switchGrid false [4] [3,1] bound301 (by decide +kernel)

lemma bound882 : Lower 25088061440 4091 9 :=
  switchGrid true [25,8,17,9] [24,1,11,2] bound786 (by decide +kernel)

lemma bound883 : Lower 27924209690 4091 8 :=
  switchGrid true [29] [23,19,10,8] bound4 (by decide +kernel)

lemma bound884 : FullLower 62159822400 8 :=
  switchGrid true [17,10] [6,5,10,2] bound155 (by decide +kernel)

lemma bound886 : Lower 56922427445 4091 9 :=
  switchGrid false [11,10] [] bound301 (by decide +kernel)

def query887 : GridQuery := ⟨12516335,8573542,3942793,(2^100-1),2080,2080,8,[(3994575,8),(11451115,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test887d0 : (query887.seeds INP_ALL false).all (query887.stops 8) = true := by
  decide +kernel
lemma bound887 : FullLower 12516335 8 :=
  queryInitial query887 (by decide +kernel) (bc bound694 (bc bound697 (ball_nil))) test887d0

def query891 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),9150170671482912,10861358741866789,14,[(16106188815,9),(1022611200,10),(25088061440,10),(27924209690,9),(62159822400,9),(56922427445,10),(12516335,9),(31138633565,9),(54774411264,8)]⟩
def seeds891 := (query891.seeds (inpA 4091) true)
def forest891d1 := query891.descend 13 seeds891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test891d1 : forest891d1.all (query891.stops 13) = true := by
  change (forest891d1.drop 0).all (query891.stops 13) = true
  iterate 3
    refine all_next forest891d1 (query891.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test891d0 : seeds891.all (query891.stops 14) = true :=
  deeper query891 11 seeds891 (by decide +kernel) test891d1
lemma bound891 : ExactInputs 68719476735 4091 14 :=
  queryRoot query891 (by decide +kernel) (bc bound880 (bc bound881 (bc bound882 (bc bound883 (bc (subRefuteFrom_of_full 4091 bound884) (bc bound886 (bc (subRefuteFrom_of_full 4091 bound887) (bc (subRefuteFrom_of_full 4091 bound404) (bc (subRefuteFrom_of_full 4091 bound26) (ball_nil)))))))))) test891d0

lemma bound892 : Lower 15267267470 4093 8 :=
  switchGrid true [26,17] [23,10] bound4 (by decide +kernel)

lemma bound895 : Lower 46171077355 4093 9 :=
  switchGrid false [] [17,16] bound855 (by decide +kernel)

lemma bound896 : Lower 31146116957 4093 9 :=
  smallerPool bound487 (by decide +kernel) (by decide)

def query902 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),585610922974906400,695408501011392741,14,[(15267267470,9),(14646775,11),(66537905984,12),(46171077355,10),(31146116957,10),(16510910,11),(31138633565,9),(13581555,9),(20406076627,8),(5592405,8)]⟩
def seeds902 := (query902.seeds (inpA 4093) true)
def forest902d1 := query902.descend 13 seeds902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test902d1 : forest902d1.all (query902.stops 13) = true := by
  change (forest902d1.drop 0).all (query902.stops 13) = true
  iterate 2
    refine all_next forest902d1 (query902.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test902d0 : seeds902.all (query902.stops 14) = true :=
  deeper query902 11 seeds902 (by decide +kernel) test902d1
lemma bound902 : ExactInputs 68719476735 4093 14 :=
  queryRoot query902 (by decide +kernel) (bc bound892 (bc (subRefuteFrom_of_full 4093 bound332) (bc (subRefuteFrom_of_full 4093 bound515) (bc bound895 (bc bound896 (bc (subRefuteFrom_of_full 4093 bound333) (bc (subRefuteFrom_of_full 4093 bound404) (bc (subRefuteFrom_of_full 4093 bound155) (bc (subRefuteFrom_of_full 4093 bound96) (bc (subRefuteFrom_of_full 4093 bound25) (ball_nil))))))))))) test902d0

lemma bound903 : Lower 7516221895 4094 8 :=
  switchGrid true [27,19,11,6,2] [17,16,12,3,1] bound110 (by decide +kernel)

def query909 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,8521760,9054305,9,[(28991031003,8),(20406076627,8),(7079643,7),(28998107163,7)]⟩
def seeds909 := (query909.seeds (inpA 1770) false)
def forest909d1 := query909.descend 8 seeds909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test909d1 : forest909d1.all (query909.stops 8) = true := by
  change (forest909d1.drop 0).all (query909.stops 8) = true
  iterate 36
    refine all_next forest909d1 (query909.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test909d0 : seeds909.all (query909.stops 9) = true :=
  deeper query909 6 seeds909 (by decide +kernel) test909d1
lemma bound909 : Lower 28998108891 1770 9 :=
  queryInitial query909 (by decide +kernel) (bc (subRefuteFrom_of_full 1770 bound98) (bc (subRefuteFrom_of_full 1770 bound96) (bc (subRefuteFrom_of_full 1770 bound153) (bc (subRefuteFrom_of_full 1770 bound831) (ball_nil))))) test909d0

lemma bound910 : Lower 28998108891 4094 9 :=
  smallerPool bound909 (by decide +kernel) (by decide)

lemma bound911 : Lower 24696156183 4094 8 :=
  switchGrid false [2] [22,1] bound78 (by decide +kernel)

lemma bound912 : Lower 31138633565 4094 9 :=
  switchGrid true [10] [9,20,17,10] bound478 (by decide +kernel)

lemma bound916 : FullLower 56922427392 6 :=
  switchGrid false [23,20,12,4,1] [17,13,9,4] bound48 (by decide +kernel)

lemma bound918 : FullLower 57996435456 6 :=
  switchGrid false [23,8] [5,3,10,2] bound593 (by decide +kernel)

def query920 : GridQuery := ⟨59070443520,3233959936,55836483584,72057594037927935,8521760,9054369,9,[(54774411264,8),(41886314496,7),(56922427392,7),(57996435456,7)]⟩
def seeds920 := (query920.seeds (inpA 1516) false)
def forest920d1 := query920.descend 8 seeds920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test920d1 : forest920d1.all (query920.stops 8) = true := by
  change (forest920d1.drop 0).all (query920.stops 8) = true
  iterate 36
    refine all_next forest920d1 (query920.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test920d0 : seeds920.all (query920.stops 9) = true :=
  deeper query920 6 seeds920 (by decide +kernel) test920d1
lemma bound920 : Lower 59070443520 1516 9 :=
  queryInitial query920 (by decide +kernel) (bc (subRefuteFrom_of_full 1516 bound26) (bc (subRefuteFrom_of_full 1516 bound51) (bc (subRefuteFrom_of_full 1516 bound916) (bc (subRefuteFrom_of_full 1516 bound918) (ball_nil))))) test920d0

lemma bound921 : Lower 15267324814 4094 9 :=
  switchGrid true [25,11,9] [26,12,5] bound920 (by decide +kernel)

def query923 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),142971416741920,169637863377125,14,[(7516221895,9),(16510910,11),(28998108891,10),(24696156183,9),(31138633565,10),(14646775,11),(15267324814,10),(5592405,8)]⟩
def seeds923 := (query923.seeds (inpA 4094) true)
def forest923d1 := query923.descend 13 seeds923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test923d1 : forest923d1.all (query923.stops 13) = true := by
  change (forest923d1.drop 0).all (query923.stops 13) = true
  iterate 3
    refine all_next forest923d1 (query923.stops 13) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test923d0 : seeds923.all (query923.stops 14) = true :=
  deeper query923 11 seeds923 (by decide +kernel) test923d1
lemma bound923 : ExactInputs 68719476735 4094 14 :=
  queryRoot query923 (by decide +kernel) (bc bound903 (bc (subRefuteFrom_of_full 4094 bound333) (bc bound910 (bc bound911 (bc bound912 (bc (subRefuteFrom_of_full 4094 bound332) (bc bound921 (bc (subRefuteFrom_of_full 4094 bound25) (ball_nil))))))))) test923d0

lemma bound924 : Lower 20406153235 461 8 :=
  switchGrid false [17,13,10] [8] bound0 (by decide +kernel)

lemma bound925 : ExactInputs 24702185495 461 9 :=
  removeFlat bound924 (by decide +kernel)

lemma bound926 : Lower 20406153235 485 8 :=
  switchGrid false [17,13,10] [8] bound173 (by decide +kernel)

lemma bound927 : ExactInputs 24702185495 485 9 :=
  removeFlat bound926 (by decide +kernel)

lemma bound928 : Lower 22554169365 489 8 :=
  switchGrid false [11,10] [] bound0 (by decide +kernel)

lemma bound929 : ExactInputs 24702185495 489 9 :=
  removeFlat bound928 (by decide +kernel)

def query930 : GridQuery := ⟨16106188815,3221278726,12884910089,34359738367,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test930d0 : (query930.seeds (inpA 481) false).all (query930.stops 8) = true := by
  decide +kernel
lemma bound930 : Lower 16106188815 481 8 :=
  queryInitial query930 (by decide +kernel) (ball_nil) test930d0

lemma bound931 : Lower 24696156183 492 8 :=
  switchGrid false [2] [22,1] bound930 (by decide +kernel)

lemma bound932 : ExactInputs 24702185495 492 9 :=
  removeFlat bound931 (by decide +kernel)

lemma bound933 : Lower 24702185472 493 8 :=
  switchGrid false [8] [15] bound4 (by decide +kernel)

lemma bound934 : ExactInputs 24702185495 493 9 :=
  removeFlat bound933 (by decide +kernel)

lemma bound935 : Lower 22554169365 1229 8 :=
  switchGrid false [11,10] [] bound2 (by decide +kernel)

lemma bound936 : ExactInputs 24702185495 1229 9 :=
  removeFlat bound935 (by decide +kernel)

lemma bound937 : Lower 22554169365 1253 8 :=
  switchGrid false [11,10] [] bound192 (by decide +kernel)

lemma bound938 : ExactInputs 24702185495 1253 9 :=
  removeFlat bound937 (by decide +kernel)

lemma bound939 : Lower 22554169365 1257 8 :=
  switchGrid false [11,10] [] bound115 (by decide +kernel)

lemma bound940 : ExactInputs 24702185495 1257 9 :=
  removeFlat bound939 (by decide +kernel)

lemma bound941 : Lower 22554169365 1260 8 :=
  switchGrid false [11,10] [] bound76 (by decide +kernel)

lemma bound942 : ExactInputs 24702185495 1260 9 :=
  removeFlat bound941 (by decide +kernel)

lemma bound945 : FullLower 22554169344 5 :=
  switchGrid false [23,19,10,2] [8,4] bound9 (by decide +kernel)

def query949 : GridQuery := ⟨24702185495,3225440278,21476745217,(2^64-1),545392672,579746017,9,[(22554169365,8),(7516221447,6),(22554169344,6),(22548664341,6),(7518056455,7)]⟩
def seeds949 := (query949.seeds (inpA 1261) true)
def forest949d1 := query949.descend 8 seeds949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test949d1 : forest949d1.all (query949.stops 8) = true := by
  change (forest949d1.drop 0).all (query949.stops 8) = true
  iterate 11
    refine all_next forest949d1 (query949.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test949d0 : seeds949.all (query949.stops 9) = true :=
  deeper query949 6 seeds949 (by decide +kernel) test949d1
lemma bound949 : ExactInputs 24702185495 1261 9 :=
  queryRoot query949 (by decide +kernel) (bc (subRefuteFrom_of_full 1261 bound411) (bc (subRefuteFrom_of_full 1261 bound63) (bc (subRefuteFrom_of_full 1261 bound945) (bc (subRefuteFrom_of_full 1261 bound588) (bc (subRefuteFrom_of_full 1261 bound59) (ball_nil)))))) test949d0

lemma bound950 : Lower 20406153235 1357 8 :=
  switchGrid false [17,13,10] [8] bound115 (by decide +kernel)

lemma bound951 : ExactInputs 24702185495 1357 9 :=
  removeFlat bound950 (by decide +kernel)

lemma bound952 : Lower 20406153235 1381 8 :=
  switchGrid false [17,13,10] [8] bound192 (by decide +kernel)

lemma bound953 : ExactInputs 24702185495 1381 9 :=
  removeFlat bound952 (by decide +kernel)

lemma bound954 : Lower 20406153235 1385 8 :=
  switchGrid false [17,13,10] [8] bound2 (by decide +kernel)

lemma bound955 : ExactInputs 24702185495 1385 9 :=
  removeFlat bound954 (by decide +kernel)

lemma bound956 : Lower 20406153235 1388 8 :=
  switchGrid false [17,13,10] [8] bound76 (by decide +kernel)

lemma bound957 : ExactInputs 24702185495 1388 9 :=
  removeFlat bound956 (by decide +kernel)

def query963 : GridQuery := ⟨24702185495,3225440278,21476745217,(2^64-1),545392672,579746017,9,[(20406153235,8),(7516221447,6),(20406153216,6),(20401172499,6),(7518056455,7)]⟩
def seeds963 := (query963.seeds (inpA 1389) true)
def forest963d1 := query963.descend 8 seeds963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test963d1 : forest963d1.all (query963.stops 8) = true := by
  change (forest963d1.drop 0).all (query963.stops 8) = true
  iterate 11
    refine all_next forest963d1 (query963.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test963d0 : seeds963.all (query963.stops 9) = true :=
  deeper query963 6 seeds963 (by decide +kernel) test963d1
lemma bound963 : ExactInputs 24702185495 1389 9 :=
  queryRoot query963 (by decide +kernel) (bc (subRefuteFrom_of_full 1389 bound575) (bc (subRefuteFrom_of_full 1389 bound63) (bc (subRefuteFrom_of_full 1389 bound597) (bc (subRefuteFrom_of_full 1389 bound585) (bc (subRefuteFrom_of_full 1389 bound59) (ball_nil)))))) test963d0

lemma bound964 : Lower 22554169365 1421 8 :=
  switchGrid false [11,10] [] bound113 (by decide +kernel)

lemma bound965 : ExactInputs 24702185495 1421 9 :=
  removeFlat bound964 (by decide +kernel)

def query966 : GridQuery := ⟨28998108864,3225420352,25772688512,34359738367,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test966d0 : (query966.seeds (inpA 1698) false).all (query966.stops 8) = true := by
  decide +kernel
lemma bound966 : Lower 28998108864 1698 8 :=
  queryInitial query966 (by decide +kernel) (ball_nil) test966d0

lemma bound967 : Lower 24702185472 1445 8 :=
  switchGrid false [8] [15] bound966 (by decide +kernel)

lemma bound968 : ExactInputs 24702185495 1445 9 :=
  removeFlat bound967 (by decide +kernel)

lemma bound969 : Lower 20406153235 1449 8 :=
  switchGrid false [17,13,10] [8] bound113 (by decide +kernel)

lemma bound970 : ExactInputs 24702185495 1449 9 :=
  removeFlat bound969 (by decide +kernel)

lemma bound971 : Lower 20406153235 1452 8 :=
  switchGrid false [17,13,10] [8] bound279 (by decide +kernel)

lemma bound972 : ExactInputs 24702185495 1452 9 :=
  removeFlat bound971 (by decide +kernel)

lemma bound973 : Lower 24696156183 1453 8 :=
  switchGrid false [2] [22,1] bound110 (by decide +kernel)

lemma bound974 : ExactInputs 24702185495 1453 9 :=
  removeFlat bound973 (by decide +kernel)

def query982 : GridQuery := ⟨24702185495,3225440278,21476745217,(2^64-1),2233928386592,2443359172705,9,[(20406153235,8),(22554169365,8),(20406075411,6),(22554169344,6),(20401172499,6),(20406153216,6),(22548664341,6)]⟩
def seeds982 := (query982.seeds (inpA 1485) true)
def forest982d1 := query982.descend 8 seeds982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test982d1 : forest982d1.all (query982.stops 8) = true := by
  change (forest982d1.drop 0).all (query982.stops 8) = true
  iterate 8
    refine all_next forest982d1 (query982.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test982d0 : seeds982.all (query982.stops 9) = true :=
  deeper query982 6 seeds982 (by decide +kernel) test982d1
lemma bound982 : ExactInputs 24702185495 1485 9 :=
  queryRoot query982 (by decide +kernel) (bc (subRefuteFrom_of_full 1485 bound575) (bc (subRefuteFrom_of_full 1485 bound411) (bc (subRefuteFrom_of_full 1485 bound7) (bc (subRefuteFrom_of_full 1485 bound945) (bc (subRefuteFrom_of_full 1485 bound585) (bc (subRefuteFrom_of_full 1485 bound597) (bc (subRefuteFrom_of_full 1485 bound588) (ball_nil)))))))) test982d0

lemma bound983 : Lower 24702185472 1509 8 :=
  switchGrid false [8] [15] bound612 (by decide +kernel)

lemma bound984 : ExactInputs 24702185495 1509 9 :=
  removeFlat bound983 (by decide +kernel)

def query992 : GridQuery := ⟨24702185495,3225440278,21476745217,(2^64-1),2233928386592,2443359172705,9,[(20406153235,8),(22554169365,8),(5591061,6),(20406153216,6),(22548664341,6),(22554169344,6),(20401172499,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test992d0 : (query992.seeds (inpA 1513) true).all (query992.stops 9) = true := by
  decide +kernel
lemma bound992 : ExactInputs 24702185495 1513 9 :=
  queryRoot query992 (by decide +kernel) (bc (subRefuteFrom_of_full 1513 bound575) (bc (subRefuteFrom_of_full 1513 bound411) (bc (subRefuteFrom_of_full 1513 bound206) (bc (subRefuteFrom_of_full 1513 bound597) (bc (subRefuteFrom_of_full 1513 bound588) (bc (subRefuteFrom_of_full 1513 bound945) (bc (subRefuteFrom_of_full 1513 bound585) (ball_nil)))))))) test992d0

lemma bound993 : Lower 24696156183 1516 8 :=
  switchGrid false [2] [22,1] bound78 (by decide +kernel)

lemma bound994 : ExactInputs 24702185495 1516 9 :=
  removeFlat bound993 (by decide +kernel)

lemma bound1004 : FullLower 7518027783 4 :=
  switchGrid false [17,16] [8] bound162 (by decide +kernel)

def query1007 : GridQuery := ⟨24702185495,3225440278,21476745217,(2^64-1),(((32) <<< 60) + 585610922974906400),(((36) <<< 60) + 658244870536575073),9,[(20406153235,8),(22554169365,8),(7516221447,6),(22554083349,6),(20406153216,6),(5058579,6),(22548664341,6),(20401172499,6),(7518056455,7),(7518027783,5),(1863687,5)]⟩
def seeds1007 := (query1007.seeds (inpA 1517) true)
def forest1007d1 := query1007.descend 8 seeds1007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1007d1 : forest1007d1.all (query1007.stops 8) = true := by
  change (forest1007d1.drop 0).all (query1007.stops 8) = true
  iterate 17
    refine all_next forest1007d1 (query1007.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1007d0 : seeds1007.all (query1007.stops 9) = true :=
  deeper query1007 6 seeds1007 (by decide +kernel) test1007d1
lemma bound1007 : ExactInputs 24702185495 1517 9 :=
  queryRoot query1007 (by decide +kernel) (bc (subRefuteFrom_of_full 1517 bound575) (bc (subRefuteFrom_of_full 1517 bound411) (bc (subRefuteFrom_of_full 1517 bound63) (bc (subRefuteFrom_of_full 1517 bound590) (bc (subRefuteFrom_of_full 1517 bound597) (bc (subRefuteFrom_of_full 1517 bound267) (bc (subRefuteFrom_of_full 1517 bound588) (bc (subRefuteFrom_of_full 1517 bound585) (bc (subRefuteFrom_of_full 1517 bound59) (bc (subRefuteFrom_of_full 1517 bound1004) (bc (subRefuteFrom_of_full 1517 bound162) (ball_nil)))))))))))) test1007d0

def masks1008 : List ℕ := [461,485,489,492,493,1229,1253,1257,1260,1261,1357,1381,1385,1388,1389,1421,1445,1449,1452,1453,1485,1509,1513,1516,1517]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover1008 : maskListCovers 24702185495 9 INP_ALL masks1008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound1008 : FullLower 24702185495 9 :=
  partitionInputs (by decide +kernel) cover1008 (bc bound925 (bc bound927 (bc bound929 (bc bound932 (bc bound934 (bc bound936 (bc bound938 (bc bound940 (bc bound942 (bc bound949 (bc bound951 (bc bound953 (bc bound955 (bc bound957 (bc bound963 (bc bound965 (bc bound968 (bc bound970 (bc bound972 (bc bound974 (bc bound982 (bc bound984 (bc bound992 (bc bound994 (bc bound1007 (ball_nil))))))))))))))))))))))))))

lemma bound1009 : Lower 20406076627 987 8 :=
  switchGrid false [17,16] [8] bound0 (by decide +kernel)

lemma bound1010 : ExactInputs 33814218719 987 11 :=
  removeFlat bound1009 (by decide +kernel)

lemma bound1011 : Lower 20719862995 1003 8 :=
  switchGrid false [15,23,16] [8] bound173 (by decide +kernel)

lemma bound1012 : ExactInputs 33814218719 1003 11 :=
  removeFlat bound1011 (by decide +kernel)

lemma bound1013 : Lower 20406076627 1011 8 :=
  switchGrid false [17,16] [8] bound173 (by decide +kernel)

lemma bound1014 : ExactInputs 33814218719 1011 11 :=
  removeFlat bound1013 (by decide +kernel)

def query1019 : GridQuery := ⟨6125015,4214870,1910145,9223372036854775807,8521760,9320609,9,[(5592405,8),(5059795,7),(87381,6),(4981971,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1019d0 : (query1019.seeds (inpA 461) false).all (query1019.stops 9) = true := by
  decide +kernel
lemma bound1019 : Lower 6125015 461 9 :=
  queryInitial query1019 (by decide +kernel) (bc (subRefuteFrom_of_full 461 bound25) (bc (subRefuteFrom_of_full 461 bound154) (bc (subRefuteFrom_of_full 461 bound187) (bc (subRefuteFrom_of_full 461 bound9) (ball_nil))))) test1019d0

lemma bound1020 : Lower 24702092759 1017 9 :=
  switchGrid false [17,16] [8] bound1019 (by decide +kernel)

lemma bound1021 : ExactInputs 33814218719 1017 11 :=
  removeFlat bound1020 (by decide +kernel)

lemma bound1022 : Lower 28991031003 1018 8 :=
  switchGrid true [10,8] [17,13,10] bound113 (by decide +kernel)

lemma bound1023 : ExactInputs 33814218719 1018 11 :=
  removeFlat bound1022 (by decide +kernel)

lemma bound1024 : Lower 28998108864 1019 8 :=
  smallerPool bound4 (by decide +kernel) (by decide)

lemma bound1025 : ExactInputs 33814218719 1019 11 :=
  removeFlat bound1024 (by decide +kernel)

lemma bound1026 : Lower 16106128335 1499 8 :=
  switchGrid true [8] [17,13,10] bound192 (by decide +kernel)

lemma bound1027 : ExactInputs 33814218719 1499 11 :=
  removeFlat bound1026 (by decide +kernel)

def query1028 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1028d0 : (query1028.seeds (inpA 1251) false).all (query1028.stops 9) = true := by
  decide +kernel
lemma bound1028 : Lower 28998108891 1251 9 :=
  queryInitial query1028 (by decide +kernel) (ball_nil) test1028d0

lemma bound1029 : Lower 16357786575 1515 9 :=
  switchGrid false [22] [16] bound1028 (by decide +kernel)

lemma bound1030 : ExactInputs 33814218719 1515 11 :=
  removeFlat bound1029 (by decide +kernel)

lemma bound1031 : Lower 28998108891 1523 9 :=
  smallerPool bound1028 (by decide +kernel) (by decide)

lemma bound1032 : ExactInputs 33814218719 1523 11 :=
  removeFlat bound1031 (by decide +kernel)

lemma bound1033 : Lower 16106128335 1529 8 :=
  switchGrid true [8] [17,13,10] bound173 (by decide +kernel)

lemma bound1034 : ExactInputs 33814218719 1529 11 :=
  removeFlat bound1033 (by decide +kernel)

lemma bound1035 : Lower 15267267470 1530 8 :=
  switchGrid true [26,17] [23,10] bound966 (by decide +kernel)

lemma bound1036 : ExactInputs 33814218719 1530 11 :=
  removeFlat bound1035 (by decide +kernel)

lemma bound1037 : Lower 15267267470 1531 8 :=
  switchGrid true [26,17] [23,10] bound612 (by decide +kernel)

lemma bound1038 : ExactInputs 33814218719 1531 11 :=
  removeFlat bound1037 (by decide +kernel)

lemma bound1039 : Lower 7633633735 1755 8 :=
  switchGrid false [15,23,16] [19,10,8] bound0 (by decide +kernel)

lemma bound1040 : ExactInputs 33814218719 1755 11 :=
  removeFlat bound1039 (by decide +kernel)

lemma bound1041 : Lower 7633633735 1771 8 :=
  switchGrid false [15,23,16] [19,10,8] bound173 (by decide +kernel)

lemma bound1042 : ExactInputs 33814218719 1771 11 :=
  removeFlat bound1041 (by decide +kernel)

lemma bound1043 : Lower 25087967255 1779 9 :=
  switchGrid true [4,3,2,1] [9,8,5] bound220 (by decide +kernel)

lemma bound1044 : ExactInputs 33814218719 1779 11 :=
  removeFlat bound1043 (by decide +kernel)

lemma bound1045 : Lower 15267267470 1785 8 :=
  switchGrid true [26,17] [23,10] bound90 (by decide +kernel)

lemma bound1046 : ExactInputs 33814218719 1785 11 :=
  removeFlat bound1045 (by decide +kernel)

lemma bound1047 : Lower 16106128335 1786 8 :=
  switchGrid true [8] [17,13,10] bound113 (by decide +kernel)

lemma bound1048 : ExactInputs 33814218719 1786 11 :=
  removeFlat bound1047 (by decide +kernel)

lemma bound1049 : Lower 16357786560 1787 8 :=
  switchGrid false [22] [16] bound4 (by decide +kernel)

lemma bound1050 : ExactInputs 33814218719 1787 11 :=
  removeFlat bound1049 (by decide +kernel)

lemma bound1051 : Lower 7633633735 1883 8 :=
  switchGrid false [15,23,16] [19,10,8] bound115 (by decide +kernel)

lemma bound1052 : ExactInputs 33814218719 1883 11 :=
  removeFlat bound1051 (by decide +kernel)

lemma bound1053 : Lower 7633633735 1899 8 :=
  switchGrid false [15,23,16] [19,10,8] bound192 (by decide +kernel)

lemma bound1054 : ExactInputs 33814218719 1899 11 :=
  removeFlat bound1053 (by decide +kernel)

lemma bound1055 : Lower 20406076627 1907 8 :=
  switchGrid false [17,16] [8] bound192 (by decide +kernel)

lemma bound1056 : ExactInputs 33814218719 1907 11 :=
  removeFlat bound1055 (by decide +kernel)

lemma bound1057 : Lower 16106128335 1913 8 :=
  switchGrid true [8] [17,13,10] bound0 (by decide +kernel)

lemma bound1058 : ExactInputs 33814218719 1913 11 :=
  removeFlat bound1057 (by decide +kernel)

lemma bound1059 : Lower 7633633735 1914 8 :=
  switchGrid false [15,23,16] [19,10,8] bound76 (by decide +kernel)

lemma bound1060 : ExactInputs 33814218719 1914 11 :=
  removeFlat bound1059 (by decide +kernel)

lemma bound1061 : Lower 16357786575 1915 9 :=
  switchGrid false [22] [16] bound786 (by decide +kernel)

lemma bound1062 : ExactInputs 33814218719 1915 11 :=
  removeFlat bound1061 (by decide +kernel)

lemma bound1063 : Lower 16106128335 1947 8 :=
  switchGrid true [8] [17,13,10] bound76 (by decide +kernel)

lemma bound1064 : ExactInputs 33814218719 1947 11 :=
  removeFlat bound1063 (by decide +kernel)

lemma bound1065 : Lower 16357786560 1963 8 :=
  switchGrid false [22] [16] bound966 (by decide +kernel)

lemma bound1066 : ExactInputs 33814218719 1963 11 :=
  removeFlat bound1065 (by decide +kernel)

lemma bound1067 : Lower 28998108864 1971 8 :=
  smallerPool bound966 (by decide +kernel) (by decide)

lemma bound1068 : ExactInputs 33814218719 1971 11 :=
  removeFlat bound1067 (by decide +kernel)

lemma bound1069 : Lower 7633633735 1977 8 :=
  switchGrid false [15,23,16] [19,10,8] bound113 (by decide +kernel)

lemma bound1070 : ExactInputs 33814218719 1977 11 :=
  removeFlat bound1069 (by decide +kernel)

lemma bound1071 : Lower 7633633735 1978 8 :=
  switchGrid false [15,23,16] [19,10,8] bound279 (by decide +kernel)

lemma bound1072 : ExactInputs 33814218719 1978 11 :=
  removeFlat bound1071 (by decide +kernel)

lemma bound1073 : Lower 24702092759 1979 9 :=
  switchGrid false [17,16] [8] bound378 (by decide +kernel)

lemma bound1074 : ExactInputs 33814218719 1979 11 :=
  removeFlat bound1073 (by decide +kernel)

lemma bound1075 : Lower 16357786575 2011 9 :=
  switchGrid false [22] [16] bound834 (by decide +kernel)

lemma bound1076 : ExactInputs 33814218719 2011 11 :=
  removeFlat bound1075 (by decide +kernel)

lemma bound1077 : Lower 16357786560 2027 8 :=
  switchGrid false [22] [16] bound612 (by decide +kernel)

lemma bound1078 : ExactInputs 33814218719 2027 11 :=
  removeFlat bound1077 (by decide +kernel)

lemma bound1079 : Lower 28998108864 2035 8 :=
  smallerPool bound612 (by decide +kernel) (by decide)

lemma bound1080 : ExactInputs 33814218719 2035 11 :=
  removeFlat bound1079 (by decide +kernel)

lemma bound1081 : Lower 15267267470 2041 8 :=
  switchGrid true [26,17] [23,10] bound4 (by decide +kernel)

lemma bound1082 : ExactInputs 33814218719 2041 11 :=
  removeFlat bound1081 (by decide +kernel)

lemma bound1083 : Lower 16357786575 2042 9 :=
  switchGrid false [22] [16] bound909 (by decide +kernel)

lemma bound1084 : ExactInputs 33814218719 2042 11 :=
  removeFlat bound1083 (by decide +kernel)

lemma bound1085 : FullLower 7633633735 7 :=
  switchGrid false [15,23,16] [19,10,8] bound25 (by decide +kernel)

lemma bound1087 : FullLower 477103872 5 :=
  switchGrid true [1,3,10,2] [9,6,2] bound9 (by decide +kernel)

lemma bound1091 : FullLower 23997186048 5 :=
  switchGrid true [4,3,2] [5,9,2] bound9 (by decide +kernel)

lemma bound1093 : FullLower 7341852 5 :=
  switchGrid false [] [1,9,2] bound9 (by decide +kernel)

lemma bound1095 : FullLower 234881934 5 :=
  switchGrid false [22] [18,4,2] bound9 (by decide +kernel)

lemma bound1098 : FullLower 27262977600 5 :=
  switchGrid false [23,10,6,2] [9,8,4] bound9 (by decide +kernel)

lemma bound1101 : FullLower 436209306 5 :=
  switchGrid false [22] [3,2] bound9 (by decide +kernel)

lemma bound1104 : FullLower 22906404864 5 :=
  switchGrid true [4,3,2,1] [5,9,2] bound9 (by decide +kernel)

lemma bound1107 : FullLower 7633633287 5 :=
  switchGrid true [2,1] [1,11,4,9,2] bound6 (by decide +kernel)

def query1113 : GridQuery := ⟨33814218719,3560964694,30253254025,(2^150-1),(((9150170671482912) <<< 60) + 585610922974906400),(((10579882691418341) <<< 60) + 677112629688940899),11,[(7633633735,8),(477103872,6),(20406076627,8),(25087967255,9),(23997186048,6),(7341852,6),(234881934,6),(357827904,6),(27262977600,6),(26850100800,6),(436209306,6),(16106128335,8),(22906404864,6),(20406075411,6),(7633633287,6),(28991031003,8),(20406076608,6),(15032386446,6),(6817434,6)]⟩
def seeds1113 := (query1113.seeds (inpA 2043) true)
def forest1113d1 := query1113.descend 10 seeds1113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1113d1 : forest1113d1.all (query1113.stops 10) = true := by
  change (forest1113d1.drop 0).all (query1113.stops 10) = true
  iterate 13
    refine all_next forest1113d1 (query1113.stops 10) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1113d0 : seeds1113.all (query1113.stops 11) = true :=
  deeper query1113 8 seeds1113 (by decide +kernel) test1113d1
lemma bound1113 : ExactInputs 33814218719 2043 11 :=
  queryRoot query1113 (by decide +kernel) (bc (subRefuteFrom_of_full 2043 bound1085) (bc (subRefuteFrom_of_full 2043 bound1087) (bc (subRefuteFrom_of_full 2043 bound96) (bc (subRefuteFrom_of_full 2043 bound734) (bc (subRefuteFrom_of_full 2043 bound1091) (bc (subRefuteFrom_of_full 2043 bound1093) (bc (subRefuteFrom_of_full 2043 bound1095) (bc (subRefuteFrom_of_full 2043 bound546) (bc (subRefuteFrom_of_full 2043 bound1098) (bc (subRefuteFrom_of_full 2043 bound10) (bc (subRefuteFrom_of_full 2043 bound1101) (bc (subRefuteFrom_of_full 2043 bound723) (bc (subRefuteFrom_of_full 2043 bound1104) (bc (subRefuteFrom_of_full 2043 bound7) (bc (subRefuteFrom_of_full 2043 bound1107) (bc (subRefuteFrom_of_full 2043 bound98) (bc (subRefuteFrom_of_full 2043 bound767) (bc (subRefuteFrom_of_full 2043 bound742) (bc (subRefuteFrom_of_full 2043 bound751) (ball_nil)))))))))))))))))))) test1113d0

def masks1114 : List ℕ := [987,1003,1011,1017,1018,1019,1499,1515,1523,1529,1530,1531,1755,1771,1779,1785,1786,1787,1883,1899,1907,1913,1914,1915,1947,1963,1971,1977,1978,1979,2011,2027,2035,2041,2042,2043]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover1114 : maskListCovers 33814218719 11 INP_ALL masks1114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound1114 : FullLower 33814218719 11 :=
  partitionInputs (by decide +kernel) cover1114 (bc bound1010 (bc bound1012 (bc bound1014 (bc bound1021 (bc bound1023 (bc bound1025 (bc bound1027 (bc bound1030 (bc bound1032 (bc bound1034 (bc bound1036 (bc bound1038 (bc bound1040 (bc bound1042 (bc bound1044 (bc bound1046 (bc bound1048 (bc bound1050 (bc bound1052 (bc bound1054 (bc bound1056 (bc bound1058 (bc bound1060 (bc bound1062 (bc bound1064 (bc bound1066 (bc bound1068 (bc bound1070 (bc bound1072 (bc bound1074 (bc bound1076 (bc bound1078 (bc bound1080 (bc bound1082 (bc bound1084 (bc bound1113 (ball_nil)))))))))))))))))))))))))))))))))))))

lemma bound1115 : FullLower 51266718703 11 :=
  switchGrid false [] [29] bound1114 (by decide +kernel)

lemma bound1116 : Lower 37590141155 1743 8 :=
  switchGrid false [17,16] [29,8] bound0 (by decide +kernel)

lemma bound1117 : ExactInputs 63366479611 1743 11 :=
  removeFlat bound1116 (by decide +kernel)

lemma bound1118 : Lower 37590141155 1767 8 :=
  switchGrid false [17,16] [29,8] bound173 (by decide +kernel)

lemma bound1119 : ExactInputs 63366479611 1767 11 :=
  removeFlat bound1118 (by decide +kernel)

lemma bound1120 : Lower 54774411264 1771 8 :=
  switchGrid true [13,11,16,9] [29,3,1] bound115 (by decide +kernel)

lemma bound1121 : ExactInputs 63366479611 1771 11 :=
  removeFlat bound1120 (by decide +kernel)

lemma bound1122 : Lower 45097331370 1773 8 :=
  switchGrid false [11,10,9,2] [17,16,15,1] bound192 (by decide +kernel)

lemma bound1123 : ExactInputs 63366479611 1773 11 :=
  removeFlat bound1122 (by decide +kernel)

lemma bound1124 : Lower 45097331370 1774 8 :=
  switchGrid false [11,10,9,2] [17,16,15,1] bound115 (by decide +kernel)

lemma bound1125 : ExactInputs 63366479611 1774 11 :=
  removeFlat bound1124 (by decide +kernel)

lemma bound1126 : Lower 46182173376 1775 8 :=
  switchGrid false [] [29] bound4 (by decide +kernel)

lemma bound1127 : ExactInputs 63366479611 1775 11 :=
  removeFlat bound1126 (by decide +kernel)

lemma bound1128 : Lower 20406076627 2767 8 :=
  switchGrid false [17,16] [8] bound0 (by decide +kernel)

lemma bound1129 : ExactInputs 63366479611 2767 11 :=
  removeFlat bound1128 (by decide +kernel)

lemma bound1130 : Lower 20406076627 2791 8 :=
  switchGrid false [17,16] [8] bound173 (by decide +kernel)

lemma bound1131 : ExactInputs 63366479611 2791 11 :=
  removeFlat bound1130 (by decide +kernel)

lemma bound1132 : Lower 54774411264 2795 8 :=
  switchGrid true [13,11,16,9] [29,3,1] bound2 (by decide +kernel)

lemma bound1133 : ExactInputs 63366479611 2795 11 :=
  removeFlat bound1132 (by decide +kernel)

lemma bound1134 : Lower 27924104858 2797 8 :=
  switchGrid true [29] [23,19,10] bound90 (by decide +kernel)

lemma bound1135 : ExactInputs 63366479611 2797 11 :=
  removeFlat bound1134 (by decide +kernel)

lemma bound1136 : Lower 54761041971 2798 8 :=
  switchGrid false [2] [15,23,16,1] bound930 (by decide +kernel)

lemma bound1137 : ExactInputs 63366479611 2798 11 :=
  removeFlat bound1136 (by decide +kernel)

lemma bound1138 : Lower 28998108864 2799 8 :=
  smallerPool bound4 (by decide +kernel) (by decide)

lemma bound1139 : ExactInputs 63366479611 2799 11 :=
  removeFlat bound1138 (by decide +kernel)

lemma bound1140 : Lower 62277267130 3279 9 :=
  switchGrid false [23,22] [17,10,3] bound271 (by decide +kernel)

lemma bound1141 : ExactInputs 63366479611 3279 11 :=
  removeFlat bound1140 (by decide +kernel)

lemma bound1142 : Lower 28998108891 3303 9 :=
  smallerPool bound1028 (by decide +kernel) (by decide)

lemma bound1143 : ExactInputs 63366479611 3303 11 :=
  removeFlat bound1142 (by decide +kernel)

lemma bound1144 : Lower 28991139867 3307 8 :=
  switchGrid true [10,8] [17,16] bound173 (by decide +kernel)

lemma bound1145 : ExactInputs 63366479611 3307 11 :=
  removeFlat bound1144 (by decide +kernel)

lemma bound1146 : Lower 28991031003 3309 8 :=
  switchGrid true [10,8] [17,13,10] bound173 (by decide +kernel)

lemma bound1147 : ExactInputs 63366479611 3309 11 :=
  removeFlat bound1146 (by decide +kernel)

lemma bound1148 : Lower 45097331370 3310 8 :=
  switchGrid false [11,10,9,2] [17,16,15,1] bound0 (by decide +kernel)

lemma bound1149 : ExactInputs 63366479611 3310 11 :=
  removeFlat bound1148 (by decide +kernel)

lemma bound1150 : Lower 27924104858 3311 8 :=
  switchGrid true [29] [23,19,10] bound612 (by decide +kernel)

lemma bound1151 : ExactInputs 63366479611 3311 11 :=
  removeFlat bound1150 (by decide +kernel)

lemma bound1152 : Lower 20406076627 3663 8 :=
  switchGrid false [17,16] [8] bound115 (by decide +kernel)

lemma bound1153 : ExactInputs 63366479611 3663 11 :=
  removeFlat bound1152 (by decide +kernel)

lemma bound1154 : Lower 54774414528 3687 9 :=
  switchGrid true [13,11,16,9] [29,3] bound271 (by decide +kernel)

lemma bound1155 : ExactInputs 63366479611 3687 11 :=
  removeFlat bound1154 (by decide +kernel)

lemma bound1156 : Lower 28991139867 3691 8 :=
  switchGrid true [10,8] [17,16] bound0 (by decide +kernel)

lemma bound1157 : ExactInputs 63366479611 3691 11 :=
  removeFlat bound1156 (by decide +kernel)

lemma bound1158 : Lower 28991031003 3693 8 :=
  switchGrid true [10,8] [17,13,10] bound0 (by decide +kernel)

lemma bound1159 : ExactInputs 63366479611 3693 11 :=
  removeFlat bound1158 (by decide +kernel)

lemma bound1160 : Lower 20406076627 3694 8 :=
  switchGrid false [17,16] [8] bound76 (by decide +kernel)

lemma bound1161 : ExactInputs 63366479611 3694 11 :=
  removeFlat bound1160 (by decide +kernel)

lemma bound1162 : Lower 62292467712 3695 8 :=
  switchGrid false [23,8] [5,10,2] bound4 (by decide +kernel)

lemma bound1163 : ExactInputs 63366479611 3695 11 :=
  removeFlat bound1162 (by decide +kernel)

lemma bound1164 : Lower 28991031003 3727 8 :=
  switchGrid true [10,8] [17,13,10] bound76 (by decide +kernel)

lemma bound1165 : ExactInputs 63366479611 3727 11 :=
  removeFlat bound1164 (by decide +kernel)

lemma bound1166 : Lower 28998108864 3751 8 :=
  smallerPool bound966 (by decide +kernel) (by decide)

lemma bound1167 : ExactInputs 63366479611 3751 11 :=
  removeFlat bound1166 (by decide +kernel)

lemma bound1168 : Lower 20406153235 3755 8 :=
  switchGrid false [17,13,10] [8] bound113 (by decide +kernel)

lemma bound1169 : ExactInputs 63366479611 3755 11 :=
  removeFlat bound1168 (by decide +kernel)

lemma bound1170 : Lower 37581109475 3757 8 :=
  switchGrid true [6,2] [17,16,12,3,1] bound930 (by decide +kernel)

lemma bound1171 : ExactInputs 63366479611 3757 11 :=
  removeFlat bound1170 (by decide +kernel)

lemma bound1172 : Lower 20406076627 3758 8 :=
  switchGrid false [17,16] [8] bound279 (by decide +kernel)

lemma bound1173 : ExactInputs 63366479611 3758 11 :=
  removeFlat bound1172 (by decide +kernel)

lemma bound1174 : Lower 54761041971 3759 8 :=
  switchGrid false [2] [15,23,16,1] bound110 (by decide +kernel)

lemma bound1175 : ExactInputs 63366479611 3759 11 :=
  removeFlat bound1174 (by decide +kernel)

lemma bound1176 : Lower 45108341376 3791 8 :=
  switchGrid true [9] [29,9,2] bound4 (by decide +kernel)

lemma bound1177 : ExactInputs 63366479611 3791 11 :=
  removeFlat bound1176 (by decide +kernel)

lemma bound1178 : Lower 28998108864 3815 8 :=
  smallerPool bound612 (by decide +kernel) (by decide)

lemma bound1179 : ExactInputs 63366479611 3815 11 :=
  removeFlat bound1178 (by decide +kernel)

lemma bound1180 : Lower 27924209690 3819 8 :=
  switchGrid true [29] [23,19,10,8] bound4 (by decide +kernel)

lemma bound1181 : ExactInputs 63366479611 3819 11 :=
  removeFlat bound1180 (by decide +kernel)

lemma bound1182 : Lower 27924104858 3821 8 :=
  switchGrid true [29] [23,19,10] bound4 (by decide +kernel)

lemma bound1183 : ExactInputs 63366479611 3821 11 :=
  removeFlat bound1182 (by decide +kernel)

lemma bound1184 : Lower 37581109475 3822 8 :=
  switchGrid true [6,2] [17,16,12,3,1] bound110 (by decide +kernel)

lemma bound1185 : ExactInputs 63366479611 3822 11 :=
  removeFlat bound1184 (by decide +kernel)

lemma bound1187 : FullLower 46170901227 7 :=
  switchGrid true [11,10,8] [17,13,10] bound25 (by decide +kernel)

lemma bound1194 : FullLower 45097331370 7 :=
  switchGrid false [11,10,9,2] [17,16,15,1] bound25 (by decide +kernel)

lemma bound1199 : FullLower 52613550129 5 :=
  switchGrid false [11,10,9] [13,11,16,9] bound6 (by decide +kernel)

lemma bound1204 : FullLower 15445690 8 :=
  switchGrid false [] [3,2] bound155 (by decide +kernel)

def query1206 : GridQuery := ⟨63366479611,3233976946,60132502665,(2^156-1),(((34905131040) <<< 60) + 585610922974906400),(((37087500645) <<< 60) + 640512084425713891),11,[(20406153235,8),(46170901227,8),(62292471424,9),(13581555,9),(61203521145,9),(54774411264,8),(37581107235,6),(45097331370,8),(28991031003,8),(20406076627,8),(4981971,6),(52613550129,6),(145635,6),(26843547225,6),(61218463296,9),(15445690,9)]⟩
def seeds1206 := (query1206.seeds (inpA 3823) true)
def forest1206d1 := query1206.descend 10 seeds1206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1206d1 : forest1206d1.all (query1206.stops 10) = true := by
  change (forest1206d1.drop 0).all (query1206.stops 10) = true
  iterate 6
    refine all_next forest1206d1 (query1206.stops 10) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1206d0 : seeds1206.all (query1206.stops 11) = true :=
  deeper query1206 8 seeds1206 (by decide +kernel) test1206d1
lemma bound1206 : ExactInputs 63366479611 3823 11 :=
  queryRoot query1206 (by decide +kernel) (bc (subRefuteFrom_of_full 3823 bound575) (bc (subRefuteFrom_of_full 3823 bound1187) (bc (subRefuteFrom_of_full 3823 bound738) (bc (subRefuteFrom_of_full 3823 bound155) (bc (subRefuteFrom_of_full 3823 bound511) (bc (subRefuteFrom_of_full 3823 bound26) (bc (subRefuteFrom_of_full 3823 bound64) (bc (subRefuteFrom_of_full 3823 bound1194) (bc (subRefuteFrom_of_full 3823 bound98) (bc (subRefuteFrom_of_full 3823 bound96) (bc (subRefuteFrom_of_full 3823 bound9) (bc (subRefuteFrom_of_full 3823 bound1199) (bc (subRefuteFrom_of_full 3823 bound141) (bc (subRefuteFrom_of_full 3823 bound93) (bc (subRefuteFrom_of_full 3823 bound496) (bc (subRefuteFrom_of_full 3823 bound1204) (ball_nil))))))))))))))))) test1206d0

def masks1207 : List ℕ := [1743,1767,1771,1773,1774,1775,2767,2791,2795,2797,2798,2799,3279,3303,3307,3309,3310,3311,3663,3687,3691,3693,3694,3695,3727,3751,3755,3757,3758,3759,3791,3815,3819,3821,3822,3823]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover1207 : maskListCovers 63366479611 11 INP_ALL masks1207 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound1207 : FullLower 63366479611 11 :=
  partitionInputs (by decide +kernel) cover1207 (bc bound1117 (bc bound1119 (bc bound1121 (bc bound1123 (bc bound1125 (bc bound1127 (bc bound1129 (bc bound1131 (bc bound1133 (bc bound1135 (bc bound1137 (bc bound1139 (bc bound1141 (bc bound1143 (bc bound1145 (bc bound1147 (bc bound1149 (bc bound1151 (bc bound1153 (bc bound1155 (bc bound1157 (bc bound1159 (bc bound1161 (bc bound1163 (bc bound1165 (bc bound1167 (bc bound1169 (bc bound1171 (bc bound1173 (bc bound1175 (bc bound1177 (bc bound1179 (bc bound1181 (bc bound1183 (bc bound1185 (bc bound1206 (ball_nil)))))))))))))))))))))))))))))))))))))

lemma bound1208 : FullLower 64340868859 11 :=
  switchGrid false [22] [] bound1207 (by decide +kernel)

lemma bound1209 : FullLower 38168168675 7 :=
  switchGrid false [15,23,16] [29,8] bound25 (by decide +kernel)

lemma bound1210 : FullLower 42540625920 8 :=
  switchGrid true [5,4,3,2] [5,9,2] bound155 (by decide +kernel)

lemma bound1211 : Lower 37590141155 975 8 :=
  switchGrid false [17,16] [29,8] bound0 (by decide +kernel)

lemma bound1212 : ExactInputs 50478382063 975 11 :=
  removeFlat bound1211 (by decide +kernel)

lemma bound1213 : Lower 37590141155 999 8 :=
  switchGrid false [17,16] [29,8] bound173 (by decide +kernel)

lemma bound1214 : ExactInputs 50478382063 999 11 :=
  removeFlat bound1213 (by decide +kernel)

lemma bound1215 : Lower 45097331370 1003 8 :=
  switchGrid false [11,10,9,2] [17,16,15,1] bound76 (by decide +kernel)

lemma bound1216 : ExactInputs 50478382063 1003 11 :=
  removeFlat bound1215 (by decide +kernel)

lemma bound1217 : Lower 45097331370 1005 8 :=
  switchGrid false [11,10,9,2] [17,16,15,1] bound192 (by decide +kernel)

lemma bound1218 : ExactInputs 50478382063 1005 11 :=
  removeFlat bound1217 (by decide +kernel)

lemma bound1219 : Lower 45097331370 1006 8 :=
  switchGrid false [11,10,9,2] [17,16,15,1] bound115 (by decide +kernel)

lemma bound1220 : ExactInputs 50478382063 1006 11 :=
  removeFlat bound1219 (by decide +kernel)

lemma bound1221 : Lower 46182173376 1007 8 :=
  switchGrid false [] [29] bound4 (by decide +kernel)

lemma bound1222 : ExactInputs 50478382063 1007 11 :=
  removeFlat bound1221 (by decide +kernel)

lemma bound1223 : Lower 16106128335 2511 8 :=
  switchGrid true [8] [17,13,10] bound192 (by decide +kernel)

lemma bound1224 : ExactInputs 50478382063 2511 11 :=
  removeFlat bound1223 (by decide +kernel)

lemma bound1225 : Lower 46182173419 2535 9 :=
  switchGrid false [] [29] bound1028 (by decide +kernel)

lemma bound1226 : ExactInputs 50478382063 2535 11 :=
  removeFlat bound1225 (by decide +kernel)

lemma bound1227 : Lower 16106188815 2539 8 :=
  smallerPool bound930 (by decide +kernel) (by decide)

lemma bound1228 : ExactInputs 50478382063 2539 11 :=
  removeFlat bound1227 (by decide +kernel)

lemma bound1229 : Lower 15032443790 2541 8 :=
  switchGrid false [11,10,9,2] [22,1] bound173 (by decide +kernel)

lemma bound1230 : ExactInputs 50478382063 2541 11 :=
  removeFlat bound1229 (by decide +kernel)

lemma bound1231 : Lower 15032443790 2542 8 :=
  switchGrid false [11,10,9,2] [22,1] bound0 (by decide +kernel)

lemma bound1232 : ExactInputs 50478382063 2542 11 :=
  removeFlat bound1231 (by decide +kernel)

lemma bound1233 : Lower 45108169386 2543 8 :=
  switchGrid true [] [23,19,10] bound612 (by decide +kernel)

lemma bound1234 : ExactInputs 50478382063 2543 11 :=
  removeFlat bound1233 (by decide +kernel)

lemma bound1235 : Lower 15032443790 2767 8 :=
  switchGrid false [11,10,9,2] [22,1] bound2 (by decide +kernel)

lemma bound1236 : ExactInputs 50478382063 2767 11 :=
  removeFlat bound1235 (by decide +kernel)

def query1237 : GridQuery := ⟨41886314535,3229765670,38656548865,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1237d0 : (query1237.seeds (inpA 2277) false).all (query1237.stops 9) = true := by
  decide +kernel
lemma bound1237 : Lower 41886314535 2277 9 :=
  queryInitial query1237 (by decide +kernel) (ball_nil) test1237d0

lemma bound1238 : Lower 41886314535 2791 9 :=
  smallerPool bound1237 (by decide +kernel) (by decide)

lemma bound1239 : ExactInputs 50478382063 2791 11 :=
  removeFlat bound1238 (by decide +kernel)

lemma bound1240 : Lower 15032443790 2795 8 :=
  switchGrid false [11,10,9,2] [22,1] bound76 (by decide +kernel)

lemma bound1241 : ExactInputs 50478382063 2795 11 :=
  removeFlat bound1240 (by decide +kernel)

lemma bound1242 : Lower 15032443790 2797 8 :=
  switchGrid false [11,10,9,2] [22,1] bound192 (by decide +kernel)

lemma bound1243 : ExactInputs 50478382063 2797 11 :=
  removeFlat bound1242 (by decide +kernel)

lemma bound1244 : Lower 15032443790 2798 8 :=
  switchGrid false [11,10,9,2] [22,1] bound115 (by decide +kernel)

lemma bound1245 : ExactInputs 50478382063 2798 11 :=
  removeFlat bound1244 (by decide +kernel)

lemma bound1246 : Lower 16106189775 2799 9 :=
  smallerPool bound728 (by decide +kernel) (by decide)

lemma bound1247 : ExactInputs 50478382063 2799 11 :=
  removeFlat bound1246 (by decide +kernel)

lemma bound1248 : Lower 16106128335 2895 8 :=
  switchGrid true [8] [17,13,10] bound115 (by decide +kernel)

lemma bound1249 : ExactInputs 50478382063 2895 11 :=
  removeFlat bound1248 (by decide +kernel)

lemma bound1250 : Lower 37590141155 2919 8 :=
  switchGrid false [17,16] [29,8] bound192 (by decide +kernel)

lemma bound1251 : ExactInputs 50478382063 2919 11 :=
  removeFlat bound1250 (by decide +kernel)

lemma bound1252 : Lower 45108341376 2923 8 :=
  switchGrid true [9] [29,9,2] bound966 (by decide +kernel)

lemma bound1253 : ExactInputs 50478382063 2923 11 :=
  removeFlat bound1252 (by decide +kernel)

lemma bound1254 : Lower 16106128335 2925 8 :=
  switchGrid true [8] [17,13,10] bound0 (by decide +kernel)

lemma bound1255 : ExactInputs 50478382063 2925 11 :=
  removeFlat bound1254 (by decide +kernel)

lemma bound1256 : Lower 37590141155 2926 8 :=
  switchGrid false [17,16] [29,8] bound76 (by decide +kernel)

lemma bound1257 : ExactInputs 50478382063 2926 11 :=
  removeFlat bound1256 (by decide +kernel)

lemma bound1258 : Lower 16106188815 2927 8 :=
  smallerPool bound110 (by decide +kernel) (by decide)

lemma bound1259 : ExactInputs 50478382063 2927 11 :=
  removeFlat bound1258 (by decide +kernel)

lemma bound1260 : Lower 16106128335 2959 8 :=
  switchGrid true [8] [17,13,10] bound76 (by decide +kernel)

lemma bound1261 : ExactInputs 50478382063 2959 11 :=
  removeFlat bound1260 (by decide +kernel)

lemma bound1262 : Lower 46182173376 2983 8 :=
  switchGrid false [] [29] bound966 (by decide +kernel)

lemma bound1263 : ExactInputs 50478382063 2983 11 :=
  removeFlat bound1262 (by decide +kernel)

def query1264 : GridQuery := ⟨16106189775,3221279302,12884910473,9223372036854775807,0,0,9,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1264d0 : (query1264.seeds (inpA 931) false).all (query1264.stops 9) = true := by
  decide +kernel
lemma bound1264 : Lower 16106189775 931 9 :=
  queryInitial query1264 (by decide +kernel) (ball_nil) test1264d0

lemma bound1265 : Lower 16106189775 2987 9 :=
  smallerPool bound1264 (by decide +kernel) (by decide)

lemma bound1266 : ExactInputs 50478382063 2987 11 :=
  removeFlat bound1265 (by decide +kernel)

lemma bound1267 : Lower 7516221895 2989 8 :=
  switchGrid true [27,19,11,6,2] [17,16,12,3,1] bound930 (by decide +kernel)

lemma bound1268 : ExactInputs 50478382063 2989 11 :=
  removeFlat bound1267 (by decide +kernel)

lemma bound1269 : Lower 16106128335 2990 8 :=
  switchGrid true [8] [17,13,10] bound279 (by decide +kernel)

lemma bound1270 : ExactInputs 50478382063 2990 11 :=
  removeFlat bound1269 (by decide +kernel)

lemma bound1271 : Lower 7516221895 2991 8 :=
  switchGrid true [27,19,11,6,2] [17,16,12,3,1] bound78 (by decide +kernel)

lemma bound1272 : ExactInputs 50478382063 2991 11 :=
  removeFlat bound1271 (by decide +kernel)

lemma bound1273 : Lower 45108341376 3023 8 :=
  switchGrid true [9] [29,9,2] bound4 (by decide +kernel)

lemma bound1274 : ExactInputs 50478382063 3023 11 :=
  removeFlat bound1273 (by decide +kernel)

lemma bound1275 : Lower 46182173376 3047 8 :=
  switchGrid false [] [29] bound612 (by decide +kernel)

lemma bound1276 : ExactInputs 50478382063 3047 11 :=
  removeFlat bound1275 (by decide +kernel)

lemma bound1277 : Lower 16106188815 3051 8 :=
  smallerPool bound78 (by decide +kernel) (by decide)

lemma bound1278 : ExactInputs 50478382063 3051 11 :=
  removeFlat bound1277 (by decide +kernel)

lemma bound1279 : Lower 45108169386 3053 8 :=
  switchGrid true [] [23,19,10] bound4 (by decide +kernel)

lemma bound1280 : ExactInputs 50478382063 3053 11 :=
  removeFlat bound1279 (by decide +kernel)

lemma bound1281 : Lower 7516221895 3054 8 :=
  switchGrid true [27,19,11,6,2] [17,16,12,3,1] bound110 (by decide +kernel)

lemma bound1282 : ExactInputs 50478382063 3054 11 :=
  removeFlat bound1281 (by decide +kernel)

lemma bound1284 : FullLower 37590141155 7 :=
  switchGrid false [17,16] [29,8] bound25 (by decide +kernel)

lemma bound1286 : FullLower 11537196 5 :=
  switchGrid false [] [29,1,9,2] bound9 (by decide +kernel)

def query1289 : GridQuery := ⟨41886314535,3229765670,38656548865,9223372036854775807,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1289d0 : (query1289.seeds INP_ALL false).all (query1289.stops 8) = true := by
  decide +kernel
lemma bound1289 : FullLower 41886314535 8 :=
  queryInitial query1289 (by decide +kernel) (ball_nil) test1289d0

lemma bound1293 : FullLower 44034165312 5 :=
  switchGrid false [23,19,10,6,2] [5,9,8,4] bound9 (by decide +kernel)

def query1304 : GridQuery := ⟨50478382063,3229799014,47248583049,(2^156-1),(((2233928386592) <<< 60) + 585610922974906400),(((2582979696996) <<< 60) + 677112627491920099),11,[(16106128335,8),(37590141155,8),(11537196,6),(40812306432,6),(41886314535,9),(45097331370,8),(29127,6),(44034165312,6),(11811205131,6),(15032443776,6),(39738298405,7),(145635,6),(9701733,6),(45108338688,6),(13958644557,6),(37590282240,6),(7516221447,6)]⟩
def seeds1304 := (query1304.seeds (inpA 3055) true)
def forest1304d1 := query1304.descend 10 seeds1304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1304d1 : forest1304d1.all (query1304.stops 10) = true := by
  change (forest1304d1.drop 0).all (query1304.stops 10) = true
  iterate 11
    refine all_next forest1304d1 (query1304.stops 10) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1304d0 : seeds1304.all (query1304.stops 11) = true :=
  deeper query1304 8 seeds1304 (by decide +kernel) test1304d1
lemma bound1304 : ExactInputs 50478382063 3055 11 :=
  queryRoot query1304 (by decide +kernel) (bc (subRefuteFrom_of_full 3055 bound723) (bc (subRefuteFrom_of_full 3055 bound1284) (bc (subRefuteFrom_of_full 3055 bound1286) (bc (subRefuteFrom_of_full 3055 bound18) (bc (subRefuteFrom_of_full 3055 bound1289) (bc (subRefuteFrom_of_full 3055 bound1194) (bc (subRefuteFrom_of_full 3055 bound6) (bc (subRefuteFrom_of_full 3055 bound1293) (bc (subRefuteFrom_of_full 3055 bound802) (bc (subRefuteFrom_of_full 3055 bound81) (bc (subRefuteFrom_of_full 3055 bound44) (bc (subRefuteFrom_of_full 3055 bound141) (bc (subRefuteFrom_of_full 3055 bound202) (bc (subRefuteFrom_of_full 3055 bound627) (bc (subRefuteFrom_of_full 3055 bound117) (bc (subRefuteFrom_of_full 3055 bound30) (bc (subRefuteFrom_of_full 3055 bound63) (ball_nil)))))))))))))))))) test1304d0

def masks1305 : List ℕ := [975,999,1003,1005,1006,1007,2511,2535,2539,2541,2542,2543,2767,2791,2795,2797,2798,2799,2895,2919,2923,2925,2926,2927,2959,2983,2987,2989,2990,2991,3023,3047,3051,3053,3054,3055]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover1305 : maskListCovers 50478382063 11 INP_ALL masks1305 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound1305 : FullLower 50478382063 11 :=
  partitionInputs (by decide +kernel) cover1305 (bc bound1212 (bc bound1214 (bc bound1216 (bc bound1218 (bc bound1220 (bc bound1222 (bc bound1224 (bc bound1226 (bc bound1228 (bc bound1230 (bc bound1232 (bc bound1234 (bc bound1236 (bc bound1239 (bc bound1241 (bc bound1243 (bc bound1245 (bc bound1247 (bc bound1249 (bc bound1251 (bc bound1253 (bc bound1255 (bc bound1257 (bc bound1259 (bc bound1261 (bc bound1263 (bc bound1266 (bc bound1268 (bc bound1270 (bc bound1272 (bc bound1274 (bc bound1276 (bc bound1278 (bc bound1280 (bc bound1282 (bc bound1304 (ball_nil)))))))))))))))))))))))))))))))))))))

lemma bound1306 : Lower 54774411264 1502 8 :=
  switchGrid true [13,11,16,9] [29,3,1] bound0 (by decide +kernel)

lemma bound1307 : ExactInputs 59993193920 1502 11 :=
  removeFlat bound1306 (by decide +kernel)

lemma bound1308 : Lower 55616683200 1518 9 :=
  switchGrid true [13,11,16,9] [24,5,3] bound371 (by decide +kernel)

lemma bound1309 : ExactInputs 59993193920 1518 11 :=
  removeFlat bound1308 (by decide +kernel)

lemma bound1310 : Lower 54774414528 1526 9 :=
  switchGrid true [13,11,16,9] [29,3] bound371 (by decide +kernel)

lemma bound1311 : ExactInputs 59993193920 1526 11 :=
  removeFlat bound1310 (by decide +kernel)

lemma bound1312 : Lower 54774411264 1530 8 :=
  switchGrid true [13,11,16,9] [29,3,1] bound115 (by decide +kernel)

lemma bound1313 : ExactInputs 59993193920 1530 11 :=
  removeFlat bound1312 (by decide +kernel)

lemma bound1314 : Lower 31146116957 1641 9 :=
  smallerPool bound487 (by decide +kernel) (by decide)

lemma bound1315 : Lower 42540468672 1532 9 :=
  switchGrid true [8,17,9] [24,5,2,1] bound1314 (by decide +kernel)

lemma bound1316 : ExactInputs 59993193920 1532 11 :=
  removeFlat bound1315 (by decide +kernel)

lemma bound1317 : Lower 59070443520 1534 9 :=
  smallerPool bound920 (by decide +kernel) (by decide)

lemma bound1318 : ExactInputs 59993193920 1534 11 :=
  removeFlat bound1317 (by decide +kernel)

lemma bound1319 : Lower 57811619840 2526 9 :=
  switchGrid false [11,4] [] bound178 (by decide +kernel)

lemma bound1320 : ExactInputs 59993193920 2526 11 :=
  removeFlat bound1319 (by decide +kernel)

lemma bound1321 : Lower 25082032128 2542 8 :=
  switchGrid true [10,9] [24,5,3,1] bound113 (by decide +kernel)

lemma bound1322 : ExactInputs 59993193920 2542 11 :=
  removeFlat bound1321 (by decide +kernel)

lemma bound1323 : Lower 357913920 2550 8 :=
  switchGrid false [4] [] bound173 (by decide +kernel)

lemma bound1324 : ExactInputs 59993193920 2550 11 :=
  removeFlat bound1323 (by decide +kernel)

lemma bound1325 : Lower 357913920 2554 8 :=
  switchGrid false [4] [] bound0 (by decide +kernel)

lemma bound1326 : ExactInputs 59993193920 2554 11 :=
  removeFlat bound1325 (by decide +kernel)

lemma bound1327 : Lower 903306560 2556 9 :=
  switchGrid false [4] [] bound178 (by decide +kernel)

lemma bound1328 : ExactInputs 59993193920 2556 11 :=
  removeFlat bound1327 (by decide +kernel)

lemma bound1329 : Lower 24702185472 2558 8 :=
  switchGrid false [8] [15] bound4 (by decide +kernel)

lemma bound1330 : ExactInputs 59993193920 2558 11 :=
  removeFlat bound1329 (by decide +kernel)

lemma bound1331 : Lower 25082032128 3294 8 :=
  switchGrid true [10,9] [24,5,3,1] bound0 (by decide +kernel)

lemma bound1332 : ExactInputs 59993193920 3294 11 :=
  removeFlat bound1331 (by decide +kernel)

lemma bound1333 : Lower 357913920 3310 8 :=
  switchGrid false [4] [] bound76 (by decide +kernel)

lemma bound1334 : ExactInputs 59993193920 3310 11 :=
  removeFlat bound1333 (by decide +kernel)

lemma bound1335 : Lower 357913920 3318 8 :=
  switchGrid false [4] [] bound192 (by decide +kernel)

lemma bound1336 : ExactInputs 59993193920 3318 11 :=
  removeFlat bound1335 (by decide +kernel)

lemma bound1337 : Lower 357913920 3322 8 :=
  switchGrid false [4] [] bound115 (by decide +kernel)

lemma bound1338 : ExactInputs 59993193920 3322 11 :=
  removeFlat bound1337 (by decide +kernel)

lemma bound1339 : Lower 357913920 3324 8 :=
  switchGrid false [4] [] bound2 (by decide +kernel)

lemma bound1340 : ExactInputs 59993193920 3324 11 :=
  removeFlat bound1339 (by decide +kernel)

lemma bound1341 : Lower 25088061440 3326 9 :=
  switchGrid true [25,8,17,9] [24,1,11,2] bound834 (by decide +kernel)

lemma bound1342 : ExactInputs 59993193920 3326 11 :=
  removeFlat bound1341 (by decide +kernel)

lemma bound1343 : Lower 25082032128 3422 8 :=
  switchGrid true [10,9] [24,5,3,1] bound173 (by decide +kernel)

lemma bound1344 : ExactInputs 59993193920 3422 11 :=
  removeFlat bound1343 (by decide +kernel)

lemma bound1345 : Lower 23997276160 3438 8 :=
  switchGrid true [29,13,9] [24,1,3,11,2] bound966 (by decide +kernel)

lemma bound1346 : ExactInputs 59993193920 3438 11 :=
  removeFlat bound1345 (by decide +kernel)

lemma bound1347 : Lower 54774414528 3446 9 :=
  switchGrid true [13,11,16,9] [29,3] bound271 (by decide +kernel)

lemma bound1348 : ExactInputs 59993193920 3446 11 :=
  removeFlat bound1347 (by decide +kernel)

lemma bound1349 : Lower 25082032128 3450 8 :=
  switchGrid true [10,9] [24,5,3,1] bound192 (by decide +kernel)

lemma bound1350 : ExactInputs 59993193920 3450 11 :=
  removeFlat bound1349 (by decide +kernel)

lemma bound1351 : FullLower 24702092759 8 :=
  switchGrid false [17,16] [8] bound258 (by decide +kernel)

def query1353 : GridQuery := ⟨28998108891,3225420370,25772688521,9223372036854775807,2080,2080,8,[(20406076627,8),(28991031003,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1353d0 : (query1353.seeds INP_ALL false).all (query1353.stops 8) = true := by
  decide +kernel
lemma bound1353 : FullLower 28998108891 8 :=
  queryInitial query1353 (by decide +kernel) (bc bound96 (bc bound98 (ball_nil))) test1353d0

def query1356 : GridQuery := ⟨392000960,339759168,52241792,1152921504606846975,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1356d0 : (query1356.seeds INP_ALL false).all (query1356.stops 7) = true := by
  decide +kernel
lemma bound1356 : FullLower 392000960 7 :=
  queryInitial query1356 (by decide +kernel) (ball_nil) test1356d0

lemma bound1357 : FullLower 16110060495 7 :=
  switchGrid true [1,3,10,2] [17,13,15,6,4] bound1356 (by decide +kernel)

def query1361 : GridQuery := ⟨32220120990,2151678486,30068442504,1152921504606846975,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1361d0 : (query1361.seeds INP_ALL false).all (query1361.stops 7) = true := by
  decide +kernel
lemma bound1361 : FullLower 32220120990 7 :=
  queryInitial query1361 (by decide +kernel) (ball_nil) test1361d0

def query1363 : GridQuery := ⟨14646720,12734528,1912192,18014398509481983,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1363d0 : (query1363.seeds INP_ALL false).all (query1363.stops 7) = true := by
  decide +kernel
lemma bound1363 : FullLower 14646720 7 :=
  queryInitial query1363 (by decide +kernel) (ball_nil) test1363d0

lemma bound1364 : FullLower 33294123039 7 :=
  switchGrid false [23,19,10,6,2] [19,11,4] bound1363 (by decide +kernel)

lemma bound1367 : FullLower 7518028231 6 :=
  switchGrid true [8,3] [19,10] bound139 (by decide +kernel)

def query1372 : GridQuery := ⟨33294125023,3225420374,30068704649,(2^96-1),(((133152) <<< 60) + 585610922974906400),(((149731) <<< 60) + 640507479147030625),10,[(24702092759,9),(28998108891,9),(16106128335,8),(16110060495,8),(20406076627,8),(31146116957,8),(32220120990,8),(33294123039,8),(7604061,7),(7518028231,7),(22554084693,7),(24702091287,7),(5506389,6)]⟩
def seeds1372 := (query1372.seeds (inpA 1763) false)
def forest1372d1 := query1372.descend 9 seeds1372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1372d1 : forest1372d1.all (query1372.stops 9) = true := by
  change (forest1372d1.drop 0).all (query1372.stops 9) = true
  iterate 12
    refine all_next forest1372d1 (query1372.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1372d0 : seeds1372.all (query1372.stops 10) = true :=
  deeper query1372 7 seeds1372 (by decide +kernel) test1372d1
lemma bound1372 : Lower 33294125023 1763 10 :=
  queryInitial query1372 (by decide +kernel) (bc (subRefuteFrom_of_full 1763 bound1351) (bc (subRefuteFrom_of_full 1763 bound1353) (bc (subRefuteFrom_of_full 1763 bound723) (bc (subRefuteFrom_of_full 1763 bound1357) (bc (subRefuteFrom_of_full 1763 bound96) (bc (subRefuteFrom_of_full 1763 bound421) (bc (subRefuteFrom_of_full 1763 bound1361) (bc (subRefuteFrom_of_full 1763 bound1364) (bc (subRefuteFrom_of_full 1763 bound356) (bc (subRefuteFrom_of_full 1763 bound1367) (bc (subRefuteFrom_of_full 1763 bound352) (bc (subRefuteFrom_of_full 1763 bound581) (bc (subRefuteFrom_of_full 1763 bound209) (ball_nil)))))))))))))) test1372d0

lemma bound1373 : Lower 25088062912 3452 10 :=
  switchGrid true [25,8,17,9] [24,8,5] bound1372 (by decide +kernel)

lemma bound1374 : ExactInputs 59993193920 3452 11 :=
  removeFlat bound1373 (by decide +kernel)

lemma bound1375 : Lower 57996435456 3454 8 :=
  switchGrid false [23,8] [5,3,10,2] bound4 (by decide +kernel)

lemma bound1376 : ExactInputs 59993193920 3454 11 :=
  removeFlat bound1375 (by decide +kernel)

lemma bound1377 : Lower 22906490880 3486 8 :=
  switchGrid false [11,4] [] bound113 (by decide +kernel)

lemma bound1378 : ExactInputs 59993193920 3486 11 :=
  removeFlat bound1377 (by decide +kernel)

lemma bound1379 : Lower 357913920 3502 8 :=
  switchGrid false [4] [] bound279 (by decide +kernel)

lemma bound1380 : ExactInputs 59993193920 3502 11 :=
  removeFlat bound1379 (by decide +kernel)

lemma bound1381 : Lower 24702185472 3510 8 :=
  switchGrid false [8] [15] bound966 (by decide +kernel)

lemma bound1382 : ExactInputs 59993193920 3510 11 :=
  removeFlat bound1381 (by decide +kernel)

lemma bound1383 : Lower 903306560 3514 9 :=
  switchGrid false [4] [] bound274 (by decide +kernel)

lemma bound1384 : ExactInputs 59993193920 3514 11 :=
  removeFlat bound1383 (by decide +kernel)

lemma bound1385 : Lower 357913920 3516 8 :=
  switchGrid false [4] [] bound113 (by decide +kernel)

lemma bound1386 : ExactInputs 59993193920 3516 11 :=
  removeFlat bound1385 (by decide +kernel)

lemma bound1387 : Lower 903306560 3518 9 :=
  switchGrid false [4] [] bound286 (by decide +kernel)

lemma bound1388 : ExactInputs 59993193920 3518 11 :=
  removeFlat bound1387 (by decide +kernel)

lemma bound1389 : Lower 23997276160 3550 8 :=
  switchGrid true [29,13,9] [24,1,3,11,2] bound4 (by decide +kernel)

lemma bound1390 : ExactInputs 59993193920 3550 11 :=
  removeFlat bound1389 (by decide +kernel)

lemma bound1391 : Lower 25082033600 3566 9 :=
  switchGrid true [10,9] [24,5,3] bound378 (by decide +kernel)

lemma bound1392 : ExactInputs 59993193920 3566 11 :=
  removeFlat bound1391 (by decide +kernel)

lemma bound1393 : Lower 24702185472 3574 8 :=
  switchGrid false [8] [15] bound612 (by decide +kernel)

lemma bound1394 : ExactInputs 59993193920 3574 11 :=
  removeFlat bound1393 (by decide +kernel)

lemma bound1395 : Lower 25088061440 3578 9 :=
  switchGrid true [25,8,17,9] [24,1,11,2] bound786 (by decide +kernel)

lemma bound1396 : ExactInputs 59993193920 3578 11 :=
  removeFlat bound1395 (by decide +kernel)

lemma bound1398 : FullLower 55616683200 8 :=
  switchGrid true [13,11,16,9] [24,5,3] bound258 (by decide +kernel)

def query1400 : GridQuery := ⟨664697280,612520000,52177280,9223372036854775807,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1400d0 : (query1400.seeds INP_ALL false).all (query1400.stops 7) = true := by
  decide +kernel
lemma bound1400 : FullLower 664697280 7 :=
  queryInitial query1400 (by decide +kernel) (ball_nil) test1400d0

lemma bound1401 : FullLower 42530404800 7 :=
  switchGrid false [1,11,9,4] [20,12,5] bound697 (by decide +kernel)

lemma bound1402 : FullLower 42540468672 7 :=
  switchGrid true [8,17,9] [24,5,2,1] bound421 (by decide +kernel)

lemma bound1403 : FullLower 7635497408 7 :=
  switchGrid true [3,2] [1,11,8,3] bound1363 (by decide +kernel)

def query1404 : GridQuery := ⟨42540628416,3833745472,38706882944,(2^99-1),545392672,562436192,9,[(42540625920,9),(664697280,8),(42530404800,8),(42540468672,8),(7635497408,8)]⟩
def seeds1404 := (query1404.seeds INP_ALL false)
def forest1404d1 := query1404.descend 8 seeds1404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1404d1 : forest1404d1.all (query1404.stops 8) = true := by
  change (forest1404d1.drop 0).all (query1404.stops 8) = true
  iterate 21
    refine all_next forest1404d1 (query1404.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1404d0 : seeds1404.all (query1404.stops 9) = true :=
  deeper query1404 6 seeds1404 (by decide +kernel) test1404d1
lemma bound1404 : FullLower 42540628416 9 :=
  queryInitial query1404 (by decide +kernel) (bc bound1210 (bc bound1400 (bc bound1401 (bc bound1402 (bc bound1403 (ball_nil)))))) test1404d0

lemma bound1406 : FullLower 54774414528 8 :=
  switchGrid true [13,11,16,9] [29,3] bound258 (by decide +kernel)

lemma bound1408 : FullLower 22906406208 6 :=
  switchGrid true [4,3,2,1] [19,11,6,2] bound153 (by decide +kernel)

lemma bound1410 : FullLower 37590141120 5 :=
  switchGrid true [11,10,9] [29,3,2] bound9 (by decide +kernel)

lemma bound1412 : FullLower 903306560 8 :=
  switchGrid false [4] [] bound157 (by decide +kernel)

lemma bound1414 : ExactInputs 937393600 1486 9 :=
  removeFlat (subRefuteFrom_of_full 1486 bound1412) (by decide +kernel)

lemma bound1416 : ExactInputs 937393600 1494 9 :=
  removeFlat (subRefuteFrom_of_full 1494 bound1412) (by decide +kernel)

lemma bound1418 : ExactInputs 937393600 1498 9 :=
  removeFlat (subRefuteFrom_of_full 1498 bound1412) (by decide +kernel)

lemma bound1420 : ExactInputs 937393600 1500 9 :=
  removeFlat (subRefuteFrom_of_full 1500 bound1412) (by decide +kernel)

lemma bound1422 : ExactInputs 937393600 1502 9 :=
  removeFlat (subRefuteFrom_of_full 1502 bound1412) (by decide +kernel)

lemma bound1424 : ExactInputs 937393600 2510 9 :=
  removeFlat (subRefuteFrom_of_full 2510 bound862) (by decide +kernel)

lemma bound1426 : ExactInputs 937393600 2518 9 :=
  removeFlat (subRefuteFrom_of_full 2518 bound862) (by decide +kernel)

lemma bound1428 : ExactInputs 937393600 2522 9 :=
  removeFlat (subRefuteFrom_of_full 2522 bound862) (by decide +kernel)

lemma bound1430 : ExactInputs 937393600 2524 9 :=
  removeFlat (subRefuteFrom_of_full 2524 bound862) (by decide +kernel)

lemma bound1432 : ExactInputs 937393600 2526 9 :=
  removeFlat (subRefuteFrom_of_full 2526 bound862) (by decide +kernel)

lemma bound1434 : ExactInputs 937393600 3278 9 :=
  removeFlat (subRefuteFrom_of_full 3278 bound862) (by decide +kernel)

lemma bound1436 : ExactInputs 937393600 3286 9 :=
  removeFlat (subRefuteFrom_of_full 3286 bound862) (by decide +kernel)

lemma bound1438 : ExactInputs 937393600 3290 9 :=
  removeFlat (subRefuteFrom_of_full 3290 bound862) (by decide +kernel)

lemma bound1440 : ExactInputs 937393600 3292 9 :=
  removeFlat (subRefuteFrom_of_full 3292 bound862) (by decide +kernel)

lemma bound1442 : ExactInputs 937393600 3294 9 :=
  removeFlat (subRefuteFrom_of_full 3294 bound862) (by decide +kernel)

lemma bound1443 : Lower 385971648 3406 7 :=
  switchGrid false [22] [20,17] bound615 (by decide +kernel)

lemma bound1444 : ExactInputs 937393600 3406 9 :=
  removeFlat bound1443 (by decide +kernel)

lemma bound1445 : Lower 13581504 3414 7 :=
  smallerPool bound615 (by decide +kernel) (by decide)

lemma bound1446 : ExactInputs 937393600 3414 9 :=
  removeFlat bound1445 (by decide +kernel)

lemma bound1447 : Lower 391999488 3418 7 :=
  switchGrid false [13,15,10] [20,17,4] bound615 (by decide +kernel)

lemma bound1448 : ExactInputs 937393600 3418 9 :=
  removeFlat bound1447 (by decide +kernel)

def query1449 : GridQuery := ⟨664697280,612520000,52177280,9223372036854775807,0,0,8,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1449d0 : (query1449.seeds (inpA 2396) false).all (query1449.stops 8) = true := by
  decide +kernel
lemma bound1449 : Lower 664697280 2396 8 :=
  queryInitial query1449 (by decide +kernel) (ball_nil) test1449d0

lemma bound1450 : Lower 664697280 3420 8 :=
  smallerPool bound1449 (by decide +kernel) (by decide)

lemma bound1451 : ExactInputs 937393600 3420 9 :=
  removeFlat bound1450 (by decide +kernel)

lemma bound1452 : FullLower 391999488 6 :=
  switchGrid false [13,15,10] [20,17,4] bound139 (by decide +kernel)

lemma bound1456 : FullLower 855850176 6 :=
  switchGrid false [22] [] bound139 (by decide +kernel)

lemma bound1458 : FullLower 630458688 5 :=
  switchGrid true [5,4,3,2,1] [9,6,2] bound9 (by decide +kernel)

lemma bound1460 : FullLower 374956032 4 :=
  switchGrid true [4,3,1] [13,12,10,3] bound162 (by decide +kernel)

def query1462 : GridQuery := ⟨937393600,885149760,52243840,(2^99-1),34905131040,39250958498,9,[(391999488,7),(13581504,7),(664697280,8),(855850176,7),(630458688,6),(374956032,5)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1462d0 : (query1462.seeds (inpA 3422) true).all (query1462.stops 9) = true := by
  decide +kernel
lemma bound1462 : ExactInputs 937393600 3422 9 :=
  queryRoot query1462 (by decide +kernel) (bc (subRefuteFrom_of_full 3422 bound1452) (bc (subRefuteFrom_of_full 3422 bound139) (bc (subRefuteFrom_of_full 3422 bound1400) (bc (subRefuteFrom_of_full 3422 bound1456) (bc (subRefuteFrom_of_full 3422 bound1458) (bc (subRefuteFrom_of_full 3422 bound1460) (ball_nil))))))) test1462d0

lemma bound1464 : ExactInputs 937393600 3470 9 :=
  removeFlat (subRefuteFrom_of_full 3470 bound862) (by decide +kernel)

lemma bound1466 : ExactInputs 937393600 3478 9 :=
  removeFlat (subRefuteFrom_of_full 3478 bound862) (by decide +kernel)

lemma bound1468 : ExactInputs 937393600 3482 9 :=
  removeFlat (subRefuteFrom_of_full 3482 bound862) (by decide +kernel)

lemma bound1470 : ExactInputs 937393600 3484 9 :=
  removeFlat (subRefuteFrom_of_full 3484 bound862) (by decide +kernel)

lemma bound1472 : ExactInputs 937393600 3486 9 :=
  removeFlat (subRefuteFrom_of_full 3486 bound862) (by decide +kernel)

lemma bound1474 : ExactInputs 937393600 3534 9 :=
  removeFlat (subRefuteFrom_of_full 3534 bound862) (by decide +kernel)

lemma bound1476 : ExactInputs 937393600 3542 9 :=
  removeFlat (subRefuteFrom_of_full 3542 bound862) (by decide +kernel)

lemma bound1478 : ExactInputs 937393600 3546 9 :=
  removeFlat (subRefuteFrom_of_full 3546 bound862) (by decide +kernel)

lemma bound1480 : ExactInputs 937393600 3548 9 :=
  removeFlat (subRefuteFrom_of_full 3548 bound862) (by decide +kernel)

lemma bound1482 : ExactInputs 937393600 3550 9 :=
  removeFlat (subRefuteFrom_of_full 3550 bound862) (by decide +kernel)

def masks1483 : List ℕ := [1486,1494,1498,1500,1502,2510,2518,2522,2524,2526,3278,3286,3290,3292,3294,3406,3414,3418,3420,3422,3470,3478,3482,3484,3486,3534,3542,3546,3548,3550]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover1483 : maskListCovers 937393600 9 INP_ALL masks1483 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound1483 : FullLower 937393600 9 :=
  partitionInputs (by decide +kernel) cover1483 (bc bound1414 (bc bound1416 (bc bound1418 (bc bound1420 (bc bound1422 (bc bound1424 (bc bound1426 (bc bound1428 (bc bound1430 (bc bound1432 (bc bound1434 (bc bound1436 (bc bound1438 (bc bound1440 (bc bound1442 (bc bound1444 (bc bound1446 (bc bound1448 (bc bound1451 (bc bound1462 (bc bound1464 (bc bound1466 (bc bound1468 (bc bound1470 (bc bound1472 (bc bound1474 (bc bound1476 (bc bound1478 (bc bound1480 (bc bound1482 (ball_nil)))))))))))))))))))))))))))))))

lemma bound1485 : FullLower 822287424 5 :=
  switchGrid true [13,11,16,9] [4,3] bound6 (by decide +kernel)

def query1489 : GridQuery := ⟨59993193920,4106375232,55886818688,(2^154-1),585610922974906400,677112354794248355,11,[(357913920,8),(55616683200,9),(42540628416,10),(54774414528,9),(22906406208,7),(37590141120,6),(937393600,10),(822287424,6),(13048896,6),(630458688,6)]⟩
def seeds1489 := (query1489.seeds (inpA 3580) true)
def forest1489d1 := query1489.descend 10 seeds1489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1489d1 : forest1489d1.all (query1489.stops 10) = true := by
  change (forest1489d1.drop 0).all (query1489.stops 10) = true
  iterate 6
    refine all_next forest1489d1 (query1489.stops 10) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1489d0 : seeds1489.all (query1489.stops 11) = true :=
  deeper query1489 8 seeds1489 (by decide +kernel) test1489d1
lemma bound1489 : ExactInputs 59993193920 3580 11 :=
  queryRoot query1489 (by decide +kernel) (bc (subRefuteFrom_of_full 3580 bound862) (bc (subRefuteFrom_of_full 3580 bound1398) (bc (subRefuteFrom_of_full 3580 bound1404) (bc (subRefuteFrom_of_full 3580 bound1406) (bc (subRefuteFrom_of_full 3580 bound1408) (bc (subRefuteFrom_of_full 3580 bound1410) (bc (subRefuteFrom_of_full 3580 bound1483) (bc (subRefuteFrom_of_full 3580 bound1485) (bc (subRefuteFrom_of_full 3580 bound166) (bc (subRefuteFrom_of_full 3580 bound1458) (ball_nil))))))))))) test1489d0

lemma bound1491 : FullLower 55616679936 7 :=
  switchGrid true [13,11,16,9] [24,5,3,1] bound25 (by decide +kernel)

lemma bound1493 : FullLower 41449684992 5 :=
  switchGrid true [5,4,3,2] [5,9,2] bound9 (by decide +kernel)

lemma bound1501 : FullLower 23991508992 5 :=
  switchGrid true [22,2] [5,1,9,2] bound9 (by decide +kernel)

lemma bound1503 : FullLower 25082032128 7 :=
  switchGrid true [10,9] [24,5,3,1] bound25 (by decide +kernel)

def query1506 : GridQuery := ⟨58902405120,3032629248,55869775872,(2^64-1),0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1506d0 : (query1506.seeds INP_ALL false).all (query1506.stops 7) = true := by
  decide +kernel
lemma bound1506 : FullLower 58902405120 7 :=
  queryInitial query1506 (by decide +kernel) (ball_nil) test1506d0

def query1507 : GridQuery := ⟨58902408576,3032629248,55869779328,(2^96-1),32,32,8,[(58902405120,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1507d0 : (query1507.seeds INP_ALL false).all (query1507.stops 8) = true := by
  decide +kernel
lemma bound1507 : FullLower 58902408576 8 :=
  queryInitial query1507 (by decide +kernel) (bc bound1506 (ball_nil)) test1507d0

def query1509 : GridQuery := ⟨59993193920,4106375232,55886818688,(2^154-1),(((133152) <<< 60) + 585610922974906400),(((141667) <<< 60) + 677112627507910883),11,[(357913920,8),(55616679936,8),(41449684992,6),(42540625920,9),(54774411264,8),(22906490880,8),(630458688,6),(822287424,6),(40812306432,6),(23991508992,6),(25082032128,8),(13048896,6),(58902408576,9)]⟩
def seeds1509 := (query1509.seeds (inpA 3582) true)
def forest1509d1 := query1509.descend 10 seeds1509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1509d1 : forest1509d1.all (query1509.stops 10) = true := by
  change (forest1509d1.drop 0).all (query1509.stops 10) = true
  iterate 9
    refine all_next forest1509d1 (query1509.stops 10) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1509d0 : seeds1509.all (query1509.stops 11) = true :=
  deeper query1509 8 seeds1509 (by decide +kernel) test1509d1
lemma bound1509 : ExactInputs 59993193920 3582 11 :=
  queryRoot query1509 (by decide +kernel) (bc (subRefuteFrom_of_full 3582 bound862) (bc (subRefuteFrom_of_full 3582 bound1491) (bc (subRefuteFrom_of_full 3582 bound1493) (bc (subRefuteFrom_of_full 3582 bound1210) (bc (subRefuteFrom_of_full 3582 bound26) (bc (subRefuteFrom_of_full 3582 bound867) (bc (subRefuteFrom_of_full 3582 bound1458) (bc (subRefuteFrom_of_full 3582 bound1485) (bc (subRefuteFrom_of_full 3582 bound18) (bc (subRefuteFrom_of_full 3582 bound1501) (bc (subRefuteFrom_of_full 3582 bound1503) (bc (subRefuteFrom_of_full 3582 bound166) (bc (subRefuteFrom_of_full 3582 bound1507) (ball_nil)))))))))))))) test1509d0

def masks1510 : List ℕ := [1502,1518,1526,1530,1532,1534,2526,2542,2550,2554,2556,2558,3294,3310,3318,3322,3324,3326,3422,3438,3446,3450,3452,3454,3486,3502,3510,3514,3516,3518,3550,3566,3574,3578,3580,3582]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover1510 : maskListCovers 59993193920 11 INP_ALL masks1510 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound1510 : FullLower 59993193920 11 :=
  partitionInputs (by decide +kernel) cover1510 (bc bound1307 (bc bound1309 (bc bound1311 (bc bound1313 (bc bound1316 (bc bound1318 (bc bound1320 (bc bound1322 (bc bound1324 (bc bound1326 (bc bound1328 (bc bound1330 (bc bound1332 (bc bound1334 (bc bound1336 (bc bound1338 (bc bound1340 (bc bound1342 (bc bound1344 (bc bound1346 (bc bound1348 (bc bound1350 (bc bound1374 (bc bound1376 (bc bound1378 (bc bound1380 (bc bound1382 (bc bound1384 (bc bound1386 (bc bound1388 (bc bound1390 (bc bound1392 (bc bound1394 (bc bound1396 (bc bound1489 (bc bound1509 (ball_nil)))))))))))))))))))))))))))))))))))))

lemma bound1511 : FullLower 31632773120 8 :=
  switchGrid false [19,12,11,4] [9,4] bound258 (by decide +kernel)

lemma bound1512 : FullLower 33806219231 11 :=
  switchGrid false [22] [17] bound1207 (by decide +kernel)

lemma bound1513 : FullLower 855850227 8 :=
  switchGrid false [22] [] bound155 (by decide +kernel)

lemma bound1514 : FullLower 32723558400 8 :=
  switchGrid true [27,19,11] [11,10,9,8] bound738 (by decide +kernel)

lemma bound1515 : FullLower 50176122880 7 :=
  switchGrid false [11,2] [29,6,3] bound423 (by decide +kernel)

lemma bound1516 : FullLower 15974460 6 :=
  switchGrid false [] [3,1] bound168 (by decide +kernel)

lemma bound1517 : FullLower 30072225820 6 :=
  switchGrid true [19,10] [22,6,8,5] bound139 (by decide +kernel)

def query1518 : GridQuery := ⟨64440483900,12763188,64427720712,(2^64-1),2080,2080,7,[(15974460,7),(30072225820,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1518d0 : (query1518.seeds INP_ALL false).all (query1518.stops 7) = true := by
  decide +kernel
lemma bound1518 : FullLower 64440483900 7 :=
  queryInitial query1518 (by decide +kernel) (bc bound1516 (bc bound1517 (ball_nil))) test1518d0

lemma bound1519 : FullLower 65447116800 7 :=
  switchGrid false [4,1] [] bound1518 (by decide +kernel)

def query1520 : GridQuery := ⟨937390080,885149696,52240384,72057594037927935,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1520d0 : (query1520.seeds INP_ALL false).all (query1520.stops 7) = true := by
  decide +kernel
lemma bound1520 : FullLower 937390080 7 :=
  queryInitial query1520 (by decide +kernel) (ball_nil) test1520d0

lemma bound1521 : FullLower 1056694272 7 :=
  switchGrid false [] [3] bound1520 (by decide +kernel)

def query1522 : GridQuery := ⟨67628687360,3032662016,64596025344,(2^99-1),545392672,562436192,9,[(32723558400,9),(50176122880,8),(58902405120,8),(65447116800,8),(1056694272,8)]⟩
def seeds1522 := (query1522.seeds INP_ALL false)
def forest1522d1 := query1522.descend 8 seeds1522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1522d1 : forest1522d1.all (query1522.stops 8) = true := by
  change (forest1522d1.drop 0).all (query1522.stops 8) = true
  iterate 21
    refine all_next forest1522d1 (query1522.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1522d0 : seeds1522.all (query1522.stops 9) = true :=
  deeper query1522 6 seeds1522 (by decide +kernel) test1522d1
lemma bound1522 : FullLower 67628687360 9 :=
  queryInitial query1522 (by decide +kernel) (bc bound1514 (bc bound1515 (bc bound1506 (bc bound1519 (bc bound1521 (ball_nil)))))) test1522d0

lemma bound1523 : FullLower 29444124699 8 :=
  switchGrid false [22,8] [] bound1353 (by decide +kernel)

lemma bound1524 : FullLower 42540466215 8 :=
  switchGrid true [5,4,3,2,1] [9,8,5] bound155 (by decide +kernel)

def query1525 : GridQuery := ⟨11983725,8573540,3410185,9223372036854775807,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1525d0 : (query1525.seeds INP_ALL false).all (query1525.stops 7) = true := by
  decide +kernel
lemma bound1525 : FullLower 11983725 7 :=
  queryInitial query1525 (by decide +kernel) (ball_nil) test1525d0

lemma bound1526 : FullLower 766958400 7 :=
  switchGrid false [4] [] bound1525 (by decide +kernel)

def query1527 : GridQuery := ⟨801045440,612553280,188492160,(2^99-1),2080,2080,8,[(766958400,8),(664697280,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1527d0 : (query1527.seeds INP_ALL false).all (query1527.stops 8) = true := by
  decide +kernel
lemma bound1527 : FullLower 801045440 8 :=
  queryInitial query1527 (by decide +kernel) (bc bound1526 (bc bound1400 (ball_nil))) test1527d0

lemma bound1528 : FullLower 16110121920 7 :=
  switchGrid true [4,3,2] [1,11,8,3] bound1400 (by decide +kernel)

def query1529 : GridQuery := ⟨62292467770,2160230450,60132237320,(2^64-1),0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1529d0 : (query1529.seeds INP_ALL false).all (query1529.stops 7) = true := by
  decide +kernel
lemma bound1529 : FullLower 62292467770 7 :=
  queryInitial query1529 (by decide +kernel) (ball_nil) test1529d0

lemma bound1530 : FullLower 16357848000 7 :=
  switchGrid true [25,11] [9,20,17,10] bound1529 (by decide +kernel)

def query1531 : GridQuery := ⟨16361780160,3288388160,13073392000,(2^96-1),2080,2080,8,[(16110121920,8),(16357848000,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1531d0 : (query1531.seeds INP_ALL false).all (query1531.stops 8) = true := by
  decide +kernel
lemma bound1531 : FullLower 16361780160 8 :=
  queryInitial query1531 (by decide +kernel) (bc bound1528 (bc bound1530 (ball_nil))) test1531d0

def query1532 : GridQuery := ⟨29451093696,3493855808,25957237888,1152921504606846975,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1532d0 : (query1532.seeds INP_ALL false).all (query1532.stops 7) = true := by
  decide +kernel
lemma bound1532 : FullLower 29451093696 7 :=
  queryInitial query1532 (by decide +kernel) (ball_nil) test1532d0

lemma bound1533 : FullLower 46903593664 7 :=
  switchGrid false [] [29] bound1532 (by decide +kernel)

lemma bound1534 : FullLower 46182349504 7 :=
  switchGrid true [13,11] [8,17,10] bound1529 (by decide +kernel)

def query1535 : GridQuery := ⟨46903769792,3766653504,43137116288,(2^99-1),2080,2080,8,[(46903593664,8),(46182349504,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1535d0 : (query1535.seeds INP_ALL false).all (query1535.stops 8) = true := by
  decide +kernel
lemma bound1535 : FullLower 46903769792 8 :=
  queryInitial query1535 (by decide +kernel) (bc bound1533 (bc bound1534 (ball_nil))) test1535d0

lemma bound1536 : FullLower 48318569325 7 :=
  switchGrid false [23,22,1] [20,12,5] bound1525 (by decide +kernel)

def query1537 : GridQuery := ⟨48330365805,1082315364,47248050441,(2^100-1),2080,2080,8,[(11983725,8),(48318569325,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1537d0 : (query1537.seeds INP_ALL false).all (query1537.stops 8) = true := by
  decide +kernel
lemma bound1537 : FullLower 48330365805 8 :=
  queryInitial query1537 (by decide +kernel) (bc bound1525 (bc bound1536 (ball_nil))) test1537d0

lemma bound1538 : FullLower 49085340480 8 :=
  switchGrid false [4] [] bound1537 (by decide +kernel)

lemma bound1539 : FullLower 24702186944 7 :=
  switchGrid true [25,8,17,9] [29,8] bound1361 (by decide +kernel)

def query1540 : GridQuery := ⟨33294251968,3225473600,30068778368,(2^96-1),2080,2080,8,[(16110121920,8),(24702186944,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1540d0 : (query1540.seeds INP_ALL false).all (query1540.stops 8) = true := by
  decide +kernel
lemma bound1540 : FullLower 33294251968 8 :=
  queryInitial query1540 (by decide +kernel) (bc bound1528 (bc bound1539 (ball_nil))) test1540d0

lemma bound1541 : FullLower 50176125824 8 :=
  switchGrid true [17,13,9] [27,20,12,5] bound1540 (by decide +kernel)

def query1542 : GridQuery := ⟨50478382016,3229798976,47248583040,(2^99-1),2080,2080,8,[(16110121920,8),(46182349504,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1542d0 : (query1542.seeds INP_ALL false).all (query1542.stops 8) = true := by
  decide +kernel
lemma bound1542 : FullLower 50478382016 8 :=
  queryInitial query1542 (by decide +kernel) (bc bound1528 (bc bound1534 (ball_nil))) test1542d0

lemma bound1543 : FullLower 49073544000 7 :=
  switchGrid false [23,6,4] [20,12,5] bound1525 (by decide +kernel)

def query1544 : GridQuery := ⟨51254590400,3825390144,47429200256,(2^100-1),2080,2080,8,[(42530404800,8),(49073544000,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1544d0 : (query1544.seeds INP_ALL false).all (query1544.stops 8) = true := by
  decide +kernel
lemma bound1544 : FullLower 51254590400 8 :=
  queryInitial query1544 (by decide +kernel) (bc bound1401 (bc bound1543 (ball_nil))) test1544d0

lemma bound1545 : FullLower 25087968704 7 :=
  switchGrid true [25,8,17,9] [24,5,2,1] bound421 (by decide +kernel)

def query1546 : GridQuery := ⟨33814218688,3560964672,30253254016,(2^91-1),2080,2080,8,[(25087968704,8),(29451093696,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1546d0 : (query1546.seeds INP_ALL false).all (query1546.stops 8) = true := by
  decide +kernel
lemma bound1546 : FullLower 33814218688 8 :=
  queryInitial query1546 (by decide +kernel) (bc bound1545 (bc bound1532 (ball_nil))) test1546d0

lemma bound1547 : FullLower 51266718656 8 :=
  switchGrid false [] [29] bound1546 (by decide +kernel)

def query1548 : GridQuery := ⟨65514495808,1086509632,64427986176,(2^99-1),32,31,8,[(61218463296,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1548d0 : (query1548.seeds INP_ALL false).all (query1548.stops 8) = true := by
  decide +kernel
lemma bound1548 : FullLower 65514495808 8 :=
  queryInitial query1548 (by decide +kernel) (bc bound496 (ball_nil)) test1548d0

lemma bound1549 : FullLower 51266908160 8 :=
  switchGrid false [23,10] [15,10,5] bound1548 (by decide +kernel)

lemma bound1550 : FullLower 784001920 7 :=
  switchGrid false [] [3] bound1400 (by decide +kernel)

lemma bound1551 : FullLower 46892497600 7 :=
  switchGrid true [13,11] [9,20,17,10] bound1529 (by decide +kernel)

def query1552 : GridQuery := ⟨51266911168,3833778752,47433132416,(2^154-1),(((585610922974906400) <<< 60) + 585610922974906400),(((622211605660838049) <<< 60) + 603911264317872224),10,[(42540628416,10),(42540625920,9),(801045440,9),(16361780160,9),(46903769792,9),(49085340480,9),(50176125824,9),(50478382016,9),(51254590400,9),(51266718656,9),(51266908160,9),(664697280,8),(766958400,8),(784001920,8),(16110121920,8),(16357848000,8),(42530404800,8),(42540468672,8),(46182349504,8),(46892497600,8)]⟩
def seeds1552 := (query1552.seeds INP_ALL false)
def forest1552d1 := query1552.descend 9 seeds1552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1552d1 : forest1552d1.all (query1552.stops 9) = true := by
  change (forest1552d1.drop 0).all (query1552.stops 9) = true
  iterate 7
    refine all_next forest1552d1 (query1552.stops 9) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1552d0 : seeds1552.all (query1552.stops 10) = true :=
  deeper query1552 7 seeds1552 (by decide +kernel) test1552d1
lemma bound1552 : FullLower 51266911168 10 :=
  queryInitial query1552 (by decide +kernel) (bc bound1404 (bc bound1210 (bc bound1527 (bc bound1531 (bc bound1535 (bc bound1538 (bc bound1541 (bc bound1542 (bc bound1544 (bc bound1547 (bc bound1549 (bc bound1400 (bc bound1526 (bc bound1550 (bc bound1528 (bc bound1530 (bc bound1401 (bc bound1402 (bc bound1534 (bc bound1551 (ball_nil))))))))))))))))))))) test1552d0

def query1553 : GridQuery := ⟨32220241950,2151727126,30068514824,9223372036854775807,0,0,8,[]⟩
def seeds1553 := (query1553.seeds INP_ALL false)
def forest1553d1 := query1553.descend 7 seeds1553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1553d1 : forest1553d1.all (query1553.stops 7) = true := by
  change (forest1553d1.drop 0).all (query1553.stops 7) = true
  iterate 131
    refine all_next forest1553d1 (query1553.stops 7) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1553d0 : seeds1553.all (query1553.stops 8) = true :=
  deeper query1553 5 seeds1553 (by decide +kernel) test1553d1
lemma bound1553 : FullLower 32220241950 8 :=
  queryInitial query1553 (by decide +kernel) (ball_nil) test1553d0

def query1554 : GridQuery := ⟨16110120975,3221278726,12888842249,9223372036854775807,0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1554d0 : (query1554.seeds INP_ALL false).all (query1554.stops 7) = true := by
  decide +kernel
lemma bound1554 : FullLower 16110120975 7 :=
  queryInitial query1554 (by decide +kernel) (ball_nil) test1554d0

def query1555 : GridQuery := ⟨46182346795,3229782050,42952564745,(2^64-1),0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1555d0 : (query1555.seeds INP_ALL false).all (query1555.stops 7) = true := by
  decide +kernel
lemma bound1555 : FullLower 46182346795 7 :=
  queryInitial query1555 (by decide +kernel) (ball_nil) test1555d0

def query1556 : GridQuery := ⟨10385895,8540262,1845633,(2^64-1),0,0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1556d0 : (query1556.seeds INP_ALL false).all (query1556.stops 7) = true := by
  decide +kernel
lemma bound1556 : FullLower 10385895 7 :=
  queryInitial query1556 (by decide +kernel) (ball_nil) test1556d0

lemma bound1557 : FullLower 49404370990 7 :=
  switchGrid false [11,10,2] [6,3] bound1556 (by decide +kernel)

lemma bound1558 : FullLower 50478186543 7 :=
  switchGrid false [23,19,10,6,2] [3,19,11,4] bound1363 (by decide +kernel)

def query1559 : GridQuery := ⟨50478379055,3229798438,47248580617,(2^100-1),545392672,562436192,9,[(41886314535,9),(16110120975,8),(46182346795,8),(49404370990,8),(50478186543,8)]⟩
def seeds1559 := (query1559.seeds INP_ALL false)
def forest1559d1 := query1559.descend 8 seeds1559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1559d1 : forest1559d1.all (query1559.stops 8) = true := by
  change (forest1559d1.drop 0).all (query1559.stops 8) = true
  iterate 22
    refine all_next forest1559d1 (query1559.stops 8) _ 4 (by decide +kernel) ?_
  decide +kernel
lemma test1559d0 : seeds1559.all (query1559.stops 9) = true :=
  deeper query1559 6 seeds1559 (by decide +kernel) test1559d1
lemma bound1559 : FullLower 50478379055 9 :=
  queryInitial query1559 (by decide +kernel) (bc bound1289 (bc bound1554 (bc bound1555 (bc bound1557 (bc bound1558 (ball_nil)))))) test1559d0

def query1560 : GridQuery := ⟨68719476735,4106408566,64613068169,(2^323-1),((((((((((((545392672) <<< 60) + 585610922974906400)) <<< 60) + 585610922974906400)) <<< 60) + 585610922974906400)) <<< 60) + 585610922974906400),((((((((((((681724325) <<< 60) + 695140222305196392)) <<< 60) + 677398502713231780)) <<< 60) + 676255007348500901)) <<< 60) + 622510950922725604),14,[(24702185495,10),(16510910,11),(51266718703,12),(64340868859,12),(66537905984,12),(32715696000,9),(38168168675,8),(54774411264,8),(14646775,11),(33814218719,12),(42540625920,9),(5592405,8),(50478382063,12),(31138633565,9),(59993193920,12),(63366479611,12),(31632773120,9),(33806219231,12),(65514495869,12),(855850227,9),(67628687360,10),(15032443790,8),(9701733,6),(20406076627,8),(62292471424,9),(29444124699,9),(42540466215,9),(477218560,8),(55616679936,8),(973319866,9),(23991508992,6),(503441310,9),(56922427445,9),(62159822400,9),(51266911168,11),(32220241950,9),(32723558400,9),(22554083349,6),(14114165,9),(28991031003,8),(13581555,9),(7633633735,8),(50478379055,10),(4981971,6),(29127,6)]⟩
def seeds1560 := (query1560.seeds INP_ALL true)
def forest1560d1 := query1560.descend 13 seeds1560
def forest1560d2 := query1560.descend 12 forest1560d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test1560d2 : forest1560d2.all (query1560.stops 12) = true := by
  change (forest1560d2.drop 0).all (query1560.stops 12) = true
  iterate 28
    refine all_next forest1560d2 (query1560.stops 12) _ 12 (by decide +kernel) ?_
  decide +kernel
lemma test1560d1 : forest1560d1.all (query1560.stops 13) = true :=
  deeper query1560 10 forest1560d1 (by decide +kernel) test1560d2
lemma test1560d0 : seeds1560.all (query1560.stops 14) = true :=
  deeper query1560 11 seeds1560 (by decide +kernel) test1560d1
lemma bound1560 : RootFree 68719476735 INP_ALL 14 INP_ALL :=
  queryRoot query1560 (by decide +kernel) (bc bound1008 (bc bound333 (bc bound1115 (bc bound1208 (bc bound515 (bc bound739 (bc bound1209 (bc bound26 (bc bound332 (bc bound1114 (bc bound1210 (bc bound25 (bc bound1305 (bc bound404 (bc bound1510 (bc bound1207 (bc bound1511 (bc bound1512 (bc bound514 (bc bound1513 (bc bound1522 (bc bound721 (bc bound202 (bc bound96 (bc bound738 (bc bound1523 (bc bound1524 (bc bound857 (bc bound1491 (bc bound860 (bc bound1501 (bc bound730 (bc bound519 (bc bound884 (bc bound1552 (bc bound1553 (bc bound1514 (bc bound590 (bc bound157 (bc bound98 (bc bound155 (bc bound1085 (bc bound1559 (bc bound9 (bc bound6 (ball_nil)))))))))))))))))))))))))))))))))))))))))))))) test1560d0

def supportMasks : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coversMasks : (allPools CELL_FULL 14 INP_ALL).all (fun l => supportMasks.any (fun m => l == inpA m)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allSupports : ∀ m ∈ supportMasks, RootFree CELL_FULL (inpA m) 14 (inpA m) :=
  bc bound17 (bc bound39 (bc bound75 (bc bound89 (bc bound109 (bc bound125 (bc bound522 (bc bound524 (bc bound539 (bc bound570 (bc bound572 (bc bound574 (bc bound601 (bc bound609 (bc bound625 (bc bound632 (bc bound634 (bc bound649 (bc bound671 (bc bound685 (bc bound703 (bc bound705 (bc bound707 (bc bound709 (bc bound711 (bc bound713 (bc bound715 (bc bound746 (bc bound748 (bc bound758 (bc bound760 (bc bound772 (bc bound774 (bc bound776 (bc bound791 (bc bound793 (bc bound795 (bc bound797 (bc bound809 (bc bound811 (bc bound813 (bc bound826 (bc bound848 (bc bound869 (bc bound879 (bc bound891 (bc bound902 (bc bound923 (bc bound1560 (ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute CELL_FULL 14 :=
  handlesAll (by decide +kernel) (matchMasks coversMasks allSupports)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4106408566 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb


def witness : Circuit := ⟨[⟨.or, [5, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [18, 2]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [17, 1]⟩, ⟨.or, [21, 19]⟩, ⟨.and, [22, 20]⟩, ⟨.or, [22, 16]⟩, ⟨.not, [24]⟩, ⟨.or, [25, 23]⟩], 26⟩
theorem witnessBasis : FanInTwo witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125295__k15_aux

open PEqualNP.Outside.V_meta_125295__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125295__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness,witnessBasis,?_,?_,?_⟩,?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro C basis _ represents
    by_contra small
    exact refute_core C (fun g h => ⟨(basis g h).1,(basis g h).2⟩) (by omega) represents
