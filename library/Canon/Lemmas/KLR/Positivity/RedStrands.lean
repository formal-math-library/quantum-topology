import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Red strands read as strands with labels of their own

An arrangement of `n` black and `l` red strands is the same as a sequence of `n + l` labels in
`I ⊕ Fin l` in which the labels of the red strands occur in increasing order.

* `KLR.StendhalTriple.strandPos`: the position of each strand among all the strands.
* `KLR.StendhalTriple.withRedStrands`: the sequence of all labels; it determines the triple.
* What two neighbouring positions can hold (`adjacent_of_pos`, `exists_step_of_strandPos`,
  `exists_step_left_of_pos`) and what a crossing does to the positions (`strandPos_swap`,
  `Step.strandPos_eq`).
-/

universe u

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi)

namespace StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  (s : StendhalTriple lam ν)

/-- The number of red strands on the left of the black strand `a`. -/
def redsBefore (a : ℕ) : ℕ :=
  (univ.filter fun m => (s.kappa m : ℕ) ≤ a).card

/-- The red strands on the left of a black strand are the first ones. -/
theorem lt_redsBefore_iff (a : ℕ) (m : Fin l) :
    (m : ℕ) < s.redsBefore a ↔ (s.kappa m : ℕ) ≤ a := by
  constructor
  · intro h
    by_contra hcon
    have hsub : (univ.filter fun m' => (s.kappa m' : ℕ) ≤ a) ⊆ Finset.Iio m := by
      intro m' hm'
      rw [mem_filter] at hm'
      rw [Finset.mem_Iio]
      by_contra hle
      have hk := Fin.le_def.1 (s.kappa.monotone (not_lt.1 hle))
      omega
    have hc := card_le_card hsub
    rw [Fin.card_Iio] at hc
    unfold redsBefore at h
    omega
  · intro h
    have hsub : Finset.Iic m ⊆ univ.filter fun m' => (s.kappa m' : ℕ) ≤ a := by
      intro m' hm'
      rw [Finset.mem_Iic] at hm'
      have hk := Fin.le_def.1 (s.kappa.monotone hm')
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
    have hc := card_le_card hsub
    rw [Fin.card_Iic] at hc
    unfold redsBefore
    omega

/-- At most `l` red strands stand on the left of a black strand. -/
theorem redsBefore_le (a : ℕ) : s.redsBefore a ≤ l := by
  simpa [redsBefore] using (univ.filter fun m => (s.kappa m : ℕ) ≤ a).card_le_univ

/-- Further to the right there are at least as many red strands on the left. -/
theorem redsBefore_mono {a b : ℕ} (h : a ≤ b) : s.redsBefore a ≤ s.redsBefore b :=
  card_le_card fun m hm => by
    rw [mem_filter] at hm ⊢
    exact ⟨mem_univ _, by omega⟩

/-- The number of red strands on the left is determined by the red strands it contains. -/
theorem redsBefore_eq_of_iff (a : ℕ) {b : ℕ} (hb : b ≤ l)
    (h : ∀ m : Fin l, (m : ℕ) < b ↔ (s.kappa m : ℕ) ≤ a) : s.redsBefore a = b := by
  have hle := s.redsBefore_le a
  rcases lt_trichotomy (s.redsBefore a) b with hlt | heq | hgt
  · have h1 := (h ⟨s.redsBefore a, by omega⟩).1 hlt
    exact absurd ((s.lt_redsBefore_iff a _).2 h1) (lt_irrefl _)
  · exact heq
  · have h1 := (s.lt_redsBefore_iff a ⟨b, by omega⟩).1 hgt
    exact absurd ((h _).2 h1) (lt_irrefl _)

variable (ν l) in
/-- The labels of all strands: those of the black strands, and the number of each red strand. -/
abbrev allLabels : Multiset (I ⊕ Fin l) := ν.disjSum (univ : Finset (Fin l)).val

/-- There are `n + l` strands. -/
theorem card_allLabels (ν : Multiset I) :
    Multiset.card (allLabels l ν) = Multiset.card ν + l := by
  simp [allLabels]

/-- The position, as a number, of a black or red strand among all strands. -/
def rawPos : Fin (Multiset.card ν) ⊕ Fin l → ℕ :=
  Sum.elim (fun a => a + s.redsBefore a) fun m => s.kappa m + m

/-- The raw position is a position. -/
theorem rawPos_lt (x : Fin (Multiset.card ν) ⊕ Fin l) :
    s.rawPos x < Multiset.card (allLabels l ν) := by
  rw [card_allLabels]
  rcases x with a | m
  · have := s.redsBefore_le a
    have := a.isLt
    simp only [rawPos, Sum.elim_inl]
    omega
  · have := (s.kappa m).isLt
    have := m.isLt
    simp only [rawPos, Sum.elim_inr]
    omega

/-- Different strands have different positions. -/
theorem rawPos_injective : Function.Injective s.rawPos := by
  rintro (a | m) (b | m') h <;> simp only [rawPos, Sum.elim_inl, Sum.elim_inr] at h
  · rcases lt_trichotomy (a : ℕ) b with hl | he | hr
    · have := s.redsBefore_mono hl.le
      omega
    · rw [Fin.ext he]
    · have := s.redsBefore_mono hr.le
      omega
  · exfalso
    have := s.lt_redsBefore_iff a m'
    omega
  · exfalso
    have := s.lt_redsBefore_iff b m
    omega
  · rcases lt_trichotomy (m : ℕ) m' with hl | he | hr
    · have := Fin.le_def.1 (s.kappa.monotone (Fin.le_def.2 hl.le))
      omega
    · rw [Fin.ext he]
    · have := Fin.le_def.1 (s.kappa.monotone (Fin.le_def.2 hr.le))
      omega

/-- The positions of the black and red strands among all strands. -/
noncomputable def strandPos :
    Fin (Multiset.card ν) ⊕ Fin l ≃ Fin (Multiset.card (allLabels l ν)) :=
  Equiv.ofBijective (fun x => ⟨s.rawPos x, s.rawPos_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => s.rawPos_injective (congrArg Fin.val h), by simp⟩)

/-- The position of a black strand. -/
theorem strandPos_inl (a : Fin (Multiset.card ν)) :
    (s.strandPos (Sum.inl a) : ℕ) = a + s.redsBefore a := rfl

/-- The position of a red strand. -/
theorem strandPos_inr (m : Fin l) : (s.strandPos (Sum.inr m) : ℕ) = s.kappa m + m := rfl

/-- The sequence of the labels of all strands, read from the left. -/
noncomputable def withRedStrands : Seq (allLabels l ν) :=
  ⟨Sum.map s.seq id ∘ s.strandPos.symm, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, ← Finset.univ_disjSum_univ,
      Finset.val_disjSum]
    unfold allLabels Multiset.disjSum
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    conv_rhs => rw [← s.seq.2]
    rw [Multiset.map_map]
    rfl⟩

/-- The label at the position of a strand. -/
theorem withRedStrands_strandPos (x : Fin (Multiset.card ν) ⊕ Fin l) :
    s.withRedStrands (s.strandPos x) = Sum.map s.seq id x := by
  change Sum.map s.seq id (s.strandPos.symm (s.strandPos x)) = _
  rw [Equiv.symm_apply_apply]

/-- A red label stands at the position of that red strand. -/
theorem eq_strandPos_of_red {p : Fin (Multiset.card (allLabels l ν))} {m : Fin l}
    (h : s.withRedStrands p = Sum.inr m) : p = s.strandPos (Sum.inr m) := by
  obtain ⟨x, rfl⟩ := s.strandPos.surjective p
  rw [withRedStrands_strandPos] at h
  rcases x with a | m'
  · exact absurd h Sum.inl_ne_inr
  · obtain rfl : m' = m := Sum.inr_injective h
    rfl

/-- The sequence of all labels determines the triple. -/
theorem withRedStrands_injective :
    Function.Injective (withRedStrands : StendhalTriple lam ν → Seq (allLabels l ν)) := by
  intro s t h
  have hk : s.kappa = t.kappa := by
    refine OrderHom.ext _ _ (funext fun m => Fin.ext ?_)
    have h1 : t.withRedStrands (s.strandPos (Sum.inr m)) = Sum.inr m := by
      rw [← h, withRedStrands_strandPos]
      rfl
    have h2 := congrArg Fin.val (t.eq_strandPos_of_red h1)
    rw [strandPos_inr, strandPos_inr] at h2
    omega
  refine ext (KLRAlgebra.Seq.ext fun a => ?_) hk
  have hp : s.strandPos (Sum.inl a) = t.strandPos (Sum.inl a) := Fin.ext <| by
    rw [strandPos_inl, strandPos_inl, redsBefore, redsBefore, hk]
  have h1 : s.withRedStrands (t.strandPos (Sum.inl a)) =
      t.withRedStrands (t.strandPos (Sum.inl a)) := by rw [h]
  rw [withRedStrands_strandPos, ← hp, withRedStrands_strandPos] at h1
  exact Sum.inl_injective h1

/-- Two black strands in neighbouring positions are neighbouring black strands without a red
strand between them. -/
theorem adjacent_of_pos {p : Fin (Multiset.card (allLabels l ν) - 1)}
    {a a' : Fin (Multiset.card ν)} (ha : lo p = s.strandPos (Sum.inl a))
    (ha' : hi p = s.strandPos (Sum.inl a')) :
    ∃ c : Fin (Multiset.card ν - 1), a = lo c ∧ a' = hi c ∧ s.Adjacent c := by
  have h := congrArg Fin.val ha
  have h' := congrArg Fin.val ha'
  rw [strandPos_inl, KLRAlgebra.lo_val] at h
  rw [strandPos_inl, KLRAlgebra.hi_val] at h'
  have hlt : (a : ℕ) < a' := by
    rcases lt_trichotomy (a : ℕ) a' with hl | he | hr
    · exact hl
    · rw [he] at h
      omega
    · have := s.redsBefore_mono hr.le
      omega
  have := s.redsBefore_mono hlt.le
  refine ⟨⟨a, by omega⟩, Fin.ext rfl, Fin.ext (show (a' : ℕ) = a + 1 by omega), fun m hm => ?_⟩
  change (s.kappa m : ℕ) = a + 1 at hm
  have h1 := s.lt_redsBefore_iff a m
  have h2 := s.lt_redsBefore_iff a' m
  omega

/-- A red strand with a black strand right next to it on the right can move to its right. -/
theorem exists_step_of_strandPos {p : Fin (Multiset.card (allLabels l ν) - 1)} {m : Fin l}
    {a : Fin (Multiset.card ν)} (hm : lo p = s.strandPos (Sum.inr m))
    (ha : hi p = s.strandPos (Sum.inl a)) :
    ∃ t, ∃ h : s.Step m t, h.strand = a := by
  have h := congrArg Fin.val hm
  have h' := congrArg Fin.val ha
  rw [strandPos_inr, KLRAlgebra.lo_val] at h
  rw [strandPos_inl, KLRAlgebra.hi_val] at h'
  have h1 := s.lt_redsBefore_iff a m
  have hk : (s.kappa m : ℕ) = a := by omega
  obtain ⟨t, ht⟩ := s.exists_step m (by omega) fun m' hm' => by
    have h2 := s.lt_redsBefore_iff a m'
    rw [Fin.lt_def] at hm' ⊢
    omega
  exact ⟨t, ht, Fin.ext (by rw [Step.strand_val, hk])⟩

/-- A red strand with a black strand right next to it on the left can move to its left. -/
theorem exists_step_left_of_pos {p : Fin (Multiset.card (allLabels l ν) - 1)} {m : Fin l}
    {a : Fin (Multiset.card ν)} (ha : lo p = s.strandPos (Sum.inl a))
    (hm : hi p = s.strandPos (Sum.inr m)) :
    ∃ r : StendhalTriple lam ν, ∃ h : r.Step m s, h.strand = a := by
  classical
  have h := congrArg Fin.val ha
  have h' := congrArg Fin.val hm
  rw [strandPos_inl, KLRAlgebra.lo_val] at h
  rw [strandPos_inr, KLRAlgebra.hi_val] at h'
  have h1 := s.lt_redsBefore_iff a m
  have hk : (s.kappa m : ℕ) = a + 1 ∧ s.redsBefore a = m := by omega
  have hmono : Monotone (Function.update (s.kappa : Fin l → Fin (Multiset.card ν + 1)) m
      ⟨a, by omega⟩) := by
    intro x y hxy
    have hx2 := s.lt_redsBefore_iff a x
    have hxy' := Fin.le_def.1 hxy
    have hs := Fin.le_def.1 (s.kappa.monotone hxy)
    rw [Fin.le_def]
    by_cases hx : x = m <;> by_cases hy : y = m
    · rw [hx, hy]
    · subst hx
      rw [Function.update_self, Function.update_of_ne hy]
      simp only
      omega
    · subst hy
      rw [Function.update_self, Function.update_of_ne hx]
      simp only
      have : (x : ℕ) ≠ y := fun e => hx (Fin.ext e)
      omega
    · rw [Function.update_of_ne hx, Function.update_of_ne hy]
      exact hs
  refine ⟨⟨s.seq, ⟨_, hmono⟩⟩, ⟨rfl, ?_, fun m' hne => ?_⟩, Fin.ext ?_⟩
  · show (s.kappa m : ℕ) = Nat.succ
      (Function.update (s.kappa : Fin l → Fin (Multiset.card ν + 1)) m _ m : Fin _)
    rw [Function.update_self]
    exact hk.1
  · show _ = Function.update (s.kappa : Fin l → Fin (Multiset.card ν + 1)) m _ m'
    rw [Function.update_of_ne hne]
  · show (Function.update (s.kappa : Fin l → Fin (Multiset.card ν + 1)) m _ m : ℕ) = a
    rw [Function.update_self]

/-- Exchanging two black strands does not move the positions. -/
theorem strandPos_swap (c : Fin (Multiset.card ν - 1))
    (x : Fin (Multiset.card ν) ⊕ Fin l) : (s.swap c).strandPos x = s.strandPos x := rfl

/-- Two neighbouring black strands stand in neighbouring positions. -/
theorem pos_of_adjacent {c : Fin (Multiset.card ν - 1)} (h : s.Adjacent c) :
    ∃ p : Fin (Multiset.card (allLabels l ν) - 1),
      lo p = s.strandPos (Sum.inl (lo c)) ∧ hi p = s.strandPos (Sum.inl (hi c)) := by
  have heq : s.redsBefore (c + 1) = s.redsBefore c :=
    s.redsBefore_eq_of_iff _ (s.redsBefore_le _) fun m => by
      rw [lt_redsBefore_iff]
      have : (s.kappa m : ℕ) ≠ c + 1 := h m
      omega
  have hlt := (s.strandPos (Sum.inl (hi c))).isLt
  rw [strandPos_inl, KLRAlgebra.hi_val, heq] at hlt
  refine ⟨⟨c + s.redsBefore c, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
  · rw [strandPos_inl, KLRAlgebra.lo_val, KLRAlgebra.lo_val]
  · rw [strandPos_inl, KLRAlgebra.hi_val, KLRAlgebra.hi_val, heq]
    simp only
    omega

/-- Exchanging the labels of two neighbouring black strands exchanges those of the positions. -/
theorem withRedStrands_swap {c : Fin (Multiset.card ν - 1)}
    {p : Fin (Multiset.card (allLabels l ν) - 1)} (h1 : lo p = s.strandPos (Sum.inl (lo c)))
    (h2 : hi p = s.strandPos (Sum.inl (hi c))) :
    (s.swap c).withRedStrands = s.withRedStrands.swap p := by
  refine KLRAlgebra.Seq.ext fun q => ?_
  obtain ⟨x, rfl⟩ := s.strandPos.surjective q
  rw [KLRAlgebra.Seq.swap_apply, h1, h2, s.strandPos.injective.swap_apply,
    ← strandPos_swap s c x, withRedStrands_strandPos, withRedStrands_strandPos]
  rcases x with a | m
  · simp only [Sum.map_inl, KLRAlgebra.Seq.swap_apply]
    rcases eq_or_ne a (lo c) with ha | ha
    · subst ha
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Sum.map_inl]
    · rcases eq_or_ne a (hi c) with hb | hb
      · subst hb
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Sum.map_inl]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne (fun e => ha (Sum.inl_injective e))
            (fun e => hb (Sum.inl_injective e)), Sum.map_inl]
  · rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
    rfl

variable {s} {t : StendhalTriple lam ν} {m : Fin l}

/-- In a step the red strand stands right next to the black strand that crosses it. -/
theorem Step.exists_pos (h : s.Step m t) :
    ∃ p : Fin (Multiset.card (allLabels l ν) - 1),
      lo p = s.strandPos (Sum.inr m) ∧ hi p = s.strandPos (Sum.inl h.strand) := by
  have h1 := (s.lt_redsBefore_iff (s.kappa m) m).2 le_rfl
  have h2 : s.redsBefore (s.kappa m) = m + 1 := by
    refine s.redsBefore_eq_of_iff _ (by have := m.isLt; omega) fun m' => ?_
    constructor
    · intro hm'
      exact Fin.le_def.1 (s.kappa.monotone (Fin.le_def.2 (by omega)))
    · intro hm'
      by_contra hgt
      have hlt : m < m' := Fin.lt_def.2 (by omega)
      have hk := Fin.le_def.1 (t.kappa.monotone hlt.le)
      rw [h.kappa_eq, h.kappa_eq_of_ne hlt.ne'] at hk
      omega
  have hlt := (s.strandPos (Sum.inl h.strand)).isLt
  rw [strandPos_inl, Step.strand_val, h2] at hlt
  refine ⟨⟨s.kappa m + m, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
  · rw [strandPos_inr, KLRAlgebra.lo_val]
  · rw [strandPos_inl, KLRAlgebra.hi_val, Step.strand_val, h2]
    simp only
    omega

/-- A step exchanges two neighbouring positions and moves nothing else. -/
theorem Step.strandPos_eq (h : s.Step m t) {p : Fin (Multiset.card (allLabels l ν) - 1)}
    (hp : lo p = s.strandPos (Sum.inr m)) (x : Fin (Multiset.card ν) ⊕ Fin l) :
    t.strandPos x = Equiv.swap (lo p) (hi p) (s.strandPos x) := by
  obtain ⟨q, hq, hq'⟩ := h.exists_pos
  obtain rfl : p = q := Fin.ext (by simpa using congrArg Fin.val (hp.trans hq.symm))
  have hval := congrArg Fin.val hq
  have hval' := congrArg Fin.val hq'
  rw [strandPos_inr, KLRAlgebra.lo_val] at hval
  rw [strandPos_inl, Step.strand_val, KLRAlgebra.hi_val] at hval'
  rw [hq, hq']
  have key : ∀ a : ℕ, a ≠ s.kappa m → t.redsBefore a = s.redsBefore a := fun a ha =>
    t.redsBefore_eq_of_iff _ (s.redsBefore_le _) fun m' => by
      rw [lt_redsBefore_iff]
      rcases eq_or_ne m' m with rfl | hne
      · rw [h.kappa_eq]
        omega
      · rw [h.kappa_eq_of_ne hne]
  have key' : t.redsBefore (s.kappa m) = m :=
    t.redsBefore_eq_of_iff _ m.isLt.le fun m' => by
      constructor
      · intro hm'
        rw [h.kappa_eq_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hm'))]
        exact Fin.le_def.1 (s.kappa.monotone (Fin.le_def.2 hm'.le))
      · intro hm'
        by_contra hge
        have hk := Fin.le_def.1 (t.kappa.monotone (Fin.le_def.2 (not_lt.1 hge)))
        rw [h.kappa_eq] at hk
        omega
  rcases eq_or_ne x (Sum.inr m) with rfl | hx
  · rw [Equiv.swap_apply_left]
    refine Fin.ext ?_
    rw [strandPos_inr, h.kappa_eq, strandPos_inl, Step.strand_val]
    omega
  · rcases eq_or_ne x (Sum.inl h.strand) with rfl | hx'
    · rw [Equiv.swap_apply_right]
      refine Fin.ext ?_
      rw [strandPos_inr, strandPos_inl, Step.strand_val, key']
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hx (s.strandPos.injective e))
        (fun e => hx' (s.strandPos.injective e))]
      refine Fin.ext ?_
      rcases x with a | m'
      · rw [strandPos_inl, strandPos_inl,
          key a fun e => hx' (congrArg Sum.inl (Fin.ext (e.trans h.strand_val.symm)))]
      · rw [strandPos_inr, strandPos_inr, h.kappa_eq_of_ne fun e => hx (congrArg Sum.inr e)]

/-- A step exchanges the labels at two neighbouring positions. -/
theorem Step.withRedStrands_eq (h : s.Step m t) {p : Fin (Multiset.card (allLabels l ν) - 1)}
    (hp : lo p = s.strandPos (Sum.inr m)) : t.withRedStrands = s.withRedStrands.swap p := by
  refine KLRAlgebra.Seq.ext fun q => ?_
  obtain ⟨x, rfl⟩ := t.strandPos.surjective q
  rw [withRedStrands_strandPos, KLRAlgebra.Seq.swap_apply, h.strandPos_eq hp,
    Equiv.swap_apply_self, withRedStrands_strandPos, h.seq_eq]

end StendhalTriple

end KLR
