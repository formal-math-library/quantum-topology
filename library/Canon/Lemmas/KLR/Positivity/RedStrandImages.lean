import Canon.Lemmas.KLR.Positivity.RedStrands

/-!
# Values of the generators when red strands are read as strands with labels

For the algebra of Stendhal diagrams, the values that will be given to the generators of the
Khovanov–Lauda–Rouquier algebra on the labels `I ⊕ Fin l`: a sequence in which the red labels
are not in increasing order goes to `0`, dots on red strands and crossings of two red strands go
to `0`, and everything else to the diagram that it is (`KLR.StendhalAlgebra.imageIdem`,
`imageDot`, `imageCross`).
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi)

namespace StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  {s t : StendhalTriple lam ν} {m : Fin l} {p : Fin (Multiset.card (allLabels l ν) - 1)}

/-- At the bottom of a step the crossing black strand is on the right. -/
theorem Step.hi_eq (h : s.Step m t) (hp : lo p = s.strandPos (Sum.inr m)) :
    hi p = s.strandPos (Sum.inl h.strand) := by
  obtain ⟨q, hq, hq'⟩ := h.exists_pos
  obtain rfl : p = q := Fin.ext (by simpa using congrArg Fin.val (hp.trans hq.symm))
  exact hq'

/-- At the top of a step the red strand is on the right. -/
theorem Step.hi_eq_red (h : s.Step m t) (hp : lo p = s.strandPos (Sum.inr m)) :
    hi p = t.strandPos (Sum.inr m) := by
  rw [h.strandPos_eq hp, ← hp, Equiv.swap_apply_left]

/-- At the top of a step the crossing black strand is on the left. -/
theorem Step.lo_eq (h : s.Step m t) (hp : lo p = s.strandPos (Sum.inr m)) :
    lo p = t.strandPos (Sum.inl h.strand) := by
  rw [h.strandPos_eq hp, ← h.hi_eq hp, Equiv.swap_apply_right]

/-- A step does not move the strands outside the two positions that it exchanges. -/
theorem Step.strandPos_of_ne (h : s.Step m t) (hp : lo p = s.strandPos (Sum.inr m))
    {x : Fin (Multiset.card ν) ⊕ Fin l} (h1 : s.strandPos x ≠ lo p)
    (h2 : s.strandPos x ≠ hi p) : t.strandPos x = s.strandPos x := by
  rw [h.strandPos_eq hp, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A step undoes itself on the labels. -/
theorem Step.withRedStrands_eq' (h : s.Step m t) (hp : lo p = s.strandPos (Sum.inr m)) :
    s.withRedStrands = t.withRedStrands.swap p := by
  rw [h.withRedStrands_eq hp, KLRAlgebra.Seq.swap_swap]

/-- The positions of a step are known from the red strand at its top. -/
theorem Step.lo_eq_of_hi (h : s.Step m t) (hp : hi p = t.strandPos (Sum.inr m)) :
    lo p = s.strandPos (Sum.inr m) := by
  obtain ⟨q, hq, -⟩ := h.exists_pos
  obtain rfl : p = q := Fin.ext (by
    simpa using congrArg Fin.val (hp.trans (h.hi_eq_red hq).symm))
  exact hq

variable (s p) in
/-- Two neighbouring positions hold two black strands without a red one between them, or the two
strands of a step, or two red strands. -/
theorem pos_cases :
    (∃ c : Fin (Multiset.card ν - 1), s.Adjacent c ∧ lo p = s.strandPos (Sum.inl (lo c)) ∧
      hi p = s.strandPos (Sum.inl (hi c))) ∨
    (∃ m, ∃ t, s.Step m t ∧ lo p = s.strandPos (Sum.inr m)) ∨
    (∃ m, ∃ r : StendhalTriple lam ν, r.Step m s ∧ lo p = r.strandPos (Sum.inr m)) ∨
    ∃ m m', s.withRedStrands (lo p) = Sum.inr m ∧ s.withRedStrands (hi p) = Sum.inr m' := by
  obtain ⟨x, hx⟩ := s.strandPos.surjective (lo p)
  obtain ⟨y, hy⟩ := s.strandPos.surjective (hi p)
  rcases x with a | m <;> rcases y with b | m'
  · obtain ⟨c, rfl, rfl, hc⟩ := s.adjacent_of_pos hx.symm hy.symm
    exact Or.inl ⟨c, hc, hx.symm, hy.symm⟩
  · obtain ⟨r, h, -⟩ := s.exists_step_left_of_pos hx.symm hy.symm
    exact Or.inr (Or.inr (Or.inl ⟨m', r, h, h.lo_eq_of_hi hy.symm⟩))
  · obtain ⟨t, h, -⟩ := s.exists_step_of_strandPos hx.symm hy.symm
    exact Or.inr (Or.inl ⟨m, t, h, hx.symm⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨m, m', ?_, ?_⟩))
    · rw [← hx, withRedStrands_strandPos]
      rfl
    · rw [← hy, withRedStrands_strandPos]
      rfl

end StendhalTriple

namespace StendhalAlgebra

open StendhalTriple (allLabels)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The value of a sequence of labels: the straight diagram, or `0` when there is none. -/
noncomputable def imageIdem : Seq (allLabels l ν) → StendhalAlgebra Q lam ν :=
  Function.extend StendhalTriple.withRedStrands (idem Q lam) 0

/-- The value of a dot on a strand: the dot, or `0` on a red strand. -/
noncomputable def imageDot (p : Fin (Multiset.card (allLabels l ν))) :
    Seq (allLabels l ν) → StendhalAlgebra Q lam ν :=
  Function.extend (StendhalTriple.withRedStrands (lam := lam))
    (fun s => Sum.elim (fun a => dot Q lam a s) (fun _ => 0) (s.strandPos.symm p)) 0

open Classical in
/-- The crossing at a pair of neighbouring positions of a triple. -/
noncomputable def crossAt (p : Fin (Multiset.card (allLabels l ν) - 1))
    (s : StendhalTriple lam ν) : StendhalAlgebra Q lam ν :=
  (∑ c : Fin (Multiset.card ν - 1),
      if h : s.Adjacent c ∧ lo p = s.strandPos (Sum.inl (lo c)) ∧
        hi p = s.strandPos (Sum.inl (hi c)) then cross Q lam c s h.1 else 0) +
    (∑ m : Fin l, ∑ t : StendhalTriple lam ν,
      if h : s.Step m t ∧ lo p = s.strandPos (Sum.inr m) then up Q lam h.1 else 0) +
    ∑ m : Fin l, ∑ r : StendhalTriple lam ν,
      if h : r.Step m s ∧ lo p = r.strandPos (Sum.inr m) then down Q lam h.1 else 0

/-- The value of a crossing: the crossing, or `0` for two red strands. -/
noncomputable def imageCross (p : Fin (Multiset.card (allLabels l ν) - 1)) :
    Seq (allLabels l ν) → StendhalAlgebra Q lam ν :=
  Function.extend StendhalTriple.withRedStrands (crossAt Q lam p) 0

/-- The value of the labels of a triple. -/
@[simp] theorem imageIdem_withRedStrands (s : StendhalTriple lam ν) :
    imageIdem Q lam s.withRedStrands = idem Q lam s :=
  StendhalTriple.withRedStrands_injective.extend_apply ..

/-- The value of a sequence without a triple. -/
theorem imageIdem_eq_zero {i : Seq (allLabels l ν)}
    (h : ¬ ∃ s : StendhalTriple lam ν, s.withRedStrands = i) : imageIdem Q lam i = 0 :=
  Function.extend_apply' _ _ _ h

/-- The value of a dot on a sequence without a triple. -/
theorem imageDot_eq_zero (p : Fin (Multiset.card (allLabels l ν))) {i : Seq (allLabels l ν)}
    (h : ¬ ∃ s : StendhalTriple lam ν, s.withRedStrands = i) : imageDot Q lam p i = 0 :=
  Function.extend_apply' _ _ _ h

/-- The value of a crossing on a sequence without a triple. -/
theorem imageCross_eq_zero (p : Fin (Multiset.card (allLabels l ν) - 1))
    {i : Seq (allLabels l ν)}
    (h : ¬ ∃ s : StendhalTriple lam ν, s.withRedStrands = i) : imageCross Q lam p i = 0 :=
  Function.extend_apply' _ _ _ h

/-- A dot on a red strand goes to `0`. -/
theorem imageDot_red {p : Fin (Multiset.card (allLabels l ν))} {i : Seq (allLabels l ν)}
    {m : Fin l} (h : i p = Sum.inr m) : imageDot Q lam p i = 0 := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    rw [imageDot, StendhalTriple.withRedStrands_injective.extend_apply,
      s.eq_strandPos_of_red h, Equiv.symm_apply_apply]
    rfl
  · exact imageDot_eq_zero Q lam p hi'

/-- A dot on a black strand goes to the dot. -/
@[simp] theorem imageDot_black (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    imageDot Q lam (s.strandPos (Sum.inl a)) s.withRedStrands = dot Q lam a s := by
  rw [imageDot, StendhalTriple.withRedStrands_injective.extend_apply, Equiv.symm_apply_apply]
  rfl

variable {Q lam} {s t : StendhalTriple lam ν} {p : Fin (Multiset.card (allLabels l ν) - 1)}
  {m : Fin l}

/-- A crossing of two black strands goes to that crossing. -/
theorem imageCross_black {c : Fin (Multiset.card ν - 1)} (h : s.Adjacent c)
    (h1 : lo p = s.strandPos (Sum.inl (lo c))) (h2 : hi p = s.strandPos (Sum.inl (hi c))) :
    imageCross Q lam p s.withRedStrands = cross Q lam c s h := by
  rw [imageCross, StendhalTriple.withRedStrands_injective.extend_apply, crossAt,
    Fintype.sum_eq_single c fun c' hne => dif_neg fun hc => hne (Fin.ext (by
      simpa using congrArg Fin.val
        (Sum.inl_injective (s.strandPos.injective (hc.2.1.symm.trans h1))))),
    dif_pos ⟨h, h1, h2⟩,
    Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun t _ => dif_neg fun ht =>
      Sum.inl_ne_inr (s.strandPos.injective (h1.symm.trans ht.2)),
    Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ => dif_neg fun hr =>
      Sum.inl_ne_inr (s.strandPos.injective (h2.symm.trans (hr.1.hi_eq_red hr.2))),
    add_zero, add_zero]

/-- A crossing of a red strand with a black strand on its right goes to that crossing. -/
theorem imageCross_up (h : s.Step m t) (hp : lo p = s.strandPos (Sum.inr m)) :
    imageCross Q lam p s.withRedStrands = up Q lam h := by
  rw [imageCross, StendhalTriple.withRedStrands_injective.extend_apply, crossAt,
    Finset.sum_eq_zero fun c _ => dif_neg fun hc =>
      Sum.inl_ne_inr (s.strandPos.injective (hc.2.1.symm.trans hp)),
    Fintype.sum_eq_single m fun m' hne => Finset.sum_eq_zero fun t' _ => dif_neg fun ht =>
      hne (Sum.inr_injective (s.strandPos.injective (ht.2.symm.trans hp))),
    Fintype.sum_eq_single t fun t' hne => dif_neg fun ht => hne (ht.1.unique h),
    dif_pos ⟨h, hp⟩,
    Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun r _ => dif_neg fun hr =>
      Sum.inl_ne_inr (s.strandPos.injective ((h.hi_eq hp).symm.trans (hr.1.hi_eq_red hr.2))),
    add_zero, zero_add]

/-- A crossing of a black strand with a red strand on its right goes to that crossing. -/
theorem imageCross_down (h : s.Step m t) (hp : lo p = s.strandPos (Sum.inr m)) :
    imageCross Q lam p t.withRedStrands = down Q lam h := by
  rw [imageCross, StendhalTriple.withRedStrands_injective.extend_apply, crossAt,
    Finset.sum_eq_zero fun c _ => dif_neg fun hc =>
      Sum.inl_ne_inr (t.strandPos.injective (hc.2.2.symm.trans (h.hi_eq_red hp))),
    Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun t' _ => dif_neg fun ht =>
      Sum.inr_ne_inl (t.strandPos.injective (ht.2.symm.trans (h.lo_eq hp))),
    Fintype.sum_eq_single m fun m' hne => Finset.sum_eq_zero fun r _ => dif_neg fun hr =>
      hne (Sum.inr_injective
        (t.strandPos.injective ((hr.1.hi_eq_red hr.2).symm.trans (h.hi_eq_red hp)))),
    Fintype.sum_eq_single s fun r hne => dif_neg fun hr => hne (hr.1.unique_left h),
    dif_pos ⟨h, hp⟩, zero_add, zero_add]

variable (Q lam) in
/-- A crossing of two red strands goes to `0`. -/
theorem imageCross_red {i : Seq (allLabels l ν)} {m' : Fin l} (h1 : i (lo p) = Sum.inr m)
    (h2 : i (hi p) = Sum.inr m') : imageCross Q lam p i = 0 := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    have e1 := s.eq_strandPos_of_red h1
    have e2 := s.eq_strandPos_of_red h2
    rw [imageCross, StendhalTriple.withRedStrands_injective.extend_apply, crossAt,
      Finset.sum_eq_zero fun c _ => dif_neg fun hc =>
        Sum.inl_ne_inr (s.strandPos.injective (hc.2.1.symm.trans e1)),
      Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun t _ => dif_neg fun ht =>
        Sum.inl_ne_inr (s.strandPos.injective ((ht.1.hi_eq ht.2).symm.trans e2)),
      Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun r _ => dif_neg fun hr =>
        Sum.inl_ne_inr (s.strandPos.injective ((hr.1.lo_eq hr.2).symm.trans e1)),
      add_zero, add_zero]
  · exact imageCross_eq_zero Q lam p hi'

end StendhalAlgebra

end KLR
