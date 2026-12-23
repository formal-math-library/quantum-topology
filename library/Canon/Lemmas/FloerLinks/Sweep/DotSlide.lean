/-
A dot slides past a crossing by a homotopy at that crossing alone.
-/
import Canon.Lemmas.FloerLinks.Sweep.PartialInverse
import Canon.Lemmas.FloerLinks.Sweep.StepMatrices

/-!
# Dots sliding past a crossing

Over the rational functions of the roots the dots on the two sides of a strand at a crossing
differ, as diagonal matrices on coloured resolutions, by the boundary of a homotopy.  This
homotopy changes the choice at this crossing alone, backwards: so it lowers the homological degree
at no other crossing.

* `FloerLinks.Sweep.slideWeight`: the difference of the dots.
* `FloerLinks.Sweep.slideHomotopy`: the homotopy.
* `FloerLinks.Sweep.dotSlide`: it is one, and `eq_of_slideHomotopy_ne_zero`: it is local.
* `FloerLinks.Sweep.dotValue_otherStrand`: the other strand has the opposite difference.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween MvPolynomial

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D : DrawnDiagram} {c d : Fin D.numCrossings}

/-- The dot on a piece at a coloured resolution: the sum of the roots of its pigments. -/
def dotValue (x : Coloured N D) (p : D.Piece) : RatFunInt N :=
  algebraMap _ _ (∑ i ∈ pigments x p, (X i : MvPolynomial (Fin N) ℤ))

/-- The dot before the crossing less the dot after it, on the strand that enters on the left. -/
def slideWeight (c : Fin D.numCrossings) (x : Coloured N D) : RatFunInt N :=
  dotValue x (.inr (c, 0)) - dotValue x (.inr (c, 6))

/-- The homotopy of the slide. -/
def slideHomotopy (N : ℕ) (D : DrawnDiagram) (c : Fin D.numCrossings) :
    Matrix (Coloured N D) (Coloured N D) (RatFunInt N) :=
  Matrix.diagonal (slideWeight c) * entrywiseInverse (stepEntries N D c)

/-- The ends of a crossing have thickness one in every resolution. -/
theorem thickness_end (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings) {k : Fin 8}
    (hk : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) : D.pieceThickness r (.inr (c, k)) = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hD r c) with h | h <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    first
    | simp [pieceThickness_smooth hD h]
    | simp [pieceThickness_crossing hD h]

/-- The ends of a crossing carry one pigment each. -/
theorem exists_pigment_end (hD : D.IsUncoloured) (x : Coloured N D) (c : Fin D.numCrossings)
    {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) :
    ∃ p, pigments x (.inr (c, k)) = {p} := by
  exact Finset.card_eq_one.1
    (((isPieceColouring_pigments x).card _).trans (thickness_end hD x.1 c hk))

/-- The weight vanishes exactly where the left strand keeps its pigment. -/
theorem slideWeight_eq_zero_iff (hD : D.IsUncoloured) {x : Coloured N D} :
    slideWeight c x = 0 ↔ pigments x (.inr (c, 0)) = pigments x (.inr (c, 6)) := by
  obtain ⟨p, hp⟩ := exists_pigment_end hD x c (k := 0) (by decide)
  obtain ⟨q, hq⟩ := exists_pigment_end hD x c (k := 6) (by decide)
  rw [slideWeight, dotValue, dotValue, hp, hq, Finset.sum_singleton, Finset.sum_singleton,
    sub_eq_zero, (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)).eq_iff,
    X_injective.eq_iff, Finset.singleton_inj]

/-- The pigments come in as they go out. -/
theorem pigments_union (hD : D.IsUncoloured) (x : Coloured N D) (c : Fin D.numCrossings) :
    pigments x (.inr (c, 1)) = pigments x (.inr (c, 6)) ∧
        pigments x (.inr (c, 0)) = pigments x (.inr (c, 7)) ∨
      pigments x (.inr (c, 1)) = pigments x (.inr (c, 7)) ∧
        pigments x (.inr (c, 0)) = pigments x (.inr (c, 6)) := by
  have hκ := isPieceColouring_pigments x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hD x.1 c) with h | h
  · obtain ⟨h₁, h₀, -, -⟩ := hκ.straight (c := c) (by simp [pieceThickness_smooth hD h])
      (by simp [pieceThickness_smooth hD h])
    exact Or.inl ⟨h₁, h₀⟩
  · obtain ⟨d₁, d₂, -, -, h₂, h₂'⟩ := hκ.disjoint (c := c)
      (by simp [pieceThickness_crossing hD h])
    obtain ⟨p, hp⟩ := exists_pigment_end hD x c (k := 0) (by decide)
    obtain ⟨q, hq⟩ := exists_pigment_end hD x c (k := 1) (by decide)
    obtain ⟨s, hs⟩ := exists_pigment_end hD x c (k := 6) (by decide)
    obtain ⟨t, ht⟩ := exists_pigment_end hD x c (k := 7) (by decide)
    rw [hp, hq] at d₁ h₂
    rw [hs, ht] at d₂ h₂'
    rw [h₂] at h₂'
    simp only [Finset.disjoint_singleton] at d₁ d₂
    simp only [hp, hq, hs, ht, Finset.singleton_inj]
    simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_singleton] at h₂'
    have := h₂' p
    have := h₂' q
    grind

/-- **The other strand has the opposite difference.** -/
theorem dotValue_otherStrand (hD : D.IsUncoloured) (x : Coloured N D) :
    dotValue x (.inr (c, 1)) - dotValue x (.inr (c, 7)) = -slideWeight c x := by
  rcases pigments_union hD x c with ⟨h₁, h₀⟩ | ⟨h₁, h₀⟩ <;>
    simp [slideWeight, dotValue, h₁, h₀]

/-- The ends of a crossing keep their pigments along a step. -/
theorem pigments_end_eq (hD : D.IsUncoloured) {x y : Coloured N D}
    (h : stepEntries N D d x y ≠ 0) (c : Fin D.numCrossings) {k : Fin 8}
    (hk : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) :
    pigments y (.inr (c, k)) = pigments x (.inr (c, k)) := by
  obtain ⟨-, a, ha⟩ := (stepEntries_ne_zero_iff hD).1 h
  exact ha.eq_of_eq ((thickness_end hD y.1 c hk).trans (thickness_end hD x.1 c hk).symm)

/-- The weight is the same at the two ends of every step. -/
theorem slideWeight_eq_of_step (hD : D.IsUncoloured) {x y : Coloured N D}
    (h : stepEntries N D d x y ≠ 0) : slideWeight c x = slideWeight c y := by
  rw [slideWeight, slideWeight, dotValue, dotValue, dotValue, dotValue,
    pigments_end_eq hD h c (by decide), pigments_end_eq hD h c (by decide)]

/-- Where the left strand changes its pigment the other choice has a colouring. -/
theorem exists_change (hD : D.IsUncoloured) {x : Coloured N D}
    (h : slideWeight c x ≠ 0) {r : D.State} (hne : ∀ e, e ≠ c → r e = x.1 e)
    (hc : (r c : ℕ) + x.1 c = 1) :
    ∃ γ a, D.IsPigmentChange a (D.pieceThickness x.1) (D.pieceThickness r) (pigments x)
      (pigments (⟨r, γ⟩ : Coloured N D)) := by
  rw [ne_eq, slideWeight_eq_zero_iff hD] at h
  have h₁ := ((pigments_union hD x c).resolve_right fun h' => h h'.2).1
  suffices ∃ a κ', D.IsPieceColouring (D.pieceThickness r) κ' ∧
      D.IsPigmentChange a (D.pieceThickness x.1) (D.pieceThickness r) (pigments x) κ' by
    obtain ⟨a, κ', hκ', ha⟩ := this
    obtain ⟨γ, hγ⟩ := exists_pigments_eq hκ'
    exact ⟨γ, a, hγ.symm ▸ ha⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hD x.1 c) with hx | hx
  · refine exists_thicken hD hne hx (by omega) (isPieceColouring_pigments x) ?_
    obtain ⟨p, hp⟩ := exists_pigment_end hD x c (k := 0) (by decide)
    obtain ⟨q, hq⟩ := exists_pigment_end hD x c (k := 6) (by decide)
    rw [hp, hq] at h
    rw [hp, h₁, hq, Finset.disjoint_singleton]
    exact fun e => h (by rw [e])
  · exact exists_smoothen hD hne hx (by omega) (isPieceColouring_pigments x) h₁

/-- The other choice at a crossing. -/
theorem exists_other_choice (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings) :
    ∃ r' : D.State, (∀ e, e ≠ c → r' e = r e) ∧ (r' c : ℕ) + r c = 1 := by
  classical
  have := choice_le_one hD r c
  refine ⟨Function.update r c ⟨1 - (r c : ℕ), by
    simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]⟩,
    fun e he => Function.update_of_ne he _ _, ?_⟩
  simp only [Function.update_self]
  omega

open Classical in
/-- The choice at the start of a step. -/
def sourceChoice (D : DrawnDiagram) (c : Fin D.numCrossings) : ℕ :=
  if D.IsPositive c then 1 else 0

/-- **The coloured resolutions with a step from them.** -/
theorem exists_step_from_iff (hD : D.IsUncoloured) {x : Coloured N D} :
    (∃ y, stepEntries N D c x y ≠ 0) ↔
      (x.1 c : ℕ) = sourceChoice D c ∧ slideWeight c x ≠ 0 := by
  classical
  refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨hsrc, hw⟩ => ?_⟩
  · obtain ⟨hs, a, ha⟩ := (stepEntries_ne_zero_iff hD).1 hy
    have := choice_le_one hD x.1 c
    have := choice_le_one hD y.1 c
    refine ⟨by have := hs.2; unfold sourceChoice; split_ifs at this ⊢ <;> omega, fun h0 => ?_⟩
    -- at the smoothed end both strands would carry one pigment
    rcases choices_of_step hD hs with ⟨h, h'⟩ | ⟨h', h⟩
    · have hx := isPieceColouring_pigments x
      have e := ha.eq_of_thicken hx (isPieceColouring_pigments y) hD h h'
      have d₁ := ((isPieceColouring_pigments y).disjoint (c := c)
        (by simp [pieceThickness_crossing hD h'])).1
      rw [pigments_end_eq hD hy c (by decide), pigments_end_eq hD hy c (by decide),
        (slideWeight_eq_zero_iff hD).1 h0,
        ← (hx.straight (c := c) (by simp [pieceThickness_smooth hD h])
          (by simp [pieceThickness_smooth hD h])).1, e] at d₁
      simp at d₁
    · have hy' := isPieceColouring_pigments y
      have e := ha.symm.eq_of_thicken hy' (isPieceColouring_pigments x) hD h h'
      have d₁ := ((isPieceColouring_pigments x).disjoint (c := c)
        (by simp [pieceThickness_crossing hD h'])).1
      rw [← pigments_end_eq hD hy c (by decide), ← pigments_end_eq hD hy c (by decide)] at d₁
      rw [slideWeight_eq_of_step hD hy] at h0
      rw [(slideWeight_eq_zero_iff hD).1 h0,
        ← (hy'.straight (c := c) (by simp [pieceThickness_smooth hD h])
          (by simp [pieceThickness_smooth hD h])).1, e] at d₁
      simp at d₁
  · obtain ⟨r, hne, hrc⟩ := exists_other_choice hD x.1 c
    obtain ⟨γ, a, ha⟩ := exists_change hD hw hne hrc
    refine ⟨⟨r, γ⟩, (stepEntries_ne_zero_iff hD).2 ⟨⟨hne, ?_⟩, a, ha⟩⟩
    unfold sourceChoice at hsrc
    split_ifs at hsrc ⊢ <;> simp only <;> omega

/-- **The coloured resolutions with a step to them.** -/
theorem exists_step_to_iff (hD : D.IsUncoloured) {y : Coloured N D} :
    (∃ x, stepEntries N D c x y ≠ 0) ↔
      (y.1 c : ℕ) ≠ sourceChoice D c ∧ slideWeight c y ≠ 0 := by
  classical
  refine ⟨fun ⟨x, hxy⟩ => ?_, fun ⟨hsrc, hw⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (exists_step_from_iff hD).1 ⟨y, hxy⟩
    refine ⟨fun e => ?_, slideWeight_eq_of_step hD hxy ▸ h₂⟩
    rcases choices_of_step hD ((stepEntries_ne_zero_iff hD).1 hxy).1 with h | h <;> omega
  · obtain ⟨r, hne, hrc⟩ := exists_other_choice hD y.1 c
    obtain ⟨γ, a, ha⟩ := exists_change hD hw hne hrc
    refine ⟨⟨r, γ⟩, (stepEntries_ne_zero_iff hD).2
      ⟨⟨fun e he => (hne e he).symm, ?_⟩, a, ha.symm⟩⟩
    have := choice_le_one hD y.1 c
    unfold sourceChoice at hsrc
    split_ifs at hsrc ⊢ <;> simp only <;> omega

/-- The steps at one crossing have one entry in each row and column. -/
theorem isMonomial_stepEntries (hD : D.IsUncoloured) : IsMonomial (stepEntries N D c) :=
  ⟨stepEntries_row hD, stepEntries_col hD⟩

/-- **The dot slide.**  The difference of the dots on a strand is the boundary of the homotopy,
which anticommutes with the steps at the other crossings. -/
theorem dotSlide (hD : D.IsUncoloured) (c : Fin D.numCrossings) :
    (∑ d, stepEntries N D d) * slideHomotopy N D c +
      slideHomotopy N D c * (∑ d, stepEntries N D d) = Matrix.diagonal (slideWeight c) := by
  classical
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)]
  · refine (isMonomial_stepEntries hD).mul_homotopy (stepEntries_mul_self hD)
      (fun x y h => slideWeight_eq_of_step hD h) fun x hx => ?_
    by_cases h : (x.1 c : ℕ) = sourceChoice D c
    · exact Or.inl ((exists_step_from_iff hD).2 ⟨h, hx⟩)
    · exact Or.inr ((exists_step_to_iff hD).2 ⟨h, hx⟩)
  · have key : ∀ x z, stepEntries N D d x z ≠ 0 →
        (x.1 c : ℕ) = z.1 c ∧ slideWeight c x = slideWeight c z := fun x z h =>
      ⟨(congrArg Fin.val (((stepEntries_ne_zero_iff hD).1 h).1.1 c hd.symm)).symm,
        slideWeight_eq_of_step hD h⟩
    refine (isMonomial_stepEntries hD).homotopy_anticomm (stepEntries_anticomm hd.symm)
      (fun x z h => ?_) (fun x z h => ?_) fun x z h => (key x z h).2
    · simp only [hasRow, exists_step_from_iff hD, (key x z h).1, (key x z h).2]
    · simp only [hasCol, exists_step_to_iff hD, (key x z h).1, (key x z h).2]

/-- **The homotopy is local**: it goes back along a step at its crossing. -/
theorem eq_of_slideHomotopy_ne_zero (hD : D.IsUncoloured) {x y : Coloured N D}
    (h : slideHomotopy N D c x y ≠ 0) : D.IsStepAt c y.1 x.1 := by
  classical
  rw [slideHomotopy, Matrix.diagonal_mul, entrywiseInverse] at h
  exact ((stepEntries_ne_zero_iff hD).1 fun h0 => right_ne_zero_of_mul h (by rw [h0, inv_zero])).1

end FloerLinks.Sweep
