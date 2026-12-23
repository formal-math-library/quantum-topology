/-
Slope systems with one free dimension.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Null
import Canon.Lemmas.Jacobi.Strands.Collision.Shift
import Canon.Lemmas.Jacobi.Strands.Jumps

/-!
# Lines of configurations with prescribed slopes

With two more coordinates than slopes and one normalisation the configurations with given slopes
form a line.  A further affine equation makes the system square: the determinant is the rate of
that function along a fixed direction of the line, and the solution is where it vanishes.

## Main definitions

* `Jacobi.Strands.LineSystem`: numerators, denominators and the normalisation.
* `Jacobi.Strands.LineSystem.bordered`: the square system with one more equation.
* `Jacobi.Strands.LineSystem.direction`: the direction of the line.

## Main results

* `Jacobi.Strands.LineSystem.linear_direction`
* `Jacobi.Strands.LineSystem.eq_crossing_add`
* `Jacobi.Strands.LineSystem.volume_collapsed`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set

noncomputable section

namespace Jacobi.Strands

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The indices of coordinates and of rows: two more than the slopes. -/
abbrev LineIndex (H : Type*) : Type _ := H ⊕ Fin 2

/-- Quotients of affine functions, two fewer than coordinates, and a normalisation. -/
structure LineSystem (H : Type*) where
  /-- The numerators. -/
  num : H → ((LineIndex H → ℝ) →ᵃ[ℝ] ℝ)
  /-- The denominators. -/
  den : H → ((LineIndex H → ℝ) →ᵃ[ℝ] ℝ)
  /-- The normalisation, to be zero. -/
  norm : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ

namespace LineSystem

variable (S : LineSystem H)

/-- The square system with the equation `c = 0`. -/
def bordered (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) : SlopeSystem (LineIndex H) where
  num := Sum.elim S.num ![S.norm, c]
  den := Sum.elim S.den fun _ => AffineMap.const ℝ (LineIndex H → ℝ) 1

/-- The slopes, with zero for the two other equations. -/
def extendSlopes (u : H → ℝ) : LineIndex H → ℝ := Sum.elim u 0

/-- The matrix of the square system. -/
def borderedMatrix (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) :
    Matrix (LineIndex H) (LineIndex H) ℝ :=
  (S.bordered c).matrix (extendSlopes u)

/-- The point of the line at which `c` vanishes. -/
def crossing (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) : LineIndex H → ℝ :=
  (S.bordered c).solve (extendSlopes u)

/-- The direction of the line. -/
def direction (u : H → ℝ) : LineIndex H → ℝ :=
  fun i => (S.borderedMatrix 0 u).adjugate i (Sum.inr 1)

/-- A configuration of the line of the slopes `u`. -/
def OnLine (u : H → ℝ) (x : LineIndex H → ℝ) : Prop :=
  (∀ h, S.num h x = u h * S.den h x) ∧ S.norm x = 0

omit [Fintype H] in
theorem borderedMatrix_inl (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) (h : H)
    (j : LineIndex H) : S.borderedMatrix c u (Sum.inl h) j =
      (S.num h).linear (Pi.single j 1) - u h * (S.den h).linear (Pi.single j 1) := rfl

omit [Fintype H] in
theorem borderedMatrix_inr_zero (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) (j : LineIndex H) :
    S.borderedMatrix c u (Sum.inr 0) j = S.norm.linear (Pi.single j 1) := by
  simp [borderedMatrix, SlopeSystem.matrix, bordered, extendSlopes]

omit [Fintype H] in
theorem borderedMatrix_inr_one (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) (j : LineIndex H) :
    S.borderedMatrix c u (Sum.inr 1) j = c.linear (Pi.single j 1) := by
  simp [borderedMatrix, SlopeSystem.matrix, bordered, extendSlopes]

omit [Fintype H] in
/-- The extra equation changes one row only. -/
theorem borderedMatrix_eq_updateRow (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) :
    S.borderedMatrix c u =
      (S.borderedMatrix 0 u).updateRow (Sum.inr 1) (S.borderedMatrix c u (Sum.inr 1)) := by
  ext i j
  rcases i with h | i
  · rw [Matrix.updateRow_ne Sum.inl_ne_inr, borderedMatrix_inl, borderedMatrix_inl]
  · fin_cases i
    · rw [Matrix.updateRow_ne (by simp)]
      exact (S.borderedMatrix_inr_zero c u j).trans (S.borderedMatrix_inr_zero 0 u j).symm
    · simp [Matrix.updateRow_self]

/-- The direction is the last column of the adjugate, whatever the extra equation is. -/
theorem direction_eq (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) :
    S.direction u = fun i => (S.borderedMatrix c u).adjugate i (Sum.inr 1) := by
  funext i
  rw [direction, Matrix.adjugate_apply, Matrix.adjugate_apply, S.borderedMatrix_eq_updateRow c,
    Matrix.updateRow_idem]

theorem borderedMatrix_mulVec_direction (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ)
    (i : LineIndex H) : (S.borderedMatrix c u).mulVec (S.direction u) i =
      if i = Sum.inr 1 then (S.borderedMatrix c u).det else 0 := by
  rw [S.direction_eq c]
  change ((S.borderedMatrix c u) * (S.borderedMatrix c u).adjugate) i (Sum.inr 1) = _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole]

/-- **The rate of an affine function along the line is the determinant of its system.** -/
theorem linear_direction (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ) :
    c.linear (S.direction u) = (S.borderedMatrix c u).det := by
  have h := S.borderedMatrix_mulVec_direction c u (Sum.inr 1)
  rw [if_pos rfl, borderedMatrix, SlopeSystem.matrix_mulVec] at h
  simpa [borderedMatrix, bordered, extendSlopes] using h

/-- The direction keeps the slopes. -/
theorem num_direction (u : H → ℝ) (h : H) :
    (S.num h).linear (S.direction u) = u h * (S.den h).linear (S.direction u) := by
  have e := S.borderedMatrix_mulVec_direction 0 u (Sum.inl h)
  rw [if_neg Sum.inl_ne_inr, borderedMatrix, SlopeSystem.matrix_mulVec] at e
  simp only [bordered, extendSlopes, Sum.elim_inl] at e
  linarith

/-- The direction keeps the normalisation. -/
theorem norm_direction (u : H → ℝ) : S.norm.linear (S.direction u) = 0 := by
  have e := S.borderedMatrix_mulVec_direction 0 u (Sum.inr 0)
  rw [if_neg (by simp), borderedMatrix, SlopeSystem.matrix_mulVec] at e
  simpa [bordered, extendSlopes] using e

theorem mulVec_eq_target_iff (c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ) (u : H → ℝ)
    (x : LineIndex H → ℝ) :
    (S.borderedMatrix c u).mulVec x = (S.bordered c).target (extendSlopes u) ↔
      S.OnLine u x ∧ c x = 0 := by
  rw [borderedMatrix, SlopeSystem.mulVec_eq_target_iff, Sum.forall, Fin.forall_fin_two]
  simp [bordered, extendSlopes, OnLine, and_assoc]

variable {S} {c : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ} {u : H → ℝ}

/-- The crossing is on the line and on the zero set. -/
theorem onLine_crossing (hc : (S.borderedMatrix c u).det ≠ 0) :
    S.OnLine u (S.crossing c u) ∧ c (S.crossing c u) = 0 :=
  (S.mulVec_eq_target_iff c u _).1 ((S.bordered c).mulVec_solve hc)

/-- The crossing is the only such point. -/
theorem eq_crossing (hc : (S.borderedMatrix c u).det ≠ 0) {x : LineIndex H → ℝ}
    (hx : S.OnLine u x) (hcx : c x = 0) : x = S.crossing c u := by
  have h := (S.mulVec_eq_target_iff c u x).2 ⟨hx, hcx⟩
  rw [crossing, SlopeSystem.solve, ← h, borderedMatrix, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by exact hc)), Matrix.one_mulVec]

/-- Moving along the direction stays on the line. -/
theorem OnLine.add_smul {x : LineIndex H → ℝ} (hx : S.OnLine u x) (τ : ℝ) :
    S.OnLine u (x + τ • S.direction u) := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [SlopeSystem.affine_add_smul, SlopeSystem.affine_add_smul, hx.1 h, S.num_direction u h]
    ring
  · rw [SlopeSystem.affine_add_smul, hx.2, S.norm_direction u, mul_zero, add_zero]

/-- Every configuration of the line is reached from the crossing along the direction. -/
theorem eq_crossing_add (hc : (S.borderedMatrix c u).det ≠ 0) {x : LineIndex H → ℝ}
    (hx : S.OnLine u x) :
    x = S.crossing c u + (c x / (S.borderedMatrix c u).det) • S.direction u := by
  have h := eq_crossing hc (hx.add_smul (-(c x / (S.borderedMatrix c u).det))) (by
    rw [SlopeSystem.affine_add_smul, S.linear_direction, neg_mul, div_mul_cancel₀ _ hc, add_neg_cancel])
  rw [← h]
  simp

variable (S c)

omit [Fintype H] [DecidableEq H] in
theorem continuous_extendSlopes : Continuous (extendSlopes : (H → ℝ) → LineIndex H → ℝ) :=
  continuous_pi fun i => by
    rcases i with h | i
    · exact continuous_apply h
    · exact continuous_const

theorem measurable_crossing : Measurable (S.crossing c) :=
  (S.bordered c).measurable_solve.comp continuous_extendSlopes.measurable

theorem measurable_det : Measurable fun u => (S.borderedMatrix c u).det :=
  ((S.bordered c).continuous_det.comp continuous_extendSlopes).measurable

theorem measurable_linear_direction : Measurable fun u => c.linear (S.direction u) := by
  simp only [S.linear_direction c]
  exact S.measurable_det c

omit [DecidableEq H] in
/-- **Slopes of collapsed configurations.**  If the configurations in `W` have fewer dimensions
than there are equations outside `Z`, the slopes of those of them that are regular outside `Z`
form a null set. -/
theorem volume_collapsed (Z : Finset H) (W : AffineSubspace ℝ (LineIndex H → ℝ))
    (hdim : finrank ℝ W.direction + Z.card < Fintype.card H) :
    volume {u : H → ℝ | ∃ x ∈ W, ∀ h ∉ Z, S.den h x ≠ 0 ∧ S.num h x = u h * S.den h x} = 0 := by
  classical
  rcases (W : Set (LineIndex H → ℝ)).eq_empty_or_nonempty with hW | ⟨x₀, hx₀⟩
  · refine measure_mono_null (fun u hu => ?_) measure_empty
    obtain ⟨x, hx, -⟩ := hu
    have : x ∈ (W : Set (LineIndex H → ℝ)) := hx
    rw [hW] at this
    exact this
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : H => ℝ) (· ∈ Z)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : H => ℝ) (· ∈ Z)
  set F : W.direction → ({h // h ∉ Z} → ℝ) := fun v h =>
    S.num h (x₀ + v) / S.den h (x₀ + v)
  set t : Set W.direction := {v | ∀ h ∉ Z, S.den h (x₀ + v) ≠ 0}
  have hF : DifferentiableOn ℝ F t := by
    refine fun v hv => DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_pi.2 fun h => ?_
    have hd : ∀ f : (LineIndex H → ℝ) →ᵃ[ℝ] ℝ,
        DifferentiableAt ℝ (fun w : W.direction => f (x₀ + (w : LineIndex H → ℝ))) v := fun f => by
      have e' : (fun w : W.direction => f (x₀ + (w : LineIndex H → ℝ))) =
          fun w => f x₀ + f.linear.toContinuousLinearMap.comp W.direction.subtypeL w := by
        funext w
        simpa using SlopeSystem.affine_add_smul f x₀ (w : LineIndex H → ℝ) 1
      rw [e']
      exact (differentiableAt_const _).add (ContinuousLinearMap.differentiableAt _)
    exact (hd (S.num h)).fun_mul ((hd (S.den h)).fun_inv (hv h h.2)) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => div_eq_mul_inv _ _)
  have hnull : volume (F '' t) = 0 := volume_image_of_finrank_lt F hF (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega)
  refine measure_mono_null (t := e ⁻¹' (univ ×ˢ toMeasurable volume (F '' t))) ?_ ?_
  · rintro u ⟨x, hx, hreg⟩
    refine ⟨mem_univ _, subset_toMeasurable _ _
      ⟨⟨x - x₀, W.vsub_mem_direction hx hx₀⟩, fun h hh => ?_, funext fun h => ?_⟩⟩
    · simpa using (hreg h hh).1
    · simp only [F, add_sub_cancel]
      rw [(hreg h h.2).2, mul_div_cancel_right₀ _ (hreg h h.2).1]
      rfl
  · rw [he.measure_preimage
      ((MeasurableSet.univ.prod (measurableSet_toMeasurable _ _)).nullMeasurableSet),
      Measure.volume_eq_prod, Measure.prod_prod, measure_toMeasurable, hnull, mul_zero]

end LineSystem

end Jacobi.Strands

end
