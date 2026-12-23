/-
Slopes of collapsed configurations.
-/
import Canon.Lemmas.Jacobi.Strands.SlopeSystem
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Collapsed configurations have slopes in a null set

Let `Z` be a set of equations and `W` an affine subspace of configurations on which numerators
and denominators of `Z` vanish.  The slopes whose configuration lies in `W` are free in `Z`, the
others are differentiable functions on `W`; so if `W` has fewer dimensions than there are other
equations they form a null set.  Where the system is not singular `W` has at most that dimension,
and if it has exactly that one it is cut out by the equations of `Z`.

## Main results

* `Jacobi.Strands.SlopeSystem.volume_collapsed`
* `Jacobi.Strands.SlopeSystem.finrank_add_card_le`
* `Jacobi.Strands.SlopeSystem.mem_of_collapsed_rows`
-/

open MeasureTheory Set Module

noncomputable section

namespace Jacobi.Strands

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The image of a space of smaller dimension under a differentiable map is a null set. -/
theorem volume_image_of_finrank_lt (F : V → ι → ℝ) {t : Set V} (hF : DifferentiableOn ℝ F t)
    (h : finrank ℝ V < Fintype.card ι) : volume (F '' t) = 0 := by
  classical
  obtain ⟨e, he⟩ : ∃ e : V →ₗ[ℝ] (ι → ℝ), Function.Injective e :=
    finrank_le_iff_exists_linearMap.1 (by rw [finrank_fintype_fun_eq_card]; omega)
  obtain ⟨p, hp⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 he)
  have hpe : ∀ v, p (e v) = v := fun v => LinearMap.congr_fun hp v
  have heq : F '' t = (F ∘ p) '' (e '' t) := by
    rw [image_image]
    simp [hpe]
  rw [heq]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ ?_
  · refine DifferentiableOn.comp hF (LinearMap.toContinuousLinearMap p).differentiable.differentiableOn ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hpe v).symm ▸ hv
  · refine measure_mono_null (t := (LinearMap.range e : Set (ι → ℝ)))
      (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩) ?_
    refine Measure.addHaar_submodule volume _ fun htop => ?_
    have := LinearMap.finrank_range_of_inj he
    rw [htop, finrank_top, finrank_fintype_fun_eq_card] at this
    omega

namespace SlopeSystem

variable {H : Type*} [Fintype H] [DecidableEq H] (S : SlopeSystem H)

/-- **Slopes of collapsed configurations.** -/
theorem volume_collapsed (Z : Finset H) (W : AffineSubspace ℝ (H → ℝ))
    (hdim : finrank ℝ W.direction + Z.card < Fintype.card H) :
    volume {u | (S.matrix u).det ≠ 0 ∧ S.solve u ∈ W ∧
      ∀ h ∉ Z, S.den h (S.solve u) ≠ 0} = 0 := by
  rcases (W : Set (H → ℝ)).eq_empty_or_nonempty with hW | ⟨x₀, hx₀⟩
  · refine measure_mono_null (fun u hu => ?_) measure_empty
    have : S.solve u ∈ (W : Set (H → ℝ)) := hu.2.1
    rw [hW] at this
    exact this.elim
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : H => ℝ) (· ∈ Z)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : H => ℝ) (· ∈ Z)
  set F : W.direction → ({h // h ∉ Z} → ℝ) := fun v h => S.slope (x₀ + v) h
  set t : Set W.direction := {v | ∀ h ∉ Z, S.den h (x₀ + v) ≠ 0}
  have hF : DifferentiableOn ℝ F t := by
    refine fun v hv => DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_pi.2 fun h => ?_
    have hl : DifferentiableAt ℝ (fun w : W.direction => x₀ + (w : H → ℝ)) v :=
      ((differentiableAt_const x₀).add W.direction.subtypeL.differentiableAt :)
    have hn := (hasFDerivAt_affine (S.num h) (x₀ + (v : H → ℝ))).differentiableAt.comp v hl
    have hd := (hasFDerivAt_affine (S.den h) (x₀ + (v : H → ℝ))).differentiableAt.comp v hl
    exact (hn.mul (DifferentiableAt.inv hd (hv h h.2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => div_eq_mul_inv _ _)
  have hnull : volume (F '' t) = 0 := volume_image_of_finrank_lt F hF (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega)
  refine measure_mono_null (t := e ⁻¹' (univ ×ˢ toMeasurable volume (F '' t))) ?_ ?_
  · rintro u ⟨hd, hu, hden⟩
    refine ⟨mem_univ _, subset_toMeasurable _ _
      ⟨⟨S.solve u - x₀, W.vsub_mem_direction hu hx₀⟩, fun h hh => ?_, funext fun h => ?_⟩⟩
    · simpa using hden h hh
    · simp only [F, add_sub_cancel, slope]
      rw [(S.mulVec_eq_target_iff u _).1 (S.mulVec_solve hd) h,
        mul_div_cancel_right₀ _ (hden h h.2)]
      rfl
  · rw [he.measure_preimage
      ((MeasurableSet.univ.prod (measurableSet_toMeasurable _ _)).nullMeasurableSet),
      Measure.volume_eq_prod, Measure.prod_prod, measure_toMeasurable, hnull, mul_zero]

/-- The rows of the equations of `Z` at the slopes `u`. -/
def rows (Z : Finset H) (u : H → ℝ) : (H → ℝ) →ₗ[ℝ] (Z → ℝ) :=
  LinearMap.pi fun h => (S.num h).linear - u h • (S.den h).linear

/-- The rows are the components of the matrix of the system. -/
theorem rows_apply (Z : Finset H) (u x : H → ℝ) (h : Z) :
    S.rows Z u x h = (S.matrix u).mulVec x h := by
  rw [matrix_mulVec]
  rfl

/-- Where the system is not singular the rows of any set of equations are independent. -/
theorem finrank_ker_rows (Z : Finset H) {u : H → ℝ} (hu : (S.matrix u).det ≠ 0) :
    finrank ℝ (LinearMap.ker (S.rows Z u)) + Z.card = Fintype.card H := by
  have hs : Function.Surjective (S.rows Z u) := fun y => by
    refine ⟨(S.matrix u)⁻¹.mulVec fun h => if hh : h ∈ Z then y ⟨h, hh⟩ else 0, funext fun h => ?_⟩
    rw [rows_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu),
      Matrix.one_mulVec, dif_pos h.2]
  have := LinearMap.finrank_range_add_finrank_ker (S.rows Z u)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  omega

omit [Fintype H] [DecidableEq H] in
/-- Collapsed directions are killed by the rows. -/
theorem le_ker_rows (Z : Finset H) (u : H → ℝ) (V : Submodule ℝ (H → ℝ))
    (hV : ∀ v ∈ V, ∀ h ∈ Z, (S.num h).linear v = 0 ∧ (S.den h).linear v = 0) :
    V ≤ LinearMap.ker (S.rows Z u) := fun v hv => by
  refine LinearMap.mem_ker.2 (funext fun h => ?_)
  simp [rows, hV v hv h h.2]

/-- Where the system is not singular, configurations collapsed on `Z` have at most as many
dimensions as there are other equations. -/
theorem finrank_add_card_le (Z : Finset H) {u : H → ℝ} (hu : (S.matrix u).det ≠ 0)
    (V : Submodule ℝ (H → ℝ))
    (hV : ∀ v ∈ V, ∀ h ∈ Z, (S.num h).linear v = 0 ∧ (S.den h).linear v = 0) :
    finrank ℝ V + Z.card ≤ Fintype.card H := by
  have := Submodule.finrank_mono (S.le_ker_rows Z u V hV)
  have := S.finrank_ker_rows Z hu
  omega

/-- If the collapsed configurations have the largest dimension, the equations of `Z` alone cut
out their directions. -/
theorem mem_of_collapsed_rows (Z : Finset H) {u : H → ℝ} (hu : (S.matrix u).det ≠ 0)
    (V : Submodule ℝ (H → ℝ))
    (hV : ∀ v ∈ V, ∀ h ∈ Z, (S.num h).linear v = 0 ∧ (S.den h).linear v = 0)
    (hdim : finrank ℝ V + Z.card = Fintype.card H) {v : H → ℝ}
    (hv : ∀ h ∈ Z, (S.num h).linear v = u h * (S.den h).linear v) : v ∈ V := by
  have e : V = LinearMap.ker (S.rows Z u) :=
    Submodule.eq_of_le_of_finrank_eq (S.le_ker_rows Z u V hV)
      (by have := S.finrank_ker_rows Z hu; omega)
  rw [e, LinearMap.mem_ker]
  funext h
  simp [rows, hv h h.2]

end SlopeSystem

end Jacobi.Strands

end
