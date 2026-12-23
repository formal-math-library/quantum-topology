/-
The shortest solutions of a linear equation depend smoothly on the equation.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Orthogonal right inverses

A surjective linear map `A` from a Hermitian space has one right inverse with values orthogonal to
its kernel, which gives the shortest solutions of `A v = w`.  It is a smooth function of `A`.

## Main definitions and results

* `SeidelSmith.Transport.orthLift A`: this right inverse.
* `SeidelSmith.Transport.contDiffAt_orthLift`: it is smooth in `A`.
-/

open Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

variable (W) in
/-- Orthogonal coordinates on a complex space. -/
def coords : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

variable (E W) in
/-- The adjoints of maps to `W`, in orthogonal coordinates on `W`, as a real linear map. -/
def coordAdjoint :
    (E →L[ℂ] W) →L[ℝ] (EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →L[ℂ] E) :=
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  LinearMap.mkContinuous
    { toFun := fun A => ContinuousLinearMap.adjoint ((coords W).toContinuousLinearMap ∘L A)
      map_add' := fun A A' => by simp
      map_smul' := fun r A => by
        rw [show (coords W).toContinuousLinearMap ∘L (r • A) =
          (r : ℂ) • ((coords W).toContinuousLinearMap ∘L A) from by
            ext v; simp, map_smulₛₗ]
        ext v
        simp } ‖(coords W).toContinuousLinearMap‖ fun A => by
    exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _).trans_le
      (ContinuousLinearMap.opNorm_comp_le _ A)

theorem inner_coordAdjoint (A : E →L[ℂ] W) (x : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))
    (v : E) : ⟪coordAdjoint E W A x, v⟫_ℂ = ⟪x, coords W (A v)⟫_ℂ := by
  have := FiniteDimensional.complete ℂ E
  simp [coordAdjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The Gram operator of `A`, in orthogonal coordinates on the target. -/
def gram (A : E →L[ℂ] W) : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →L[ℂ]
    EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
  (coords W).toContinuousLinearMap ∘L A ∘L coordAdjoint E W A

/-- The right inverse of a surjective map with values orthogonal to the kernel. -/
def orthLift (A : E →L[ℂ] W) : W →L[ℂ] E :=
  coordAdjoint E W A ∘L Ring.inverse (gram A) ∘L (coords W).toContinuousLinearMap

theorem isUnit_gram_iff {A : E →L[ℂ] W} : IsUnit (gram A) ↔ Surjective A := by
  constructor
  · intro h w
    obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 h).2 (coords W w)
    exact ⟨_, (coords W).injective hx⟩
  · intro h
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
      LinearMap.ker_eq_bot']
    intro x hx
    have h1 : coordAdjoint E W A x = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), inner_coordAdjoint]
      exact (congrArg (fun z => ⟪x, z⟫_ℂ) hx).trans (inner_zero_right x)
    obtain ⟨v, hv⟩ := h ((coords W).symm x)
    have h2 := inner_coordAdjoint A x v
    rw [h1, inner_zero_left, hv, ContinuousLinearEquiv.apply_symm_apply] at h2
    exact inner_self_eq_zero.1 h2.symm

/-- It is a right inverse. -/
theorem apply_orthLift {A : E →L[ℂ] W} (hA : Surjective A) (w : W) : A (orthLift A w) = w :=
  (coords W).injective <| DFunLike.congr_fun
    (Ring.mul_inverse_cancel (gram A) (isUnit_gram_iff.2 hA)) (coords W w)

/-- Its values are orthogonal to the kernel. -/
theorem inner_orthLift (A : E →L[ℂ] W) (w : W) {v : E} (hv : A v = 0) :
    ⟪orthLift A w, v⟫_ℂ = 0 := by
  have h := inner_coordAdjoint A (Ring.inverse (gram A) (coords W w)) v
  rw [hv, map_zero, inner_zero_right] at h
  exact h

/-- A solution orthogonal to the kernel is the value of the right inverse. -/
theorem eq_orthLift {A : E →L[ℂ] W} (hA : Surjective A) {v : E}
    (hv : ∀ u, A u = 0 → ⟪v, u⟫_ℂ = 0) : v = orthLift A (A v) := by
  have h0 : A (v - orthLift A (A v)) = 0 := by rw [map_sub, apply_orthLift hA, sub_self]
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
  rw [inner_sub_left, hv _ h0, inner_orthLift A _ h0, sub_zero]

/-- It gives the shortest solutions. -/
theorem norm_orthLift_le {A : E →L[ℂ] W} (hA : Surjective A) (v : E) :
    ‖orthLift A (A v)‖ ≤ ‖v‖ := by
  have h0 : A (v - orthLift A (A v)) = 0 := by rw [map_sub, apply_orthLift hA, sub_self]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_orthLift A (A v) h0)
  rw [add_sub_cancel] at h
  nlinarith [norm_nonneg (orthLift A (A v)), norm_nonneg v, mul_self_nonneg ‖v - orthLift A (A v)‖]

/-- Composition of complex linear maps is smooth over the reals. -/
theorem contDiff_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    ContDiff ℝ ∞ fun p : (Y →L[ℂ] Z) × (X →L[ℂ] Y) => p.1 ∘L p.2 :=
  (isBoundedBilinearMap_comp (𝕜 := ℂ)).contDiff.restrict_scalars ℝ

theorem contDiff_gram : ContDiff ℝ ∞ (gram : (E →L[ℂ] W) → _) :=
  contDiff_comp.comp (contDiff_const.prodMk
    (contDiff_comp.comp (contDiff_id.prodMk (coordAdjoint E W).contDiff)))

variable (E W) in
/-- Surjective maps form an open set. -/
theorem isOpen_setOf_surjective : IsOpen {A : E →L[ℂ] W | Surjective A} := by
  simp only [← isUnit_gram_iff]
  exact Units.isOpen.preimage contDiff_gram.continuous

/-- **The right inverse is smooth.** -/
theorem contDiffAt_orthLift {A : E →L[ℂ] W} (hA : Surjective A) :
    ContDiffAt ℝ ∞ (orthLift : (E →L[ℂ] W) → _) A := by
  obtain ⟨x, hx⟩ := isUnit_gram_iff.2 hA
  have h : ContDiffAt ℝ ∞ Ring.inverse (gram A) := hx ▸ contDiffAt_ringInverse ℝ x
  exact contDiff_comp.contDiffAt.comp A ((coordAdjoint E W).contDiff.contDiffAt.prodMk
    (contDiff_comp.contDiffAt.comp A ((h.comp A contDiff_gram.contDiffAt).prodMk contDiffAt_const)))

end SeidelSmith.Transport
