/-
The phases of multiplicative functions with one zero and one pole as integrals.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Abel

/-!
# The reciprocity law for multiplicative functions

On a closed quotient of the half-plane a multiplicative function with the zero `y` and the pole `p`
has phases of absolute value one.  The phase of a transformation is the exponential of the real part
of an integral from `p` to `y`, of a holomorphic one-form that depends on the transformation alone.

## Main results

* `LaszloRigidity.finiteDimensional_differentials`: the one-forms have finite dimension.
* `LaszloRigidity.exists_phase_eq`: the reciprocity law.
-/

open Complex MeasureTheory Module
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate MatrixGroups Real

noncomputable section

namespace LaszloRigidity

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- **The holomorphic one-forms** on a closed quotient of the half-plane have finite dimension. -/
theorem finiteDimensional_differentials [Group.FG Γ] (h : IsProperCocompact ι) :
    FiniteDimensional ℝ (differentials ι) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨S, hS⟩ := Group.fg_def.1 ‹Group.FG Γ›
  let L : differentials ι →ₗ[ℝ] (S → ℝ) := {
    toFun q γ := (primitive q (moebius (ι γ) I)).re
    map_add' p q := funext fun γ => by
      rw [primitive_add p q (moebius_mem _ hI), add_re, Pi.add_apply]
    map_smul' a q := funext fun γ => by
      rw [← Complex.coe_smul, primitive_smul _ q (moebius_mem _ hI), re_ofReal_mul,
        RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).2 fun q hq => ?_)
  refine eq_zero_of_re_periods h fun γ => ?_
  let R : Γ →* Multiplicative ℝ := {
    toFun γ := .ofAdd (primitive q (moebius (ι γ) I)).re
    map_one' := by rw [map_one, moebius_one hI, primitive_I, zero_re, ofAdd_zero]
    map_mul' γ δ := by
      rw [map_mul ι, moebius_mul _ _ hI, primitive_moebius q γ (moebius_mem _ hI), add_re,
        ofAdd_add] }
  have hR : R = 1 := MonoidHom.eq_of_eqOn_dense hS fun γ hγ => congrFun hq ⟨γ, hγ⟩
  exact congrArg (fun R : Γ →* Multiplicative ℝ => (R γ).toAdd) hR

/-- **The reciprocity law**: the phases of a multiplicative function with one zero and one pole. -/
theorem exists_phase_eq [Group.FG Γ] (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (γ : Γ) :
    ∃ θ : differentials ι, ∀ y ∈ upperHalfPlaneSet, ∀ p ∈ upperHalfPlaneSet, ∀ F,
      HasMultiplier ι (orbitDivisor ι y - orbitDivisor ι p) F →
        F γ = Circle.exp (primitive θ y - primitive θ p).re := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨χ, hχ₁, hχ₂, hχ₃, hχ₄, hχ₅⟩ := h.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨hχ₁, hχ₂, hχ₃, hχ₄, hχ₅⟩
  have hint : ∀ q θ : differentials ι, Integrable fun z => χ z • (conj (q.1 z) * θ.1 z) :=
    fun q θ => (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul
        ((Complex.continuous_conj.comp_continuousOn q.2.1.continuousOn).mul θ.2.1.continuousOn))
      isOpen_upperHalfPlaneSet ((tsupport_smul_subset_left _ _).trans
        hχ.tsupport_subset)).integrable_of_hasCompactSupport hχ.hasCompactSupport.smul_right
  have hsmul : ∀ (a : ℝ) (θ : differentials ι) z, (a • θ).1 z = a * θ.1 z := fun _ _ _ =>
    Complex.real_smul
  -- the real parts of the inner products
  let B : differentials ι →ₗ[ℝ] Dual ℝ (differentials ι) := LinearMap.mk₂ ℝ
    (fun θ q => (∫ z, χ z • (conj (q.1 z) * θ.1 z)).re)
    (fun θ θ' q => by
      rw [← add_re, ← integral_add (hint q θ) (hint q θ')]
      simp only [Submodule.coe_add, Pi.add_apply, mul_add, smul_add])
    (fun a θ q => by
      rw [← smul_re, ← integral_smul]
      simp only [hsmul, Complex.real_smul, mul_left_comm (a : ℂ)])
    (fun θ q q' => by
      rw [← add_re, ← integral_add (hint q θ) (hint q' θ)]
      simp only [Submodule.coe_add, Pi.add_apply, map_add, add_mul, smul_add])
    (fun a θ q => by
      rw [← smul_re, ← integral_smul]
      simp only [hsmul, Complex.real_smul, map_mul, conj_ofReal, mul_assoc, mul_left_comm (a : ℂ)])
  have := finiteDimensional_differentials h
  have hB : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1
      ((injective_iff_map_eq_zero B).2 fun θ hθ =>
        eq_zero_of_integral_conj_mul hχ (DFunLike.congr_fun hθ θ))
  let L : Dual ℝ (differentials ι) := {
    toFun q := 2 * (primitive q (moebius (ι γ) I)).im
    map_add' p q := by rw [primitive_add p q (moebius_mem _ hI), add_im, mul_add]
    map_smul' a q := by
      rw [← Complex.coe_smul, primitive_smul _ q (moebius_mem _ hI), im_ofReal_mul,
        RingHom.id_apply, smul_eq_mul, mul_left_comm] }
  obtain ⟨θ, hθ⟩ := hB L
  refine ⟨(π : ℂ) • θ, fun y hy p hp F hF => ?_⟩
  obtain ⟨f, s, hf⟩ := exists_isInvariantSolution h hfree hy hp
  obtain ⟨q, hq, hqP⟩ := hf.exists_differential h
  rw [hF.unique h hq, primitive_smul _ _ hy, primitive_smul _ _ hp, ← mul_sub, ← hqP χ hχ θ]
  exact congrArg Circle.exp (DFunLike.congr_fun hθ q).symm

end LaszloRigidity
