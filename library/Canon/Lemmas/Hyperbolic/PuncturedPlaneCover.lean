/-
The exponential as the universal cover of the punctured plane, and the holonomy of its fibre.
-/
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.FibreBasePoint
import Canon.Lemmas.Hyperbolic.FibreMonodromy
import Canon.Lemmas.Hyperbolic.FibreHolonomy
import Canon.Lemmas.Hyperbolic.PuncturedPlaneTorus
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# The universal cover of the punctured plane

* `Hyperbolic.expCover`: the exponential onto the punctured plane, a quotient by the group of
  periods `Hyperbolic.periods`.
* `Hyperbolic.fundamentalGroupToMulOpposite_puncturedLoop`: the unit circle lifts from `0` to
  `2 π i`.
* `Hyperbolic.exists_puncturedHolonomy`: the identity of the punctured plane has a holonomy
  representation with value the translation by `-1` at the unit circle.
* `Hyperbolic.not_isFibreHolonomy_reflection`: the reflection has none, at any base point.
-/

noncomputable section

namespace Hyperbolic

open Filter Topology
open scoped Manifold

/-- The periods of the exponential, written multiplicatively. -/
abbrev periods : Type :=
  Multiplicative (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I))

/-- The period `2 π i`. -/
def period : periods :=
  Multiplicative.ofAdd ⟨2 * (Real.pi : ℂ) * Complex.I, AddSubgroup.mem_zmultiples _⟩

/-- The exponential onto the punctured plane. -/
def expCover (z : ℂ) : punctured := ⟨Complex.exp z, Complex.exp_ne_zero z⟩

/-- The exponential is the quotient by the periods. -/
theorem isQuotientCoveringMap_expCover : IsQuotientCoveringMap expCover periods :=
  Complex.isAddQuotientCoveringMap_exp.toMultiplicative _

/-- The point `0` over the base point. -/
def expBase : expCover ⁻¹' {puncturedBase} := ⟨0, Subtype.ext Complex.exp_zero⟩

/-- The unit circle lifts from `0` to the period `2 π i`. -/
theorem fundamentalGroupToMulOpposite_puncturedLoop :
    isQuotientCoveringMap_expCover.fundamentalGroupToMulOpposite expBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop)) =
        MulOpposite.op period := by
  refine isQuotientCoveringMap_expCover.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
  let L : Path (0 : ℂ) (2 * (Real.pi : ℂ) * Complex.I) :=
    { toFun := fun s => 2 * (Real.pi : ℂ) * (s : ℝ) * Complex.I
      source' := by simp
      target' := by simp }
  have hend : expCover (2 * (Real.pi : ℂ) * Complex.I) = puncturedBase :=
    Subtype.ext Complex.exp_two_pi_mul_I
  have hm : isQuotientCoveringMap_expCover.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk puncturedLoop) expBase =
      (⟨_, hend⟩ : expCover ⁻¹' {puncturedBase}) :=
    isQuotientCoveringMap_expCover.isCoveringMap.monodromy_eq_of_map_eq
      (ex := expBase) (ey := ⟨_, hend⟩) (Path.Homotopic.Quotient.mk L)
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl)))
  refine Eq.trans ?_ (congrArg Subtype.val hm).symm
  exact add_zero (2 * (Real.pi : ℂ) * Complex.I)

/-- The identity of the punctured plane has a holonomy representation, with value the translation
by `-1` at the unit circle. -/
theorem exists_puncturedHolonomy :
    ∃ r : FundamentalGroup punctured puncturedBase →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsFibreHolonomy puncturedOrientation (Homeomorph.refl punctured) r ∧
        r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop)) =
          (translationMatrix (-1) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  have ho : IsOrientedFor puncturedOrientation (Homeomorph.refl punctured)
      puncturedTorusStructure := by
    refine ⟨closure_pair_translation_le_orientationPreserving 1 Complex.I, fun c t => ?_⟩
    obtain ⟨D, a, h1, h2, h3, h4, h5, h6⟩ := exists_oriented_section c t
    exact ⟨D, toPunctured, a, h1, Eventually.of_forall h2, h3, h4, h5, h6⟩
  obtain ⟨r, hr⟩ := exists_isHolonomyAlong puncturedTorusStructure ho.1 proj_puncturedLiftBase
  refine ⟨r, ⟨_, ho, _, hr⟩, ?_⟩
  obtain ⟨hmem, hlift⟩ := hr.2 puncturedLoop
  have h1 := hlift puncturedLoopLift (UpperHalfSpace.ext (by simp [puncturedLoopLift,
    puncturedLiftBase]) rfl) proj_puncturedLoopLift
  obtain ⟨m, n, hmn⟩ := mem_closure_pair_translation.1 hmem
  refine pslIsometry_injective_of_moebius ?_
  show pslIsometry _ = moebius (translationMatrix (-1))
  rw [moebius_translationMatrix]
  rw [hmn] at h1 ⊢
  have h2 : translation (m * 1 + n * Complex.I) (puncturedLoopLift 1) = puncturedLiftBase := by
    rw [h1, IsometryEquiv.apply_inv_self]
  have h3 := congrArg UpperHalfSpace.z h2
  congr 1
  simp [puncturedLoopLift, puncturedLiftBase] at h3 ⊢
  linear_combination h3

/-- The reflection of the punctured plane has no holonomy representation at any base point: it
would conjugate the holonomy of the unit circle, an element of infinite order, to its inverse. -/
theorem not_isFibreHolonomy_reflection {x₀ : punctured}
    (r : FundamentalGroup punctured x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ¬ IsFibreHolonomy puncturedOrientation conjPunctured r := fun h => by
  obtain ⟨z, hz⟩ := isQuotientCoveringMap_expCover.surjective x₀
  let δ : Path puncturedBase x₀ :=
    ((PathConnectedSpace.somePath (0 : ℂ) z).map isQuotientCoveringMap_expCover.continuous).cast
      expBase.2.symm hz.symm
  obtain ⟨K, hK, q₀, hr⟩ := h.changeBasePoint δ
  obtain ⟨A, hA, hconj⟩ :=
    hr.monodromy_conj hK.1 ((Path.refl puncturedBase).cast conjPunctured_base rfl)
  set c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop) with hc
  have e := hconj c
  rw [hc, conjPunctured_loop, map_inv, ← hc] at e
  refine ne_inv_conj_of_free K.free hA ?_ e.symm
  rw [← map_mul]
  intro h1
  have h2 : c * c = 1 := hr.injective (h1.trans (map_one _).symm)
  obtain ⟨r₀, -, hr₀⟩ := exists_puncturedHolonomy
  have h3 := congrArg r₀ h2
  rw [map_mul, hr₀, map_one] at h3
  have h4 := congrArg (fun g => (pslIsometry g puncturedLiftBase).z) h3
  simp only [map_mul, map_one] at h4
  rw [show pslIsometry (translationMatrix (-1) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
    translation (-1) from moebius_translationMatrix (-1)] at h4
  simp [puncturedLiftBase] at h4

end Hyperbolic

end
