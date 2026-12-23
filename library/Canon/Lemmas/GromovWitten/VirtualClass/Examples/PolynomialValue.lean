/-
The values of the virtual class of genus one and degree one are polynomials.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.EllipticClass
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# Values without denominators

The constant coefficient of the value of an equivariant class on a space of fixed points is the
ordinary pull-back.  The maps with a curve attached at `0` and at `∞` are homotopic, since the point
can be moved along the sphere.  So in genus one and degree one the values of the virtual class,
differences over the parameter, are polynomials in the parameter.

## Main results

* `GromovWitten.coeff_zero_fixedPullback`: the constant coefficient.
* `GromovWitten.FixedMaps.IsVirtualClass.apply_one_one`: the values are polynomials.
-/

open AlgebraicTopology FurtherTheory Polynomial StableMappingClass.Moduli StableMappingClass.Recon
open LaurentPolynomial (T)
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- **The constant coefficient** of the value on a space of fixed points is the pull-back of the
restriction to one space in the homotopy quotient. -/
theorem coeff_zero_fixedPullback {P F : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
    [TopologicalSpace F] (φ : C(F, P)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y)
    (a : ComplexCohomology (HomotopyQuotient Unit P)) :
    (fixedPullback φ hφ a).coeff 0 = ComplexCohomology.pullback ((atBasic P).comp φ) a := by
  rw [fixedPullback_apply, ← pullback_atBasic_ofPolynomial, ofPolynomial_toPolynomial]
  exact singularCohomologyRingMap_map _ _ _ _

namespace FixedMaps

open Canon.Models.RiemannSphereOnePoint in
attribute [local instance] sphereChartedSpace in
/-- **The point at which a curve is attached can be moved** from `0` to `∞`. -/
theorem homotopic_tailMap (g : ℕ) : (tailMap g false).Homotopic (tailMap g true) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  have : PathConnectedSpace (OnePoint ℂ) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let γ := PathConnectedSpace.somePath (endPoint false) (endPoint true)
  refine ⟨⟨⟨fun x => StableMap.toSmallModuli g 0 1
    (StableMap.attach ((toSmallModuli g 1).symm x.2, γ x.1)), by fun_prop⟩, fun x => ?_,
      fun x => ?_⟩⟩
  · exact congrArg (fun z => StableMap.toSmallModuli g 0 1
      (StableMap.attach ((toSmallModuli g 1).symm x, z))) γ.source
  · exact congrArg (fun z => StableMap.toSmallModuli g 0 1
      (StableMap.attach ((toSmallModuli g 1).symm x, z))) γ.target

/-- The values at `0` and at `∞` have the same constant coefficient. -/
theorem coeff_zero_tailValue {g : ℕ} (a : MapCohomology g 1) :
    (tailValue false a).coeff 0 = (tailValue true a).coeff 0 := by
  have h := singularCohomologyRingMap_eq_of_homotopic ℂ
    ((ContinuousMap.Homotopic.refl (atBasic (StableMap.SmallModuli g 0 1))).comp
      (homotopic_tailMap g))
  simp only [tailValue, AlgHom.comp_apply, coe_mapAlgHom, coeff_map, coeff_zero_fixedPullback]
  exact congrArg _ (DFunLike.congr_fun h a)

/-- **The values of the virtual class are polynomials** in genus one and degree one. -/
theorem IsVirtualClass.apply_one_one {c : MapCohomology 1 1 →ₗ[ℂ] ℂ[T;T⁻¹]}
    (hc : IsVirtualClass one_pos c) (a : MapCohomology 1 1) :
    c a = (coeffForm (DeligneMumford.integral 1 1) (tailValue false a - tailValue true a).divX).toLaurent := by
  refine (LaurentPolynomial.isUnit_T 1).mul_left_cancel ((isVirtualClass_one_one.1 hc a).trans ?_)
  rw [← toLaurent_X, ← map_mul]
  refine congrArg _ (ext fun n => ?_)
  rw [coeff_coeffForm]
  cases n with
  | zero => rw [coeff_sub, coeff_zero_tailValue, sub_self, map_zero, mul_coeff_zero, coeff_X_zero,
      zero_mul]
  | succ n => rw [coeff_X_mul, coeff_coeffForm, coeff_divX]

end FixedMaps

end GromovWitten
