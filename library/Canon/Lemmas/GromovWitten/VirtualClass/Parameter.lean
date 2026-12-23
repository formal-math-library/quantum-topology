/-
The parameter of equivariant cohomology is nilpotent off the fixed points.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Whitney

/-!
# The parameter off the fixed points

The equivariant cohomology of a space with an action of the multiplicative group is the cohomology
of its homotopy quotient, with the parameter in degree two.  If functions of positive weights have
no common zero, a power of the parameter is zero.

## Main definitions

* `GromovWitten.borelParameter`: the parameter.

## Main results

* `GromovWitten.borelParameter_pow_eq_zero`: functions without a common zero.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

section

variable (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P]

/-- The parameter of the equivariant cohomology of a space. -/
def borelParameter : ComplexCohomology (HomotopyQuotient Unit P) :=
  ComplexCohomology.of 2 (coordinateClass Unit P ℂ ())

end

variable {P P' : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
  [ContinuousSMul (Unit → ℂˣ) P] [TopologicalSpace P'] [MulAction (Unit → ℂˣ) P']
  [ContinuousSMul (Unit → ℂˣ) P']

/-- The parameter pulls back to the parameter along equivariant maps. -/
theorem pullback_borelParameter (g : C(P, P')) (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x) :
    ComplexCohomology.pullback (homotopyQuotientMap id g hg) (borelParameter P') =
      borelParameter P := by
  rw [borelParameter, borelParameter, ComplexCohomology.of, ComplexCohomology.of,
    DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  exact (singularCohomologyRingMap_of _ _ _ _).trans
    (congrArg _ (map_coordinateClass ℂ id g hg ()))

/-- **The parameter off the fixed points**: if `m + 1` functions of positive weights have no common
zero, the power `m + 1` of the parameter is zero. -/
theorem borelParameter_pow_eq_zero {m : ℕ} {w : Fin (m + 1) → ℕ} (hw : ∀ i, 0 < w i)
    (φ : C(P, Fin (m + 1) → ℂ)) (hφ : ∀ (t : Unit → ℂˣ) x, φ (t • x) = weightScale w (t ()) (φ x))
    (h0 : ∀ x, φ x ≠ 0) : borelParameter P ^ (m + 1) = 0 := by
  have h := (pointBundle w hw).borelPullback_map_eulerPolynomial
    (p := (ContinuousMap.const P () : C(P, Unit))) (fun _ _ => rfl) (ContinuousMap.id Unit) φ hφ
    (fun _ => rfl) fun x ⟨_, hx⟩ => h0 x hx.symm
  rw [(pointBundle w hw).eulerPolynomial_of_coordinates (ContinuousMap.id (Fin (m + 1) → ℂ))
    (fun _ _ => rfl) fun x hx => ⟨(), hx.symm⟩, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C, map_mul, map_pow, borelPullback_X, borelPullback_C] at h
  have hc : (∏ i, (w i : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.cast_ne_zero.2 (hw i).ne'
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_one, smul_mul_assoc,
    one_mul] at h
  exact (smul_eq_zero.1 h).resolve_left hc

end GromovWitten
