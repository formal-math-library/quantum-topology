/-
Equivariant cohomology classes on the fixed points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Parameter

/-!
# Equivariant classes on the fixed points

The equivariant classes of a space with an action of the multiplicative group have a value on every
space of fixed points, a polynomial in the parameter over its cohomology.

## Main definitions

* `GromovWitten.fixedPullback`: the value on a space of fixed points.

## Main results

* `GromovWitten.fixedPullback_borelParameter`: the value of the parameter.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {P P' F F' : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
  [TopologicalSpace P'] [MulAction (Unit → ℂˣ) P'] [TopologicalSpace F] [TopologicalSpace F']

/-- A map of the homotopy quotients, from a map to the fixed points. -/
def borelInclusion (φ : C(F, P)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) :
    C(HomotopyQuotient Unit (Still F), HomotopyQuotient Unit P) :=
  homotopyQuotientMap (P := Still F) id ⟨φ, φ.continuous⟩ fun t y => (hφ t y).symm

/-- The value of equivariant classes on a space of fixed points. -/
def fixedPullback (φ : C(F, P)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) :
    ComplexCohomology (HomotopyQuotient Unit P) →ₐ[ℂ] (ComplexCohomology F)[X] where
  toRingHom := (toPolynomial F).toRingHom.comp
    (ComplexCohomology.pullback (borelInclusion φ hφ)).toRingHom
  commutes' r := by
    have h := toPolynomial_ofPolynomial (B := F) (algebraMap ℂ _ r)
    rw [Polynomial.algebraMap_apply, ofPolynomial_C, AlgHom.commutes] at h
    exact (congrArg (toPolynomial F) (AlgHom.commutes _ r)).trans h

theorem fixedPullback_apply (φ : C(F, P)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y)
    (a : ComplexCohomology (HomotopyQuotient Unit P)) : fixedPullback φ hφ a =
      toPolynomial F (ComplexCohomology.pullback (borelInclusion φ hφ) a) :=
  rfl

/-- The parameter has the value `X`. -/
@[simp]
theorem fixedPullback_borelParameter [ContinuousSMul (Unit → ℂˣ) P] (φ : C(F, P))
    (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) :
    fixedPullback φ hφ (borelParameter P) = X := by
  rw [← toPolynomial_ofPolynomial (B := F) X, ofPolynomial_X]
  exact congrArg (toPolynomial F) (pullback_borelParameter (P := Still F) _ _)

/-- The value of a class that is pulled back along an equivariant map. -/
theorem fixedPullback_pullback (φ : C(F, P)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y)
    (b : C(P, P')) (hb : ∀ (t : Unit → ℂˣ) x, b (t • x) = t • b x)
    (a : ComplexCohomology (HomotopyQuotient Unit P')) :
    fixedPullback φ hφ (ComplexCohomology.pullback (homotopyQuotientMap id b hb) a) =
      fixedPullback (b.comp φ) (fun t y => (hb t _).symm.trans (congrArg b (hφ t y))) a := by
  rw [fixedPullback_apply, fixedPullback_apply]
  refine congrArg _ ((singularCohomologyRingMap_map _ _ _ _).trans
    (congrArg (fun k => ComplexCohomology.pullback k a) ?_))
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  rfl

/-- The value on a space with a map to the space of fixed points. -/
theorem fixedPullback_comp (φ : C(F, P)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) (f : C(F', F))
    (a : ComplexCohomology (HomotopyQuotient Unit P)) :
    fixedPullback (φ.comp f) (fun t y => hφ t (f y)) a =
      (fixedPullback φ hφ a).map (ComplexCohomology.pullback f).toRingHom := by
  have h := pullback_borelPullback (P := Still F) (P' := Still F') (p := ⟨id, continuous_id⟩)
    (p' := ⟨id, continuous_id⟩) (fun _ _ => rfl) (fun _ _ => rfl) f ⟨f, f.continuous⟩
    (fun _ _ => rfl) (fun _ => rfl) (fixedPullback φ hφ a)
  have hid : ∀ {F : Type} [TopologicalSpace F] (x : (ComplexCohomology F)[X]),
      borelPullback (P := Still F) (p := ⟨id, continuous_id⟩) (fun _ _ => rfl) x =
        ofPolynomial F x := fun {F} _ x => by
    refine Eq.trans ?_ (DFunLike.congr_fun (singularCohomologyRingMap_id (R := ℂ)
      (X := HomotopyQuotient Unit (Still F))) (ofPolynomial F x))
    refine congrArg (fun k => ComplexCohomology.pullback k (ofPolynomial F x)) ?_
    ext z
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    rfl
  replace h := (congrArg _ ((hid _).trans (ofPolynomial_toPolynomial _))).symm.trans
    (h.trans (hid _))
  rw [← toPolynomial_ofPolynomial (B := F') ((fixedPullback φ hφ a).map _), fixedPullback_apply]
  refine congrArg _ (Eq.trans ?_ h)
  refine Eq.trans (congrArg (fun k => ComplexCohomology.pullback k a) ?_)
    (singularCohomologyRingMap_map _ _ _ _).symm
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  rfl

end GromovWitten
