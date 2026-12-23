/-
Polynomials over the cohomology of the base on spaces with an action over it.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.OpenEmbedding
import Canon.Lemmas.GromovWitten.Orbibundle.Total

/-!
# Polynomials on spaces over the base

A polynomial over the cohomology of `B` has a value on the homotopy quotient of every space over
`B` on which the multiplicative group acts along the fibres.  Products of polynomials that vanish
on the sets of an open cover vanish.

## Main definitions

* `GromovWitten.borelPullback`: the value.

## Main results

* `GromovWitten.borelPullback_mul_eq_zero`: the product over a cover.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {B P P' : Type} [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace P']
  [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P] [MulAction (Unit → ℂˣ) P']
  [ContinuousSMul (Unit → ℂˣ) P']

/-- The value of a polynomial over the cohomology of the base on the homotopy quotient of a space
over it. -/
def borelPullback (p : C(P, B)) (hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = p x) :
    (ComplexCohomology B)[X] →+* ComplexCohomology (HomotopyQuotient Unit P) :=
  (ComplexCohomology.pullback (homotopyQuotientMap id (toStill p) hp)).toRingHom.comp
    (ofPolynomial B)

variable {p : C(P, B)} (hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = p x)

omit [ContinuousSMul (Unit → ℂˣ) P] in
/-- The value is a pull-back. -/
theorem borelPullback_apply (f : (ComplexCohomology B)[X]) : borelPullback p hp f =
    ComplexCohomology.pullback (homotopyQuotientMap id (toStill p) hp) (ofPolynomial B f) :=
  rfl

/-- The value of the parameter is the class of the coordinate. -/
theorem borelPullback_X :
    borelPullback p hp X = ComplexCohomology.of 2 (coordinateClass Unit P ℂ ()) := by
  rw [borelPullback_apply, ofPolynomial_X, parameter, ComplexCohomology.of, ComplexCohomology.of,
    DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  refine (singularCohomologyRingMap_of _ _ _ _).trans (congrArg _ ?_)
  exact map_coordinateClass ℂ id (toStill p) hp ()

omit [ContinuousSMul (Unit → ℂˣ) P] in
/-- The value of a constant is its pull-back. -/
theorem borelPullback_C (a : ComplexCohomology B) : borelPullback p hp (C a) =
    ComplexCohomology.pullback (toBase.comp (homotopyQuotientMap id (toStill p) hp)) a := by
  rw [borelPullback_apply, ofPolynomial_C]
  exact singularCohomologyRingMap_map _ _ _ _

/-- **Naturality** along equivariant maps over a map of the bases. -/
theorem pullback_borelPullback {B' : Type} [TopologicalSpace B'] {p' : C(P', B')}
    (hp' : ∀ (t : Unit → ℂˣ) x, p' (t • x) = p' x) (φ : C(B', B)) (g : C(P', P))
    (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x) (h : ∀ x, p (g x) = φ (p' x))
    (f : (ComplexCohomology B)[X]) :
    ComplexCohomology.pullback (homotopyQuotientMap id g hg) (borelPullback p hp f) =
      borelPullback p' hp' (f.map (ComplexCohomology.pullback φ).toRingHom) := by
  have hX : ComplexCohomology.pullback (homotopyQuotientMap id g hg) (borelPullback p hp X) =
      borelPullback p' hp' X := by
    rw [borelPullback_X, borelPullback_X, ComplexCohomology.of, ComplexCohomology.of,
      DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    exact (singularCohomologyRingMap_of _ _ _ _).trans
      (congrArg _ (map_coordinateClass ℂ id g hg ()))
  have hC : ∀ a, ComplexCohomology.pullback (homotopyQuotientMap id g hg)
      (borelPullback p hp (C a)) = borelPullback p' hp' (C (ComplexCohomology.pullback φ a)) :=
    fun a => by
      rw [borelPullback_C, borelPullback_C]
      refine (singularCohomologyRingMap_map _ _ _ _).trans
        (Eq.trans (congrArg (fun k => ComplexCohomology.pullback k a) ?_)
          (singularCohomologyRingMap_map _ _ _ _).symm)
      ext z
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
      exact h x.1
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' => rw [map_add, map_add, hf, hf', Polynomial.map_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul,
      map_mul, map_mul, map_pow, map_pow, map_pow, hX, hC]
    rfl

omit [ContinuousSMul (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P'] in
/-- Naturality along equivariant maps over the base. -/
theorem pullback_borelPullback_of_eq {p' : C(P', B)} (hp' : ∀ (t : Unit → ℂˣ) x, p' (t • x) = p' x)
    (g : C(P', P)) (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x) (h : ∀ x, p (g x) = p' x)
    (f : (ComplexCohomology B)[X]) :
    ComplexCohomology.pullback (homotopyQuotientMap id g hg) (borelPullback p hp f) =
      borelPullback p' hp' f := by
  rw [borelPullback_apply, borelPullback_apply]
  refine (singularCohomologyRingMap_map _ _ _ _).trans
    (congrArg (fun k => ComplexCohomology.pullback k (ofPolynomial B f)) ?_)
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  exact congrArg (fun b : B => toHomotopyQuotient (ι := Unit) (P := Still B) (b, x.2)) (h x.1)

section Cover

variable (U : SubMulAction (Unit → ℂˣ) P)

instance : ContinuousSMul (Unit → ℂˣ) ↥U :=
  ⟨Continuous.subtype_mk (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) _⟩

/-- The inclusion of an invariant subset. -/
def subInclusion : C(↥U, P) :=
  ⟨Subtype.val, continuous_subtype_val⟩

omit [TopologicalSpace P] [ContinuousSMul (Unit → ℂˣ) P] in
/-- The inclusion of an invariant subset is equivariant. -/
theorem subInclusion_smul [TopologicalSpace P] (t : Unit → ℂˣ) (x : ↥U) :
    subInclusion U (t • x) = t • subInclusion U x :=
  rfl

omit [ContinuousSMul (Unit → ℂˣ) P] in
include hp in
/-- A map along the fibres, on an invariant subset. -/
theorem comp_subInclusion_smul (t : Unit → ℂˣ) (x : ↥U) :
    p.comp (subInclusion U) (t • x) = p.comp (subInclusion U) x :=
  hp t x.1

/-- The inclusion of the homotopy quotient of an open invariant subset. -/
theorem isOpenEmbedding_subInclusion (hU : IsOpen (U : Set P)) :
    IsOpenEmbedding (homotopyQuotientMap id (subInclusion U) (subInclusion_smul U)) :=
  isOpenEmbedding_homotopyQuotientMap (subInclusion_smul U) hU.isOpenEmbedding_subtypeVal

/-- A class vanishes on the image of an embedding when it pulls back to zero. -/
theorem pullback_restrict_range_eq_zero_iff {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {i : C(Y, Z)} (hi : IsEmbedding i) {a : ComplexCohomology Z} :
    ComplexCohomology.pullback ((ContinuousMap.id Z).restrict (range i)) a = 0 ↔
      ComplexCohomology.pullback i a = 0 := by
  have h : ComplexCohomology.pullback (hi.toHomeomorph : C(Y, ↥(range i)))
      (ComplexCohomology.pullback ((ContinuousMap.id Z).restrict (range i)) a) =
      ComplexCohomology.pullback i a := singularCohomologyRingMap_map _ _ _ _
  rw [← h]
  exact (map_eq_zero_iff _
    (singularCohomologyRingMap_bijective ℂ hi.toHomeomorph.toHomotopyEquiv).1).symm

variable {U} {V : SubMulAction (Unit → ℂˣ) P}

/-- **The product over a cover**: polynomials that vanish on two open invariant sets covering the
space have a product that vanishes. -/
theorem borelPullback_mul_eq_zero (hU : IsOpen (U : Set P)) (hV : IsOpen (V : Set P))
    (hUV : ∀ x, x ∈ U ∨ x ∈ V) {f g : (ComplexCohomology B)[X]}
    (hf : borelPullback (p.comp (subInclusion U)) (comp_subInclusion_smul hp _) f = 0)
    (hg : borelPullback (p.comp (subInclusion V)) (comp_subInclusion_smul hp _) g = 0) :
    borelPullback p hp (f * g) = 0 := by
  have key : ∀ (U : SubMulAction (Unit → ℂˣ) P), IsOpen (U : Set P) → ∀ f,
      borelPullback (p.comp (subInclusion U)) (comp_subInclusion_smul hp _) f = 0 →
      ComplexCohomology.pullback ((ContinuousMap.id _).restrict (range (homotopyQuotientMap id
        (subInclusion U) (subInclusion_smul U)))) (borelPullback p hp f) = 0 := fun U hU f hf =>
    (pullback_restrict_range_eq_zero_iff (isOpenEmbedding_subInclusion _ hU).isEmbedding).2
      ((pullback_borelPullback_of_eq hp (comp_subInclusion_smul hp U) _ _ (fun _ => rfl) f).trans
        hf)
  rw [map_mul]
  refine StableMappingClass.ComplexCohomology.mul_eq_zero_of_cover
    (isOpenEmbedding_subInclusion U hU).isOpen_range
    (isOpenEmbedding_subInclusion V hV).isOpen_range (eq_univ_of_forall fun z => ?_)
    (key U hU f hf) (key V hV g hg)
  obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
  exact (hUV x).imp (fun h => ⟨toHomotopyQuotient (⟨x, h⟩, e), rfl⟩)
    fun h => ⟨toHomotopyQuotient (⟨x, h⟩, e), rfl⟩

end Cover

end GromovWitten
