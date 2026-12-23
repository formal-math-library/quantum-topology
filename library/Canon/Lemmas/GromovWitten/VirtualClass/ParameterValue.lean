/-
Values of the parameter, and powers of the torus.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CharacterPower
import Canon.Lemmas.GromovWitten.VirtualClass.FixedPullback

/-!
# Values of the parameter

Over a space with the trivial action the equivariant classes are polynomials in the parameter, and
have values at the numbers.  Along the `n`-th power of the multiplicative group the parameter pulls
back to `n` times the parameter, so the value at a number is the value at its `n`-th part.

## Main definitions

* `GromovWitten.powerMap`: a map of spaces with a power of the group, on the homotopy quotients.
* `GromovWitten.atNumber`: the value at a number.

## Main results

* `GromovWitten.atNumber_pullback_powerMap`.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Recon Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pull-backs compose. -/
theorem pullback_pullback (g : C(Y, Z)) (f : C(X, Y)) (a : ComplexCohomology Z) :
    ComplexCohomology.pullback f (ComplexCohomology.pullback g a) =
      ComplexCohomology.pullback (g.comp f) a :=
  singularCohomologyRingMap_map ℂ g f a

/-- The pull-back of a class of one degree. -/
theorem pullback_of (f : C(X, Y)) (n : ℕ) (a : singularCohomologyB ℂ Y ℂ n) :
    ComplexCohomology.pullback f (ComplexCohomology.of n a) =
      ComplexCohomology.of n (singularCohomologyB.map ℂ ℂ n f a) :=
  singularCohomologyRingMap_of ℂ f n a

end

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] {n : ℤ}
  {ν : C(NonzeroSeq, NonzeroSeq)} (g : C(B', B)) (hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ n • ν v)

/-- A map of spaces with a power of the multiplicative group, on the homotopy quotients for the
trivial actions. -/
def powerMap : C(HomotopyQuotient Unit (Still B'), HomotopyQuotient Unit (Still B)) :=
  CharacterFrame.orbitSpaceLift (zpowGroupHom n)
    (⟨fun x => (g x.1, fun _ => ν (x.2 ())),
      ((g.continuous.comp continuous_fst).prodMk (by fun_prop))⟩ :
        C(Still B' × (Unit → NonzeroSeq), Still B × (Unit → NonzeroSeq)))
    fun t x => Prod.ext rfl (funext fun _ => hν (t.1 ()) (x.2 ()))

/-- The map over the map of spaces. -/
theorem toBase_comp_powerMap : toBase.comp (powerMap g hν) = g.comp toBase :=
  ContinuousMap.ext fun u => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl

variable {g hν}

/-- The parameter pulls back to its multiple. -/
theorem pullback_powerMap_parameter
    (h : singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν) seqClass = (n : ℂ) • seqClass) :
    ComplexCohomology.pullback (powerMap g hν) (parameter B) = (n : ℂ) • parameter B' := by
  let r (B : Type) [TopologicalSpace B] : C(HomotopyQuotient Unit (Still B), SeqLine) :=
    homotopyQuotientMap (P := Still B) (P' := Still Unit) id (ContinuousMap.const _ ())
      fun _ _ => rfl
  have hr (B : Type) [TopologicalSpace B] : singularCohomologyB.map ℂ ℂ 2 (r B) seqClass =
      coordinateClass Unit (Still B) ℂ () := map_coordinateClass ℂ id _ _ ()
  have h1 : (r B).comp (powerMap g hν) = (seqLineMap hν).comp (r B') :=
    ContinuousMap.ext fun u => by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      rfl
  rw [parameter, parameter, ← map_smul, ComplexCohomology.of, ComplexCohomology.of,
    DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  refine (singularCohomologyRingMap_of _ _ _ _).trans (congrArg _ ?_)
  rw [← hr, singularCohomologyB.map_map, h1, ← singularCohomologyB.map_map, h, map_smul, hr]

variable (B) in
/-- The value of an equivariant class at a number. -/
def atNumber (c : ℂ) :
    ComplexCohomology (HomotopyQuotient Unit (Still B)) →+* ComplexCohomology B :=
  (atOne B).comp ((stretch B c).comp (toPolynomial B).toRingHom)

/-- The value of a class of the space. -/
theorem atNumber_ofPolynomial_C (c : ℂ) (a : ComplexCohomology B) :
    atNumber B c (ofPolynomial B (C a)) = a := by
  change atOne B (stretch B c (toPolynomial B _)) = a
  rw [toPolynomial_ofPolynomial]
  exact (congrArg _ (eval₂_C _ _)).trans (eval₂_C _ _)

/-- The value is linear. -/
theorem atNumber_smul (c r : ℂ) (x : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    atNumber B c (r • x) = r • atNumber B c x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  refine congrArg (· * _) (Eq.trans (congrArg (atNumber B c) ?_) (atNumber_ofPolynomial_C c _))
  rw [ofPolynomial_C, AlgHom.commutes]

/-- The value of the parameter. -/
theorem atNumber_parameter (c : ℂ) : atNumber B c (parameter B) = c • 1 := by
  change atOne B (stretch B c (toPolynomial B _)) = _
  rw [← ofPolynomial_X, toPolynomial_ofPolynomial]
  refine (congrArg _ (eval₂_X _ _)).trans ((map_mul _ _ _).trans ?_)
  exact (congrArg₂ (· * ·) (eval₂_C _ _) (eval₂_X _ _)).trans (mul_one _)

/-- The value at a number, on a space of fixed points. -/
theorem atNumber_pullback {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
    (φ : C(B, P)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) (c : ℂ)
    (a : ComplexCohomology (HomotopyQuotient Unit P)) :
    atNumber B c (ComplexCohomology.pullback (borelInclusion φ hφ) a) =
      (fixedPullback φ hφ a).eval (algebraMap ℂ _ c) := by
  have h : (atOne B).comp (stretch B c) = eval₂RingHom' (RingHom.id _) (algebraMap ℂ _ c) fun a =>
      (Algebra.commutes c a).symm := by
    refine Polynomial.ringHom_ext' (RingHom.ext fun a => (congrArg _ (eval₂_C _ _)).trans
      ((eval₂_C _ _).trans (eval₂_C _ _).symm)) ?_
    refine (congrArg (atOne B) (eval₂_X _ _)).trans ((map_mul (atOne B) _ _).trans ?_)
    refine (congrArg₂ (· * ·) (eval₂_C _ _) (eval₂_X _ _)).trans ?_
    refine Eq.trans ?_ (eval₂_X _ _).symm
    rw [RingHom.id_apply, mul_one, Algebra.algebraMap_eq_smul_one]
  exact DFunLike.congr_fun h _

/-- **The value at a number along a power of the group.** -/
theorem atNumber_pullback_powerMap
    (h : singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν) seqClass = (n : ℂ) • seqClass) (c : ℂ)
    (x : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    atNumber B' c (ComplexCohomology.pullback (powerMap g hν) x) =
      ComplexCohomology.pullback g (atNumber B (n * c) x) := by
  rw [← ofPolynomial_toPolynomial x]
  refine DFunLike.congr_fun (Polynomial.ringHom_ext'
    (f := ((atNumber B' c).comp (ComplexCohomology.pullback (powerMap g hν)).toRingHom).comp
      (ofPolynomial B))
    (g := ((ComplexCohomology.pullback g).toRingHom.comp (atNumber B (n * c))).comp
      (ofPolynomial B)) (RingHom.ext fun a => ?_) ?_) (toPolynomial B x)
  · change atNumber B' c (ComplexCohomology.pullback (powerMap g hν) (ofPolynomial B (C a))) =
      ComplexCohomology.pullback g (atNumber B (n * c) (ofPolynomial B (C a)))
    rw [atNumber_ofPolynomial_C, ofPolynomial_C]
    refine (congrArg (atNumber B' c) ?_).trans (atNumber_ofPolynomial_C c _)
    rw [ofPolynomial_C]
    refine (singularCohomologyRingMap_map _ _ _ _).trans ?_
    rw [toBase_comp_powerMap]
    exact (singularCohomologyRingMap_map _ _ _ _).symm
  · change atNumber B' c (ComplexCohomology.pullback (powerMap g hν) (ofPolynomial B X)) =
      ComplexCohomology.pullback g (atNumber B (n * c) (ofPolynomial B X))
    rw [ofPolynomial_X, pullback_powerMap_parameter h, atNumber_smul, atNumber_parameter,
      atNumber_parameter, smul_smul, map_smul, map_one]

end GromovWitten
