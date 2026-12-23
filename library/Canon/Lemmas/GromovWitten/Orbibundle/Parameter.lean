/-
The equivariant cohomology of a space with the trivial action is a polynomial ring.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Gysin
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The parameter

Let the multiplicative group act trivially on a space.  The cohomology of the homotopy quotient is
the ring of polynomials over the cohomology of the space in the class of the coordinate.

## Main definitions

* `GromovWitten.Still`: a space with the trivial action.
* `GromovWitten.toBase`: the projection of its homotopy quotient.
* `GromovWitten.parameter`: the class of the coordinate.
* `GromovWitten.ofPolynomial`: the ring homomorphism from the polynomials.

## Main results

* `GromovWitten.bijective_ofPolynomial`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- A space with the trivial action of the multiplicative group. -/
def Still (B : Type) : Type := B

variable {B : Type} [TopologicalSpace B]

instance : TopologicalSpace (Still B) :=
  inferInstanceAs (TopologicalSpace B)

instance {B : Type} : MulAction (Unit → ℂˣ) (Still B) where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousSMul (Unit → ℂˣ) (Still B) :=
  ⟨continuous_snd⟩

/-- A map to the space, as a map to the space with the trivial action. -/
def toStill {P : Type} [TopologicalSpace P] (p : C(P, B)) : C(P, Still B) :=
  p

/-- The projection of the homotopy quotient to the space. -/
def toBase : C(HomotopyQuotient Unit (Still B), B) :=
  ⟨Quotient.lift (fun a : Still B × (Unit → NonzeroSeq) => (a.1 : B)) fun _ b hab => by
    obtain ⟨t, rfl⟩ := hab
    rfl, (continuous_fst (X := Still B)).quotient_lift _⟩

variable (B) in
/-- The class of the coordinate. -/
def parameter : ComplexCohomology (HomotopyQuotient Unit (Still B)) :=
  ComplexCohomology.of 2 (coordinateClass Unit (Still B) ℂ ())

/-- The projection of the product with the sequences to the space is bijective in cohomology. -/
theorem bijective_map_toBase_comp (n : ℕ) : Function.Bijective (singularCohomologyB.map ℂ ℂ n
    ((toBase (B := B)).comp (toHomotopyQuotient (ι := Unit) (P := Still B)))) :=
  bijective_map_fst (ι := Unit) (P := B) ℂ n

/-- The pull-back from the homotopy quotient to the product is onto. -/
theorem surjective_map_toHomotopyQuotient (n : ℕ) : Function.Surjective
    (singularCohomologyB.map ℂ ℂ n (toHomotopyQuotient (ι := Unit) (P := Still B))) := fun y => by
  obtain ⟨a, rfl⟩ := (bijective_map_toBase_comp (B := B) n).2 y
  exact ⟨singularCohomologyB.map ℂ ℂ n (toBase (B := B)) a, singularCohomologyB.map_map n _ _ _⟩

/-- Classes of the homotopy quotient are, up to multiples of the class of the coordinate, those of
the space. -/
theorem exists_eq_add_cup (n : ℕ)
    (x : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ (n + 2)) :
    ∃ (a : singularCohomologyB ℂ B ℂ (n + 2)) (y : _), x =
      singularCohomologyB.map ℂ ℂ (n + 2) toBase a +
        cupProductB (LinearMap.mul ℂ ℂ) y (coordinateClass Unit (Still B) ℂ ()) := by
  obtain ⟨a, ha⟩ := (bijective_map_toBase_comp (B := B) (n + 2)).2
    (singularCohomologyB.map ℂ ℂ (n + 2) toHomotopyQuotient x)
  obtain ⟨y, hy⟩ := ((gysin_toHomotopyQuotient (Still B)).2.1 n
    (x - singularCohomologyB.map ℂ ℂ (n + 2) toBase a)).1 (by
      rw [map_sub, ← ha, singularCohomologyB.map_map, sub_self])
  exact ⟨a, y, by rw [hy, add_sub_cancel]⟩

/-- In the degrees below two every class comes from the space. -/
theorem exists_eq_map_toBase {n : ℕ} (hn : n < 2)
    (x : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ n) :
    ∃ a : singularCohomologyB ℂ B ℂ n, x = singularCohomologyB.map ℂ ℂ n toBase a := by
  obtain ⟨a, ha⟩ := (bijective_map_toBase_comp (B := B) n).2
    (singularCohomologyB.map ℂ ℂ n toHomotopyQuotient x)
  refine ⟨a, (gysin_toHomotopyQuotient (Still B)).1 n hn ?_⟩
  rw [← ha, singularCohomologyB.map_map]

/-- The class of the coordinate commutes with every class. -/
theorem commute_parameter (x : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    Commute x (parameter B) := by
  induction x using DirectSum.induction_on with
  | zero => exact Commute.zero_left _
  | add a b ha hb => exact ha.add_left hb
  | of k a =>
    rw [← DirectSum.lof_eq_of ℂ]
    refine (StableMappingClass.Moduli.of_mul_of_comm a _).trans ?_
    rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_smul]
    rfl

variable (B) in
/-- The polynomials over the cohomology of the space go to the cohomology of the homotopy
quotient. -/
def ofPolynomial :
    (ComplexCohomology B)[X] →+* ComplexCohomology (HomotopyQuotient Unit (Still B)) :=
  Polynomial.eval₂RingHom' (ComplexCohomology.pullback (toBase (B := B))).toRingHom (parameter B)
    fun _ => commute_parameter _

@[simp]
theorem ofPolynomial_C (a : ComplexCohomology B) :
    ofPolynomial B (C a) = ComplexCohomology.pullback toBase a :=
  Polynomial.eval₂_C _ _

@[simp]
theorem ofPolynomial_X : ofPolynomial B X = parameter B :=
  Polynomial.eval₂_X _ _

/-- The components of a multiple of the class of the coordinate. -/
theorem mul_parameter_apply (y : ComplexCohomology (HomotopyQuotient Unit (Still B))) (n : ℕ) :
    (y * parameter B) (n + 2) =
      cupProductB (LinearMap.mul ℂ ℂ) (y n) (coordinateClass Unit (Still B) ℂ ()) := by
  induction y using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply]
  | add a b ha hb => rw [add_mul, DirectSum.add_apply, ha, hb, DirectSum.add_apply, map_add,
      LinearMap.add_apply]
  | of k a =>
    rw [parameter, ← DirectSum.lof_eq_of ℂ, StableMappingClass.Moduli.of_mul_of_eq]
    rcases eq_or_ne k n with rfl | hk
    · rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega),
        DirectSum.of_eq_of_ne _ _ _ hk.symm, map_zero, LinearMap.zero_apply]

/-- Multiplication by the class of the coordinate is injective. -/
theorem eq_zero_of_mul_parameter {y : ComplexCohomology (HomotopyQuotient Unit (Still B))}
    (h : y * parameter B = 0) : y = 0 := by
  refine DFinsupp.ext fun n => ?_
  refine (gysin_toHomotopyQuotient (Still B)).2.2 n (surjective_map_toHomotopyQuotient _) ?_
  change cupProductB _ (y n) _ = cupProductB _ (0 : singularCohomologyB ℂ _ ℂ n) _
  rw [← mul_parameter_apply, h, map_zero, LinearMap.zero_apply]
  rfl

/-- The class of the coordinate is zero on the product with the sequences. -/
theorem pullback_parameter :
    ComplexCohomology.pullback (toHomotopyQuotient (ι := Unit) (P := Still B)) (parameter B) =
      0 := by
  have h := ((gysin_toHomotopyQuotient (Still B)).2.1 0 (coordinateClass Unit (Still B) ℂ ())).2
    ⟨GradedMonoid.GOne.one, DirectSum.of_injective
      (β := fun k => singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ k) 2
      ((DirectSum.of_mul_of (A := fun k =>
        singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ k) GradedMonoid.GOne.one
          (coordinateClass Unit (Still B) ℂ ())).symm.trans (one_mul _))⟩
  rw [parameter, ComplexCohomology.of, DirectSum.lof_eq_of, singularCohomologyRingMap_of]
  exact (congrArg _ h).trans (map_zero _)

/-- A class of the space which is zero on the product with the sequences is zero. -/
theorem eq_zero_of_pullback_pullback {a : ComplexCohomology B}
    (h : ComplexCohomology.pullback (toHomotopyQuotient (ι := Unit) (P := Still B))
      (ComplexCohomology.pullback toBase a) = 0) : a = 0 := by
  refine DFinsupp.ext fun n => (bijective_map_toBase_comp n).1 ?_
  rw [← singularCohomologyB.map_map, ← StableMappingClass.ComplexCohomology.pullback_apply,
    ← StableMappingClass.ComplexCohomology.pullback_apply, h]
  exact (map_zero _).symm

variable (B) in
/-- **The cohomology of the homotopy quotient is the ring of polynomials.** -/
theorem bijective_ofPolynomial : Function.Bijective (ofPolynomial B) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ n ih =>
    have hX := p.divX_mul_X_add
    have h0 : p.coeff 0 = 0 := by
      have h1 := congrArg (ComplexCohomology.pullback
        (toHomotopyQuotient (ι := Unit) (P := Still B))) hp
      rw [← hX, map_add, map_mul, map_add, map_mul, ofPolynomial_X, pullback_parameter, mul_zero,
        zero_add, map_zero, ofPolynomial_C] at h1
      exact eq_zero_of_pullback_pullback h1
    rw [h0, C_0, add_zero] at hX
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [eq_C_of_natDegree_eq_zero hn, h0, C_0]
    rw [← hX, ih p.divX.natDegree (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) p.divX
      (eq_zero_of_mul_parameter (by rw [← ofPolynomial_X, ← map_mul, hX, hp])) rfl, zero_mul]
  · intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := And.intro ha hb
      exact ⟨p + q, map_add _ _ _⟩
    | of n x =>
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      rcases lt_or_ge n 2 with hn | hn
      · obtain ⟨a, rfl⟩ := exists_eq_map_toBase hn x
        exact ⟨C (ComplexCohomology.of n a), by
          rw [ofPolynomial_C, ComplexCohomology.of, DirectSum.lof_eq_of,
            singularCohomologyRingMap_of]⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        obtain ⟨a, y, rfl⟩ := exists_eq_add_cup m x
        obtain ⟨p, hp⟩ := ih m (by omega) y
        refine ⟨C (ComplexCohomology.of (m + 2) a) + p * X, ?_⟩
        rw [map_add, map_mul, hp, ofPolynomial_C, ofPolynomial_X, map_add, ComplexCohomology.of,
          DirectSum.lof_eq_of, singularCohomologyRingMap_of]
        exact congrArg _ (DirectSum.of_mul_of (A := fun k =>
          singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ k) _ _)

end GromovWitten
