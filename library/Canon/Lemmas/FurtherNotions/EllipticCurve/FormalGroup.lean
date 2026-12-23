import Canon.Lemmas.FurtherNotions.EllipticCurve.BaseChange
import Mathlib.Dynamics.Newton

/-!
# The points of a Weierstrass curve that are infinitely near to the zero section

Near its zero section a Weierstrass curve has the coordinate `t = x / y`. The points with values in
a ring `B` that are zero at all points of `Spec B` correspond to the nilpotent elements of `B`.

## Main results

* `FurtherNotions.WeierstrassScheme.exists_hasCoord_isNilpotent_iff`
* `FurtherNotions.WeierstrassScheme.existsUnique_equation_of_isNilpotent`
-/

open CategoryTheory hiding Projective
open AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : Projective R) {B : Type u} [CommRing B] [Algebra R B]

/-- A nilpotent value of the coordinate `t = x / y` determines a nilpotent value of `z / y`. -/
theorem existsUnique_equation_of_isNilpotent {t : B} (ht : IsNilpotent t) :
    ∃! z, IsNilpotent z ∧ (W⁄B).Equation ![t, 1, z] := by
  let W' := W⁄B
  let f (c : B) : Polynomial B := .C c + .C (1 + t * (W'.a₁ - W'.a₂ * t)) * .X +
    .C (W'.a₃ - W'.a₄ * t) * .X ^ 2 - .C W'.a₆ * .X ^ 3
  have hf (z : B) : W'.Equation ![t, 1, z] ↔ Polynomial.aeval z (f (-t ^ 3)) = 0 := by
    rw [WeierstrassCurve.Projective.equation_iff]
    simp [f]
    ring_nf
  have h := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (S := B) (x := 0)
    (P := f (-t ^ 3)) (by simpa [f] using ht.pow_succ 2) (by
      have hu : IsUnit (1 + t * (W'.a₁ - W'.a₂ * t)) :=
        ((Commute.all _ _).isNilpotent_mul_right ht).isUnit_one_add
      generalize -t ^ 3 = c
      simpa [f] using hu)
  refine (existsUnique_congr fun z => ?_).1 h
  rw [hf, zero_sub, isNilpotent_neg_iff]

/-- A point is zero at all points of `Spec B` if and only if it has nilpotent coordinates. -/
theorem exists_hasCoord_isNilpotent_iff {p : Spec (.of B) ⟶ scheme W}
    (hp : p ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    (∃ t z, IsNilpotent t ∧ IsNilpotent z ∧ HasCoord W p ![t, 1, z]) ↔
      ∀ (K : Type u) [Field K] [Algebra R K] (θ : B →ₐ[R] K),
        HasCoord W (Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ p) ![0, 1, 0] := by
  refine ⟨fun ⟨t, z, ht, hz, h⟩ K _ _ θ => ?_, fun h => ?_⟩
  · refine (h.map θ).congr_coord (funext fun k => ?_)
    fin_cases k
    · exact (ht.map θ).eq_zero
    · exact map_one θ
    · exact (hz.map θ).eq_zero
  · have hker (x : PrimeSpectrum B) : RingHom.ker (algebraMap B x.asIdeal.ResidueField) = x.asIdeal :=
      Ideal.ker_algebraMap_residueField x.asIdeal
    let θ (x : PrimeSpectrum B) : B →ₐ[R] x.asIdeal.ResidueField := IsScalarTower.toAlgHom R B _
    obtain ⟨P, hP1, hP⟩ := exists_hasCoord_of_range_subset hp (i := 0) (by
      rintro _ ⟨x, rfl⟩
      have h1 := (mem_range_chart_iff (h _ (θ x)) (IsLocalRing.closedPoint _) (i := 0)).2
        one_ne_zero
      have h2 : Spec.map (CommRingCat.ofHom (θ x).toRingHom) (IsLocalRing.closedPoint _) = x :=
        x.residueField_comap.le ⟨_, rfl⟩
      exact (congrArg (fun y => p y ∈ Set.range (chart W 0)) h2).mp h1)
    have h0 (x : PrimeSpectrum B) : P 0 ∈ x.asIdeal ∧ P 2 ∈ x.asIdeal := by
      obtain ⟨b, -, hb⟩ := (h _ (θ x)).exists_smul (hP.map (θ x))
      rw [← hker]
      exact ⟨(congrFun hb 0).trans (mul_zero b), (congrFun hb 2).trans (mul_zero b)⟩
    refine ⟨P 0, P 2, nilpotent_iff_mem_prime.2 fun J hJ => (h0 ⟨J, hJ⟩).1,
      nilpotent_iff_mem_prime.2 fun J hJ => (h0 ⟨J, hJ⟩).2, hP.congr_coord (funext fun k => ?_)⟩
    fin_cases k
    · rfl
    · exact hP1
    · rfl

end FurtherNotions.WeierstrassScheme
