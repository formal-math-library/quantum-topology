import Canon.Lemmas.FurtherTheory.Webster.ClassTriangle
import Canon.Lemmas.FloerLinks.Webster.Assembly
import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.FloerLinks.Webster.ClassRealised
import Canon.Lemmas.FloerLinks.Webster.CrossingClassLinear

/-!
# Classes from separation, coefficients and generation

If the vector of a combination is determined by its graded dimensions, an object has at most one
class. If moreover the Euler characteristics of every object are those of a combination and the
vectors of the triples generate the completion, every object has a class and every element is one.

## Main results

* `FloerLinks.Webster.eq_of_isClass`
* `FloerLinks.Webster.hasClasses_of_inputs`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open FurtherTheory.Webster (isClass_add_of_isExactTriangle)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w} {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- An object has at most one class when the vectors are separated. -/
theorem eq_of_isClass (hsep : VectorsSeparated Q C.index.natAbs col r)
    {X : Cat C Q D (labels C w r)} {x y : Completion col r} (hx : IsClass Q D col X x)
    (hy : IsClass Q D col X y) : x = y := by
  obtain ⟨a, hafin, ha, rfl⟩ := hx
  obtain ⟨b, hbfin, hb, rfl⟩ := hy
  refine finsum_congr fun ν => ?_
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have h0 (s) : ∑ t, (a ν t - b ν t) * gram C Q C.index.natAbs (labels C w r) s t = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
    exact sub_eq_zero.2 (qSeries_ext (Supplements.Webster.eq_of_isSameSeries (ha ν s) (hb ν s)))
  refine sub_eq_zero.1 (Eq.trans ?_ (hsep ν _ h0))
  exact (Finset.sum_sub_distrib _ _).symm.trans
    (Finset.sum_congr rfl fun t _ => (TensorProduct.sub_tmul _ _ _).symm)

variable [NeZero D]

variable (Q D col)

/-- **Classes exist, are unique and exhaust the completion**, granted separation, coefficients
for every object and generation by the vectors of the triples. -/
theorem hasClasses_of_inputs (hD : (D : ℤ) = C.index)
    (hsep : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool), VectorsSeparated Q D col r)
    (hcoeff : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (X : Cat C Q D (labels C w r)),
      ∃ a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries,
        {ν | ∃ t, a ν t ≠ 0}.Finite ∧
        ∀ ν s, eulerSeries s (X ν) = ∑ t, a ν t * gram C Q D (labels C w r) s t)
    (hspan : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (x : Completion col r),
      ∃ a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries,
        {ν | ∃ t, a ν t ≠ 0}.Finite ∧
        x = ∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) :
    HasClasses k Q D col := fun r => by
  have hsep' {n : ℕ} (r : Fin n → (I → ℕ) × Bool) : VectorsSeparated Q C.index.natAbs col r := by
    rw [← hD, Int.natAbs_natCast]
    exact hsep r
  refine ⟨fun X => ?_, fun x => ?_, fun X Y Z a b c x y z h hx hy hz =>
    eq_of_isClass (hsep' r) hy (isClass_add_of_isExactTriangle h hx hz)⟩
  · obtain ⟨a, hfin, ha⟩ := hcoeff r X
    refine existsUnique_of_exists_of_unique
      ⟨_, (isClass_iff_of_eq_index hD).2 ⟨a, hfin, fun ν s j => ?_, rfl⟩⟩
      fun x y hx hy => eq_of_isClass (hsep' r) hx hy
    rw [finsum_eq_sum_of_fintype, ← coeff_eulerSeries, ha ν s]
  · obtain ⟨a, hfin, rfl⟩ := hspan r x
    exact exists_isClass_finsum col r hD a hfin

end FloerLinks.Webster
