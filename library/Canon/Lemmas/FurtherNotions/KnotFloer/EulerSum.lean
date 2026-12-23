/-
The graded Euler characteristic of the homology of a complex with bigraded generators.
-/
import Canon.Grid.Homology
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.Algebra.GradedEulerChar
import Canon.Lemmas.Homology.EulerPoincare
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The Euler characteristic from the generators

A free module on finitely many generators has a Maslov grading, which the differential lowers by
one, and an Alexander grading, which it keeps.  The graded Euler characteristic of the homology is
then the signed count of the generators.

## Main results

* `FurtherNotions.KnotFloer.finsum_finrank_cyclesModBoundaries`: with weights.
* `FurtherNotions.KnotFloer.gradedEulerChar_cyclesModBoundaries`: the Euler characteristic.
-/

namespace FurtherNotions.KnotFloer

open HeegaardFloer Module AddMonoidAlgebra

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {G : Type*} [Finite G]
  {M : G → ℤ} {δ : (G →₀ R) →ₗ[R] (G →₀ R)}

/-- **The Euler characteristic** of the homology, with a weight for every value of a second grading,
is the signed count of the generators. -/
theorem finsum_finrank_cyclesModBoundaries {ι B : Type*} [AddCommGroup B] {A : G → ι}
    (hδ : δ ∘ₗ δ = 0)
    (hdeg : ∀ m s, ∀ c ∈ Finsupp.supported R R {x | M x = m + 1 ∧ A x = s},
      δ c ∈ Finsupp.supported R R {x | M x = m ∧ A x = s}) (w : ι → B) :
    ∑ᶠ p : ℤ × ι, ((p.1.negOnePow : ℤ) * (finrank R (Grid.cyclesModBoundaries δ
        (Finsupp.supported R R {x | M x = p.1 ∧ A x = p.2})
        (Finsupp.supported R R {x | M x = p.1 + 1 ∧ A x = p.2})) : ℤ)) • w p.2 =
      ∑ᶠ x, ((M x).negOnePow : ℤ) • w (A x) := by
  classical
  have := Fintype.ofFinite G
  set P : ℤ → ι → Submodule R (G →₀ R) := fun i j =>
    Finsupp.supported R R {x | M x = -i ∧ A x = j} with hP
  have hrank : ∀ p : ℤ × ι, finrank R (P p.1 p.2) =
      Nat.card {x : G // (-M x, A x) = p} := fun p => by
    have e : {x : G | M x = -p.1 ∧ A x = p.2} = {x : G | (-M x, A x) = p} := by
      ext x
      simp only [Set.mem_ofPred_eq, Prod.ext_iff]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩
    have h : finrank R (P p.1 p.2) = Nat.card ↥{x : G | M x = -p.1 ∧ A x = p.2} :=
      (Finsupp.supportedEquivFinsupp {x : G | M x = -p.1 ∧ A x = p.2}).finrank_eq.trans (by
        rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card])
    rw [h, e]
    rfl
  have hfin' : ∀ i j, Module.Finite R (P i j) := fun i j =>
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have hfin : (Function.support fun p : ℤ × ι => finrank R (P p.1 p.2)).Finite := by
    refine (Set.finite_range fun x : G => (-M x, A x)).subset fun p hp => ?_
    rw [Function.mem_support, hrank] at hp
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_ne_zero.1 hp).1
    exact ⟨x, hx⟩
  have key := EulerPoincare.finsum_negOnePow_finrank_subquotient δ P
    (fun i j x _ => LinearMap.congr_fun hδ x)
    (fun i j x hx => by
      have h := hdeg (-(i + 1)) j x (by rwa [show -(i + 1) + 1 = -i by ring])
      exact h) hfin w
  let sh : ℤ × ι ≃ ℤ × ι :=
    { toFun := fun p => (-p.1, p.2)
      invFun := fun p => (-p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← finsum_comp_equiv sh]
  refine Eq.trans (finsum_congr fun p => ?_) (key.trans ?_)
  · change (((-p.1).negOnePow : ℤ) * (finrank R (Grid.cyclesModBoundaries δ
      (Finsupp.supported R R {x | M x = -p.1 ∧ A x = p.2})
      (Finsupp.supported R R {x | M x = -p.1 + 1 ∧ A x = p.2})) : ℤ)) • w p.2 = _
    rw [Int.negOnePow_neg,
      show P (p.1 - 1) p.2 = Finsupp.supported R R {x | M x = -p.1 + 1 ∧ A x = p.2} by
        rw [hP]; simp only; rw [neg_sub, sub_eq_neg_add]]
  · have h2 := EulerPoincare.finsum_card_fiber_smul (fun x : G => (-M x, A x))
      (fun p : ℤ × ι => (p.1.negOnePow : ℤ) • w p.2)
    refine Eq.trans (finsum_congr fun p => ?_) (h2.trans ?_)
    · rw [hrank, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]
    · rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Int.negOnePow_neg]

/-- **The graded Euler characteristic** of the homology is the signed count of the generators. -/
theorem gradedEulerChar_cyclesModBoundaries {A : G → ℤ} (hδ : δ ∘ₗ δ = 0)
    (hdeg : ∀ m s, ∀ c ∈ Finsupp.supported R R {x | M x = m + 1 ∧ A x = s},
      δ c ∈ Finsupp.supported R R {x | M x = m ∧ A x = s}) :
    gradedEulerChar R (fun m s : ℤ => Grid.cyclesModBoundaries δ
        (Finsupp.supported R R {x | M x = m ∧ A x = s})
        (Finsupp.supported R R {x | M x = m + 1 ∧ A x = s})) =
      IsKnotFilteredComplex.eulerSum M A :=
  (finsum_congr fun p => by rw [smul_single, smul_eq_mul, mul_one]).trans
    (finsum_finrank_cyclesModBoundaries hδ hdeg fun j : ℤ => (single j (1 : ℤ) :
      AddMonoidAlgebra ℤ ℤ))

end FurtherNotions.KnotFloer
