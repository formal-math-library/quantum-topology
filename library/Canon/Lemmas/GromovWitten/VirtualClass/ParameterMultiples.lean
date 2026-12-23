/-
The equivariant classes that are zero on the space are the multiples of the parameter.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic
import Canon.Lemmas.GromovWitten.VirtualClass.Parameter

/-!
# The multiples of the parameter

A space with an action of the multiplicative group is a part of its homotopy quotient, so its
equivariant classes restrict to ordinary ones.  Those that restrict to zero are the multiples of the
parameter.

## Main results

* `GromovWitten.pullback_atBasic_eq_zero_iff`: the classes that restrict to zero.
-/

open AlgebraicTopology Polynomial StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]

/-- A class of the homotopy quotient is zero on the space when it is zero on the product with the
sequences. -/
theorem map_atBasic_eq_zero_iff {n : ℕ} {a : singularCohomologyB ℂ (HomotopyQuotient Unit P) ℂ n} :
    singularCohomologyB.map ℂ ℂ n (atBasic P) a = 0 ↔
      singularCohomologyB.map ℂ ℂ n (toHomotopyQuotient (ι := Unit) (P := P)) a = 0 := by
  rw [atBasic, ← singularCohomologyB.map_map]
  obtain ⟨b, hb⟩ := (bijective_map_fst (ι := Unit) (P := P) ℂ n).2
    (singularCohomologyB.map ℂ ℂ n toHomotopyQuotient a)
  rw [← hb, singularCohomologyB.map_map, map_eq_zero_iff _ (bijective_map_fst ℂ n).1]
  exact Eq.congr_left (LinearMap.congr_fun (singularCohomologyB.map_id ℂ ℂ n) b)

variable [ContinuousSMul (Unit → ℂˣ) P]

variable (P) in
/-- The parameter is zero on the space. -/
theorem pullback_atBasic_borelParameter :
    ComplexCohomology.pullback (atBasic P) (borelParameter P) = 0 := by
  let f : C(P, Still Unit) := ⟨fun _ => (), continuous_const⟩
  have h := pullback_atBasic_ofPolynomial (B := Unit) X
  rw [ofPolynomial_X, coeff_X_zero] at h
  rw [← pullback_borelParameter f fun _ _ => rfl]
  exact (singularCohomologyRingMap_map ..).trans ((singularCohomologyRingMap_map ℂ
    (atBasic (Still Unit)) f _).symm.trans ((congrArg _ h).trans (map_zero _)))

/-- **The classes that are zero on the space** are the multiples of the parameter. -/
theorem pullback_atBasic_eq_zero_iff {x : ComplexCohomology (HomotopyQuotient Unit P)} :
    ComplexCohomology.pullback (atBasic P) x = 0 ↔ ∃ y, y * borelParameter P = x := by
  obtain ⟨h1, h2, -⟩ := gysin_toHomotopyQuotient P
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => by
    rw [← hy, map_mul, pullback_atBasic_borelParameter, mul_zero]⟩
  have hn (n : ℕ) : ∃ y, y * borelParameter P = ComplexCohomology.of n (x n) := by
    have h := map_atBasic_eq_zero_iff.1 ((StableMappingClass.ComplexCohomology.pullback_apply _ _
      n).symm.trans (congrArg (· n) hx))
    obtain hn | hn := lt_or_ge n 2
    · exact ⟨0, by rw [h1 n hn (h.trans (map_zero _).symm), map_zero, zero_mul]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨a, ha⟩ := (h2 m _).1 h
      exact ⟨ComplexCohomology.of m a, (of_mul_of_eq a _).trans (congrArg _ ha)⟩
  choose y hy using hn
  classical
  refine ⟨∑ n ∈ DFinsupp.support x, y n, ?_⟩
  rw [Finset.sum_mul]
  simp only [hy]
  exact DirectSum.sum_support_of x

end GromovWitten
