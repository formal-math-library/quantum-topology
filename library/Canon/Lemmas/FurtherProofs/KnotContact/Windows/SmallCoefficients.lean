/-
Small maps see the constant and the linear coefficients of a differential.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.WordCoefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.SmallMaps

/-!
# Small maps and coefficients

A map to the dual numbers with small values on the generators sees the constant coefficient of an
element and those of its letters.  So some generators of degree one are counted if a map of the
coefficients removes all constants of the differentials, and the coefficients of these generators.

## Main result

* `KnotContact.Windows.card_le_of_wordCoeff`: the bound.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA
open scoped DualNumber

variable {S X Y : Type*} [CommRing S] [Algebra Coefficient S]

/-- **Small maps see constants and letters.** -/
theorem smallMap_eq [Fintype X] (v : X → S) (p : FreeAlgebra Coefficient X) :
    smallMap Coefficient v p = algebraMap S S[ε] (algebraMap Coefficient S (wordCoeff [] p)) +
      (∑ x, algebraMap Coefficient S (wordCoeff [x] p) * v x) • ε := by
  classical
  have hp := (FreeAlgebra.basisFreeMonoid Coefficient X).mem_span p
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
    simp only [wordCoeff_prod]
    rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
    · simp
    · simp [apply_ite (algebraMap Coefficient S)]
    · have h : (ε : S[ε]) * ε = 0 := DualNumber.eps_mul_eps
      simp [← mul_assoc, h]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, ha, hb, add_mul, Finset.sum_add_distrib, add_smul]
    abel
  | smul r a _ ha =>
    simp only [map_smul, ha, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    rw [smul_add, Algebra.smul_def, Algebra.smul_def, mul_smul, Algebra.smul_def (algebraMap _ _ r)]
    rfl

variable [Finite X] [Finite Y] {deg : X → ℕ} {d : X → FreeAlgebra Coefficient X} {deg' : Y → ℕ}
  {d' : Y → FreeAlgebra Coefficient Y}

/-- **Coefficients count generators.**  If a map of the coefficients removes the constants of the
differentials and the coefficients of some generators `C` of degree one, then a stable tame
isomorphic algebra has enough generators of degree one. -/
theorem card_le_of_wordCoeff [Nontrivial S] (h : IsStableTameIsomorphic deg d deg' d') {C : Set X}
    (hC : ∀ x ∈ C, deg x = 1) (h0 : ∀ x, algebraMap Coefficient S (wordCoeff [] (d x)) = 0)
    (h1 : ∀ x, ∀ y ∈ C, algebraMap Coefficient S (wordCoeff [y] (d x)) = 0) :
    Nat.card C + Nat.card {y // deg' y = 0} ≤
      Nat.card {y // deg' y = 1} + Nat.card {x // deg x = 0} := by
  have := Fintype.ofFinite X
  refine card_le_of_smallMap (S := S) h hC fun v hv x => ?_
  rw [smallMap_eq, h0, map_zero, zero_add, Finset.sum_eq_zero fun y _ => ?_, zero_smul]
  by_cases hy : y ∈ C
  · rw [h1 x y hy, zero_mul]
  · rw [hv y hy, mul_zero]

end KnotContact.Windows

end
