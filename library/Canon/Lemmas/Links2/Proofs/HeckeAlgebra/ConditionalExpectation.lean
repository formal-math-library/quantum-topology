import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Basic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.HeckeAlgebra.MarkovTrace
import Canon.Published2.HeckeTower.ConditionalExpectation

/-!
# The conditional expectations of the two towers of Hecke algebras

The proofs define the conditional expectation `Canon.HeckeAlgebra.condExp a b τ n` from the Hecke
algebra on `n + 1` strands to the one on `n` strands by coordinates.  The official one is the only
linear map with two properties, and the map of the proofs has them.
-/

namespace Published2.Links.HeckeAlgebra

open Canon.HeckeAlgebra (condExp condExp_mul_gen_mul condExp_ofLE gen)
open HeckeTower

variable {R : Type*} [CommRing R] {a b : R} (z : R)

/-- **The conditional expectations agree** for all rings, parameters and numbers of strands, through
the isomorphisms of the Hecke algebras that keep the generators. -/
theorem algEquiv_condExp (n : ℕ) (x : Canon.HeckeAlgebra a b (n + 1)) :
    algEquiv a b n (condExp a b z n x) =
      conditionalExpectation a b z n (algEquiv a b (n + 1) x) := by
  have key : (algEquiv a b n).toLinearMap ∘ₗ condExp a b z n ∘ₗ
      (algEquiv a b (n + 1)).symm.toLinearMap = conditionalExpectation a b z n := by
    refine (existsUnique_conditionalExpectation a b z n).unique ⟨fun x => ?_, fun x y i hi => ?_⟩
      (Classical.choose_spec (existsUnique_conditionalExpectation a b z n).exists)
    · simp [algEquiv_symm_incl, condExp_ofLE]
    · obtain ⟨i, hi'⟩ := i
      obtain rfl : n = i + 1 := hi.symm
      have h : (algEquiv a b (i + 2)).symm (HeckeAlgebraB.T a b ⟨i, hi'⟩) = gen a b (i + 2) i :=
        (algEquiv_symm_T _).trans (Canon.HeckeAlgebra.T_eq_gen _)
      simp [algEquiv_symm_incl, h, condExp_mul_gen_mul]
  simpa using DFunLike.congr_fun key (algEquiv a b (n + 1) x)

end Published2.Links.HeckeAlgebra
