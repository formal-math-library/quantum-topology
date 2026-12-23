import Canon.Lemmas.Quantum.NLTS.Expander.Mixing
import Canon.Published.Expander.SecondEigenvalue

/-!
# Spectral expansion of Cayley graphs in two versions

A family `A` of elements of a finite group gives a Cayley graph, in which each element `x` has the
neighbours `A a * x`. The condition `NLTS.Expander.Contracts` says that the averages over the
neighbours of a function with sum zero are smaller than the function by a factor `c`. This is a
bound for the second eigenvalue `Published.Expander.secondEigenvalue` of the graph.

## Main results

* `Published.Links.SpectralExpansion.contracts_iff`: the condition for a factor `c` says that the
  second eigenvalue is at most `|c|` times the degree.
-/

open Finset Matrix NLTS.Expander Published.Expander

namespace Published.Links.SpectralExpansion

variable {G ι : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype ι]

/-- The adjacency matrix of a Cayley graph adds up the values of a function at the neighbours. -/
theorem cayleyMatrix_mulVec (A : ι → G) (f : G → ℝ) (x : G) :
    (cayleyMatrix A *ᵥ f) x = ∑ a, f (A a * x) := by
  simp only [cayleyMatrix, mulVec, dotProduct, of_apply, natCast_card_filter, sum_mul, ite_mul,
    one_mul, zero_mul]
  rw [sum_comm]
  simp

/-- **Spectral expansion.** The averages over a family `A` of elements of a finite group contract
the functions with sum zero by a factor `c`, in the sense of `NLTS.Expander.Contracts`, exactly when
the second eigenvalue `Published.Expander.secondEigenvalue` of the Cayley graph of the family is at
most `|c|` times the number of members of the family. -/
theorem contracts_iff (A : ι → G) (c : ℝ) :
    Contracts A c ↔ secondEigenvalue (cayleyMatrix A) ≤ |c| * Fintype.card ι := by
  have key (f : EuclideanSpace ℝ G) :
      ‖toEuclideanCLM (𝕜 := ℝ) (cayleyMatrix A) f‖ ≤ |c| * Fintype.card ι * ‖f‖ ↔
        ∑ x, (∑ a, f (A a * x)) ^ 2 ≤ c ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow, sq_abs,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [← cayleyMatrix_mulVec]
    rfl
  have hmem (f : EuclideanSpace ℝ G) :
      f ∈ (ℝ ∙ WithLp.toLp 2 (1 : G → ℝ))ᗮ ↔ ∑ x, f x = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    simp
  rw [secondEigenvalue, ContinuousLinearMap.opNorm_le_iff (by positivity)]
  exact ⟨fun h f => (key f).2 (h f ((hmem f).1 f.2)),
    fun h f hf => (key (WithLp.toLp 2 f)).1 (h ⟨WithLp.toLp 2 f, (hmem _).2 hf⟩)⟩

end Published.Links.SpectralExpansion
