/-
Ascending walks in a graph sorted by levels are the paths of its Bratteli diagram.
-/
import Canon.Lemmas.Links2.Bratteli.Dimension
import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.LevelGraph
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Ascending walks in a graph sorted by levels

A graph sorted by levels, `Canon.Subfactor.IndexGap.LevelGraph`, is a Bratteli diagram: its vertices
of level `n` form the level `n` of the diagram, with the same edges up to the next level. The number
of ascending walks to a vertex is the official number of ascending paths, and the rank of a level is
the dimension of the algebra of this level in each tower of algebras with this Bratteli diagram.

## Main results

* `Published2.Links.LevelGraph.exists_diagram`: the Bratteli diagram of a graph sorted by levels.
* `Published2.Links.LevelGraph.pathCount_eq`: the numbers of ascending paths.
* `Published2.Links.LevelGraph.finrank_eq`: the dimensions of the levels.
-/

open Canon.Subfactor.IndexGap Published2.Bratteli

namespace Published2.Links.LevelGraph

universe u

variable {δ : ℝ} (G : Canon.Subfactor.IndexGap.LevelGraph.{u} δ)

/-- The vertices of all levels and the edges between neighbouring levels form a Bratteli diagram. -/
theorem exists_diagram : ∃ (V : ℕ → Set (Σ k, G.V k)) (mult : (Σ k, G.V k) → (Σ k, G.V k) → ℕ)
    (e : ∀ k, G.V k ≃ V k), ∀ k x y, mult (e k x) (e (k + 1) y) = G.edge k x y := by
  classical
  exact ⟨fun k ↦ Set.range (Sigma.mk k),
    fun x y ↦ if h : y.1 = x.1 + 1 then G.edge x.1 x.2 (h ▸ y.2) else 0,
    fun k ↦ Equiv.ofInjective _ sigma_mk_injective, fun _ _ _ ↦ dif_pos rfl⟩

variable {ι : Type*} {V : ℕ → Set ι} {mult : ι → ι → ℕ} (e : ∀ k, G.V k ≃ V k)

/-- Sums over the vertices of a level. -/
theorem finsum_eq_sum {n : ℕ} {f : ι → ℕ} (hf : ∀ x ∉ V n, f x = 0) :
    ∑ᶠ x, f x = ∑ x : G.V n, f (e n x) := by
  let i : G.V n ↪ ι := ⟨fun x ↦ e n x, Subtype.val_injective.comp (e n).injective⟩
  rw [finsum_eq_sum_of_support_subset f (s := Finset.univ.map i), Finset.sum_map]
  · rfl
  · intro x hx
    have hV : x ∈ V n := by_contra fun h ↦ hx (hf x h)
    simpa [i] using ⟨(e n).symm ⟨x, hV⟩, by simp⟩

/-- No path ends outside the level. -/
theorem pathCount_eq_zero (n : ℕ) {x : ι} (hx : x ∉ V n) : pathCount V mult n x = 0 := by
  cases n <;> simp [pathCount, hx]

variable (he : ∀ k x y, mult (e k x) (e (k + 1) y) = G.edge k x y)
include he

/-- **Ascending walks are the paths of the Bratteli diagram.** -/
theorem pathCount_eq : ∀ n (x : G.V n), pathCount V mult n (e n x) = G.first n x
  | 0, x => by simp [pathCount, G.first_zero]
  | n + 1, y => by
    rw [pathCount, Set.indicator_of_mem (e (n + 1) y).2,
      finsum_eq_sum G e fun x hx ↦ by rw [pathCount_eq_zero n hx, zero_mul], G.first_succ]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [pathCount_eq n x, he, mul_comm]

/-- **The rank of a level is the dimension of the algebra of this level** in a tower that starts
with the scalars and has this Bratteli diagram. -/
theorem finrank_eq {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B] {A : ℕ → Subalgebra ℂ B}
    (h : Subfactor.IsBratteliDiagram A V mult) (h0 : A 0 = ⊥) (n : ℕ) :
    Module.finrank ℂ (A n) = G.rank n := by
  rw [finrank_eq_finsum_sq h h0,
    finsum_eq_sum G e fun x hx ↦ by rw [pathCount_eq_zero n hx, zero_pow two_ne_zero]]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [pathCount_eq G e he]

end Published2.Links.LevelGraph
