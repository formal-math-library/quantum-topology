import Canon.Published2.LocalCoefficients.Map
import Canon.Published2.LocalCoefficients.Subspace

/-!
# Lemmas on maps of singular chains with local coefficients

The map of chains induced by a map of pairs `(X, A) → (Y, B)` carries the chains of `A` to chains of
`B`.
-/

universe u u' v w

open CategoryTheory

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u'}
  [TopologicalSpace Y] {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u', v, w} R Y}

/-- Every simplex of the image of a chain `c` is `f ∘ σ` for a simplex `σ` of `c`. -/
theorem exists_of_map_ne_zero {f : C(X, Y)} {φ : L ⟶ pullback f M} {n : ℕ} {c : Chain L n}
    {τ : C(stdSimplex ℝ (Fin (n + 1)), Y)} (h : map f φ n c τ ≠ 0) :
    ∃ σ, c σ ≠ 0 ∧ f.comp σ = τ := by
  classical
  by_contra! h'
  refine h ?_
  rw [← DFinsupp.sum_single (f := c), DFinsupp.sum, map_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  exact (congrArg (fun d : Chain M n => d τ) (map_single f φ σ (c σ))).trans
    (DFinsupp.single_eq_of_ne (h' σ (DFinsupp.mem_support_iff.1 hσ)).symm)

/-- A map of pairs carries the chains of the subspace to chains of the subspace. -/
theorem map_mem_chainsIn {f : C(X, Y)} (φ : L ⟶ pullback f M) {A : Set X} {B : Set Y}
    (h : Set.MapsTo f A B) {n : ℕ} {c : Chain L n} (hc : c ∈ chainsIn L A n) :
    map f φ n c ∈ chainsIn M B n := fun τ hτ => by
  obtain ⟨σ, hσ, rfl⟩ := exists_of_map_ne_zero hτ
  rintro _ ⟨x, rfl⟩
  exact h (hc σ hσ ⟨x, rfl⟩)

end Published2.LocalCoefficients
