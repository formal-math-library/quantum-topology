import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.DiscreteRightFibration

/-!
# The inclusion of the last vertex of `Δ[1]`

The inclusion `Δ[0] ⟶ Δ[1]` of the vertex `1` lifts against every horn inclusion
`Λ[n + 1, i] ⟶ Δ[n + 1]` with `i` not the last vertex, so it is a left fibration and an inner
fibration. It is not a right fibration, and it has no section: the vertex `0` is not in its
image.

* `InfinityCat.exists_lift_horn_stdSimplex_δ_zero`: the lifting against the horns `Λ[n + 1, i]`
  with `i < n + 1`.
* `InfinityCat.not_exists_section_stdSimplex_δ_zero`: there is no section.
* `InfinityCat.exists_section_of_isHomotopyEquivalence_restrict`: a map `q : X ⟶ T` through
  which `p : S ⟶ T` factors has a section as soon as the restriction along `p` of the sections
  of `q` has a homotopy inverse.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {S T X : SSet.{u}}

/-- If the restriction along `p : S ⟶ T` of the sections of `q : X ⟶ T` has a homotopy inverse
and `p` factors through `q`, then `q` has a section. -/
theorem exists_section_of_isHomotopyEquivalence_restrict {p : S ⟶ T} {q : X ⟶ T}
    (h : IsHomotopyEquivalence (mapOver.restrict p q)) (l : S ⟶ X) (hl : l ≫ q = p) :
    ∃ k : T ⟶ X, k ≫ q = 𝟙 T := by
  obtain ⟨g, -, -⟩ := h
  let b : (mapOver p q) _⦋0⦌ := ⟨fst _ _ ≫ l, by rw [Category.assoc, hl]⟩
  refine ⟨lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (g.app _ b).1, ?_⟩
  rw [Category.assoc, (g.app _ b).2, Category.comp_id, lift_fst]

/-- Every vertex of a simplex of `Δ[1]` in the image of the inclusion of the vertex `1` is the
vertex `1`. -/
theorem stdSimplex_δ_zero_app_apply {d : ℕ} (y : (Δ[0] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    ((stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌) y) j = 1 := by
  change Fin.succAbove 0 (y j) = 1
  have hy : (y j : Fin (0 + 1)) = 0 := Fin.ext (by omega)
  rw [hy]
  rfl

/-- The inclusion of the vertex `1` of `Δ[1]` has no section. -/
theorem not_exists_section_stdSimplex_δ_zero :
    ¬ ∃ k : (Δ[1] : SSet.{u}) ⟶ Δ[0], k ≫ stdSimplex.δ 0 = 𝟙 _ := by
  rintro ⟨k, hk⟩
  have h0 : (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 := rfl
  have h2 := (stdSimplex_δ_zero_app_apply
      (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) 0).symm.trans
    ((congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] =>
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) 0) hk).trans h0)
  exact absurd h2 (by decide)

/-- The inclusion of the vertex `1` of `Δ[1]` lifts against every horn inclusion
`Λ[n + 1, i] ⟶ Δ[n + 1]` with `i` not the last vertex: such a horn contains the vertex `0`, and
a simplex of `Δ[1]` whose vertex `0` is the vertex `1` is constant. -/
theorem exists_lift_horn_stdSimplex_δ_zero {n : ℕ} (i : Fin (n + 2)) (hi : i < Fin.last (n + 1))
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ Δ[0]) (τ : Δ[n + 1] ⟶ Δ[1])
    (h : σ₀ ≫ stdSimplex.δ 0 = Λ[n + 1, i].ι ≫ τ) :
    ∃ σ : Δ[n + 1] ⟶ Δ[0], Λ[n + 1, i].ι ≫ σ = σ₀ ∧ σ ≫ stdSimplex.δ 0 = τ := by
  refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  have key : (τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) 0 = 1 := by
    cases n with
    | zero =>
      have hi0 : i = 0 := by
        have hi' := Fin.lt_def.1 hi
        rw [Fin.val_last] at hi'
        exact Fin.ext (by simpa using hi')
      subst hi0
      have h' := congrArg (fun f : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] =>
        (f.app (op ⦋0⦌) hornZeroVertex) 0) h
      exact h'.symm.trans (stdSimplex_δ_zero_app_apply _ _)
    | succ m =>
      have h' := congrArg (fun f : (Λ[m + 2, i] : SSet.{u}) ⟶ Δ[1] =>
        (f.app (op ⦋0⦌) (hornVertex m i 0)) 0) h
      exact h'.symm.trans (stdSimplex_δ_zero_app_apply _ _)
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j => ?_
  have h1 : (SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[n + 1] : SSet.{u}) ≫
      stdSimplex.δ 0)) j = 1 := stdSimplex_δ_zero_app_apply _ j
  have h2 : (SSet.yonedaEquiv τ) 0 = 1 := by
    have hv := vertexOf_yonedaEquiv τ 0
    rw [← hv] at key
    exact key
  have h3 : (SSet.yonedaEquiv τ) 0 ≤ (SSet.yonedaEquiv τ) j :=
    (stdSimplex.asOrderHom (SSet.yonedaEquiv τ)).monotone (Fin.zero_le j)
  rw [h1]
  rw [h2] at h3
  exact (le_antisymm h3 (Fin.le_last _)).symm ▸ rfl

end InfinityCat
