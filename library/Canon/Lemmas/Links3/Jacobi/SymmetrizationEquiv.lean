import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Forest.PBWFiltration

/-!
# The symmetrization map along a list of colours is a graded bijection

When no site carries link relations, the symmetrization map along a list of colours is a bijection
of the spaces of Jacobi diagrams and carries the part of each degree onto the part of the same
degree. So, applied to every term, it carries the series of the one space onto those of the other.

## Main results

* `Published3.symmetrization_bijective`: the map is a bijection.
* `Published3.map_degreePart_symmetrization`: it carries each graded part onto a graded part.
* `Published3.map_space_piCongrRight`: isomorphisms that carry the pieces of one graded space onto
  those of another, applied to the terms, carry the completion of the one onto that of the other.
-/

namespace Published3

open Jacobi TangleSpace TangleDiagram

section diagrams

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {l : List S}
  {κ κ' : S → SiteKind} (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t)

/-- The symmetrization map along a list of colours is a bijection when no site carries link
relations. -/
theorem symmetrization_bijective (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    Function.Bijective (symmetrization k l κ κ' hl h hκ) :=
  (Jacobi.symmetrizationEquiv k l κ κ' hl h hκ hno).bijective

/-- The symmetrization map along a list of colours carries an element of degree `n` to an element
of degree `n`. -/
theorem symmetrization_mem_degreePart (n : ℕ) (x : TangleSpace k κ)
    (hx : x ∈ degreePart k κ n) : symmetrization k l κ κ' hl h hκ x ∈ degreePart k κ' n :=
  symmetrization_mem_span hl h hκ (P := fun D => D.degree = n) (fun _ _ _ hD _ => hD) hx

/-- The symmetrization map along a list of colours carries the part of degree `n` onto the part of
degree `n` when no site carries link relations. -/
theorem map_degreePart_symmetrization (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) (n : ℕ) :
    (degreePart k κ n).map (symmetrization k l κ κ' hl h hκ) = degreePart k κ' n := by
  have hb := symmetrization_bijective (k := k) hl h hκ hno
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr
    (symmetrization_mem_degreePart hl h hκ n)) fun y hy => ?_
  obtain ⟨x, rfl⟩ := hb.2 y
  exact ⟨x, mem_degreePart_of_map_mem _ (symmetrization_mem_degreePart hl h hκ) hb.1 hy, rfl⟩

end diagrams

/-- Let `e d`, for every degree `d`, be an isomorphism of two graded spaces that carries the piece
of degree `d` of the one onto that of the other. Then these isomorphisms, applied to the terms of
the series, carry the graded completion of the one space onto the graded completion of the other. -/
theorem map_space_piCongrRight {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (e : ℕ → V ≃ₗ[K] W) {ℳ : ℕ → Submodule K V}
    {𝒩 : ℕ → Submodule K W} (he : ∀ d, (ℳ d).map (e d : V →ₗ[K] W) = 𝒩 d) :
    (GradedCompletion.space ℳ).map
        ((LinearEquiv.piCongrRight e : (ℕ → V) ≃ₗ[K] (ℕ → W)) : (ℕ → V) →ₗ[K] (ℕ → W)) =
      GradedCompletion.space 𝒩 := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩ d
    exact he d ▸ ⟨v d, hv d, rfl⟩
  · intro hw
    choose v hv hvw using fun d => (he d ▸ hw d : w d ∈ (ℳ d).map (e d : V →ₗ[K] W))
    exact ⟨v, hv, funext hvw⟩

end Published3
