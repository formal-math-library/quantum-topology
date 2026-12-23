import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Bases of a union

Four modules `M₀`, `M₁`, `M₂`, `M` are related as the homology groups of the intersection of two
open sets, of the two sets and of their union.  Vectors of `M₁` and of `M₂` which agree on the
common indices then give independent or spanning vectors of `M`.

## Main results

* `linearIndepOn_union_of_exact`, `top_le_span_union`.
-/

open Set

/-- A linear map sends a linear combination of vectors to the one of their images. -/
theorem LinearMap.map_linearCombination_of_mem_supported {R V N M : Type*} [Ring R]
    [AddCommGroup N] [AddCommGroup M] [Module R N] [Module R M] (g : N →ₗ[R] M) {S : Set V}
    {e' : V → N} {e : V → M} (h : ∀ p ∈ S, g (e' p) = e p) {l : V →₀ R}
    (hl : l ∈ Finsupp.supported R R S) :
    g (Finsupp.linearCombination R e' l) = Finsupp.linearCombination R e l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun p hp => by rw [map_smul, h p (hl hp)]

section Exact

variable {R V M₀ M₁ M₂ M : Type*} [Ring R] [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup M] [Module R M₀] [Module R M₁] [Module R M₂] [Module R M]
  {f₁ : M₀ →ₗ[R] M₁} {f₂ : M₀ →ₗ[R] M₂} {g₁ : M₁ →ₗ[R] M} {g₂ : M₂ →ₗ[R] M}

/-- **Independence of a union.**  Let `M₁` and `M₂` map to `M` in such a way that vectors with the
same image come from one vector of `M₀`.  Vectors `e p` of `M` with `p` in `S₁ ∪ S₂` are linearly
independent if they come from linearly independent vectors of `M₁` for `p` in `S₁` and of `M₂` for
`p` in `S₂` and, for `p` in `S₁ ∩ S₂`, from vectors which span `M₀`. -/
theorem linearIndepOn_union_of_exact
    (hex : ∀ a b, g₁ a = g₂ b → ∃ c, f₁ c = a ∧ f₂ c = b) {S₁ S₂ : Set V}
    {e₀ : V → M₀} {e₁ : V → M₁} {e₂ : V → M₂} {e : V → M}
    (h₀₁ : ∀ p ∈ S₁ ∩ S₂, f₁ (e₀ p) = e₁ p) (h₀₂ : ∀ p ∈ S₁ ∩ S₂, f₂ (e₀ p) = e₂ p)
    (h₁ : ∀ p ∈ S₁, g₁ (e₁ p) = e p) (h₂ : ∀ p ∈ S₂, g₂ (e₂ p) = e p)
    (hs₀ : ⊤ ≤ Submodule.span R (e₀ '' (S₁ ∩ S₂))) (hi₁ : LinearIndepOn R e₁ S₁)
    (hi₂ : LinearIndepOn R e₂ S₂) : LinearIndepOn R e (S₁ ∪ S₂) := by
  classical
  rw [linearIndepOn_iff] at hi₁ hi₂ ⊢
  intro l hl hl0
  obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ : ∃ l₁ ∈ Finsupp.supported R R S₁,
      ∃ l₂ ∈ Finsupp.supported R R S₂, l₁ + l₂ = l := by
    rw [Finsupp.supported_union] at hl
    exact Submodule.mem_sup.1 hl
  rw [map_add, ← g₁.map_linearCombination_of_mem_supported h₁ hl₁,
    ← g₂.map_linearCombination_of_mem_supported h₂ hl₂, add_eq_zero_iff_eq_neg, ← map_neg] at hl0
  obtain ⟨c, hc₁, hc₂⟩ := hex _ _ hl0
  obtain ⟨m, hm, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1
    (hs₀ (Submodule.mem_top (x := c)))
  have hm₁ := Finsupp.supported_mono (R := R) (M := R) (inter_subset_left : S₁ ∩ S₂ ⊆ S₁) hm
  have hm₂ := Finsupp.supported_mono (R := R) (M := R) (inter_subset_right : S₁ ∩ S₂ ⊆ S₂) hm
  rw [f₁.map_linearCombination_of_mem_supported h₀₁ hm] at hc₁
  rw [f₂.map_linearCombination_of_mem_supported h₀₂ hm] at hc₂
  have e₁' := hi₁ (m - l₁) (Submodule.sub_mem _ hm₁ hl₁) (by rw [map_sub, hc₁, sub_self])
  have e₂' := hi₂ (m + l₂) (Submodule.add_mem _ hm₂ hl₂) (by rw [map_add, hc₂, neg_add_cancel])
  rw [← sub_eq_zero.1 e₁', e₂']

/-- **Span of a union.**  If every vector of `M` is a sum of images of vectors of `M₁` and of `M₂`,
the images of two spanning families span `M`. -/
theorem top_le_span_union (hs : ∀ m, ∃ a b, m = g₁ a + g₂ b) {S₁ S₂ : Set V}
    {e₁ : V → M₁} {e₂ : V → M₂} {e : V → M}
    (h₁ : ∀ p ∈ S₁, g₁ (e₁ p) = e p) (h₂ : ∀ p ∈ S₂, g₂ (e₂ p) = e p)
    (hs₁ : ⊤ ≤ Submodule.span R (e₁ '' S₁)) (hs₂ : ⊤ ≤ Submodule.span R (e₂ '' S₂)) :
    ⊤ ≤ Submodule.span R (e '' (S₁ ∪ S₂)) := by
  intro m _
  obtain ⟨a, b, rfl⟩ := hs m
  rw [image_union, Submodule.span_union]
  refine Submodule.add_mem_sup ?_ ?_
  · have := Submodule.mem_map_of_mem (f := g₁) (hs₁ (Submodule.mem_top (x := a)))
    rwa [Submodule.map_span, image_image, image_congr h₁] at this
  · have := Submodule.mem_map_of_mem (f := g₂) (hs₂ (Submodule.mem_top (x := b)))
    rwa [Submodule.map_span, image_image, image_congr h₂] at this

end Exact
