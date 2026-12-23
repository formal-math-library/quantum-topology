/-
A space of endomorphisms that contains all maps through a second space is everything.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Endomorphisms that factor through a second space

Let `U` be a set of linear maps `H → V` and `L` a set of linear maps `V → H`.  If a space of
endomorphisms of `V` contains all composites `u ∘ Z ∘ l` with an endomorphism `Z` of `H`, and the
identity of `V` is a sum of multiples of composites `u ∘ l`, then it contains every endomorphism
`E`: write `E` as `id ∘ E ∘ id`.

## Main results

* `FurtherNotions.PointAction.eq_top_of_id_mem_span`: the space is everything.
-/

open Set

namespace FurtherNotions.PointAction

variable {K V H : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]

/-- **Endomorphisms that factor.**  A space of endomorphisms which contains all composites through a
second space, of maps which make up the identity, is everything. -/
theorem eq_top_of_id_mem_span {R : Submodule K (Module.End K V)} {U : Set (H →ₗ[K] V)}
    {L : Set (V →ₗ[K] H)} (h : ∀ u ∈ U, ∀ l ∈ L, ∀ Z : Module.End K H, u ∘ₗ Z ∘ₗ l ∈ R)
    (hid : LinearMap.id ∈ Submodule.span K (image2 (fun u l => u ∘ₗ l) U L)) : R = ⊤ := by
  have key : ∀ E : Module.End K V, ∀ x ∈ Submodule.span K (image2 (fun u l => u ∘ₗ l) U L),
      ∀ y ∈ Submodule.span K (image2 (fun u l => u ∘ₗ l) U L), x ∘ₗ E ∘ₗ y ∈ R := by
    intro E x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨u, hu, l, -, rfl⟩ := hx
      obtain ⟨u', -, l', hl', rfl⟩ := hy
      exact h u hu l' hl' (l ∘ₗ E ∘ₗ u')
    | zero_left y _ => simp
    | zero_right x _ => simp
    | add_left x x' y _ _ _ h1 h2 => simpa only [LinearMap.add_comp] using R.add_mem h1 h2
    | add_right x y y' _ _ _ h1 h2 => simpa only [LinearMap.comp_add] using R.add_mem h1 h2
    | smul_left c x y _ _ h1 => simpa only [LinearMap.smul_comp] using R.smul_mem c h1
    | smul_right c x y _ _ h1 => simpa only [LinearMap.comp_smul] using R.smul_mem c h1
  exact eq_top_iff.2 fun E _ => key E _ hid _ hid

end FurtherNotions.PointAction
