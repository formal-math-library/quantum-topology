import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Open handles inside open handles

The diffeomorphism of a Euclidean space with its open unit ball squeezes one factor of an open
handle `V × W`.  A change of an embedding of the squeezed handle that has compact support is a
change of the embedding of the whole handle.

## Main statements

* `Published2.OpenHandle.isLocalDiffeomorph_prodMap_univUnitBall`,
  `Published2.OpenHandle.isLocalDiffeomorph_univUnitBall_prodMap`: squeezing one factor is a local
  diffeomorphism.
* `Published2.OpenHandle.exists_isOpenEmbedding_comp_eq`: the change of the whole embedding.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.OpenHandle

section UnitBall

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- The diffeomorphism of a Euclidean space with its open unit ball is a local diffeomorphism of the
space. -/
theorem isLocalDiffeomorph_univUnitBall :
    IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (OpenPartialHomeomorph.univUnitBall : V → V) := fun _ =>
  Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn OpenPartialHomeomorph.univUnitBall
    OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn trivial

/-- Squeezing the second factor is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_univUnitBall :
    IsLocalDiffeomorph 𝓘(ℝ, V × W) 𝓘(ℝ, V × W) ∞
      (Prod.map id OpenPartialHomeomorph.univUnitBall : V × W → V × W) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (Diffeomorph.refl 𝓘(ℝ, V) V ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_univUnitBall

/-- Squeezing the first factor is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univUnitBall_prodMap :
    IsLocalDiffeomorph 𝓘(ℝ, V × W) 𝓘(ℝ, V × W) ∞
      (Prod.map OpenPartialHomeomorph.univUnitBall id : V × W → V × W) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact isLocalDiffeomorph_univUnitBall.prodMap (Diffeomorph.refl 𝓘(ℝ, W) W ∞).isLocalDiffeomorph

end UnitBall

/-- Let `f` be an open embedding of `X`, and `i` one of `Y` in `X`.  An open embedding `g` of `Y`
with the image of `f ∘ i` that agrees with `f ∘ i` outside a compact set comes from an open
embedding of `X` with the image of `f` that agrees with `f` outside a compact set. -/
theorem exists_isOpenEmbedding_comp_eq {X Y M : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [TopologicalSpace M] {f : X → M} (hf : IsOpenEmbedding f) {i : Y → X}
    (hi : IsOpenEmbedding i) {g : Y → M} (hg : IsOpenEmbedding g) (hr : range g = range (f ∘ i))
    {K : Set Y} (hK : IsCompact K) (hgf : EqOn g (f ∘ i) Kᶜ) :
    ∃ F : X → M, IsOpenEmbedding F ∧ range F = range f ∧ EqOn F f (i '' K)ᶜ ∧ F ∘ i = g := by
  let F := Function.extend i g f
  have hFi : ∀ y, F (i y) = g y := hi.injective.extend_apply g f
  have hFf : EqOn F f (i '' K)ᶜ := fun x hx => by
    by_cases h : ∃ y, i y = x
    · obtain ⟨y, rfl⟩ := h
      exact (hFi y).trans (hgf fun hy => hx (mem_image_of_mem i hy))
    · exact Function.extend_apply' _ _ _ h
  have hF : ∀ x, map F (𝓝 x) = 𝓝 (F x) := fun x => by
    by_cases h : ∃ y, i y = x
    · obtain ⟨y, rfl⟩ := h
      rw [← hi.map_nhds_eq, map_map, hFi, ← hg.map_nhds_eq]
      exact congrArg (map · (𝓝 y)) (funext hFi)
    · have hx : x ∈ (i '' K)ᶜ := fun ⟨y, _, hy⟩ => h ⟨y, hy⟩
      rw [hFf hx, ← hf.map_nhds_eq]
      exact map_congr (eventually_of_mem
        ((hK.image hi.continuous).isClosed.isOpen_compl.mem_nhds hx) hFf)
  have hFg : ∀ {x y}, F x = g y → x = i y := fun {x y} h => by
    by_cases hx : ∃ z, i z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hg.injective ((hFi z).symm.trans h)]
    · obtain ⟨z, hz⟩ : g y ∈ range (f ∘ i) := hr ▸ mem_range_self y
      exact absurd ⟨z, hf.injective (hz.trans (h.symm.trans (Function.extend_apply' _ _ _ hx)))⟩ hx
  have hinj : Function.Injective F := fun x z hxz => by
    by_cases hz : ∃ y, i y = z
    · obtain ⟨y, rfl⟩ := hz
      exact hFg (hxz.trans (hFi y))
    · by_cases hx : ∃ y, i y = x
      · obtain ⟨y, rfl⟩ := hx
        exact (hFg (hxz.symm.trans (hFi y))).symm
      · exact hf.injective ((Function.extend_apply' _ _ _ hx).symm.trans
          (hxz.trans (Function.extend_apply' _ _ _ hz)))
  refine ⟨F, .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x => (hF x).le)
    hinj (isOpenMap_iff_nhds_le.2 fun x => (hF x).ge), ?_, hFf, funext hFi⟩
  rw [range_extend hi.injective, hr, range_comp, ← image_union, union_compl_self, image_univ]

end Published2.OpenHandle
