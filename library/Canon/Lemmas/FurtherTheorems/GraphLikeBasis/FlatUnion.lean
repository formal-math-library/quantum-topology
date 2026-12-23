/-
Flat bands continued into a piece glued to a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatFramings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatGluing

/-!
# Flat bands continued into a glued piece

A planar handlebody with flat bands is glued to a bordism whose tangle is horizontal at level zero.
If no banded points are left, then the bands join to closed flat bands.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatFraming.union`
* `FurtherTheorems.GraphLikeBasis.IsFlatFraming.of_injective`: flat bands in a part of the surface.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- Where there are no banded points all framings are collared. -/
theorem isCollaredFraming_iff_of_strandCount_eq_zero {S : ExtendedSurface} {P : BandedPoints S}
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [T2Space X]
    [IsManifold (𝓡∂ (2 + 1)) ∞ X] (hP : P.strandCount = 0)
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {T K : Set X} :
    IsCollaredFraming P c T K ↔
      Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ (fun j t => c (halfLineMk 0, P.cable j t)) T K := by
  refine ⟨IsCollaredFraming.isRelFramingOf, fun ⟨_, n, m, b, a, hp, hT, hK⟩ =>
    ⟨n, m, b, a, 1, hp, hT, hK, one_pos, fun j => ?_⟩⟩
  obtain ⟨i, -⟩ := hp.exists_end_eq j true
  exact (Fin.cast hP i).elim0

variable {F ι : Type*} {E S T : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {D : ExtendedBordismB S T} {X : ExtendedBordismB E T}
  {j₁ : H.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : D.toBordismB.carrier → X.toBordismB.carrier} {κ : X.toBordismB.carrier → F × ℝ}

/-- **Flat bands continued at level zero.** -/
theorem IsFlatFraming.union {s : Finset ι} {Z : ι → Set F} {l : ι → ℝ} {C : Set F}
    {L K : Set H.toBordismB.carrier} (h : IsFlatFraming P H (κ ∘ j₁) s Z l C L K)
    (hg : IsGluing H.toBordismB D.toBordismB X.toBordismB j₁ j₂) {W M : Set D.toBordismB.carrier}
    (hW : IsCollaredFraming P D.toBordismB.inCollar W M) {B : Set F}
    (hM : (κ ∘ j₂) '' M = B ×ˢ {0}) (hW0 : (κ ∘ j₂) '' W ⊆ univ ×ˢ {0}) {Q : BandedPoints T}
    (hQ : Q.strandCount = 0) :
    IsFlatFraming Q X κ s Z l (C ∪ B) (j₁ '' L ∪ j₂ '' W) (j₁ '' K ∪ j₂ '' M) := by
  refine ⟨(isCollaredFraming_iff_of_strandCount_eq_zero hQ).2
    (h.framing.isRelFramingOf_union hg hW hQ _), ?_, ?_⟩
  · rw [image_union, ← image_comp, ← image_comp, h.curves, hM, union_prod, union_right_comm]
  · rw [image_union, ← image_comp, ← image_comp]
    exact union_subset h.levels (hW0.trans (prod_mono_right (by simp)))

/-- Flat bands in a larger surface are flat bands in the surface that contains them. -/
theorem IsFlatFraming.of_injective {F' : Type*} {i : F' → F} (hi : Injective i)
    {κ : H.toBordismB.carrier → F' × ℝ} {s : Finset ι} {Z : ι → Set F} {l : ι → ℝ} {C : Set F}
    {L K : Set H.toBordismB.carrier} (h : IsFlatFraming P H (Prod.map i id ∘ κ) s Z l C L K) :
    IsFlatFraming P H κ s (fun q => i ⁻¹' Z q) l (i ⁻¹' C) L K := by
  refine ⟨h.framing, ?_, ?_⟩
  · rw [← preimage_image_eq (κ '' K) (hi.prodMap injective_id), ← image_comp, h.curves]
    ext x
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact h.levels ⟨x, hx, rfl⟩

end FurtherTheorems.GraphLikeBasis
