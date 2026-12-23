/-
The crossings of the shadow of a framed link.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Published2.LinkProjection.Crossings

/-!
# Two notions of the crossings of a framed link

`Canon.FramedLink.shadowCrossings` is the set of the points under two distinct points of a family of
closed curves with a vector field along them.  `Published2.LinkProjection.crossings` is the set of
the crossing points of the projection of a link, given as a set of points.  Both agree, for the
union of the curves and for the union of the centre lines of any bands that sweep out a framed link
along them.

## Main results

* `Published2.Links.FramedLink.shadowCrossings_eq`: the crossings of the union of the curves.
* `Published2.Links.FramedLink.shadowCrossings_eq_of_bands`: the crossings of the centre lines of
  bands along the curves.
* `Published2.Links.FramedLink.eq_shadowCrossings_iff`: the crossings of a family of curves are
  those of the centre lines of a framed link that thickens it.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.FramedLink

open _root_.Skein LinkProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*}

/-- **The two notions of the crossings agree**: the crossings of a family of curves with a vector
field are the crossing points of the projection of the union of the curves. -/
theorem shadowCrossings_eq (L : Canon.FramedLink I M) (p : M → F) :
    L.shadowCrossings p = crossings p L.image :=
  rfl

/-- If the bands `b` have the curves of `L` as their centre lines and leave them along the vector
field of `L`, then the crossings of `L` are those of the centre lines of the bands. -/
theorem shadowCrossings_eq_of_bands {L : Canon.FramedLink I M}
    {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t)
    (p : M → F) : L.shadowCrossings p = crossings p (⋃ i, range fun s => b i (s, 0)) := by
  rw [shadowCrossings_eq]
  congr 1
  ext x
  simp only [Canon.FramedLink.mem_image_iff, mem_iUnion, mem_range]
  exact exists₂_congr fun i t =>
    (congrArg (fun v : TangentBundle I M => v.proj = x) (hb i t).symm).to_iff

/-- **The crossings of a family of curves as those of a framed link.**  In a Hausdorff manifold
without boundary, a set is the set of the crossings of `L` exactly when it is the set of the
crossings of the centre lines of a framed link that thickens `L`. -/
theorem eq_shadowCrossings_iff [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {L : Canon.FramedLink I M} {p : M → F} {S : Set F} :
    S = L.shadowCrossings p ↔ ∃ b : Fin L.numComponents → ℝ × ℝ → M, IsBandFamily I b ∧
      (∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t) ∧
      S = crossings p (⋃ i, range fun s => b i (s, 0)) := by
  constructor
  · rintro rfl
    obtain ⟨-, b, hb, -, hL⟩ := exists_thickens L
    exact ⟨b, hb, hL, shadowCrossings_eq_of_bands hL p⟩
  · rintro ⟨b, -, hL, rfl⟩
    exact (shadowCrossings_eq_of_bands hL p).symm

end Published2.Links.FramedLink
