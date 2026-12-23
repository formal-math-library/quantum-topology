/-
The shadow of one component of a framed link.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Definition

/-!
# The shadow of a component

`Canon.FramedLink.shadowRange` is the set of the points under one curve of a family of closed curves
with a vector field along them.  For a framed link that thickens the family of curves this is the
set of the points under the centre line of one of the bands that sweep out the link.

## Main results

* `Published2.Links.FramedLink.shadowRange_eq`: the shadow in terms of the bands.
* `Published2.Links.FramedLink.eq_shadowRange_iff`: the shadow of a curve is the set of the points
  under the corresponding component of a framed link that thickens the family of curves.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.FramedLink

open _root_.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*}

/-- If the bands `b` have the curves of `L` as their centre lines and leave them along the vector
field of `L`, then the shadow of the `i`-th curve of `L` under a map `p` is the set of the points
under the centre line of the `i`-th band. -/
theorem shadowRange_eq {L : Canon.FramedLink I M}
    {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t)
    (p : M → F) (i : Fin L.numComponents) : L.shadowRange p i = range fun s => p (b i (s, 0)) :=
  congrArg range (funext fun t => congrArg (fun v : TangentBundle I M => p v.proj) (hb i t).symm)

/-- **The shadow of a curve as the shadow of a component.**  In a Hausdorff manifold without
boundary, a set is the shadow of the `i`-th curve of `L` exactly when it is the shadow of the `i`-th
component of a framed link that thickens `L`. -/
theorem eq_shadowRange_iff [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {L : Canon.FramedLink I M} {p : M → F} {i : Fin L.numComponents} {S : Set F} :
    S = L.shadowRange p i ↔ ∃ b : Fin L.numComponents → ℝ × ℝ → M, IsBandFamily I b ∧
      (∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t) ∧
      S = range fun s => p (b i (s, 0)) := by
  constructor
  · rintro rfl
    obtain ⟨-, b, hb, -, hL⟩ := exists_thickens L
    exact ⟨b, hb, hL, shadowRange_eq hL p i⟩
  · rintro ⟨b, -, hL, rfl⟩
    exact (shadowRange_eq hL p i).symm

end Published2.Links.FramedLink
