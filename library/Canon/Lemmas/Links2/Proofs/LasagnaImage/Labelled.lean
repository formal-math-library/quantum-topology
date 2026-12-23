/-
The two forms of the image of a labelled lasagna filling under a diffeomorphism agree.
-/
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Published2.LasagnaImage.Labelled

/-!
# Labelled lasagna fillings carried by a diffeomorphism

The labelled fillings `Lasagna.LabelledFilling.push` of the proofs are the official images
`Published2.LasagnaImage.labelledFilling`, and the bijection `Lasagna.LabelledFilling.pushEquiv` is
the official one.

## Main results

* `Published2.Links.LasagnaImage.labelledFilling_push_eq`: the images.
* `Published2.Links.LasagnaImage.pushEquiv_eq`: the bijections.
-/

open scoped ContDiff Manifold

namespace Published2.Links.LasagnaImage

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type u}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {bd : Lasagna.OrientedFramedLink I W} {bd' : Lasagna.OrientedFramedLink I' W'}
  {R : Type w} [CommRing R] {N : ℕ} {A : Lasagna.Theory.{v} R N}

/-- **A labelled filling pushed forward along an orientation-preserving diffeomorphism is its
official image.** -/
theorem labelledFilling_push_eq (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f)
    (hbd : bd.IsMappedTo f bd') (F : Lasagna.LabelledFilling A o bd) :
    F.push f hf hbd = Published2.LasagnaImage.labelledFilling f hf hbd F :=
  rfl

/-- **The bijection of the labelled fillings of two diffeomorphic manifolds in the proofs is the
official one.** -/
theorem pushEquiv_eq (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) (hbd : bd.IsMappedTo f bd') :
    Lasagna.LabelledFilling.pushEquiv (A := A) f hf hbd =
      Published2.LasagnaImage.labelledFillingEquiv f hf hbd :=
  Equiv.ext fun _ => rfl

end Published2.Links.LasagnaImage
