/-
The two forms of the image of a lasagna filling under a diffeomorphism agree.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Published2.LasagnaImage.Filling

/-!
# Lasagna fillings carried by a diffeomorphism

The fillings `Lasagna.Filling.push` are the images `Published2.LasagnaImage.filling`.

## Main result

* `Published2.Links.LasagnaImage.push_eq_filling`
-/

open scoped ContDiff Manifold

namespace Published2.Links.LasagnaImage

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type u}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {bd : Lasagna.OrientedFramedLink I W} {bd' : Lasagna.OrientedFramedLink I' W'}

/-- A filling pushed forward along an orientation-preserving diffeomorphism is its image. -/
theorem push_eq_filling (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) (hbd : bd.IsMappedTo f bd')
    {ι : Type} [Finite ι] {L : ι → Lasagna.SphereLink} (F : Lasagna.Filling o bd L) :
    ({ Lasagna.Filling.push f hf hbd F with } : Published2.LasagnaImage.Skein o' bd' L) =
      Published2.LasagnaImage.filling f hf hbd
        ({ F with } : Published2.LasagnaImage.Skein o bd L) := rfl

end Published2.Links.LasagnaImage
