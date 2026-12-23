import Canon.Export.Skein.ColouredLink
import Canon.Lemmas.Skein.Transparency.GermThread

/-!
# Threading polynomials along germs of bands

A framed link with a polynomial on each component gives an element of the skein module.  The proof
of the transparency of threaded links forms it from the bands near their cores alone.

## Main results

* `Published2.Links.Skein.germThread_eq_colouredLink`: both elements agree for families of bands.
* `Published2.Links.Skein.exists_germThread_eq_colouredLink`: germs of bands.
-/

open Polynomial Set
open scoped Manifold ContDiff

namespace Published2.Links.Skein

open _root_.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]
  (o : Manifold.Orientation I M) (A : Rˣ) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (P : Fin n → R[X])

/-- **The two threadings agree**, for all maps that parametrise the components of a framed link and
all polynomials on the components. -/
theorem germThread_eq_colouredLink {L : FramedLink I M} (hb : Export.IsBandParametrisation L b) :
    germThread o A P b = Export.colouredLink o A P b := by
  rw [Export.colouredLink, if_pos hb.1, hb.1.germThread_eq o A P]

/-- **Threading along a germ of bands** is threading along all its bands that are thin enough. -/
theorem exists_germThread_eq_colouredLink (hb : IsBandGerm I b) :
    ∃ ε > 0, ∀ w ∈ Ioc 0 ε, IsBandFamily I (thinBand w b) ∧
      germThread o A P b = Export.colouredLink o A P (thinBand w b) := by
  obtain ⟨ε, hε, h⟩ := hb.exists_pos_thinBand
  refine ⟨ε, hε, fun w hw => ⟨h w hw, ?_⟩⟩
  rw [Export.colouredLink, if_pos (h w hw), hb.germThread_eq o A hw.1 (h w hw) P]

end Published2.Links.Skein
