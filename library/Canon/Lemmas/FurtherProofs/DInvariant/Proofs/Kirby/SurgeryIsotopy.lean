import Canon.Kirby.Surgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.TubeTrace

/-!
# Surgery and isotopy of framed links

* `FurtherProofs.DInvariant.Kirby.IsSurgery.of_isotopicB`: surgery does not see an isotopy of the
  framed link. -/

open scoped Manifold ContDiff

open Metric

namespace FurtherProofs.DInvariant.Kirby

open _root_.Kirby

/-- Surgery does not see an isotopy of the framed link: if the framed link `L'` is isotopic to
the framed link `L`, where the components may be relabelled and some of them reversed, the
framings following the components, then every result of surgery on `L` is a result of surgery on
`L'`. -/
theorem IsSurgery.of_isotopicB {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    (h : IsSurgery L M o) (hLL' : L.IsotopicB L') : IsSurgery L' M o := by
  obtain ⟨e, ε, hiso, hfr⟩ := hLL'
  obtain ⟨hM, T, hT, h, g, hg, hsm, hor⟩ := h
  obtain ⟨T', hT', h', g', hg', hsm', hor'⟩ :=
    Trace.exists_tube_of_isotopic T e ε hiso o h g hg hsm hor
  exact ⟨hM, T', fun k => (hT' k).trans ((hT (e k)).trans (hfr k).symm), h', g', hg', hsm', hor'⟩

end FurtherProofs.DInvariant.Kirby
