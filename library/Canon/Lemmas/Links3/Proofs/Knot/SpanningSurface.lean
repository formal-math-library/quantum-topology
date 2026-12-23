import Canon.Knot.SeifertSurface
import Canon.Lemmas.Knot.NormalTransport
import Canon.Lemmas.Knot.SeifertModelNormal
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Knot.UnitNormalEdge

/-!
# Two-sided spanning surfaces are connected Seifert surfaces

Some proofs use compact connected two-sided surfaces of `ℝ³` whose edge is any set
(`Knot.IsSpanning`). When the edge is a link with at least one component, they are exactly the
connected Seifert surfaces of the link (`Knot.Link.IsSeifertSurface`): a two-sided surface is
orientable, by the classification of surfaces, and an orientable surface of `ℝ³` is two-sided.
-/

open scoped Manifold ContDiff
open Set

namespace Published3.Links

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A connected Seifert surface of a link of `ℝ³` is two-sided. -/
theorem exists_isUnitNormal_of_isSeifertSurface (hF : L.IsSeifertSurface F) (hc : IsConnected F) :
    ∃ ν, Knot.IsUnitNormal F ν := by
  obtain ⟨-, hint, hedge, htype⟩ := hF
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨g, b, -, h⟩ := htype p hp
  rw [hc.isPreconnected.connectedComponentIn hp] at h
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h
  obtain ⟨N, hN⟩ := Knot.exists_isUnitNormal_standard g
  have hstd : ∀ q ∈ Surface.standard g, Knot.IsSurfaceAt (Surface.standard g) q := fun q hq => by
    simpa using Knot.isSurfaceAt_standard_inter g isOpen_univ ⟨hq, mem_univ q⟩
  -- the surface, as a part of the standard surface
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    Function.extend Subtype.val (fun q : F => (e q).1.1) id
  have hf : ∀ q : F, f q = (e q).1.1 := Subtype.val_injective.extend_apply _ _
  have hfc : ContinuousOn f (F \ L.carrier) := by
    refine ContinuousOn.mono ?_ sdiff_subset
    rw [continuousOn_iff_continuous_domRestrict]
    exact (by fun_prop : Continuous fun q : F => (e q).1.1).congr fun q => (hf q).symm
  have hfi : InjOn f (F \ L.carrier) := fun q hq q' hq' h => by
    have h' := (hf ⟨q, hq.1⟩).symm.trans (h.trans (hf ⟨q', hq'.1⟩))
    exact congrArg Subtype.val (e.injective (Subtype.ext (Subtype.ext h')))
  have hfm : MapsTo f (F \ L.carrier) (Surface.standard g) := fun q hq => by
    rw [hf ⟨q, hq.1⟩]
    exact (e ⟨q, hq.1⟩).1.2
  obtain ⟨ν, hν⟩ := Knot.exists_isUnitNormal_of_injOn
    (fun q hq => (hint q hq).diff_of_isClosed L.isClosed_carrier hq.2) hstd hfc hfi hfm hN
  exact Knot.exists_isUnitNormal_of_diff hint hedge hν

/-- **Spanning surfaces of a link.** For a link of `ℝ³` with at least one component, the compact
connected two-sided surfaces whose edge is the link are exactly its connected Seifert surfaces. -/
theorem isSpanning_carrier_iff_isSeifertSurface (hn : 0 < n) :
    Knot.IsSpanning L.carrier F ↔ L.IsSeifertSurface F ∧ IsConnected F := by
  constructor
  · intro h
    obtain ⟨ν, hν⟩ := h.twoSided
    obtain ⟨g, hg⟩ := (h.isOrientedSpan hν).exists_isOfType_link
    refine ⟨⟨h.isCompact, h.interior, h.edge, fun p hp => ⟨g, n, hn, ?_⟩⟩, h.isConnected⟩
    rwa [h.isConnected.isPreconnected.connectedComponentIn hp]
  · rintro ⟨h, hc⟩
    exact ⟨h.1, hc, h.2.1, h.2.2.1, exists_isUnitNormal_of_isSeifertSurface h hc⟩

end Published3.Links
