import Canon.Knot.SeifertSurface
import Canon.Lemmas.Knot.SeifertTwoSided
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Knot.Spanning

/-!
# Two-sided spanning surfaces and Seifert surfaces

A two-sided spanning surface of a link of `ℝ³` (`Knot.IsOrientedSpan`) is a compact connected smooth
surface whose boundary is the link, together with a continuous field of unit normals.  A Seifert
surface of a link (`Knot.Link.IsSeifertSurface`) is a compact orientable surface whose boundary is
the link and none of whose components is closed; it carries no normal field and need not be
connected.

## Main results

* `isOrientedSpan_iff`: for a link with at least one component, a two-sided spanning surface is a
  connected Seifert surface with a continuous field of unit normals.
* `isSeifertSurface_and_isConnected_iff`: every connected Seifert surface has such a field, so the
  connected Seifert surfaces are the two-sided spanning surfaces of the links with a component.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.SeifertSurface

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A two-sided spanning surface of a link with at least one component is a Seifert surface of the
link. -/
theorem isSeifertSurface_of_isOrientedSpan (hn : 0 < n) (h : Knot.IsOrientedSpan L F ν) :
    L.IsSeifertSurface F := by
  refine ⟨h.isCompact, h.isSurfaceAt, h.isSurfaceWithEdgeAt, fun p hp => ?_⟩
  obtain ⟨g, hg⟩ := h.exists_isOfType_link
  refine ⟨g, n, hn, ?_⟩
  rwa [h.isConnected.isPreconnected.connectedComponentIn hp]

/-- A connected Seifert surface of a link of space has a continuous field of unit normals. -/
theorem exists_isUnitNormal (h : L.IsSeifertSurface F) (hF : IsConnected F) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), Knot.IsUnitNormal F ν := by
  obtain ⟨p, hp⟩ := hF.nonempty
  obtain ⟨g, b, -, D, P, -, -, -, -, ⟨e⟩⟩ := h.2.2.2 p hp
  rw [hF.isPreconnected.connectedComponentIn hp] at e
  obtain ⟨N, hN⟩ := Knot.exists_isUnitNormal_standard g
  have he : ∀ q : F, Function.extend Subtype.val
      (fun q : F => ((e q).1 : EuclideanSpace ℝ (Fin 3))) id q = (e q).1 := fun q =>
    Subtype.val_injective.extend_apply _ _ q
  obtain ⟨ν, hν⟩ := Knot.exists_isUnitNormal_of_injOn (S₁ := F \ L.carrier)
    (fun p hp => (h.2.1 p hp).diff_of_isClosed L.isClosed_carrier hp.2)
    (fun p hp => by simpa using Knot.isSurfaceAt_standard_inter g isOpen_univ ⟨hp, mem_univ p⟩)
    (f := Function.extend Subtype.val (fun q : F => ((e q).1 : EuclideanSpace ℝ (Fin 3))) id)
    (.mono (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      (continuous_subtype_val.comp e.continuous)).congr fun q => (he q).symm)) sdiff_subset)
    (fun p hp q hq hpq => congrArg Subtype.val (e.injective (Subtype.ext (Subtype.ext
      ((he ⟨p, hp.1⟩).symm.trans (hpq.trans (he ⟨q, hq.1⟩)))))))
    (fun p hp => (he ⟨p, hp.1⟩).symm ▸ (e ⟨p, hp.1⟩).1.2) hN
  exact Knot.exists_isUnitNormal_of_diff h.2.1 h.2.2.1 hν

/-- For a link with at least one component, a two-sided spanning surface with its normal field is
the same as a connected Seifert surface of the link with a continuous field of unit normals.  For
the empty link a two-sided spanning surface is a closed surface, which is no Seifert surface. -/
theorem isOrientedSpan_iff (hn : 0 < n) :
    Knot.IsOrientedSpan L F ν ↔ L.IsSeifertSurface F ∧ IsConnected F ∧ Knot.IsUnitNormal F ν :=
  ⟨fun h => ⟨isSeifertSurface_of_isOrientedSpan hn h, h.isConnected, h.isUnitNormal⟩,
    fun ⟨h, hF, hν⟩ => ⟨h.1, hF, h.2.1, h.2.2.1, hν.continuousOn, hν.norm_eq_one,
      hν.inner_eq_zero⟩⟩

/-- The connected Seifert surfaces of a link of space are the surfaces that some normal field makes
a two-sided spanning surface of the link, when the link has at least one component. -/
theorem isSeifertSurface_and_isConnected_iff :
    L.IsSeifertSurface F ∧ IsConnected F ↔ 0 < n ∧ ∃ ν, Knot.IsOrientedSpan L F ν := by
  refine ⟨fun ⟨h, hF⟩ => ?_, fun ⟨hn, ν, h⟩ => ((isOrientedSpan_iff hn).1 h).imp_right And.left⟩
  obtain ⟨ν, hν⟩ := exists_isUnitNormal h hF
  have hs : Knot.IsOrientedSpan L F ν := ⟨h.1, hF, h.2.1, h.2.2.1, hν.continuousOn, hν.norm_eq_one,
    hν.inner_eq_zero⟩
  obtain ⟨p, hp⟩ := hF.nonempty
  obtain ⟨g, b, hb, hgb⟩ := h.2.2.2 p hp
  rw [hF.isPreconnected.connectedComponentIn hp] at hgb
  exact ⟨hs.eq_of_isOfType hgb ▸ hb, ν, hs⟩

end Published2.Links.SeifertSurface
