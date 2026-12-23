import Canon.Lemmas.HigherFusion.Ribbon.Regions.Composition
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Framed maps are proper on their open parts

## Main results

* `HigherFusion.Region.Map.isProperMap_toTarget`: a framed map from a bounded region is a proper map
  of its open part to the target.
-/

open Set Filter Topology

namespace HigherFusion.Region.Map

variable {P : ParameterSpace} {D M : Region P}

/-- The open part of a framed map is open in the region. -/
theorem isOpen_setOf_mem (f : Map D M) : IsOpen {x : D.space | (x : P.Space) ∈ f.U} := by
  obtain ⟨O, hO, hU⟩ := f.isFramedMap.exists_isOpen
  refine Eq.mpr (congrArg IsOpen (Set.ext fun x => ?_)) (hO.preimage continuous_subtype_val)
  rw [hU]
  exact and_iff_left x.2

/-- A framed map from a bounded region is proper as a map of its open part. -/
theorem isProperMap_toTarget [LocallyCompactSpace M.space] (f : Map D M)
    (hD : ∀ s : P.Point, ∃ V ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ), IsCompact B ∧
      ∀ x ∈ D.space, x.2 ∈ V → x.1 ∈ B) (hbox : D.box = univ) :
    IsProperMap fun x : f.U => (⟨f.toTarget x, f.isFramedMap.mapsTo x x.2⟩ : M.space) := by
  have := P.t2Space
  have hc : Continuous fun x : f.U => (⟨f.toTarget x, f.isFramedMap.mapsTo x x.2⟩ : M.space) :=
    (continuousOn_iff_continuous_domRestrict.1
      (f.continuousOn_ψ.prodMk continuous_snd.continuousOn)).subtype_mk _
  refine isProperMap_iff_ultrafilter.2 ⟨hc, fun 𝒰 y hy => ?_⟩
  obtain ⟨C, hC, hCy⟩ := exists_compact_mem_nhds y
  obtain ⟨V, hV, B, hB, hDB⟩ := hD y.1.2
  have hW : IsCompact (Subtype.val '' C) := hC.image continuous_subtype_val
  have hZ := f.isFramedMap.proper (B ×ˢ (Prod.snd '' (Subtype.val '' C))) (hbox ▸ subset_univ _)
    (hB.prod (hW.image continuous_snd)) _ (by rintro _ ⟨z, -, rfl⟩; exact z.2) hW
  obtain ⟨x, -, hx⟩ := ((IsInducing.subtypeVal.isCompact_preimage_iff fun x hx =>
    ⟨⟨x, hx.1⟩, rfl⟩).2 hZ).ultrafilter_le_nhds' 𝒰 (by
      filter_upwards [hy.eventually hCy, ((continuous_snd.comp'
        continuous_subtype_val).continuousAt.tendsto.comp hy).eventually hV] with x h₁ h₂
      exact ⟨x.2, ⟨hDB x (f.subset x.2) h₂, _, ⟨_, h₁, rfl⟩, rfl⟩, _, h₁, rfl⟩)
  exact ⟨x, tendsto_nhds_unique ((hc.tendsto x).mono_left hx) hy, hx⟩

end HigherFusion.Region.Map
