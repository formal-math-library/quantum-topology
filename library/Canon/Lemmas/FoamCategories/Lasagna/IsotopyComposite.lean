/-
The composite of the maps of two isotopies of the plane is the map of the composite isotopy.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Composites
import Canon.Lemmas.FoamCategories.Lasagna.OwnTraces

/-!
# Composites of the maps of isotopies

The planar isotopies of a diagram are followed by chain maps, and one isotopy after another by the
composite of their maps.

## Main results

* `FoamCat.IsIsotopyMap.trans_iff`: the map of a composite isotopy is the composite of the maps.
-/

open GlFoam

namespace FoamCat

variable {N : ℕ} {D D' D'' : DrawnDiagram} {ψ χ ω : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {τ : Fin D'.numCrossings ≃ Fin D''.numCrossings}
  {f : GradedChainMap N D D' 0} {g : GradedChainMap N D' D'' 0} {k : GradedChainMap N D D'' 0}

/-- **The map of a composite isotopy is the composite of the maps**: if an isotopy ends like one
isotopy after another and carries the first diagram onto the third, its map is the map of the first
isotopy followed by that of the second. -/
theorem IsIsotopyMap.trans_iff (hf : IsIsotopyMap ψ σ f) (hg : IsIsotopyMap χ τ g)
    (hω : ∀ x, ω.toFun 1 x = χ.toFun 1 (ψ.toFun 1 x)) (hc : CarriesDiagram D D'' ω (σ.trans τ)) :
    IsIsotopyMap ω (σ.trans τ) k ↔ ∀ i, k.toFun i = (g.toFun i).comp (f.toFun i) := by
  obtain ⟨φ, hφ, hf'⟩ := Supplements.IsIsotopyMap.exists_isTracingMap hf
  obtain ⟨δ, hδ, hg'⟩ := Supplements.IsIsotopyMap.exists_isTracingMap hg
  obtain ⟨ε, hε, h, hh, he⟩ :=
    (FloerLinks.TraceMatching.isTraceMap_of_isTracingMap hf').exists_comp
      (FloerLinks.TraceMatching.isTraceMap_of_isTracingMap hg')
  have heq : ∀ r, Set.EqOn (ε.toFun 1) (ω.toFun 1) (webSupport (D.resolution r)) := fun r x hx => by
    obtain ⟨r', hr'⟩ := Supplements.exists_matched hf'.1 hf'.2.1 σ r
    rw [hε, hω, hφ r hx, hδ r' (Supplements.IsIsotopyMap.image_webSupport hf hr' ▸
      Set.mem_image_of_mem _ hx)]
  have hi : IsIsotopyMap ω (σ.trans τ) h := IsIsotopyMap.congr (IsTracingMap.isIsotopyMap
    ⟨hh.uncoloured, hh.uncoloured', CarriesDiagram.congr hc fun x hx =>
      (heq (fun _ => 0) (Supplements.markedSupport_subset_webSupport hh.uncoloured _ hx)).symm,
      fun r r' => ⟨hh.component_eq_zero r r', hh.component_eq r r'⟩⟩) heq
  refine ⟨fun hk i => (hk.toFun_eq hi i).trans (he i), fun hk => ?_⟩
  have e : k = h := by
    cases k
    cases h
    congr
    exact funext fun i => (hk i).trans (he i).symm
  exact e ▸ hi

end FoamCat
