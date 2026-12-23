/-
Diagrams with one more handle, read on a based surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelSurfaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ReadLevels
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.HandleLevel

/-!
# One more handle on a based surface

A diagram gets one more handle next to its basepoint: a stabilisation adds two dual circles of the
handle, a one-handle adds its meridian to both families. When the diagram is read on a based
surface, the new one is read over any handle on this surface, with the handlebodies that get one
more handle.

## Main results

* `FurtherProofs.FloerNaturality.exists_isReadBy_of_isNearStabilisation`: stabilisations.
* `FurtherProofs.FloerNaturality.exists_isReadBy_of_isNearHandle`: one-handles.
* `FurtherProofs.FloerNaturality.exists_handle_over`: there is a handle over each based surface.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle
open FurtherProofs.RibbonDiagrams FurtherProofs.InvolutiveCobordism
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F G : BasedSurface}

/-- **Stabilisations** next to the basepoint, read over a given handle. -/
theorem exists_isReadBy_of_isNearStabilisation {D D' : PointedDiagram} (hk : D.k = 1)
    (h : IsNearStabilisation D D') {m : Fin D.k} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ G}
    (hd : G.IsReadOn (D.w m) d) {V X : Body G} (hV : V.IsReadBy d D.lower)
    (hX : X.IsReadBy d D.upper) {K : Cut F} (e : K.Dual) (β : Diffeo G K.base) :
    ∃ (m' : Fin D'.k) (d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), F.IsReadOn (D'.w m') d' ∧
      Body.IsReadBy (K.addCut (V.map β.loops)) d' D'.lower ∧
      Body.IsReadBy (K.addDual e (X.map β.loops)) d' D'.upper := by
  obtain ⟨c, hc, hdis, -, hm⟩ := exists_nearCoordinates D m isClosed_empty (empty_disjoint _)
  rw [union_empty] at hm
  obtain ⟨d₁, hd₁, -, -, hl, hu⟩ := exists_isReadBy_modelDiagram hc hdis e (hd.trans β)
  obtain ⟨m', d', hd', hl', hu'⟩ := exists_isReadBy_of_areLevel (D := modelDiagram D c hc hdis) hk
    ((isNearStabilisation_modelDiagram hc hdis hm).areLevel_of_same hk h) hd₁
  exact ⟨m', d', hd', hl' (hl (hV.map β)), hu' (hu (hX.map β))⟩

/-- **One-handles** next to the basepoint, read over a given handle. -/
theorem exists_isReadBy_of_isNearHandle {D D' : PointedDiagram} (hk : D.k = 1)
    (h : IsNearHandle D D') {m : Fin D.k} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ G}
    (hd : G.IsReadOn (D.w m) d) {V X : Body G} (hV : V.IsReadBy d D.lower)
    (hX : X.IsReadBy d D.upper) {K : Cut F} (e : K.Dual) (β : Diffeo G K.base) :
    ∃ (m' : Fin D'.k) (d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), F.IsReadOn (D'.w m') d' ∧
      Body.IsReadBy (K.addCut (V.map β.loops)) d' D'.lower ∧
      Body.IsReadBy (K.addCut (X.map β.loops)) d' D'.upper := by
  obtain ⟨c, hc, hdis, -, -, hD⟩ := h
  obtain ⟨hl, hu, hw⟩ := notMem_coord_source D c hdis
  let E := oneHandleDiagram D c hc hdis
  have : CompactSpace (ModelSurface c) := inferInstanceAs (CompactSpace E.Surface)
  have : ConnectedSpace (ModelSurface c) := inferInstanceAs (ConnectedSpace E.Surface)
  obtain ⟨F', d₀, hd₀⟩ := BasedSurface.exists_isReadOn (S := ModelSurface c) (oldMap c (D.w m))
  obtain ⟨d₁, hd₁, -, -, h⟩ := exists_isReadBy_snoc hc (hw m) e (hd.trans β) hd₀ (.inl ⟨rfl, rfl⟩)
  have h1 := (h (hV.map β) hl fun i => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c)
    (newMap c ∘ torusLower) (fun i => oldMap c ∘ D.lower i) i ▸
      E.lower_isSmoothEmbedding i.castSucc).1
  have h2 := (h (hX.map β) hu fun i => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c)
    (newMap c ∘ handleUpper) (fun i => oldMap c ∘ D.upper i) i ▸
      E.upper_isSmoothEmbedding i.castSucc).1
  have hr : oldMap c '' range D.w = {oldMap c (D.w m)} := by
    rw [range_w_eq_singleton hk D.w m, image_singleton]
  have hr' : range E.w = {oldMap c (D.w m)} := range_w_eq_singleton (k := D.k) hk E.w m
  have hs := MOV.isSystem_upper (D := E) (z := ∅) hk fun _ => disjoint_empty _
  rw [union_empty, hr'] at hs
  have h3 := h2.of_systemsJoined hd₁.map_point hs (hr ▸ systemsJoined_handleUpper hk hc
    (disjoint_left.2 (forall_mem_range.2 hw)) (MOV.isSystem_upper hk fun i =>
      disjoint_left.2 (forall_mem_range.2 (hu i))))
  obtain ⟨m', d', hd', hl', hu'⟩ := exists_isReadBy_of_areLevel (D := E) hk hD hd₁
  exact ⟨m', d', hd', hl' h1, hu' h3⟩

/-- There is a handle over each based surface. -/
theorem exists_handle_over (G : BasedSurface) :
    ∃ (F : BasedSurface) (K : Cut F), Nonempty K.Dual ∧ Nonempty (Diffeo G K.base) := by
  obtain ⟨g, hg⟩ := G.exists_isSurfaceOfType
  obtain ⟨β⟩ := BasedSurface.nonempty_diffeo hg
    (isOfType_modelSurface g).isSurfaceOfType_other
  exact ⟨modelSurface (g + 1), modelCut g, (modelCut g).nonempty_dual, ⟨β.trans (modelBase g)⟩⟩

end FurtherProofs.FloerNaturality

end
