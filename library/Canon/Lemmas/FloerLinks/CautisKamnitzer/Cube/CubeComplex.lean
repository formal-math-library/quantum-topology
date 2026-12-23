/-
The cube of the layers of a diagram without ends.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.RunValues
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.TowerInduction

/-!
# The cube of the layers of a diagram

The tower over the states of a diagram makes the values of the states, with the maps of the
crossings along the edges, a complex whose cohomology in each quantum degree is that of the
unoriented kernel.

## Main results

* `FloerLinks.LayerCube.hasLayerCube`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram Diagram.Sliced FoamCat

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers FlatResolution

/-- **A diagram without ends has the cube of its layers on every line of weights.** -/
theorem hasLayerCube {N : ℕ} (hN : 0 < N) (D : TangleDiagram [] []) (hD : D.width < N) (q : ℤ)
    (hE : HasDotExchanges ![2, 0] N) (hZ : HasCrossingExchanges ![2, 0] N) :
    HasLayerCube hN D q := by
  obtain ⟨δ, hδ⟩ := exists_hasCrossingCones ![2, 0] N
  have hst : ∀ σ : (toPD D.toSliced).State, stateWord D.1 (stateBit σ) =
      stateWord D.1 (bit fun c => σ (Fin.cast (numCrossings_toPD D).symm c)) := fun σ =>
    stateWord_congr D.1 fun k hk => by simp [bit, stateBit, hk, numCrossings_toPD D]
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ := (built_unorientedKernel hN hδ D hD).congr hN (numCrossings_toPD D)
    (word' := fun σ : (toPD D.toSliced).State => stateWord D.1 (stateBit σ)) hst hN
  obtain ⟨d, hsupp, hedge, hsq, hC⟩ := exists_edgeComplex hN T fun σ =>
    (stateDegreePart_properties hN hD (Iso.refl _) σ).2.1
  obtain ⟨Cx, iso, hiso, hhom⟩ := hC q
  refine ⟨layerEdge δ hN, d, Cx, iso, isLayerEdges_layerEdge δ hN hδ hE hZ, fun st c hc => ?_,
    hsupp, fun st st' k u hu => ?_, hsq, hiso, fun a => ?_⟩
  · obtain ⟨r, f, hf, hd⟩ := hedge st _ ⟨c, hc, rfl⟩
    obtain ⟨A, R, k, i, b, hs, hs', hA, hl⟩ := exists_liftMap_eq_edgeValue hN _ _ hf
    exact ⟨A, R, k, i, b, hs, hs', hA, r, hd.trans (congrArg ((r : ℂ) • ·) hl.symm)⟩
  · by_cases h : Adjacent st st'
    · obtain ⟨r, f, hf, hd⟩ := hedge st st' h
      obtain ⟨A, R, j, i, b, hs, hs', hA, hl⟩ := exists_liftMap_eq_edgeValue hN _ _ hf
      rw [hd, ← hl]
      exact Submodule.smul_mem _ _
        (liftMap_layerEdge_mem_stateDegreePart δ hN hs hs' hA k u hu)
    · have h0 : d st st' = 0 := by_contra fun h' => h (hsupp st st' h')
      rw [h0, LinearMap.zero_apply]
      exact zero_mem _
  · obtain ⟨g⟩ := hhom a (a - q) (by ring)
    obtain ⟨b⟩ := nonempty_pointPiece_transform ![2, 0]
      (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) (a - q) (-q)
    exact ⟨b.symm ≪≫ₗ ((pointPiece ![2, 0] N (a - q) (-q)).mapIso v).toLinearEquiv.symm ≪≫ₗ g⟩

end FloerLinks.LayerCube

end
