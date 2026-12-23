/-
Births realised by nodes whose levels are those of every node reading the larger diagram.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.PairModel
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.Realised
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.StandardDiagram
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.ReadingBasic
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.LevelTransport

/-!
# Birth nodes

When isotopic diagrams get cancelling pairs, nodes reading the larger diagrams have corresponding
levels: by the slam-dunk both have the handles of nodes which read standard pairs beside the old
diagrams, and these are isotopic.  So the node of a birth realised beside a reading corresponds to
every node which reads the larger diagram.

## Main results

* `HandleCalculus.areSlideRelated_of_isCancellingPair`
* `HandleCalculus.exists_birth_node`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (IsTubeSystem)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] [T2Space M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {D D₁ D' D₂ : KirbyDiagram}

/-- **Nodes reading cancelling pairs added to isotopic diagrams correspond**, when one of the
old diagrams is read on some node. -/
theorem areSlideRelated_of_isCancellingPair {N₀ N₂ : Cerf.Node M} {N' : Cerf.Node M'}
    (hD₀ : IsReading N₀ o D) (hi : D.IsIsotopic D₁) (h₂ : D₁.IsCancellingPair D₂)
    (h : D.IsCancellingPair D') (hN₂ : N₂.IsRegular) (hR₂ : IsReading N₂ o D₂)
    (hN' : N'.IsRegular) (hR' : IsReading N' o' D') : AreSlideRelated N₂ o N' o' := by
  obtain ⟨k, l, τ, σ, T, hτ, hσ, hT, hA, hB, h₀, h₁, q₀, q, hpos, hτT, hσT, hτσ, hm₀, hdot₀, hm,
    hdot⟩ := h₂.exists_tubeModel
  obtain ⟨k', l', τ', σ', T', hτ', hσ', hT', hA', hB', h₀', h₁', q₀', q', hpos', hτT', hσT', hτσ',
    hm₀', hdot₀', hm', hdot'⟩ := h.exists_tubeModel
  -- the dots of the old diagrams
  have hlm₀ := (hD₀.of_isIsotopic hi).linkingMatrix_eq_zero hm₀ hdot₀
  have hlm₀' := hD₀.linkingMatrix_eq_zero hm₀' hdot₀'
  obtain ⟨b, hb⟩ := hm₀
  obtain ⟨b', hb'⟩ := hm₀'
  obtain ⟨hd₀, -⟩ := exists_isIsotopic_pairDiagram h₀
    (framingNumber_eq_zero_of_linkingMatrix hlm₀) hb hdot₀
  obtain ⟨hd₀', -⟩ := exists_isIsotopic_pairDiagram h₀'
    (framingNumber_eq_zero_of_linkingMatrix hlm₀') hb' hdot₀'
  -- the standard pairs
  have hS := isTubeSystem_append_splitRing hT hτ hτT
  have hM := isTubeSystem_append_meridianRing hT hσ hσT
  have hap := isApart_standardPair hT hS hM hτT hσT hτσ
  have hlm := linkingMatrix_standardPair hT hτ hlm₀ hτT hS
  have hd := exists_discs_standardPair hT hτ hσ hτT hS hM h₀ hap hd₀
  have hS' := isTubeSystem_append_splitRing hT' hτ' hτT'
  have hM' := isTubeSystem_append_meridianRing hT' hσ' hσT'
  have hap' := isApart_standardPair hT' hS' hM' hτT' hσT' hτσ'
  have hlm' := linkingMatrix_standardPair hT' hτ' hlm₀' hτT' hS'
  have hd' := exists_discs_standardPair hT' hτ' hσ' hτT' hS' hM' h₀' hap' hd₀'
  obtain ⟨A, hAr, hAs, hAR⟩ := exists_node_standardPair hN₂ hR₂ hT hpos hσ hA hB hS hM hτT hσT
    hτσ h₁ hm hdot hap hlm hd
  obtain ⟨B, hBr, hBs, hBR⟩ := exists_node_standardPair hN' hR' hT' hpos' hσ' hA' hB' hS' hM'
    hτT' hσT' hτσ' h₁' hm' hdot' hap' hlm' hd'
  -- the levels
  have hiso := isIsotopic_standardPair hi.symm hT hτ hσ hS hM hτT hσT h₀ hap ⟨b, hb⟩ hdot₀
    hT' hτ' hσ' hS' hM' hτT' hσT' h₀' hap' ⟨b', hb'⟩ hdot₀'
    (framingNumber_eq_zero_of_linkingMatrix hlm) hd
    (framingNumber_eq_zero_of_linkingMatrix hlm') hd'
  obtain ⟨C, hCr, hAC, hCB⟩ := exists_isLevelMap_of_isIsotopic hAr hBr hAR hBR hiso
  obtain ⟨E, hEr, hCE, hEN⟩ := hCB.exists_of_haveSameHandles hCr (hBs.symm _ _)
  exact ⟨E, E, E, .trans _ _ _ (.trans _ _ _ hAs hAC) hCE, hEr, hEr, .inl rfl, .refl _, hEN⟩

variable [CompactSpace M] [ConnectedSpace M] {f : M → ℝ} {N : Cerf.Node M}

/-- **Birth nodes.** Beside a node on which a diagram is read some node of some Morse function
corresponds to every node which reads the diagram with a cancelling pair or a distant unknot
added. -/
theorem exists_birth_node (hf : Canon.IsMorseFunction (𝓡 4) f) (hN : Cerf.IsNodeOf f N)
    (hD : IsReading N o D) (h : D.IsCancellingPair D' ∨ D.IsUnknotAddition D') :
    ∃ (f₂ : M → ℝ) (N₂ : Cerf.Node M), Canon.IsMorseFunction (𝓡 4) f₂ ∧ Cerf.IsNodeOf f₂ N₂ ∧
      ∀ (g : M' → ℝ) (N' : Cerf.Node M'), Canon.IsMorseFunction (𝓡 4) g → Cerf.IsNodeOf g N' →
        IsReading N' o' D' → AreSlideRelated N₂ o N' o' := by
  rcases h with h | h
  · obtain ⟨f₂, N₂, D₁, D₂, hf₂, hN₂, hi, h₂, hR₂⟩ :=
      exists_node_reading_cancellingPair hf hN hD
    exact ⟨f₂, N₂, hf₂, hN₂, fun g N' _ hN' hR' =>
      areSlideRelated_of_isCancellingPair hD hi h₂ h hN₂.isRegular hR₂ hN'.isRegular hR'⟩
  · obtain ⟨f₂, N₂, D₁, D₂, hf₂, hN₂, hi, h₂, hR₂⟩ :=
      exists_node_reading_unknotAddition hf hN hD
    exact ⟨f₂, N₂, hf₂, hN₂, fun g N' _ hN' hR' => areSlideRelated_of_isIsotopic hN₂.isRegular
      hN'.isRegular hR₂ hR' (hi.of_isUnknotAddition h h₂).symm⟩

end HandleCalculus

end
