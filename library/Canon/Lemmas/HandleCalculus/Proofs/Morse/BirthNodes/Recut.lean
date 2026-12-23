/-
Carrying a node to another cut of its field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Moving a node to another cut along the flow

The orbits through the tubes of a node cross every cut which divides the zeros in the same way.
Their crossings are tubes in the new level, and with the same boxes they make a node of the same
field.

## Main definitions

* `HandleCalculus.Cerf.Node.recut N φ h`: the node with the cut `h`.

## Main results

* `HandleCalculus.Cerf.IsTubeSystem.recut`: tubes carried to another cut.
* `HandleCalculus.Cerf.IsFieldNode.recut`: the node at another cut.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}
  {f h h₀ : M → ℝ} {m : ℕ} {T : Fin m → ℝ × ℂ → M}

/-- The projection to a cut along the orbits is smooth at a crossed point. -/
theorem contMDiffAt_crossing (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∈ IsFlowCut.crossed φ h) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun y => φ (-IsFlowCut.crossTime φ h y) y) x :=
  hφ.contMDiff.contMDiffAt.comp x
    (((hh.contMDiffAt_crossTime hφ hx).2.neg).prodMk contMDiffAt_id)

/-- Tubes in the level of a cut whose orbits cross a second cut are carried along the orbits to
tubes in the level of that one. -/
theorem IsTubeSystem.recut (hT : IsTubeSystem {x | h₀ x = 0} T) (hh₀ : IsFlowCut X h₀)
    (hh : IsFlowCut X h) (hφ : IsFlowOf φ X)
    (hc : ∀ i p, T i p ∈ IsFlowCut.crossed φ h) :
    IsTubeSystem {x | h x = 0} fun i p => φ (-IsFlowCut.crossTime φ h (T i p)) (T i p) where
  contMDiff i p := (contMDiffAt_crossing hh hφ (hc i p)).comp p (hT.contMDiff i p)
  periodic i t w := by simp only [hT.periodic i t w]
  mfderiv_injective i p := by
    set τ : M → M := fun y => φ (-IsFlowCut.crossTime φ h₀ y) y
    set g : ℝ × ℂ → M := fun p => φ (-IsFlowCut.crossTime φ h (T i p)) (T i p)
    have hz : ∀ q, g q ∈ IsFlowCut.crossed φ h₀ := fun q =>
      (hh₀.crossTime_flow hφ ⟨0, by rw [hφ.map_zero]; exact hT.mem i q⟩ _).1
    have e : τ ∘ g = T i := by
      funext q
      have h0 : IsFlowCut.crossTime φ h₀ (T i q) = 0 :=
        hh₀.crossTime_eq hφ (by rw [neg_zero, hφ.map_zero]; exact hT.mem i q)
      show φ (-IsFlowCut.crossTime φ h₀ (g q)) (g q) = T i q
      rw [(hh₀.crossTime_flow hφ ⟨0, by rw [hφ.map_zero]; exact hT.mem i q⟩ _).2, h0, zero_add,
        neg_neg]
      exact hφ.apply_neg _ _
    have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) g p :=
      ((contMDiffAt_crossing hh hφ (hc i p)).comp p (hT.contMDiff i p)).mdifferentiableAt (by simp)
    have he := mfderiv_comp p
      ((contMDiffAt_crossing hh₀ hφ (hz p)).mdifferentiableAt (by simp)) hg
    have hi := hT.mfderiv_injective i p
    rw [← e, he, ContinuousLinearMap.coe_comp] at hi
    exact hi.of_comp
  injective i j s t w w' heq := by
    refine hT.injective i j s t w w' ?_
    generalize IsFlowCut.crossTime φ h (T i (s, w)) = a at heq
    generalize IsFlowCut.crossTime φ h (T j (t, w')) = b at heq
    have e : φ (b - a) (T i (s, w)) = T j (t, w') := by
      have := congrArg (φ b) heq
      rwa [← hφ.map_add, hφ.apply_neg, ← sub_eq_add_neg] at this
    have h1 : h₀ (φ (b - a) (T i (s, w))) = 0 := e ▸ hT.mem j _
    rw [← e, hh₀.eq_of_zero hφ (show h₀ (φ 0 (T i (s, w))) = 0 by
      rw [hφ.map_zero]; exact hT.mem i _) h1 |>.symm, hφ.map_zero]
  mem i p := IsFlowCut.apply_crossTime (hc i p)

/-- The node with the cut `h`: the tubes are carried along the orbits. -/
def Node.recut (N : Node M) (φ : ℝ → M → M) (h : M → ℝ) : Node M where
  cut := h
  count := N.count
  tube i p := φ (-IsFlowCut.crossTime φ h (N.tube i p)) (N.tube i p)

/-- A node carried to a cut which is crossed by its tubes and divides the zeros in the same way
is a node of the same field. -/
theorem IsFieldNode.recut_of_crossed (hN : IsFieldNode X φ N) (hh : IsFlowCut X h)
    (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0))
    (hc : ∀ i p, N.tube i p ∈ IsFlowCut.crossed φ h) : IsFieldNode X φ (N.recut φ h) where
  contMDiff_field := hN.contMDiff_field
  isFlow := hN.isFlow
  isLinearZero := hN.isLinearZero
  isFlowCut := hh
  neg_iff p i hp := (hz p hp.field_eq_zero).trans (hN.neg_iff p i hp)
  noConnection := hN.noConnection
  isTubeSystem := hN.isTubeSystem.recut hN.isFlowCut hh hN.isFlow hc
  exists_boxes := by
    obtain ⟨c, hb, hdis, hcen, hside⟩ := hN.exists_boxes
    refine ⟨c, hb, hdis, hcen, fun i s w => ?_⟩
    obtain ⟨t, ht⟩ := hside i s w
    exact ⟨-IsFlowCut.crossTime φ h (N.tube i (s, w)) + t, by rw [hN.isFlow.map_add, ht]; rfl⟩

variable [T2Space M] [CompactSpace M]

/-- The orbits of a pseudo-gradient run between zeros. -/
theorem exists_limits (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (x : M) :
    (∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a)) ∧
      ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b) := by
  have hψ := hX.isLyapunovFlow hf hφ
  refine ⟨?_, hψ.exists_tendsto x⟩
  obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
  exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩

/-- The tubes of a node cross every cut which divides the zeros in the same way. -/
theorem IsFieldNode.tube_mem_crossed (hN : IsFieldNode X φ N) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hh : IsFlowCut X h)
    (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0)) (i : Fin N.count) (p : ℝ × ℂ) :
    N.tube i p ∈ IsFlowCut.crossed φ h := by
  obtain ⟨⟨a, ha, hta⟩, b, hb, htb⟩ := exists_limits hf hX hN.isFlow (N.tube i p)
  obtain ⟨h1, h2⟩ := (hN.isFlowCut.mem_crossed_iff hN.isFlow ha hb hta htb).1
    ⟨0, by rw [hN.isFlow.map_zero]; exact hN.isTubeSystem.mem i p⟩
  exact (hh.mem_crossed_iff hN.isFlow ha hb hta htb).2 ⟨(hz a ha).2 h1,
    (hh.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun h3 =>
      h2.not_gt ((hz b hb).1 h3)⟩

/-- A node carried to a cut dividing the zeros in the same way is a node of the same field. -/
theorem IsFieldNode.recut (hN : IsFieldNode X φ N) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hh : IsFlowCut X h)
    (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0)) : IsFieldNode X φ (N.recut φ h) :=
  hN.recut_of_crossed hh hz (hN.tube_mem_crossed hf hX hh hz)

end HandleCalculus.Cerf

end
