/-
A node from boxes at the zeros of index two, and nodes with further tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.UpperLevel

/-!
# Nodes given by boxes

A cut with exactly the zeros of index at most one below it is the cut of a node as soon as boxes
at all zeros of index two have their sides cross it in given tubes: an orbit into such a zero then
crosses the cut, so it comes from a zero below.  This is how a node is found for a field which is
known only near the old boxes and near the new zeros of a birth.

## Main definitions

* `HandleCalculus.Cerf.Node.extend N h T`: the node with the cut `h` and further tubes `T`.

## Main results

* `HandleCalculus.Cerf.isFieldNode_of_boxes`: the node of given boxes.
* `HandleCalculus.Cerf.IsTubeSystem.append`: two disjoint systems of tubes make one.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- Two systems of tubes in one set with disjoint images make one. -/
theorem IsTubeSystem.append {m k : ℕ} {S : Set M} {T : Fin m → ℝ × ℂ → M}
    {T' : Fin k → ℝ × ℂ → M} (hT : IsTubeSystem S T) (hT' : IsTubeSystem S T')
    (hd : ∀ i j p q, T i p ≠ T' j q) : IsTubeSystem S (Fin.append T T') where
  contMDiff := Fin.addCases (fun i => by simpa using hT.contMDiff i)
    (fun i => by simpa using hT'.contMDiff i)
  periodic := Fin.addCases (fun i => by simpa using hT.periodic i)
    (fun i => by simpa using hT'.periodic i)
  mfderiv_injective := Fin.addCases (fun i => by rw [Fin.append_left]; exact hT.mfderiv_injective i)
    (fun i => by rw [Fin.append_right]; exact hT'.mfderiv_injective i)
  injective i j s t w w' := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        intro h
        rw [Fin.append_left, Fin.append_left] at h
        obtain ⟨e, hw, hk⟩ := hT.injective i j s t w w' h
        exact ⟨by rw [e], hw, hk⟩
      | right j => exact fun h => absurd (by simpa using h) (hd i j (s, w) (t, w'))
    | right i =>
      induction j using Fin.addCases with
      | left j => exact fun h => absurd (by simpa using h.symm) (hd j i (t, w') (s, w))
      | right j =>
        intro h
        rw [Fin.append_right, Fin.append_right] at h
        obtain ⟨e, hw, hk⟩ := hT'.injective i j s t w w' h
        exact ⟨by rw [e], hw, hk⟩
  mem := Fin.addCases (fun i => by simpa using hT.mem i) (fun i => by simpa using hT'.mem i)

/-- The node with the cut `h` which has the tubes of `N` and the further tubes `T`. -/
def Node.extend (N : Node M) (h : M → ℝ) {k : ℕ} (T : Fin k → ℝ × ℂ → M) : Node M where
  cut := h
  count := N.count + k
  tube := Fin.append N.tube T

variable [IsManifold (𝓡 4) ∞ M] {Y : M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → M → M}

/-- Boxes at all zeros of index two whose sides cross a cut in tubes, the cut having exactly the
zeros of index at most one below it, make a node. -/
theorem isFieldNode_of_boxes [T2Space M] {N : Node M}
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hψ : IsFlowOf ψ Y) (hlin : ∀ p, Y p = 0 → ∃ i, IsLinearZero Y p i)
    (hh : IsFlowCut Y N.cut) (hneg : ∀ p i, IsLinearZero Y p i → (N.cut p < 0 ↔ i ≤ 1))
    (hT : IsTubeSystem N.level N.tube) {c : Fin N.count → ℂ × ℂ → M}
    (hc : ∀ i, IsFlowBox ψ (c i))
    (hdis : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain))
    (hcen : ∀ p, IsLinearZero Y p 2 ↔ ∃ i, c i 0 = p)
    (hside : ∀ i s w, ∃ t, ψ t (c i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w)) :
    IsFieldNode Y ψ N where
  contMDiff_field := hY
  isFlow := hψ
  isLinearZero := hlin
  isFlowCut := hh
  neg_iff := hneg
  noConnection x p q i hp hi hq hbot htop := by
    obtain ⟨k, rfl⟩ := (hcen q).1 hq
    obtain ⟨t, u, hu, ht⟩ := (hc k).exists_flow_eq_fst hψ htop
    rcases eq_or_ne u 0 with rfl | hne
    · rw [← hψ.neg_apply t x, ht, Prod.mk_zero_zero,
        hψ.eq_self_of_field_eq_zero hY hq.field_eq_zero]
    · exfalso
      have hn : 0 < ‖u‖ := norm_pos_iff.2 hne
      set r := Real.log ‖u‖
      set σ : ℂ := Real.exp (-r) • u
      have hσ : ‖σ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, Real.exp_log hn,
          inv_mul_cancel₀ hn.ne']
      have hflow : ψ r (c k (u, 0)) = c k (σ, 0) := by
        rw [(hc k).flow_eq (u, 0) ⟨hu, by simp⟩ r ⟨hσ.trans_lt one_lt_two, by simp⟩]
        simp [σ]
      obtain ⟨s, hs⟩ : ∃ s : ℝ, (Circle.exp s : ℂ) = σ :=
        ⟨σ.arg, by
          have := Complex.norm_mul_exp_arg_mul_I σ
          rw [hσ, Complex.ofReal_one, one_mul] at this
          rw [Circle.coe_exp, this]⟩
      obtain ⟨t', ht'⟩ := hside k s 0
      rw [hs, show squash 0 = 0 by simp [squash], ← hflow, ← ht, ← hψ.map_add, ← hψ.map_add] at ht'
      have hcr : x ∈ IsFlowCut.crossed ψ N.cut := ⟨_, ht' ▸ hT.mem k (s, 0)⟩
      have := (hh.mem_crossed_iff hψ hp.field_eq_zero hq.field_eq_zero hbot htop).1 hcr
      have := (hneg p i hp).1 this.1
      omega
  isTubeSystem := hT
  exists_boxes := ⟨c, hc, hdis, hcen, hside⟩

end HandleCalculus.Cerf

end
