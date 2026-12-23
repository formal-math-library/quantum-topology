/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.OutwardFlowRelative
import Canon.Lemmas.Manifold.PointsOutUnion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Tiled

/-!
# Ribbon graphs in two parts of a manifold

A surface splits a manifold into two parts.  Ribbon graphs in both parts that end in the same tiles
of the surface have a common thickening.

## Main definitions

* `FurtherTheory.GraphHQFT.IsSplit`: a manifold is split by a surface.

## Main results

* `FurtherTheory.GraphHQFT.IsSplit.exists_pointsOut`: vectors that point out of both thickened
  graphs.
* `FurtherTheory.GraphHQFT.IsSplit.exists_flows`: flows out of them and out of a thickened graph in
  the whole manifold that agree on the boundary.
-/

open Set Filter Topology Manifold RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W W' V : HQFT.Cobordism.{0} 2} {S ι : Type*} {i : S → W.W} {i' : S → W'.W}
  {j : W.W → V.W} {j' : W'.W → V.W} {tile : ι → ℝ × ℝ → S}

/-- **The surface `S` splits the manifold `V`** into the images of two manifolds. -/
structure IsSplit (i : S → W.W) (i' : S → W'.W) (j : W.W → V.W) (j' : W'.W → V.W) : Prop where
  isClosedEmbedding : IsClosedEmbedding j
  isClosedEmbedding' : IsClosedEmbedding j'
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j
  contMDiff' : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j'
  injective_mfderiv : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)
  injective_mfderiv' : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j' w)
  apply_eq : ∀ m, j (i m) = j' (i' m)
  exists_eq : ∀ w w', j w = j' w' → ∃ m, i m = w ∧ i' m = w'
  range_union : range j ∪ range j' = univ

/-- The direction from the middle of a tile in the boundary is tangent to the boundary. -/
theorem tileVector_apply_zero {f : S → V.W} (hf : ∀ m, f m ∈ (𝓡∂ (2 + 1)).boundary V.W)
    (hc : ∀ a, ContinuousOn (f ∘ tile a) unitTile) (m : S) : tileVector f tile m 0 = 0 := by
  by_cases hm : ∃ x : ι × ℝ × ℝ, x.2 ∈ unitTile ∧ tile x.1 x.2 = m
  swap
  · rw [tileVector, dif_neg hm]
    rfl
  rw [tileVector, dif_pos hm]
  obtain ⟨hq, e⟩ := hm.choose_spec
  generalize hm.choose = x at hq e ⊢
  obtain ⟨a, q⟩ := x
  obtain rfl : tile a q = m := e
  set g : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun t =>
    extChartAt (𝓡∂ (2 + 1)) (f (tile a q)) (f (tile a (q + t • (q - (1 / 2, 0)))))
  by_cases hd : DifferentiableWithinAt ℝ g (Iic 0) 0
  swap
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd]
    rfl
  have h₁ := (EuclideanSpace.proj (0 : Fin (2 + 1)) :
    EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
      hd.hasDerivWithinAt
  refine (uniqueDiffWithinAt_Iic 0).eq_deriv _ h₁
    ((hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr_of_eventuallyEq_of_mem ?_ self_mem_Iic)
  have hI : ∀ᶠ t : ℝ in 𝓝[≤] 0, q + t • (q - (1 / 2, 0)) ∈ unitTile := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with t ht ht'
    exact line_mem_unitTile hq ⟨le_of_lt ht', ht⟩
  have hl : Tendsto (fun t : ℝ => q + t • (q - (1 / 2, 0))) (𝓝[≤] 0) (𝓝[unitTile] q) := by
    have hg : Continuous fun t : ℝ => q + t • (q - (1 / 2, 0)) := by fun_prop
    exact tendsto_nhdsWithin_iff.2 ⟨by simpa using (hg.tendsto 0).mono_left nhdsWithin_le_nhds, hI⟩
  filter_upwards [((hc a q hq).tendsto.comp hl).eventually
    (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) (f (tile a q)))] with t ht
  exact (isBoundaryPoint_iff_extChartAt_apply_zero ht).1 (hf _)

namespace IsSplit

variable {Γ : RibbonGraph W} {Γ' : RibbonGraph W'} {t : ι → Fin Γ.arcs × Bool}
  {t' : ι → Fin Γ'.arcs × Bool} (h : IsSplit i i' j j') (hΓ : Γ.IsTiled i tile t)
  (hΓ' : Γ'.IsTiled i' tile t')

include h

theorem symm : IsSplit i' i j' j where
  isClosedEmbedding := h.isClosedEmbedding'
  isClosedEmbedding' := h.isClosedEmbedding
  contMDiff := h.contMDiff'
  contMDiff' := h.contMDiff
  injective_mfderiv := h.injective_mfderiv'
  injective_mfderiv' := h.injective_mfderiv
  apply_eq m := (h.apply_eq m).symm
  exists_eq w w' e := (h.exists_eq w' w e.symm).imp fun _ h => h.symm
  range_union := (union_comm _ _).trans h.range_union

include hΓ hΓ'

/-- The thickened graphs agree on the surface. -/
theorem mem_body_iff {w : W.W} {w' : W'.W} (e : j w = j' w') : w ∈ Γ.body ↔ w' ∈ Γ'.body := by
  obtain ⟨m, rfl, rfl⟩ := h.exists_eq w w' e
  rw [hΓ.mem_body_iff, hΓ'.mem_body_iff]

theorem mem_interior_iff {w : W.W} {w' : W'.W} (e : j w = j' w') :
    w ∈ interior Γ.body ↔ w' ∈ interior Γ'.body := by
  obtain ⟨m, rfl, rfl⟩ := h.exists_eq w w' e
  rw [hΓ.mem_interior_iff, hΓ'.mem_interior_iff]

/-- A vector that points out of both thickened graphs points out of their union. -/
theorem pointsOut_union {x : V.W} {v : EuclideanSpace ℝ (Fin (2 + 1))}
    (hv : ∀ w, j w = x → PointsOut (extChartAt (𝓡∂ (2 + 1)) x ∘ j) Γ.body w v)
    (hv' : ∀ w, j' w = x → PointsOut (extChartAt (𝓡∂ (2 + 1)) x ∘ j') Γ'.body w v) :
    PointsOut (extChartAt (𝓡∂ (2 + 1)) x) (j '' Γ.body ∪ j' '' Γ'.body) x v :=
  PointsOut.union h.isClosedEmbedding h.isClosedEmbedding' h.range_union
    (fun _ _ => h.mem_body_iff hΓ hΓ') (fun _ _ => h.mem_interior_iff hΓ hΓ')
    (fun _ => exists_segment_extChartAt x) hv hv'

/-- **Vectors that point out of both thickened graphs.** -/
theorem exists_pointsOut (x : V.W) : ∃ v,
    PointsOut (extChartAt (𝓡∂ (2 + 1)) x) (j '' Γ.body ∪ j' '' Γ'.body) x v := by
  have hj := h.isClosedEmbedding.injective
  have hj' := h.isClosedEmbedding'.injective
  by_cases hx : x ∈ range j
  · obtain ⟨w, rfl⟩ := hx
    by_cases hx' : j w ∈ range j'
    · obtain ⟨w', e⟩ := hx'
      obtain ⟨m, rfl, rfl⟩ := h.exists_eq w w' e.symm
      refine ⟨tileVector (j ∘ i) tile m, h.pointsOut_union hΓ hΓ' (fun w e => ?_) fun w e' => ?_⟩
      · rw [hj e]
        exact hΓ.pointsOut h.contMDiff h.injective_mfderiv m
      · rw [hj' (e'.trans e.symm), show j ∘ i = j' ∘ i' from funext h.apply_eq, ← e]
        exact hΓ'.pointsOut h.contMDiff' h.injective_mfderiv' m
    · obtain ⟨v, hv⟩ := Γ.exists_pointsOut_comp h.contMDiff h.injective_mfderiv w
      exact ⟨v, h.pointsOut_union hΓ hΓ' (fun w' e => hj e ▸ hv) fun w' e => (hx' ⟨w', e⟩).elim⟩
  · obtain ⟨w, rfl⟩ := (h.range_union.superset (mem_univ x)).resolve_left hx
    obtain ⟨v, hv⟩ := Γ'.exists_pointsOut_comp h.contMDiff' h.injective_mfderiv' w
    exact ⟨v, h.pointsOut_union hΓ hΓ' (fun w' e => (hx ⟨w', e⟩).elim) fun w' e => hj' e ▸ hv⟩

/-- The direction from the middle of a tile in the boundary points out of both thickened graphs and
out of a thickened graph in the whole manifold. -/
theorem exists_pointsOut_boundary {L κ : Type*} {s : L → W.W} {tile : κ → ℝ × ℝ → L}
    {u : κ → Fin Γ.arcs × Bool} (hs : Γ.IsTiled s tile u) {Δ : RibbonGraph V}
    {b : κ → Fin Δ.arcs × Bool} (hΔ : Δ.IsTiled (j ∘ s) tile b)
    (hb : ∀ l, j (s l) ∈ (𝓡∂ (2 + 1)).boundary V.W) (hd : Disjoint (range s) (range i)) (l : L) :
    ∃ v : EuclideanSpace ℝ (Fin (2 + 1)), v 0 = 0 ∧
      PointsOut (extChartAt (𝓡∂ (2 + 1)) (j (s l))) (j '' Γ.body ∪ j' '' Γ'.body) (j (s l)) v ∧
        PointsOut (extChartAt (𝓡∂ (2 + 1)) (j (s l))) Δ.body (j (s l)) v := by
  refine ⟨tileVector (j ∘ s) tile l, tileVector_apply_zero hb hΔ.continuousOn l,
    h.pointsOut_union hΓ hΓ' (fun w e => ?_) (fun w e => ?_),
    hΔ.pointsOut (j := id) contMDiff_id (fun w => ?_) l⟩
  · rw [h.isClosedEmbedding.injective e]
    exact hs.pointsOut h.contMDiff h.injective_mfderiv l
  · obtain ⟨m, e, -⟩ := h.exists_eq _ _ e.symm
    exact (hd.ne_of_mem (mem_range_self l) (mem_range_self m) e.symm).elim
  · rw [mfderiv_id]
    exact Function.injective_id

/-- **Flows out of both thickened graphs and out of a thickened graph in the whole manifold** that
agree on the boundary, if the graphs end there in the same tiles. -/
theorem exists_flows {L N κ κ' : Type*} {s : L → W.W} {s' : N → W'.W} {tileL : κ → ℝ × ℝ → L}
    {tileN : κ' → ℝ × ℝ → N} {u : κ → Fin Γ.arcs × Bool} {u' : κ' → Fin Γ'.arcs × Bool}
    (hs : Γ.IsTiled s tileL u) (hs' : Γ'.IsTiled s' tileN u') {Δ : RibbonGraph V}
    {b : κ → Fin Δ.arcs × Bool} {b' : κ' → Fin Δ.arcs × Bool} (hΔ : Δ.IsTiled (j ∘ s) tileL b)
    (hΔ' : Δ.IsTiled (j' ∘ s') tileN b')
    (hb : (𝓡∂ (2 + 1)).boundary V.W = range (j ∘ s) ∪ range (j' ∘ s'))
    (hd : Disjoint (range s) (range i)) (hd' : Disjoint (range s') (range i')) :
    ∃ F F' : Flow ℝ V.W,
      (∀ t x, F t x ∈ (𝓡∂ (2 + 1)).boundary V.W ↔ x ∈ (𝓡∂ (2 + 1)).boundary V.W) ∧
      (∀ t x, F' t x ∈ (𝓡∂ (2 + 1)).boundary V.W ↔ x ∈ (𝓡∂ (2 + 1)).boundary V.W) ∧
      (∀ t < 0, ∀ x ∈ j '' Γ.body ∪ j' '' Γ'.body,
        F t x ∈ interior (j '' Γ.body ∪ j' '' Γ'.body)) ∧
      (∀ t < 0, ∀ x ∈ Δ.body, F' t x ∈ interior Δ.body) ∧
        ∀ t, ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.W, F t x = F' t x := by
  refine exists_flows_of_pointsOut
    ((h.isClosedEmbedding.isClosedMap _ Γ.isCompact_body.isClosed).union
      (h.isClosedEmbedding'.isClosedMap _ Γ'.isCompact_body.isClosed)) Δ.isCompact_body.isClosed
    (fun x hx => ?_) (fun x _ _ => h.exists_pointsOut hΓ hΓ' x)
    fun x hx _ => (Δ.exists_pointsOut_body hx).imp fun v h => h.2
  rcases hb.subset hx with ⟨l, rfl⟩ | ⟨n, rfl⟩
  · exact h.exists_pointsOut_boundary hΓ hΓ' hs hΔ (fun l => hb.superset (Or.inl ⟨l, rfl⟩)) hd l
  · rw [union_comm]
    exact h.symm.exists_pointsOut_boundary hΓ' hΓ hs' hΔ'
      (fun n => hb.superset (Or.inr ⟨n, rfl⟩)) hd' n

end IsSplit

end FurtherTheory.GraphHQFT

end
