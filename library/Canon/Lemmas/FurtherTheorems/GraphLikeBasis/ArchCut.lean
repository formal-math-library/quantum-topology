/-
States of the graph with a loop round a new hole, in the cells round the hole.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CellWalk
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchCells
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopAdded
import Canon.Lemmas.Skein.CableCentre

/-!
# States round a new hole, cut by cells

The graph with a loop round a new hole consists, beyond the rim, of a disc above the hole and a
strip below it.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.exists_perm_endPoint`: the strands at the rim are those of
  the edge.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.mem_archDisc`,
  `FurtherTheorems.GraphLikeBasis.IsArchSite.mem_archStrip`: the new graph in the cells round the hole.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.isTangleState_inter`: a state of the new graph, cut off at
  the rim, is a state of the old graph.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The disc of the new graph lies in the upper cell. -/
theorem archRaise_mem_archUpper {p : ℝ × ℝ} (hp : p ∈ archDisc) : archRaise p ∈ archUpper :=
  archRaise_mem_of_archDisc hp

/-- The new strip lies in the lower cell. -/
theorem archRaise_mem_archLower {p : ℝ × ℝ} (hp : p ∈ archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    archRaise p ∈ archLower := by
  have h1 := archRaise_mem_of_archStrip hp
  exact ⟨h1.1.trans (by norm_num), by linarith [h1.2.1], h1.2.2⟩

/-- Where the two cells meet the raised points come from the axis. -/
theorem eq_zero_of_archRaise_mem {p : ℝ × ℝ} (h1 : archRaise p ∈ archUpper)
    (h2 : archRaise p ∈ archLower) : p.2 = 0 := by
  obtain ⟨h3, h4⟩ := eq_one_of_mem_archUpper h1 h2
  have h5 : archStep p.1 = 1 := h3
  rw [archRaise_apply, h5] at h4
  linarith

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

/-- A tangle state lies in its graph. -/
theorem subset_support_of_isTangleState {colour : Fin nE → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    (hC : G.IsTangleState colour D C) : C ⊆ G.support :=
  hC.1.trans (union_subset_union_left _ (iUnion_mono fun _ => iUnion_subset fun _ => Subset.rfl))

namespace IsArchSite

variable (hs : IsArchSite G h ρ X)
include hs

/-- The graph does not meet the part of the chart below the rim. -/
theorem notMem_pointSurface {p : ℝ × ℝ} (hp : p.2 < 4) : X p ∉ G.pointSurface := fun hX =>
  hp.not_ge (hs.isRimChart.nonneg_iff.1 (hs.nonneg _ hX))

/-- Below the rim and on it the chart meets no disc of another vertex. -/
theorem notMem_disc {v : Fin nV} (hv : v ≠ G.ends h.1 h.2) {p : ℝ × ℝ} (hp : p.2 ≤ 4) :
    X p ∉ G.disc v := fun hX => by
  obtain ⟨t, ht, hpt⟩ := hs.exists_eq_strip hp (hs.disc_subset hv hX)
  obtain ⟨b, hb, s, hs', he⟩ := (G.strip_inter_disc h.1 v).subset
    ⟨⟨_, IsArchSite.end_mem h.2 ht, hpt.symm⟩, hX⟩
  have h1 := (G.strip_injective h.1 h.1 _ (IsArchSite.end_mem b hs') _
    (IsArchSite.end_mem h.2 ht) (he.trans hpt)).2
  have h2 : b = h.2 := by
    have := congrArg Prod.fst h1
    cases b <;> cases h.2 <;> simp_all
  exact hv (by rw [← hb, h2])

/-- Below the rim and on it the chart meets no other strip. -/
theorem notMem_strip {e : Fin nE} (he : e ≠ h.1) {p : ℝ × ℝ} (hp : p.2 ≤ 4) :
    X p ∉ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨q, hq, hqp⟩
  obtain ⟨t, ht, hpt⟩ := hs.exists_eq_strip hp (hqp ▸ IsArchSite.strip_mem hq)
  exact he (G.strip_injective e h.1 q hq _ (IsArchSite.end_mem h.2 ht) (hqp.trans hpt)).1

/-- The strands at the rim are those of the edge, in their order or in the opposite one. -/
theorem exists_perm_endPoint : ∃ τ : ∀ n, Equiv.Perm (Fin n),
    ((∀ n, τ n = 1) ∨ ∀ n, τ n = Fin.revPerm) ∧ ∀ (colour : Fin nE → ℕ) k,
      X (3 + 3 / 2 * Skein.cableCentre (colour h.1) k, 4) = G.endPoint colour h.1 h.2 (τ _ k) := by
  obtain ⟨ε, rfl | rfl, hend⟩ := hs.end_eq
  · refine ⟨fun _ => 1, Or.inl fun _ => rfl, fun colour k => ?_⟩
    rw [hend _ (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo k)), one_mul]
    rfl
  · refine ⟨fun _ => Fin.revPerm, Or.inr fun _ => rfl, fun colour k => ?_⟩
    rw [hend _ (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo k)), neg_one_mul,
      ← Skein.cableCentre_rev]
    rfl

/-- In the upper cell the new graph is its disc. -/
theorem mem_archDisc {x : F} (hx : x ∈ X '' archUpper)
    (hA : x ∈ (archGraph hs.comp_archRaise).support) : x ∈ (X ∘ archRaise) '' archDisc := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [support_archGraph] at hA
  rcases hA with hA | ⟨q, hq | hq, hqp⟩
  · obtain ⟨x, y⟩ := p
    have hy : y = 4 := le_antisymm hp.2.2 (not_lt.1 fun h1 => hs.notMem_pointSurface h1 hA)
    subst hy
    refine ⟨(x, 4), ⟨⟨by norm_num, le_rfl⟩, ?_, ?_⟩, by rw [comp_apply, archRaise_four]⟩
    · have h1 : |x - 3| ≤ 3 / 2 := hp.1
      show |x - 3| ≤ 11 / 8 + 4 / 32
      linarith
    · show 25 / 16 ≤ (x - 3) ^ 2 + 4 ^ 2
      nlinarith [sq_nonneg (x - 3)]
  · exact ⟨q, hq, hqp⟩
  · have h1 := hs.isRimChart.injective hqp
    subst h1
    have h5 := eq_zero_of_archRaise_mem hp (archRaise_mem_archLower hq)
    refine ⟨q, ?_, rfl⟩
    rw [image_archStrip] at hq
    obtain ⟨-, h6, h7⟩ := hq
    rw [h5] at h6 h7
    refine ⟨by simp [h5], ?_, by rw [h5]; exact h6⟩
    rw [h5, zero_div, add_zero]
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

/-- In the lower cell the new graph is its strip. -/
theorem mem_archStrip {x : F} (hx : x ∈ X '' archLower)
    (hA : x ∈ (archGraph hs.comp_archRaise).support) :
    x ∈ (X ∘ archRaise) '' (archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [support_archGraph] at hA
  have hp4 : p.2 < 4 := by linarith [hp.2.2, (archStep_mem p.1).2]
  rcases hA with hA | ⟨q, hq | hq, hqp⟩
  · exact (hs.notMem_pointSurface hp4 hA).elim
  · have h1 := hs.isRimChart.injective hqp
    subst h1
    have h5 := eq_zero_of_archRaise_mem (archRaise_mem_archUpper hq) hp
    refine ⟨q, ?_, rfl⟩
    rw [image_archStrip]
    obtain ⟨-, h6, h7⟩ := hq
    rw [h5] at h6 h7
    refine ⟨h5.le, by rw [h5]; exact h7, ?_⟩
    rw [h5]
    have h8 := abs_le.1 h6
    nlinarith [h8.1, h8.2]
  · exact ⟨q, hq, hqp⟩

section

variable {colour : Fin (nE + 1) → ℕ}

/-- The new graph has the incidences of the old one with a loop added. -/
theorem isLoopAdded_archGraph : IsLoopAdded G h (archGraph hs) :=
  ⟨hs.card_eq_one_iff, fun e => congrFun (archGraph_ends_castSucc hs e), archGraph_ends_last hs⟩

/-- The old edges keep the ends of their strands. -/
theorem endPoint_castSucc (e : Fin nE) (b : Bool) :
    (archGraph hs).endPoint colour e.castSucc b = G.endPoint (fun e => colour e.castSucc) e b := by
  funext k
  simp [Skein.StripGraph.endPoint]

/-- The old edges keep the ends of their strands. -/
theorem diagramPoint_castSucc (e : Fin nE) : (archGraph hs).diagramPoint colour e.castSucc =
    G.diagramPoint (fun e => colour e.castSucc) e := by
  rw [Skein.StripGraph.diagramPoint, Skein.StripGraph.diagramPoint, hs.endPoint_castSucc,
    hs.endPoint_castSucc]

/-- The other vertices keep the ends of the strands. -/
theorem vertexPoints_of_ne {v : Fin nV} (hv : v ≠ G.ends h.1 h.2) :
    (archGraph hs).vertexPoints colour v = G.vertexPoints (fun e => colour e.castSucc) v := by
  ext x
  simp only [Skein.StripGraph.vertexPoints, hs.isLoopAdded_archGraph.halfEdges_of_ne hv,
    Finset.mem_map, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨h', hh', rfl⟩, k, rfl⟩
    exact ⟨h', hh', k, (congrFun (hs.endPoint_castSucc (colour := colour) h'.1 h'.2) k).symm⟩
  · rintro ⟨h', hh', k, rfl⟩
    exact ⟨_, ⟨h', hh', rfl⟩, k, congrFun (hs.endPoint_castSucc (colour := colour) h'.1 h'.2) k⟩

/-- The state of the new graph, cut off at the rim, is a state of the old graph. -/
theorem isTangleState_inter {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    (hC : (archGraph hs).IsTangleState colour D C) :
    G.IsTangleState (fun e => colour e.castSucc) (fun e => D e.castSucc) (C ∩ G.pointSurface) := by
  have hstrip : ∀ e, C ∩ G.pointSurface ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun e => by
    have h1 : G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ G.pointSurface := fun x hx =>
      Or.inr (mem_iUnion.2 ⟨e, hx⟩)
    rw [inter_assoc, inter_eq_right.2 h1]
  refine ⟨inter_subset_right, fun e b => ?_, fun e => ?_, fun v hv => ?_⟩
  · have h1 := hC.2.1 e.castSucc b
    rw [archGraph_strip_castSucc, hs.endPoint_castSucc] at h1
    have h2 : (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 ⊆ G.pointSurface := by
      rintro _ ⟨s, hs', rfl⟩
      exact IsArchSite.strip_mem (IsArchSite.end_mem b hs')
    rw [inter_assoc, inter_eq_right.2 h2, h1]
  · have h1 := hC.2.2.1 e.castSucc
    rwa [archGraph_strip_castSucc, hs.diagramPoint_castSucc, ← hstrip] at h1
  · have hvu : v ≠ G.ends h.1 h.2 := fun h' => hv ((hs.card_eq_one_iff v).2 h')
    have hE := hs.isLoopAdded_archGraph.halfEdges_of_ne hvu
    have h1 := hC.2.2.2 v (by rwa [hE, Finset.card_map])
    rw [archGraph_disc_of_ne hs hvu, hs.vertexPoints_of_ne hvu] at h1
    rw [inter_assoc, inter_eq_right.2 (hs.disc_subset hvu)]
    intro x hx
    obtain ⟨a, ha, b, hb, hab, k, k', hk⟩ := h1 x hx
    rw [hE] at ha hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    refine ⟨a', ha', b', hb', ne_of_apply_ne _ hab, k, k', hk.trans ?_⟩
    exact congrArg₂ (fun y z => ({y, z} : Set F))
      (congrFun (hs.endPoint_castSucc (colour := colour) a'.1 a'.2) k)
      (congrFun (hs.endPoint_castSucc (colour := colour) b'.1 b'.2) k')

end

end IsArchSite

end FurtherTheorems.GraphLikeBasis
