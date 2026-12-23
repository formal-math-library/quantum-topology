/-
The nodes of a joined curve at which edges end.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.DomainBundles
import Canon.Lemmas.GromovWitten.CurveGraph.Nodes
import Canon.Lemmas.GromovWitten.FixedMaps.MovingDeformations

/-!
# The nodes at which edges end

Let a curve with nodes be put together along a graph.  It has a node at every end of an edge that is
attached to a curve, and at every point where two edges meet.  A torus that turns the spheres of the
edges moves the two tangent lines of such a node.  It does not move those of the other nodes.

## Main definitions

* `GromovWitten.CurveGraph.IsJoined.coverNode`: the nodes at which edges end.

## Main results

* `GromovWitten.CurveGraph.IsJoined.injective_coverNode`
* `GromovWitten.CurveGraph.IsJoined.zeroWeight_coverNode`: the weights of the torus at the nodes.
-/

open Function Set RiemannSurface Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint eq_of_mem_node IsRotation)

variable {V E : Type} [DecidableEq V] [Fintype E] {n : ℕ} {Γ : CurveGraph V E n}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}

/-- Not more edges end at a vertex than are listed there. -/
theorem card_edgeEnds_le (v : V) : (Γ.edgeEnds v).card ≤ (Γ.slots v).length := by
  classical
  refine (Finset.card_le_card_of_injOn Sum.inl (fun s hs => ?_)
    Sum.inl_injective.injOn).trans (Γ.slots v).toFinset_card_le
  exact List.mem_toFinset.2 (mem_slots.2 (mem_edgeEnds.1 hs))

namespace IsJoined

/-- **The nodes at which edges end**: one at every end that is attached to a curve, and one at every
point where two edges meet.  The other nodes are those of the curves of the vertices. -/
theorem exists_nodes (hD : Γ.IsJoined C D i j) :
    ∃ κ : Γ.CurveEnd ⊕ Γ.DoublePoint → Fin D.nodes,
      (∀ s, s((D.node (κ (.inl s))).1, (D.node (κ (.inl s))).2) =
        s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2))) ∧
      (∀ v : Γ.DoublePoint, ∃ s t, s ≠ t ∧ (∀ r, r ∈ Γ.edgeEnds v ↔ r = s ∨ r = t) ∧
        s((D.node (κ (.inr v))).1, (D.node (κ (.inr v))).2) =
          s(j s.1 (endPoint s.2), j t.1 (endPoint t.2))) ∧
      ∀ l, (∃ x, κ x = l) ∨ ∃ v, ¬ Γ.IsPoint v ∧
        (D.node l).1 ∈ range (i v) ∧ (D.node l).2 ∈ range (i v) := by
  have h1 (s : Γ.CurveEnd) : ∃ k, s((D.node k).1, (D.node k).2) =
      s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2)) :=
    (hD.mem_nodePairs _).2 (.inr (.inl ⟨_, endMark s, s.1, s.2, getElem?_endMark s, rfl⟩))
  have h2 (v : Γ.DoublePoint) : ∃ k, ∃ s t, s ≠ t ∧ (∀ r, r ∈ Γ.edgeEnds v ↔ r = s ∨ r = t) ∧
      s((D.node k).1, (D.node k).2) = s(j s.1 (endPoint s.2), j t.1 (endPoint t.2)) := by
    classical
    obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 v.2.2
    replace h (r : E × Bool) : r ∈ Γ.edgeEnds v ↔ r = s ∨ r = t := by simp [h]
    have hs : Γ.slotVertex (.inl s) = v := mem_edgeEnds.1 ((h s).2 (.inl rfl))
    have ht : Γ.slotVertex (.inl t) = v := mem_edgeEnds.1 ((h t).2 (.inr rfl))
    obtain ⟨k, hk⟩ := (hD.mem_nodePairs _).2 (.inr (.inr ⟨s, t, hst, hs.trans ht.symm,
      hs ▸ v.2.1, rfl⟩))
    exact ⟨k, s, t, hst, h, hk⟩
  choose κ₁ hκ₁ using h1
  choose κ₂ hκ₂ using h2
  refine ⟨Sum.elim κ₁ κ₂, hκ₁, hκ₂, fun l => ?_⟩
  have hl : s((D.node l).1, (D.node l).2) ∈ D.nodePairs := ⟨l, rfl⟩
  rcases (hD.mem_nodePairs _).1 hl with ⟨v, hv, w, -, hw⟩ | ⟨v, x, s, hv, hx, hs⟩ |
    ⟨s, t, hst, hv, hp, hs⟩
  · refine .inr ⟨v, hv, ?_, ?_⟩
    · obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hw ▸ Sym2.mem_mk_left _ _)
      exact ⟨x, hx⟩
    · obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hw ▸ Sym2.mem_mk_right _ _)
      exact ⟨x, hx⟩
  · obtain rfl := slotVertex_of_getElem? hx
    exact .inl ⟨.inl ⟨s, hv⟩, eq_of_mem_node (x := j s.1 (endPoint s.2))
      ((hκ₁ ⟨s, hv⟩).symm ▸ Sym2.mem_mk_right _ _) (hs ▸ Sym2.mem_mk_right _ _)⟩
  · classical
    have hc : (Γ.edgeEnds (Γ.slotVertex (.inl s))).card = 2 := by
      refine le_antisymm ((card_edgeEnds_le _).trans ?_) ?_
      · rw [IsPoint] at hp
        omega
      · rw [← Finset.card_pair hst]
        refine Finset.card_le_card fun r hr => mem_edgeEnds.2 ?_
        rcases Finset.mem_insert.1 hr with rfl | hr
        · rfl
        · rw [Finset.mem_singleton.1 hr]
          exact hv.symm
    obtain ⟨s', t', -, h, hk⟩ := hκ₂ ⟨_, hp, hc⟩
    refine .inl ⟨.inr ⟨_, hp, hc⟩, eq_of_mem_node (x := j s.1 (endPoint s.2)) (hk.symm ▸ ?_)
      (hs ▸ Sym2.mem_mk_left _ _)⟩
    rcases (h s).1 (mem_edgeEnds.2 rfl) with rfl | rfl
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

variable (hD : Γ.IsJoined C D i j)

/-- The node at an end of an edge that is attached to a curve, or at a point where edges meet. -/
def coverNode : Γ.CurveEnd ⊕ Γ.DoublePoint → Fin D.nodes :=
  hD.exists_nodes.choose

/-- The branches of the node of an edge and a curve. -/
theorem coverNode_inl (s : Γ.CurveEnd) :
    s((D.node (hD.coverNode (.inl s))).1, (D.node (hD.coverNode (.inl s))).2) =
      s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2)) :=
  hD.exists_nodes.choose_spec.1 s

/-- The branches of the node of two edges. -/
theorem coverNode_inr [DecidableEq E] (v : Γ.DoublePoint) :
    ∃ s t, s ≠ t ∧ Γ.edgeEnds v = {s, t} ∧
      s((D.node (hD.coverNode (.inr v))).1, (D.node (hD.coverNode (.inr v))).2) =
        s(j s.1 (endPoint s.2), j t.1 (endPoint t.2)) := by
  obtain ⟨s, t, hst, h, hn⟩ := hD.exists_nodes.choose_spec.2.1 v
  exact ⟨s, t, hst, Finset.ext fun r => by simp [h r], hn⟩

/-- The other nodes are on the curves of the vertices. -/
theorem exists_coverNode (l : Fin D.nodes) : (∃ x, hD.coverNode x = l) ∨
    ∃ v, ¬ Γ.IsPoint v ∧ (D.node l).1 ∈ range (i v) ∧ (D.node l).2 ∈ range (i v) :=
  hD.exists_nodes.choose_spec.2.2 l

/-- Different ends have different nodes. -/
theorem injective_coverNode : Injective hD.coverNode := by
  classical
  have hv {v : Γ.DoublePoint} {s t : E × Bool} (h : Γ.edgeEnds v = {s, t}) :
      Γ.ends s.1 s.2 = v :=
    mem_edgeEnds.1 (h ▸ Finset.mem_insert_self s {t})
  have h12 (s : Γ.CurveEnd) (v : Γ.DoublePoint) :
      hD.coverNode (.inl s) ≠ hD.coverNode (.inr v) := by
    intro h
    obtain ⟨r, t, -, -, h2⟩ := hD.coverNode_inr v
    rw [← h, hD.coverNode_inl s] at h2
    have h3 : i _ ((C _).mark (endMark s)) ∈ s(j r.1 (endPoint r.2), j t.1 (endPoint t.2)) :=
      h2 ▸ Sym2.mem_mk_left _ _
    exact (Sym2.mem_iff.1 h3).elim (hD.curve_ne_cover s.2 _ _ _) (hD.curve_ne_cover s.2 _ _ _)
  rintro (s | v) (t | w) h
  · have h1 := hD.coverNode_inl s
    rw [h, hD.coverNode_inl t] at h1
    have h3 : j t.1.1 (endPoint t.1.2) ∈
        s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2)) := h1 ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.1 h3 with h3 | h3
    · exact absurd h3.symm (hD.curve_ne_cover s.2 _ _ _)
    · exact congrArg _ (Subtype.ext (hD.end_injective h3.symm))
  · exact absurd h (h12 s w)
  · exact absurd h.symm (h12 t v)
  · obtain ⟨r, t, -, hrt, h1⟩ := hD.coverNode_inr v
    obtain ⟨r', t', -, hrt', h2⟩ := hD.coverNode_inr w
    rw [h, h2] at h1
    have h3 : j r.1 (endPoint r.2) ∈ s(j r'.1 (endPoint r'.2), j t'.1 (endPoint t'.2)) :=
      h1 ▸ Sym2.mem_mk_left _ _
    refine congrArg _ (Subtype.ext ?_)
    rcases Sym2.mem_iff.1 h3 with h3 | h3
    · rw [← hv hrt, hD.end_injective h3, hv hrt']
    · rw [← hv hrt, hD.end_injective h3, hv (hrt'.trans (Finset.pair_comm _ _))]

/-! ### The weights of a torus -/

variable {c : E → ℂ} {ζ : atlas ℂ D.carrier → ℂ → ℂ} (hr : IsRotation D.specialSet j c ζ)

include hr in
omit [Fintype E] in
/-- The weight of the torus on the tangent line at an end of an edge. -/
theorem zeroWeight_cover (s : E × Bool) : zeroWeight ζ (j s.1 (endPoint s.2)) = endWeight c s := by
  obtain ⟨k, s⟩ := s
  cases s with
  | false =>
    exact (hr.zeroWeight_apply (FixedMaps.fieldValue_sphereField_zero ..)).trans
      (FixedMaps.zeroWeight_sphereField_zero _)
  | true =>
    exact (hr.zeroWeight_apply ((FixedMaps.fieldValue_sphereField_infty ..).trans neg_zero)).trans
      (FixedMaps.zeroWeight_sphereField_infty _)

include hD hr

/-- The torus does not move the curves of the vertices. -/
theorem zeroWeight_curve {v : V} (hv : ¬ Γ.IsPoint v) (x : (C v).carrier) :
    zeroWeight ζ (i v x) = 0 := by
  rw [zeroWeight, (hr.eventuallyEq_zero (mem_chart_target ℂ _) fun k hk => ?_).deriv_eq,
    deriv_const]
  rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)] at hk
  obtain ⟨p, hp⟩ := hk
  exact hD.curve_ne_cover hv x k p hp.symm

/-- The torus smooths the nodes at which edges end with these weights. -/
theorem zeroWeight_coverNode (x : Γ.CurveEnd ⊕ Γ.DoublePoint) :
    zeroWeight ζ (D.node (hD.coverNode x)).1 + zeroWeight ζ (D.node (hD.coverNode x)).2 =
      Γ.nodeWeight c x := by
  have h {p q p' q' : D.carrier} (h : s(p, q) = s(p', q')) :
      zeroWeight ζ p + zeroWeight ζ q = zeroWeight ζ p' + zeroWeight ζ q' := by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, add_comm _ _]
  cases x with
  | inl s =>
    rw [h (hD.coverNode_inl s), hD.zeroWeight_curve hr s.2, zero_add, zeroWeight_cover hr]
    rfl
  | inr v =>
    classical
    obtain ⟨s, s', hs, hv, hn⟩ := hD.coverNode_inr v
    rw [h hn, zeroWeight_cover hr, zeroWeight_cover hr, nodeWeight, Sum.elim_inr, hv,
      Finset.sum_pair hs]

/-- The other nodes are not moved. -/
theorem zeroWeight_of_ne_coverNode {l : Fin D.nodes} (hl : ∀ x, hD.coverNode x ≠ l) :
    zeroWeight ζ (D.node l).1 + zeroWeight ζ (D.node l).2 = 0 := by
  obtain ⟨x, hx⟩ | ⟨v, hv, ⟨x, hx⟩, y, hy⟩ := hD.exists_coverNode l
  · exact absurd hx (hl x)
  · rw [← hx, ← hy, hD.zeroWeight_curve hr hv, hD.zeroWeight_curve hr hv, add_zero]

end IsJoined

end GromovWitten.CurveGraph
