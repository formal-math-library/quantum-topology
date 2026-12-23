/-
The laws of a foam hold for the piece with standard walls.
-/
import Canon.Lemmas.FloerLinks.RootValue.DiscBoundary
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.EndLinks
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.StandardWalls
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepStars

/-!
# The piece with standard walls is a foam

At every vertex of the piece with standard walls the link is that of a point of a foam and the
cyclic orders are compatible.  In the planes these are the laws of collars, at the centres of the
rectangles those of fans, over the ends of segments that leave the set those of two layers or of
turns, and elsewhere the triangles at the vertex are those of the given foam.

## Main results

* `FloerLinks.TangleMaps.WallFrame.fan_laws`: the laws at every vertex.
* `FloerLinks.TangleMaps.WallFrame.exists_standardWalls`: a realisation with standard walls.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

open LinkCorners

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- The cyclic orders of the right-hand rule are lawful at the bindings. -/
theorem fan_isRightHanded :
    IsRightHanded (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) where
  vertex_injective := h.fan_vertex_injective
  prev_of_binding := next_of_binding_of_edgeShape h.fan_vertex_injective h.fan_edgeShape
  exists_thick := exists_thick_of_edgeShape h.fan_vertex_injective h.fan_edgeShape
  order s hs := (thick_of_edgeShape h.fan_vertex_injective h.fan_edgeShape s hs).2

/-- The laws in the lower plane. -/
theorem lower_plane_laws {t : Fin (fanSize U W ε ε')} {k : Fin 3} {p : ℝ × ℝ}
    (hv : fanVertex U W ε ε' t k = (p, 0)) :
    IsBoundaryLink (linkGraph (fanVertex U W ε ε') (p, 0)) ∧
      IsCompatibleAt (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) (p, 0) := by
  obtain ⟨fan, hfan, hcov⟩ := h.exists_lower_fan
  obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k (congrArg Prod.snd hv)
  obtain ⟨r, hr⟩ := (hfan e j).2
  have hk : collarFan (Γ.head e) (Γ.tail e) 0 ε j (k - r) = (p, 0) := by
    rw [← hr, sub_add_cancel, hv]
  have hp : Nonempty (Γ.SegmentsAt p) := by
    have := RootValue.collarFan_end h.pos.ne _ _ (congrArg Prod.snd hk)
    rw [hk] at this
    exact ⟨⟨e, this.symm.imp Eq.symm Eq.symm⟩⟩
  exact plane_link h.fan_isRightHanded Γ fan Γ.head Γ.tail (fun _ => Or.inr ⟨rfl, rfl⟩) h.pos.ne
    (fun e j => (hfan e j).2) hcov hp

/-- The laws in the upper plane. -/
theorem upper_plane_laws {t : Fin (fanSize U W ε ε')} {k : Fin 3} {p : ℝ × ℝ}
    (hv : fanVertex U W ε ε' t k = (p, 1)) :
    IsBoundaryLink (linkGraph (fanVertex U W ε ε') (p, 1)) ∧
      IsCompatibleAt (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) (p, 1) := by
  obtain ⟨fan, hfan, hcov⟩ := h.exists_upper_fan
  obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k (congrArg Prod.snd hv)
  obtain ⟨r, hr⟩ := (hfan e j).2
  have hne : (1 : ℝ) ≠ 1 - ε' := by linarith [h.posTop]
  have hk : collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε') j (k - r) = (p, 1) := by
    rw [← hr, sub_add_cancel, hv]
  have hp : Nonempty (Γ'.SegmentsAt p) := by
    have := RootValue.collarFan_end hne _ _ (congrArg Prod.snd hk)
    rw [hk] at this
    exact ⟨⟨e, this.imp Eq.symm Eq.symm⟩⟩
  exact plane_link h.fan_isRightHanded Γ' fan Γ'.tail Γ'.head (fun _ => Or.inl ⟨rfl, rfl⟩) hne
    (fun e j => (hfan e j).2) hcov hp

/-- A vertex off the planes that is in no cell is one of the piece alone: all triangles of the
given foam there lie over the set. -/
theorem isLocal_of_no_cell {v : (ℝ × ℝ) × ℝ}
    (hno : ∀ c : FanCell U W ε ε', v ∉ range (cellVertex U W ε ε' c)) {t u : Fin W.numTriangles}
    (ht : IsLocal U W t) (hvt : v ∈ range (W.vertex t)) (hvu : v ∈ range (W.vertex u)) :
    IsLocal U W u := by
  classical
  by_contra hu
  obtain ⟨i, hi⟩ := hvu
  obtain ⟨m, hm⟩ := hvt
  have hp : v.1 ∈ U := hm ▸ ht m
  obtain ⟨e, hout, hseg, hend⟩ := h.wall_at hu (i := i) (hi.symm ▸ hp)
  rw [hi] at hseg hend
  rcases (innerAt U Γ v.1).eq_empty_or_nonempty with hnone | hin
  · exact h.fst_ne_of_isLocal hp (mem_iUnion.2 ⟨e, hseg⟩)
      (h.isArcEnd.notMem_interior hout hseg) hnone ht m (congrArg Prod.fst hm)
  · have he := (hend hin).1
    obtain ⟨z, hz, hvz⟩ := h.exists_step_of_vertex hp he hout hin (congrArg Prod.fst hm)
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    obtain ⟨c, -, hc₁, hc₂⟩ := exists_cell_of_step he hout hl
    rw [hm] at hvz
    refine hno c ?_
    rcases hvz with q | q
    · rwa [show v = (v.1, z.1) from Prod.ext rfl q]
    · rwa [show v = (v.1, z.2) from Prod.ext rfl q]

/-- The laws at a vertex of the piece alone. -/
theorem piece_laws {v : (ℝ × ℝ) × ℝ} (hz : v.2 ∈ Ioo (0 : ℝ) 1) {t₀ : Fin W.numTriangles}
    (ht₀ : IsLocal U W t₀) (hvt₀ : v ∈ range (W.vertex t₀))
    (hno : ∀ c : FanCell U W ε ε', v ∉ range (cellVertex U W ε ε' c)) :
    IsInteriorLink (linkGraph (fanVertex U W ε ε') v) ∧
      IsCompatibleAt (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) v := by
  classical
  have hnb : ∀ s, v ∈ edge W.vertex s → ¬ IsBoundary W.vertex s := fun s hs hb => by
    have hz' : v.2 ≠ 0 ∧ v.2 ≠ 1 := ⟨hz.1.ne', hz.2.ne⟩
    rcases Sym2.mem_iff.1 hs with rfl | rfl <;>
      rcases W.boundary_mem_planes s hb with ⟨i, j⟩ | ⟨i, j⟩
    exacts [hz'.1 i, hz'.2 i, hz'.1 j, hz'.2 j]
  have hpts : v ∈ points W.vertex := by
    obtain ⟨m, hm⟩ := hvt₀
    exact Finset.mem_image.2 ⟨(t₀, m), Finset.mem_univ _, hm⟩
  have hloc : ∀ u, v ∈ range (W.vertex u) → IsLocal U W u := fun u hu =>
    h.isLocal_of_no_cell hno ht₀ hvt₀ hu
  have hfan : ∀ t, v ∈ range (fanVertex U W ε ε' t) →
      ∃ u hu, t = fanIndex U W ε ε' (.inl ⟨u, hu⟩) := fun t ht => by
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨u.1, u.2, rfl⟩
    · rw [fanVertex_index] at ht
      exact absurd ht (hno c)
  let g : {t // v ∈ range (W.vertex t)} → {t // v ∈ range (fanVertex U W ε ε' t)} := fun u =>
    ⟨fanIndex U W ε ε' (.inl ⟨u.1, hloc u.1 u.2⟩), by rw [fanVertex_index]; exact u.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b e => ?_, fun ⟨t, ht⟩ => ?_⟩
    · have := (fanIndex U W ε ε').injective (congrArg Subtype.val e)
      simp only [Sum.inl.injEq, Subtype.mk.injEq] at this
      exact Subtype.ext this
    · obtain ⟨u, hu, rfl⟩ := hfan t ht
      exact ⟨⟨u, by rw [fanVertex_index] at ht; exact ht⟩, rfl⟩
  let β := (Equiv.ofBijective g hg).symm
  have hβ : ∀ t', range (W.vertex (β t').1) = range (fanVertex U W ε ε' t'.1) := fun t' => by
    conv_rhs => rw [← Equiv.ofBijective_apply_symm_apply g hg t']
    show _ = range (fanVertex U W ε ε' (g (β t')).1)
    rw [fanVertex_index]
    rfl
  refine laws_of_same_star W.vertex_injective h.fan_vertex_injective β hβ
    (fun t' w hw hwv => ?_)
    (isInteriorLink_of_no_boundary W.toFoam hpts hnb) (W.compatible v hpts)
  -- the triangles along an edge
  let γ : {t // v ∈ range (W.vertex t) ∧ w ∈ range (W.vertex t)} ≃
      {t // v ∈ range (fanVertex U W ε ε' t) ∧ w ∈ range (fanVertex U W ε ε' t)} :=
    { toFun := fun u => ⟨(β.symm ⟨u.1, u.2.1⟩).1, (β.symm ⟨u.1, u.2.1⟩).2, by
        rw [← hβ, Equiv.apply_symm_apply]; exact u.2.2⟩
      invFun := fun t => ⟨(β ⟨t.1, t.2.1⟩).1, (β ⟨t.1, t.2.1⟩).2, (hβ ⟨t.1, t.2.1⟩).symm ▸ t.2.2⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun t => Subtype.ext (by simp) }
  have hcard : Nat.card {u // v ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)} = 2 ∨
      Nat.card {u // v ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)} = 3 := by
    obtain ⟨k, hk⟩ := exists_side (β t').2 ((hβ t').symm ▸ hw) hwv.symm
    rw [← card_sidesAlong_eq W.vertex_injective hk]
    have h₁ := W.sides_le ((β t').1, k)
    have h₂ : 0 < (sidesAlong W.vertex ((β t').1, k)).card :=
      Finset.card_pos.2 ⟨((β t').1, k), by simp [sidesAlong]⟩
    have h₃ := hnb ((β t').1, k) (hk ▸ Sym2.mem_mk_left _ _)
    unfold IsBoundary at h₃
    omega
  obtain ⟨u, hu, hu'⟩ := exists_follows_pair W.embedded h.fan_isRightHanded hwv.symm γ hcard
    (fun t p p' hp hp' => by
      have e : range (fanVertex U W ε ε' (γ t).1) = range (W.vertex t.1) := by
        show range (fanVertex U W ε ε' (β.symm _).1) = _
        rw [← hβ, Equiv.apply_symm_apply]
      obtain ⟨n₁, n₂⟩ := third_ne (W.vertex_injective t.1) hwv.symm hp
      obtain rfl : p = p' := eq_of_range_triple (hp.symm.trans (e.symm.trans hp')) n₁ n₂
      exact ⟨1, 0, one_pos, by simp⟩)
    ⟨(β t').1, (β t').2, (hβ t').symm ▸ hw⟩
  refine ⟨β.symm ⟨u.1, u.2.1⟩, ?_, ?_⟩
  · have : (γ ⟨(β t').1, (β t').2, (hβ t').symm ▸ hw⟩).1 = t'.1 := by simp [γ]
    rw [this] at hu'
    exact hu'
  · rw [Equiv.apply_symm_apply]
    exact hu

/-- The laws at a vertex of a cell off the planes. -/
theorem cell_laws
    (hmid : ∀ e : Fin Γ.numEdges, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) → ∀ z, z = ε ∨ z = 1 - ε' →
      ∀ t, (Γ.tail e, z) ∈ range (W.vertex t) → (Γ.head e, z) ∈ range (W.vertex t) →
        ∃ k, (W.vertex t k).1 = Γ.segmentMiddle e)
    {v : (ℝ × ℝ) × ℝ} (hz : v.2 ∈ Ioo (0 : ℝ) 1) {c : FanCell U W ε ε'}
    (hc : v ∈ range (cellVertex U W ε ε' c)) :
    IsInteriorLink (linkGraph (fanVertex U W ε ε') v) ∧
      IsCompatibleAt (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) v := by
  classical
  by_cases hcentre : v = cellVertex U W ε ε' c 2
  · subst hcentre
    exact h.centre_laws c
  obtain ⟨p, z⟩ := v
  have hside : (p, z) = c.2.1.1 ∨ (p, z) = c.2.1.2 := by
    rw [range_cellVertex] at hc
    simpa [hcentre] using hc
  have hend : p = Γ.tail c.1.1.1 ∨ p = Γ.head c.1.1.1 := by
    rcases hside with q | q <;> rw [show p = _ from congrArg Prod.fst q]
    exacts [(h.cell_rim_fst c).1, (h.cell_rim_fst c).2]
  have he : c.1.1.1 ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 (hend.imp Eq.symm Eq.symm)
  by_cases hin : p ∈ U ∧ (innerAt U Γ p).Nonempty
  · exact h.end_laws ⟨hin.1, he, c.1.1.2, hin.2⟩ h.fan_isRightHanded hmid hz
      (t₀ := fanIndex U W ε ε' (.inr c)) (by rw [fanVertex_index]; exact hc)
  have hnone : p ∈ U → innerAt U Γ p = ∅ := fun hp =>
    Finset.not_nonempty_iff_eq_empty.1 fun hne => hin ⟨hp, hne⟩
  -- the point is at a level between two layers
  have hlev : z = wallLevel ε ε' c.1.2.castSucc ∨ z = wallLevel ε ε' c.1.2.succ := by
    have hsteps : ∀ q, q = Γ.tail c.1.1.1 ∨ q = Γ.head c.1.1.1 → q = p →
        layerSteps (localPieces U W) ε ε' q c.1.2 =
          {(wallLevel ε ε' c.1.2.castSucc, wallLevel ε ε' c.1.2.succ)} := by
      rintro q - rfl
      exact h.layerSteps_eq_single he c.1.1.2 hnone c.1.2
    rcases c.2.2 with (hs | ⟨x, hx, e⟩) | ⟨x, hx, e⟩
    · rcases hside with q | q <;> rcases hs with r | r <;> simp only [mem_singleton_iff] at * <;>
        rw [r] at q <;> simp only [Prod.mk.injEq] at q <;> simp [q.2]
    all_goals
      rcases hside with q | q <;> rw [← e] at q <;> simp only [Prod.mk.injEq] at q <;>
        obtain ⟨q₁, q₂⟩ := q <;> rw [hsteps _ (by simp) q₁.symm] at hx <;>
        rw [mem_singleton_iff.1 hx] at q₂ <;> simp [q₂]
  obtain ⟨l₀, l₁, hl, rfl⟩ : ∃ l₀ l₁ : Fin 3, l₀.succ = l₁.castSucc ∧
      z = wallLevel ε ε' l₁.castSucc := by
    obtain ⟨h0, h1⟩ := hz
    generalize c.1.2 = l at hlev
    fin_cases l <;> rcases hlev with q | q <;> simp [wallLevel] at q <;> subst q
    · exact absurd h0 (lt_irrefl _)
    · exact ⟨0, 1, rfl, by simp [wallLevel]⟩
    · exact ⟨0, 1, rfl, by simp [wallLevel]⟩
    · exact ⟨1, 2, rfl, by simp [wallLevel]⟩
    · exact ⟨1, 2, rfl, by simp [wallLevel]⟩
    · exact absurd h1 (lt_irrefl _)
  exact h.junction_laws h.fan_isRightHanded he c.1.1.2 hnone hl

/-- **The two laws of a foam hold at every vertex of the piece with standard walls.** -/
theorem fan_laws
    (hmid : ∀ e : Fin Γ.numEdges, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) → ∀ z, z = ε ∨ z = 1 - ε' →
      ∀ t, (Γ.tail e, z) ∈ range (W.vertex t) → (Γ.head e, z) ∈ range (W.vertex t) →
        ∃ k, (W.vertex t k).1 = Γ.segmentMiddle e) :
    ∀ v ∈ points (fanVertex U W ε ε'),
      (IsInteriorLink (linkGraph (fanVertex U W ε ε') v) ∨
          IsBoundaryLink (linkGraph (fanVertex U W ε ε') v)) ∧
        IsCompatibleAt (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) v := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
  change fanVertex U W ε ε' t k = v at hk
  have hslab := h.fan_mem_slab t k
  rw [hk] at hslab
  obtain ⟨p, z⟩ := v
  rcases hslab.1.eq_or_lt with h0 | h0
  · change (0 : ℝ) = z at h0
    subst h0
    exact ⟨.inr (h.lower_plane_laws hk).1, (h.lower_plane_laws hk).2⟩
  rcases hslab.2.eq_or_lt with h1 | h1
  · change z = 1 at h1
    subst h1
    exact ⟨.inr (h.upper_plane_laws hk).1, (h.upper_plane_laws hk).2⟩
  have key : IsInteriorLink (linkGraph (fanVertex U W ε ε') (p, z)) ∧
      IsCompatibleAt (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) (p, z) := by
    by_cases hcell : ∃ c : FanCell U W ε ε', (p, z) ∈ range (cellVertex U W ε ε' c)
    · exact h.cell_laws hmid ⟨h0, h1⟩ hcell.choose_spec
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index] at hk
    · exact h.piece_laws ⟨h0, h1⟩ u.2 ⟨k, hk⟩ fun c hc => hcell ⟨c, hc⟩
    · exact absurd ⟨c, k, hk⟩ hcell
  exact ⟨.inl key.1, key.2⟩

/-- **A realised piece has a realisation with standard walls**, if next to the collars over the
segments that leave the set are their middles. -/
theorem exists_standardWalls
    (hmid : ∀ e : Fin Γ.numEdges, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) → ∀ z, z = ε ∨ z = 1 - ε' →
      ∀ t, (Γ.tail e, z) ∈ range (W.vertex t) → (Γ.head e, z) ∈ range (W.vertex t) →
        ∃ k, (W.vertex t k).1 = Γ.segmentMiddle e)
    {T : LocalTerm N} (hT : T.IsRealizedBy U W) :
    ∃ V : FoamBetween Γ Γ', T.IsRealizedBy U V ∧
      localPieces Set.univ V = localPieces U W ∪
        ⋃ e ∈ {e : Fin Γ.numEdges | Γ.tail e ∉ U ∨ Γ.head e ∉ U},
          wallPieces (localPieces U W) ε ε' (Γ.tail e, Γ.head e, Γ.thickness e) :=
  h.exists_standardWalls_of h.fan_edgeShape (h.fan_laws hmid) hT

end WallFrame

end FloerLinks.TangleMaps

end
