/-
Lemmas only: the new squares of fine samplings are entered once the old ones are.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FloerLinks.Detection.Lattice.FacesAtPoint
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinalSectors
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.CoherentLeaf
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.EnteredPoints
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface

/-!
# The new squares are entered

A new square passes at each of its edges either to another new one or from an old square beside
the region.  So the squares that are not entered, if the old ones are, contain with a square every
square at its edges, hence at each vertex all the faces of a sector or none.  On the rounding of a
child they are then the only faces near the points of whole components of the edge, which then
show one sign there: but every component of the edge of a child has a suture.

## Main results

* `FloerLinks.Lattice.IsModel.not_mem_of_edgeClosed`: no such set of new squares is next to a
  model with sutures on all components of its edge.
* `FloerLinks.Lattice.IsInsertable.newSquares_entered`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Detection (refinedCurve refinedNext edgeSign axisStep boundary_octantFace_units
  edgeSign_eq_one_or)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A set of sheets that contains with a square every sheet at its edges contains all the faces
of an acute sector or none. -/
theorem IsAcuteAt.mem_of_edgeClosed {sheets : Set Square} {v : Vertex} (h : IsAcuteAt sheets v)
    {C : Square → Prop} (hC : ∀ x y u w, C x → y ∈ sheets → x.boundary u w ≠ 0 →
      y.boundary u w ≠ 0 → C y) {o o' : Octant} {p p' : Plane} (hs : SameSector sheets v o o')
    (ho : IsExposed sheets v o p) (ho' : IsExposed sheets v o' p') (hm : C (octantFace v o p)) :
    C (octantFace v o' p') := by
  classical
  -- mark the side of the sector negative on all of its faces
  let neg : Square → Bool := fun x => decide (∃ a, SameSector sheets v o a ∧
    IsExposed sheets v a x.plane ∧ a.side x.plane = true)
  have hneg : ∀ a q, SameSector sheets v o a → IsExposed sheets v a q →
      IsNegFace sheets neg v a q := fun a q ha he => by
    refine ⟨he, ?_⟩
    simp only [neg, plane_octantFace]
    cases hq : a.side q
    · exact decide_eq_false fun ⟨b, hb, hbe, hbq⟩ => by
        simpa [hq, hbq] using h b a q (hb.symm.trans ha) hbe he
    · exact decide_eq_true ⟨a, ha, he, hq⟩
  have hchain := h.reflTransGen_edgeJoinedAt (neg := neg) hs (hneg o p .refl ho)
    (hneg o' p' hs ho') fun a b _ q _ hb _ hbe _ => hneg b q hb hbe
  suffices key : ∀ x, Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (o, p) x →
      C (octantFace v x.1 x.2) from key _ hchain
  intro x hx
  induction hx with
  | refl => exact hm
  | @tail y z _ hyz ih =>
    obtain ⟨⟨hz, -⟩, r, hyr, hzr, hsteps⟩ := hyz
    have hside : z.1.side r = y.1.side r := by
      clear hz ih hzr
      generalize z.1 = b at hsteps ⊢
      induction hsteps with
      | refl => rfl
      | @tail c d _ hcd ih =>
        obtain ⟨q, hq, -, rfl⟩ := hcd
        rw [Octant.side_flip_of_ne _ hq.symm, ih]
    refine hC _ _ v (axisStep v r (y.1.side r)) ih hz ?_ ?_
    · rcases boundary_octantFace_units (v := v) hyr y.1 with e | e <;> simp [e]
    · rw [← hside]
      rcases boundary_octantFace_units (v := v) hzr z.1 with e | e <;> simp [e]

/-- Across an exposed face, in the middle of it, the frontier of the rounding has a point, read
at a corner of the face. -/
theorem exists_frontier_across {K : ℕ} {κ : ℝ} {sheets : Set Square} (hK : 0 < K)
    (hac : ∀ w, IsAcuteAt sheets w) (hκ : 0 < κ) (hκ' : κ ≤ 1) {v : Vertex} {o : Octant}
    {p : Plane} (he : IsExposed sheets v o p) :
    ∃ y a, y ∈ frontier (roundedPart K κ sheets (octantCube v o)) ∧ SameSector sheets v o a ∧
      IsNear v (latticeCoords K y) ∧ octantCube v a = cubeOf K y ∧
      sectorValue K κ sheets v a y = 15 / 16 := by
  obtain ⟨τ, ⟨hτ₀, hτ₁⟩, hτ⟩ : ∃ τ ∈ Set.Ioo (0 : ℝ) (1 / 4), step τ = 15 / 16 := by
    refine intermediate_value_Ioo (by norm_num) contDiff_step.continuous.continuousOn ⟨?_, ?_⟩
    · have h := step_neg 0
      rw [neg_zero] at h
      linarith
    · rw [step_of_ge le_rfl]
      norm_num
  let d : Plane → ℝ := fun q => if o.side q then (if q = p then τ else 1 / 2)
    else -(if q = p then τ else 1 / 2)
  have hd : ∀ q, |d q| ≤ 1 / 2 := fun q => by
    simp only [d, abs_le]
    split_ifs <;> constructor <;> linarith
  set y := latticeSpace K (ofCoord fun q => (normalCoord q v : ℝ) + κ * d q)
  have hcoord : ∀ q, pointCoord q (latticeCoords K y) = normalCoord q v + κ * d q := fun q => by
    rw [latticeCoords_latticeSpace hK, pointCoord_ofCoord]
  have hmag : ∀ q, pointCoord q (magnified K κ v y) - normalCoord q v = d q := fun q => by
    have e : pointCoord q (magnified K κ v y) - normalCoord q v =
        (pointCoord q (latticeCoords K y) - normalCoord q v) / κ := by
      cases q <;> simp [magnified, pointCoord, normalCoord, latticeCoords]
    rw [e, hcoord, add_sub_cancel_left, mul_div_cancel_left₀ _ hκ.ne']
  have hv : IsNear v (latticeCoords K y) := fun q => by
    rw [hcoord, add_sub_cancel_left, abs_mul, abs_of_pos hκ]
    calc κ * |d q| ≤ 1 * (1 / 2) := mul_le_mul hκ' (hd q) (abs_nonneg _) zero_le_one
      _ < 3 / 4 := by norm_num
  -- the two octants at the face share it all
  have hside : ∀ q, q ≠ p → sideWeight (o.side q) (d q) = 1 := fun q hq => by
    cases hs : o.side q
    · show 1 - step (d q) = 1
      rw [step_of_le (by simp [d, hs, hq]; norm_num), sub_zero]
    · exact step_of_ge (by simp [d, hs, hq]; norm_num)
  have hw : ∀ a : Octant, (∀ q, q ≠ p → a.side q = o.side q) →
      octantWeight v a (magnified K κ v y) = sideWeight (a.side p) (d p) := fun a ha => by
    refine (Finset.prod_eq_single_of_mem p (mem_planes p) fun q _ hq => ?_).trans (by rw [hmag])
    rw [hmag, ha q hq, hside q hq]
  have hmid : sideWeight (o.side p) (d p) = 15 / 16 := by
    cases hs : o.side p
    · show 1 - step (d p) = 15 / 16
      rw [show d p = -τ by simp [d, hs], step_neg, hτ]
      norm_num
    · show step (d p) = 15 / 16
      rw [show d p = τ by simp [d, hs], hτ]
  have hF : sectorValue K κ sheets v o y = 15 / 16 := by
    refine le_antisymm ?_ ?_
    · have h := sectorFun_add_octantWeight_le (p := magnified K κ v y)
        (show ¬SameSector sheets v o (o.flip p) from fun hs =>
          (hac v).sameSector_flip_iff.1 hs he)
      rw [hw _ fun q hq => o.side_flip_of_ne hq, Octant.side_flip_self] at h
      have := sideWeight_add (o.side p) (d p)
      simp only [sectorValue]
      linarith
    · rw [← hmid, ← hw o fun _ _ => rfl]
      exact Finset.single_le_sum (fun a _ => octantWeight_nonneg v a _) (mem_sector.2 .refl)
  obtain ⟨a, ha, hoa⟩ := exists_sameSector_of_mem_closedCube hκ hκ' hv
    (show 7 / 8 < sectorValue K κ sheets v o y by rw [hF]; norm_num) (mem_closedCube_cubeOf K y)
  have haF := (sectorValue_eq_of_sameSector (N := K) (κ := κ) hoa y).trans hF
  refine ⟨y, a, ?_, hoa, hv, ha, haF⟩
  rw [mem_frontier_roundedPart_iff hK hac hκ hκ', mem_roundedPart_iff hac hκ hκ' hv,
    ← sectorValue_eq_of_octantCube_eq hac hκ hκ' hv ha]
  exact ⟨⟨o, .refl, hF.ge⟩, haF⟩

variable {L : Layout} {M K : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {κ : ℝ}
  {C : Square → Prop} {v v' : Vertex} {o a a' : Octant} {p : Plane} {b : Bool} {y : Space}
  {P' : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

namespace Layout

/-- Squares of a set, none of them old, that contains with a square every square at its edges. -/
structure IsEdgeClosedNew (L : Layout) (M : ℕ) (slab : Finset Vertex) (above : Vertex → Bool)
    (C : Square → Prop) : Prop where
  /-- They are new. -/
  notMem : ∀ x, C x → x ∉ (L.refined M).sheets
  /-- With a square they contain those at its edges. -/
  closed : ∀ x y u w, C x → y ∈ (L.split M slab above).sheets → x.boundary u w ≠ 0 →
    y.boundary u w ≠ 0 → C y

/-- Off the slab, all faces of the sector are squares of the set and see the side `b`. -/
def IsFilledSector (L : Layout) (M : ℕ) (slab : Finset Vertex) (above : Vertex → Bool)
    (C : Square → Prop) (v : Vertex) (a : Octant) (b : Bool) : Prop :=
  octantCube v a ∉ slab ∧ ∀ o p, SameSector (L.split M slab above).sheets v a o →
    IsExposed (L.split M slab above).sheets v o p →
      C (octantFace v o p) ∧ above (octantCube v o) = b

/-- It is the same from every octant of the sector. -/
theorem IsFilledSector.congr (hs : SameSector (L.split M slab above).sheets v a a')
    (h : L.IsFilledSector M slab above C v a b) : L.IsFilledSector M slab above C v a' b :=
  ⟨fun hin => h.1 ((mem_slab_iff_of_sameRegion hs.sameRegion).1 hin),
    fun o p ho he => h.2 o p (hs.trans ho) he⟩

/-- Beside a new face of a cube off the slab is a cube of it. -/
theorem octantCube_flip_mem_slab (hn : octantFace v o p ∉ (L.refined M).sheets)
    (he : IsExposed (L.split M slab above).sheets v o p) (ho : octantCube v o ∉ slab) :
    octantCube v (o.flip p) ∈ slab := by
  have hch := (mem_split.1 he).resolve_left hn
  have e₁ := cubeOn_octantFace v o p
  have e₂ := cubeOn_octantFace_not v o p
  cases hs : o.side p <;> simp only [hs, Bool.not_true, Bool.not_false] at e₁ e₂ <;>
    simpa [e₁, e₂, ho] using hch

/-- A sector off the slab with one face in the set is filled. -/
theorem IsEdgeClosedNew.isFilledSector (hC : L.IsEdgeClosedNew M slab above C)
    (hac : IsAcuteAt (L.split M slab above).sheets v)
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hao : SameSector (L.split M slab above).sheets v a o)
    (he : IsExposed (L.split M slab above).sheets v o p) (hc : C (octantFace v o p))
    (ha : octantCube v a ∉ slab) :
    L.IsFilledSector M slab above C v a (above (octantCube v o)) := by
  have hout : ∀ {x}, SameSector (L.split M slab above).sheets v a x → octantCube v x ∉ slab :=
    fun hx hin => ha ((mem_slab_iff_of_sameRegion hx.sameRegion).1 hin)
  refine ⟨ha, fun o' p' hao' he' =>
    ⟨hac.mem_of_edgeClosed hC.closed (hao.symm.trans hao') he he' hc, ?_⟩⟩
  have hoo : SameSector (L.refined M).sheets v o o' :=
    ((isSplitAt_split L M slab above v).sameSector (hao.symm.trans hao')).1
  have hflip : SameSector (L.refined M).sheets v (o.flip p) o := by
    simpa using SameSector.flip (o := o.flip p) (p := p)
      fun h => hC.notMem _ hc (isExposed_flip_iff.1 h :)
  exact (hside v o o' (o.flip p) hflip (hflip.trans hoo)
    (octantCube_flip_mem_slab (hC.notMem _ hc) he (hout hao)) (hout hao) (hout hao')).symm

/-- On the frontier of a rounding a filled sector is filled seen from every near vertex. -/
theorem IsFilledSector.of_octantCube_eq (hC : L.IsEdgeClosedNew M slab above C)
    (hac : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hv : IsNear v (latticeCoords K y))
    (hv' : IsNear v' (latticeCoords K y)) (hcube : octantCube v a = octantCube v' a')
    (hF : sectorValue K κ (L.split M slab above).sheets v a y = 15 / 16)
    (h : L.IsFilledSector M slab above C v a b) : L.IsFilledSector M slab above C v' a' b := by
  set q := shrinkPoint κ (latticeCoords K y)
  have hq := isNear_shrinkPoint hκ hκ' hv
  have hq' := isNear_shrinkPoint hκ hκ' hv'
  rw [sectorValue_eq_sectorFun_shrinkPoint hκ hκ' hv] at hF
  obtain ⟨o, r, hao, he, hw, hw'⟩ := exists_weighted_exit (p := q) (by rw [hF]; norm_num)
    (show sectorFun (L.split M slab above).sheets v a q < 1 by rw [hF]; norm_num)
  obtain ⟨u, hu⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hq' (c := octantCube v o)
    (by rw [cubeWeight_octantCube hq]; exact hw.ne')
  obtain ⟨u', hu'⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hq'
    (c := octantCube v (o.flip r)) (by rw [cubeWeight_octantCube hq]; exact hw'.ne')
  obtain ⟨-, hface⟩ := sameSector_of_octantCube_eq.flip_eq (v := v) (v' := v')
    (show o.side r ≠ (o.flip r).side r by simp) hu hu'
  obtain ⟨hc, hb⟩ := h.2 o r hao he
  rw [← hb, hu]
  exact hC.isFilledSector (hac v') hside (sameSector_of_octantCube_eq (hac v) hao hcube hu)
    (show octantFace v' u r ∈ _ from hface ▸ he) (hface ▸ hc) (hcube ▸ h.1)

/-- Where the sector of a point is filled, the point is pure. -/
theorem IsFilledSector.isPureAt (hC : L.IsEdgeClosedNew M slab above C)
    (h : L.IsFilledSector M slab above C (vertexNear K y) (octantOf K y) b) :
    IsPureAt K κ (L.split M slab above) y b := by
  intro a p ha he _ _
  obtain ⟨hc, hb⟩ := h.2 a p ha he
  have hno : octantCube (vertexNear K y) a ∉ slab := (h.congr ha).1
  have hyes := octantCube_flip_mem_slab (hC.notMem _ hc) he hno
  rw [IsNegFace, and_iff_right he, split_neg_of_notMem (hC.notMem _ hc)]
  have e₁ := cubeOn_octantFace (vertexNear K y) a p
  have e₂ := cubeOn_octantFace_not (vertexNear K y) a p
  cases hsd : a.side p <;> simp only [hsd, Bool.not_true, Bool.not_false] at e₁ e₂ <;>
    simp [e₁, e₂, hno, hyes, hb]

end Layout

/-- **No set of new squares closed across edges is next to a model** with sutures on all
components of its edge: next to such a square a component of the edge would show one sign. -/
theorem IsModel.not_mem_of_edgeClosed (hK : 0 < K)
    (hac : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hC : L.IsEdgeClosedNew M slab above C) {n : Square} {up : Bool}
    (hn : n ∈ (L.split M slab above).sheets) (hup : n.cubeOn up ∉ slab)
    (hm : IsModel K κ (L.split M slab above) (n.cubeOn up) P' e) (hE : P'.HasEdgeSutures) :
    ¬C n := by
  intro hnC
  set sheets := (L.split M slab above).sheets
  set c := n.cubeOn up
  have hκ := hm.pos
  have hκ' := hm.le_one
  let Q : Space → Prop := fun z =>
    L.IsFilledSector M slab above C (vertexNear K z) (octantOf K z) (above c)
  -- a point of the frontier where this holds
  obtain ⟨v, o, hface, hoside⟩ : ∃ v o, octantFace v o n.plane = n ∧ o.side n.plane = up := by
    obtain ⟨⟨x, y, z⟩, p⟩ := n
    cases p
    exacts [⟨⟨x, y, z⟩, (true, true, up), by simp [octantFace], rfl⟩,
      ⟨⟨x, y, z⟩, (true, up, true), by simp [octantFace], rfl⟩,
      ⟨⟨x, y, z⟩, (up, true, true), by simp [octantFace], rfl⟩]
  have hcv : octantCube v o = c := (cubeOn_eq_octantCube hface hoside).symm
  have hexp : IsExposed sheets v o n.plane := show octantFace v o n.plane ∈ sheets from
    hface.symm ▸ hn
  obtain ⟨y, a, hy, hoa, hv, ha, haF⟩ := exists_frontier_across hK hac hκ hκ' hexp
  rw [hcv] at hy
  have hyQ : Q y := Layout.IsFilledSector.of_octantCube_eq hC hac hside hκ hκ' hv
    (isNear_nearestVertex _) ha haF
    ((hcv ▸ hC.isFilledSector (hac v) hside .refl hexp (hface.symm ▸ hnC) (hcv.symm ▸ hup) :
      L.IsFilledSector M slab above C v o (above c)).congr hoa)
  -- its component of the edge
  obtain ⟨x, hx, hxy⟩ : Canon.toSphereThree y ∈ e '' P'.edge := by
    rw [hm.edge]
    exact (toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ').2 hy
  set E := connectedComponentIn P'.edge x
  have hEedge : E ⊆ P'.edge := connectedComponentIn_subset _ _
  have hEr : e '' E ⊆ range Canon.toSphereThree := by
    rw [Canon.range_toSphereThree]
    rintro z hz (hp : z = SphereThree.northPole)
    exact northPole_notMem_frontier_roundedSide (N := K) (κ := κ) (c₀ := c) hK hac hκ hκ'
      (Finset.finite_toSet _) (hp ▸ hm.edge ▸ image_mono hEedge hz)
  set T := Canon.toSphereThree ⁻¹' (e '' E)
  have hT : IsPreconnected T := by
    rw [← Canon.isOpenEmbedding_toSphereThree.isEmbedding.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hEr]
    exact isPreconnected_connectedComponentIn.image _ e.continuous.continuousOn
  have hTF : ∀ z ∈ T,
      sectorValue K κ sheets (vertexNear K z) (octantOf K z) z = 15 / 16 := fun z hz =>
    ((mem_frontier_roundedPart_iff hK hac hκ hκ').1
      ((toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ').1
        (hm.edge ▸ image_mono hEedge hz))).2
  have hall : ∀ z ∈ T, Q z := by
    refine fun z hz => (hT.induction₂ (fun z w => Q z ↔ Q w) ?_
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
      (show y ∈ T from ⟨x, mem_connectedComponentIn hx, hxy⟩) hz).1 hyQ
    intro z hz
    have hzv : IsNear (vertexNear K z) (latticeCoords K z) := isNear_nearestVertex _
    filter_upwards [nhdsWithin_le_nhds (eventually_isNear_latticeCoords hzv),
      nhdsWithin_le_nhds ((contDiff_sectorValue.continuous.tendsto z).eventually
        (lt_mem_nhds (show (7 / 8 : ℝ) < sectorValue K κ sheets (vertexNear K z) (octantOf K z) z by
          rw [hTF z hz]; norm_num))), eventually_mem_nhdsWithin] with w hwv hw hwT
    obtain ⟨a, ha, hs⟩ := exists_sameSector_of_mem_closedCube hκ hκ' hwv hw
      (mem_closedCube_cubeOf K w)
    have haF : sectorValue K κ sheets (vertexNear K z) a w = 15 / 16 :=
      (sectorValue_eq_of_octantCube_eq hac hκ hκ' hwv ha).trans (hTF w hwT)
    exact ⟨fun h => Layout.IsFilledSector.of_octantCube_eq hC hac hside hκ hκ' hwv
        (isNear_nearestVertex _) ha haF (h.congr hs),
      fun h => Layout.IsFilledSector.congr hs.symm (Layout.IsFilledSector.of_octantCube_eq hC hac
        hside hκ hκ' (isNear_nearestVertex _) hwv ha.symm (hTF w hwT) h)⟩
  obtain ⟨s, hsE, hs⟩ := hE x hx
  obtain ⟨z, hz⟩ := hEr ⟨s, hsE, rfl⟩
  have hpure := (hall z ⟨s, hsE, hz.symm⟩).isPureAt (κ := κ) hC
  cases hb : above c <;> rw [hb] at hpure
  exacts [(hm.sign_pos s hs.1 z hz hpure).ne' hs.2, (hm.sign_neg s hs.1 z hz hpure).ne hs.2]

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ} {N : ℕ} {c₀ : Vertex}
  {g : Space → ℂ}

/-- **The new squares of fine samplings are entered** if the subsquares of the faces are. -/
theorem IsInsertable.newSquares_entered (hchild : ChildrenModelled)
    (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hold : HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ s ∈ L.sheets, ∀ up, SameRegion L.sheets c₀ (s.cubeOn up) → ∀ f, IsSubsquare M s f →
        IsEnteredAlways N L c₀ g M R δ l f) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ f ∈ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).squares,
        f ∉ (L.refined M).squares → IsEnteredAlways N L c₀ g M R δ l f := by
  have hgood : HoldsForFineSamplings N L c₀ g (IsGoodSampling N · L c₀ g · · ·) :=
    ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ h => h⟩⟩⟩⟩
  refine ((hold.and (hchild P φ ε N κ L c₀ e g hi)).and hgood).mono ?_
  rintro M R δ l ⟨⟨hold, κ', e', hmodel, -⟩, hl⟩ f hf hfn K S next hS c₁ hK h hcol hc₁
  set slab := slabCubes N M L c₀ g R δ l
  set above := sheetAbove N M g l
  set L₁ := L.refined M
  set L' := L.split M slab above
  set S' := refinedCurve M S next
  set next' := refinedNext M hS
  have hM := hl.pos
  have hat : L₁.IsSampledAt (coarseCube M ⁻¹' K) S' next' :=
    h.refine hi.regular hM (Layout.mem_refined hM) fun _ _ _ hsub => Layout.refined_keep hM hsub
  have hc₁' : c₁ ∉ coarseCube M ⁻¹' K := fun hin => hK (h.regions _ _ hc₁.symm hin)
  have hslab : ∀ c ∈ slab, SameRegion L₁.sheets c₁ c := fun c hc =>
    (Layout.sameRegion_refined_iff hM).2 (hc₁.symm.trans ((mem_slabCubes hM).1 hc).1)
  have hkey : ∀ {s : L'.squares} (hs : (s : Square) ∈ L₁.squares) (u v : Vertex),
      L₁.edgeValue ⟨s, hs⟩ u v = L'.edgeValue s u v := fun {s} hs u v => by
    have hneg : L'.neg (s : Square) = L₁.neg s := Layout.split_neg_of_mem hs
    simp [Layout.edgeValue, edgeSign, Layout.orientation, hneg]
  have hval : ∀ {s : L'.squares} {u v : Vertex},
      L'.edgeValue s u v ≠ 0 ↔ (s : Square).boundary u v ≠ 0 := fun {s u v} => by
    simp [Layout.edgeValue, edgeSign]
  have hunit : ∀ {s : L'.squares} {u v : Vertex}, L'.edgeValue s u v ≠ 0 →
      L'.edgeValue s u v = 1 ∨ L'.edgeValue s u v = -1 := fun hs => edgeSign_eq_one_or hs
  -- a new square has a side in the slab
  have hnewSide : ∀ {n : Square}, n ∈ L'.sheets → n ∉ L₁.sheets →
      ∃ w, n.cubeOn w ∈ slab ∧ n.cubeOn (!w) ∉ slab := fun {n} hn hn' => by
    have := (Layout.mem_split.1 hn).resolve_left hn'
    by_cases ht : n.cubeOn true ∈ slab
    · exact ⟨true, ht, by simpa [ht] using this⟩
    · exact ⟨false, by simpa [ht] using this, ht⟩
  by_contra hent
  let C : Square → Prop := fun x => x ∈ L'.sheets ∧ x ∉ L₁.sheets ∧
    ¬L.IsEnteredSquare M slab above S' next' c₁ x
  have hclosed : ∀ x y u v, C x → y ∈ L'.sheets → x.boundary u v ≠ 0 → y.boundary u v ≠ 0 →
      C y := by
    rintro n x u v ⟨hn, hn', hnent⟩ hx hnb hxb
    obtain ⟨w, hw, -⟩ := hnewSide hn hn'
    have hnv : L'.edgeValue ⟨n, hn⟩ u v ≠ 0 := hval.2 hnb
    have hnt : L₁.Touches c₁ n := ⟨w, hslab _ hw⟩
    by_cases hex : ∃ t : L'.squares, L'.edgeValue t u v ≠ 0 ∧ (t : Square) ∈ L₁.squares
    · -- an old square passes to it
      exfalso
      obtain ⟨t, htv, htm⟩ := hex
      obtain ⟨-, t', htm', -, hopp, hall⟩ :=
        Layout.exists_rim_pair hM hslab hc₁' hat hl.line ⟨n, hn⟩ t u v hn' htm hnv htv
      replace hopp : L'.edgeValue t' u v = -L'.edgeValue t u v := hopp
      have hcurve : curveChain S' next' u v = 0 :=
        hat.curveChain_eq_zero (s := ⟨t, htm⟩) (t := ⟨t', htm'⟩) ((hkey htm u v).trans_ne htv)
          (by rw [hkey, hkey, hopp])
      obtain ⟨r, hrm, hr, hrall⟩ : ∃ r : L'.squares, (r : Square) ∈ L₁.squares ∧
          L'.edgeValue ⟨n, hn⟩ u v = -L'.edgeValue r u v ∧
          ∀ z, L'.edgeValue z u v = L'.edgeValue r u v → z = r ∨ z = ⟨n, hn⟩ := by
        have h₁ := hunit htv
        have h₂ := hunit hnv
        have key : ∀ r r' : L'.squares, L'.edgeValue r' u v = -L'.edgeValue r u v →
            (∀ z, L'.edgeValue z u v ≠ 0 → z = r ∨ z = r' ∨ z = ⟨n, hn⟩) →
            L'.edgeValue r u v ≠ 0 → ∀ z, L'.edgeValue z u v = L'.edgeValue r u v →
              z = r ∨ z = ⟨n, hn⟩ := fun r r' hopp hall hr0 z hz => by
          rcases hall z (hz.trans_ne hr0) with e | e | e
          exacts [.inl e, absurd (e ▸ hz) (by omega), .inr e]
        by_cases heq : L'.edgeValue ⟨n, hn⟩ u v = -L'.edgeValue t u v
        · exact ⟨t, htm, heq, key t t' hopp hall htv⟩
        · exact ⟨t', htm', by omega, key t' t (by omega) (fun z hz => by
            rcases hall z hz with e | e | e <;> simp [e]) (by omega)⟩
      have hr0 : L'.edgeValue r u v ≠ 0 := by omega
      obtain ⟨⟨up, hup⟩, -⟩ :=
        Layout.exists_rim_pair hM hslab hc₁' hat hl.line ⟨n, hn⟩ r u v hn' hrm hnv hr0
      obtain ⟨s, hs, hsub⟩ := (Layout.mem_refined hM _).1 hrm
      have hreg : SameRegion L.sheets c₀ (s.cubeOn up) := by
        have := hc₁.trans ((Layout.sameRegion_refined_iff hM).1 hup)
        rwa [hsub.coarseCube_cubeOn hM up] at this
      have hrent := hold s hs up hreg _ hsub K S next hS c₁ hK h hcol hc₁
      exact hnent (hrent.tail (hf := r.2) (hg := hn)
        (Layout.passes_of_pair hcurve hr0 hr hrall) hnt)
    · -- two new squares pass to each other
      push Not at hex
      have hcurve : curveChain S' next' u v = 0 := by
        by_contra hc
        obtain ⟨t₀, -, -, -, e₀, -⟩ := hat.knot u v hc
        refine hex ⟨t₀, Layout.mem_split_of_mem t₀.2⟩ ?_ t₀.2
        rw [← hkey t₀.2 u v, e₀]
        exact hc
      obtain ⟨n', hn'', hopp, hall⟩ :=
        Layout.exists_new_pair hl.unate hl.side ⟨n, hn⟩ u v hn' hnv hex
      rcases hall ⟨x, hx⟩ (hval.2 hxb) with e | e
      · obtain rfl : x = n := congrArg Subtype.val e
        exact ⟨hn, hn', hnent⟩
      · obtain rfl : x = n' := congrArg Subtype.val e
        refine ⟨n'.2, hn'', fun hent' => hnent (hent'.tail (hf := n'.2) (hg := hn) ?_ hnt)⟩
        refine Layout.passes_of_pair hcurve (hopp.trans_ne (neg_ne_zero.2 hnv))
          (by rw [hopp, neg_neg]) fun z hz => ?_
        rcases hall z (hz.trans_ne (hopp.trans_ne (neg_ne_zero.2 hnv))) with e' | e'
        exacts [.inr e', .inl e']
  obtain ⟨w, hw, hwout⟩ := hnewSide hf hfn
  have hreg : SameRegion L.sheets c₀ (coarseCube M (f.cubeOn !w)) :=
    hc₁.trans ((Layout.sameRegion_refined_iff hM).1
      ((hslab _ hw).trans (Layout.sameRegion_cubeOn hfn w !w)))
  obtain ⟨P', hP', hmodel'⟩ := hmodel _ hreg hwout
  exact hmodel'.not_mem_of_edgeClosed (Nat.mul_pos hi.pos hM) (hl.isRegular hi.regular).acute
    hl.side ⟨fun x hx => hx.2.1, hclosed⟩ hf hwout
    (hP'.hasEdgeSutures Canon.isOrientableManifold_sphere hi.sheet hi.meetsEdge hi.edgeSutures
      (hi.reachingRim.hasNoCoherentLeaf hi.sheet))
    ⟨hf, hfn, hent⟩

end FloerLinks.Lattice

end
