/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkTrack
import Canon.Lemmas.FurtherTheory.GraphHQFT.Rename
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Strands

/-!
# Inserting coupons in the link of a surgery presentation

## Main definitions

* `FurtherTheory.GraphHQFT.PlainPresentation.toSurgeryPresentation`: the surgery presentation with a
  coupon in each component of the link.
* `FurtherTheory.GraphHQFT.PlainPresentation.drawing`: its drawing.
-/

open Set DefectTQFT Braid Supplements ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.PlainPresentation

open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint spaceSphere sphereBare)
open FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} (Q : PlainPresentation φ P)

/-- **The surgery presentation with a coupon in each component of the link.** -/
def toSurgeryPresentation : SurgeryPresentation P where
  components := Q.components
  link := Q.link
  tube := Q.tube
  surgery := Q.surgery
  isSurgeryMap := Q.isSurgeryMap
  stabilised := Q.stabilised.toGGraph
  ofSphere := Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  preserves_ofSphere := by
    change (Manifold.sphereOrientation 3).Preserves
      (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _
    rw [SphereCobordism.toOrientation_ofOrientation]
    exact Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3)
  thick_low e q hq := by
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).surjective e
    exact ⟨_, Q.isLaidOut.drawn_apply_two_lt e hq, Q.thick_sphereGraph e q⟩
  arc := finSumFinEquiv
  coupon := finSumFinEquiv
  legs_eq c top := (Q.legs_sphereGraph (.inl c) top).trans List.map_map
  legs_link i := Q.legs_sphereGraph (.inr i)
  thick_eq := Q.thick_eq
  framing_eq := Q.exists_parallel
  viewpoint := Q.viewpoint
  viewpoint_high := Q.viewpoint_apply_two.ge
  point_eq _ h := h.1
  map := Q.map
  viewed := Q.viewed
  homotopy := Q.homotopy
  viewed_high := Q.viewed_high
  exists_path := Q.exists_path
  mapClass_eq := ⟨Q.stabilised.rep, fun p h h' => congrArg Q.viewed (Subtype.ext (congrArg Q.surgery
    ((Manifold.OverHalfSpace.diffeomorph 3 _ ∞).symm_apply_apply p)))⟩

/-- The degree of a component of the link is that of its slot. -/
theorem linkDegree_eq (i : Fin Q.components) :
    Q.toSurgeryPresentation.linkDegree φ Q.linkTrack i = Q.degree (.inr i) :=
  Q.degree_linkTrack i _

theorem degree_eq : Q.toSurgeryPresentation.degree φ Q.tracks Q.linkTrack = Q.degree :=
  funext (Sum.rec (fun r => (Q.degree_arc r).symm) Q.linkDegree_eq)

/-- All strands belong to the graph in the 3-sphere. -/
theorem strand_mem (i : Fin Q.slots) :
    spaceSphere (spacePoint Q.slots i (Real.pi / 2)) ∈ Q.sphereGraph.support := by
  have hpi := Real.pi_pos
  have e (a : Fin Q.slots) (j : ℕ) :
      spacePoint Q.slots ((strandPerm Q.word ^ j) a : ℕ) (Real.pi / 2) =
        spacePoint Q.slots (drawnPoint Q.word a (Real.pi / 2 + (j : ℤ) * (2 * Real.pi)))
          (Real.pi / 2 + (j : ℤ) * (2 * Real.pi)) := by
    rw [Exact.drawnPoint_add_int_mul, spacePoint_add_int_mul, zpow_natCast,
      Exact.drawnPoint_of_abs_le _ _ (by rw [abs_of_pos (by positivity)])]
  rcases Q.cover i with ⟨r, j, hj, rfl⟩ | ⟨c, h⟩
  · have hj' : (j : ℝ) + 1 ≤ Q.turns r := by exact_mod_cast hj
    rw [e]
    rcases Q.isLaidOut.exists_drawn (.inl r) (θ := Real.pi / 2 + (j : ℤ) * (2 * Real.pi))
      (by push_cast; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
      (by push_cast; simp only [period, Sum.elim_inl]; nlinarith) with
      ⟨q, hq, h⟩ | ⟨c, -, q, hq, h⟩
    · exact .inr (mem_iUnion.2 ⟨finSumFinEquiv (.inl r), q, hq,
        (Q.thick_sphereGraph (.inl (.inl r)) q).trans (congrArg spaceSphere h)⟩)
    · exact .inl (mem_iUnion.2 ⟨finSumFinEquiv c, q, hq,
        (Q.thick_sphereGraph (.inr c) q).trans (congrArg spaceSphere h)⟩)
  · obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    have hT : ((Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Q.isLaidOut.turns_pos (.inr c)).ne'
    have h := Q.toSurgeryPresentation.link_mem_support c ((Real.pi / 2 + (m : ℤ) *
      (2 * Real.pi)) / Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c))
    change spaceSphere (Q.link c _) ∈ _ at h
    rwa [Q.link_eq, mul_div_cancel₀ _ hT, ← e] at h

/-- The page with the coupons on the link, where all strands run down. -/
def boxPage : List (P.Box Q.components ⊕ (G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool)) :=
  Q.couponPage.map (Sum.map (Sum.map .inl id) (Prod.map id fun a => (a, true)))

theorem map_inl_injective : Function.Injective (Sum.map Sum.inl id :
    Fin P.graph.coupons ⊕ Fin Q.components → P.Box Q.components) :=
  Sum.inl_injective.sumMap Function.injective_id

variable (turn : P.graph.Turn → G × Bool)

theorem firstSlot_boxPage (top : Bool) (c : Fin P.graph.coupons ⊕ Fin Q.components) :
    firstSlot (GGraph.labels φ Q.tracks turn top) Q.boxPage (c.map .inl id) =
      firstSlot (GGraph.plainLabels φ Q.tracks false) Q.couponPage c := by
  have h := firstSlot_map (l := GGraph.plainLabels φ Q.tracks false)
    (l' := GGraph.labels φ Q.tracks turn false) (f := Prod.map id fun a => (a, true))
    Q.map_inl_injective
    (fun c => by rw [GGraph.labels_of_isUpright φ _ Q.isUpright, List.length_map]) c Q.couponPage
  cases top
  · exact h
  · exact (firstSlot_congr (GGraph.length_labels φ Q.tracks Q.isUpright turn) _ _).symm.trans h

/-- The coupons of the graph and the link are drawn. -/
theorem drawnBox_eq (c : Fin P.graph.coupons ⊕ Fin Q.components) (q : ℝ × ℝ × ℝ) :
    drawnBox (Q.boxPage.map Sum.getLeft?) (c.map .inl id) Q.slots (boxWidth P) q =
      Q.drawn (.inr c) q := by
  let turn : P.graph.Turn → G × Bool := Q.isUpright.isEmpty_turn.elim
  refine (drawnBox_labels (φ := φ) Q.tracks turn _ _ _ q).trans (pageBox_eq_drawnCoupon
    (fun top => Q.firstSlot_boxPage turn top c) (fun top => ?_) (Q.isLaidOut.length_pos c) _ q)
  have h : (GGraph.labels φ Q.tracks turn false (c.map .inl id)).length =
      (Q.legs c false).length := by
    rw [GGraph.labels_of_isUpright φ _ Q.isUpright, List.length_map, length_labels]
  cases top
  exacts [h, (GGraph.length_labels φ Q.tracks Q.isUpright turn _).symm.trans h]

theorem pageLabels_boxPage (top : Bool) :
    pageLabels (GGraph.labels φ Q.tracks turn top) Q.boxPage =
      (pageLabels (GGraph.plainLabels φ Q.tracks top) Q.couponPage).map
        (Prod.map id fun a => (a, true)) :=
  pageLabels_map (GGraph.labels_of_isUpright φ _ Q.isUpright turn top) _

/-- Every box is once on the page. -/
theorem existsUnique_boxPage (c : P.Box Q.components) :
    ∃! i : ℕ, (Q.boxPage.map Sum.getLeft?)[i]? = some (some c) := by
  have h : Q.boxPage.filterMap Sum.getLeft? =
      (Q.couponPage.filterMap Sum.getLeft?).map (Sum.map .inl id) := by
    rw [boxPage, List.filterMap_map, List.map_filterMap]
    exact congrArg (List.filterMap · _) (funext fun a => by cases a <;> rfl)
  refine existsUnique_iff.2 ⟨h ▸ Q.nodup_couponPage.map Q.map_inl_injective, ?_⟩ c
  rintro ((c | a) | i)
  · exact List.mem_map.2 ⟨_, Q.mem_couponPage (.inl c), rfl⟩
  · exact (Q.isUpright.isEmpty_turn.false a).elim
  · exact List.mem_map.2 ⟨_, Q.mem_couponPage (.inr i), rfl⟩

/-- Both edges of the page take all slots. -/
theorem sum_width_boxPage : ∀ top, ((Q.boxPage.map Sum.getLeft?).map fun a =>
    a.elim 1 (boxWidth P top)).sum = Q.slots := by
  let turn : P.graph.Turn → G × Bool := Q.isUpright.isEmpty_turn.elim
  have h : (pageLabels (GGraph.labels φ Q.tracks turn false) Q.boxPage).length = Q.slots := by
    rw [Q.pageLabels_boxPage, List.length_map, Q.pageLabels_couponPage, Q.row_eq,
      List.length_ofFn]
  rintro (_ | _)
  · exact (sum_width_labels _ _ _ _).trans h
  · exact (sum_width_labels _ _ _ _).trans ((length_pageLabels_congr
      (GGraph.length_labels φ Q.tracks Q.isUpright turn) _).symm.trans h)

/-- Every arc starts below a coupon, from its slot, and ends above one, where its strand arrives. -/
theorem eq_of_standsIn {r : Fin P.graph.arcs ⊕ Fin Q.components} {e top : Bool} {i : ℕ}
    (h : StandsIn Q.toSurgeryPresentation (Q.boxPage.map Sum.getLeft?) r e top i) :
    e = !top ∧ i = (strandPerm Q.word ^ bif top then Q.period r else 0) (Q.start r) := by
  obtain ⟨c, j, h, rfl⟩ := h
  have h : ((Q.legs c top).map (Prod.map finSumFinEquiv id))[j]? = some (finSumFinEquiv r, e) :=
    (congrArg (·[j]?) (Q.legs_sphereGraph c top)).symm.trans h
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨r', e'⟩, hj, h⟩ := h
  obtain ⟨h, rfl⟩ := Prod.ext_iff.1 h
  obtain rfl := finSumFinEquiv.injective h
  obtain ⟨hj, h⟩ := List.getElem?_eq_some_iff.1 hj
  let turn : P.graph.Turn → G × Bool := Q.isUpright.isEmpty_turn.elim
  refine ⟨Q.isLaidOut.snd_eq c top _ (h ▸ List.getElem_mem hj), (congrArg (· + j)
    ((slotsBefore_labels (φ := φ) Q.tracks turn _ _ _).trans
      (Q.firstSlot_boxPage turn top c))).trans
      ?_⟩
  cases top
  · have := Q.isLaidOut.slot_eq c ⟨j, hj⟩
    rw [List.get_eq_getElem, h] at this
    exact this.symm
  · have := Q.isLaidOut.slot_end c ⟨j, hj⟩
    rw [List.get_eq_getElem, h] at this
    exact this.symm

/-- **The drawing of this presentation.** -/
def drawing : Q.toSurgeryPresentation.Drawing φ where
  slots := Q.slots
  word := Q.word
  tracks := Q.tracks
  linkTrack := Q.linkTrack
  turn := Q.isUpright.isEmpty_turn.elim
  page := Q.boxPage
  boxes := Q.boxPage.map Sum.getLeft?
  page_eq := rfl
  existsUnique_boxes := Q.existsUnique_boxPage
  sum_width := Q.sum_width_boxPage
  coupon_eq c q hq := (Q.thick_sphereGraph (.inr c) q).trans
    (congrArg spaceSphere (Q.drawnBox_eq c q).symm)
  exists_standsIn := DiagramPicture.exists_standsIn Q.existsUnique_boxPage Q.sum_width_boxPage
  arc_eq r i j hi hj := by
    obtain rfl : i = Q.start r := Fin.ext (Q.eq_of_standsIn hi).2
    exact ⟨Q.period r, Fin.ext (Q.eq_of_standsIn hj).2.symm,
      fun q _ => Q.thick_sphereGraph (.inl r) q⟩
  arc_eq_up r i _ hi _ := by simpa using (Q.eq_of_standsIn hi).1
  turn_eq a := (Q.isUpright.isEmpty_turn.false a).elim
  strand_mem := Q.strand_mem
  link_eq c i hi := by
    obtain rfl : i = Q.componentSlot c :=
      Fin.ext (hi.trans ((slotsBefore_labels (φ := φ) Q.tracks Q.isUpright.isEmpty_turn.elim _ _
        _).trans ((Q.firstSlot_boxPage _ false (.inr c)).trans (Q.firstSlot_inr c))))
    exact Q.link_eq c
  label i := Prod.map id (fun a => (a, true)) (Q.label i)
  row_eq := (Q.pageLabels_boxPage _ false).trans ((congrArg (List.map _)
    ((Q.pageLabels_couponPage false).trans Q.row_eq)).trans List.map_ofFn)
  wordRow_eq := (congrArg (wordRow _ _) (Q.pageLabels_boxPage _ true)).trans
    ((wordRow_rename _ _ _ _).trans ((congrArg (List.map _) ((congrArg₂ (wordRow · _) Q.degree_eq
      (Q.pageLabels_couponPage true)).trans Q.wordRow_eq)).trans List.map_ofFn))
  meridian i := by
    obtain ⟨p, hp, h⟩ := Q.meridian i
    exact ⟨p, hp, h.trans (congrArg (strandDegree · (Q.label i)) Q.degree_eq.symm)⟩
  linkTrack_eq i := by
    refine ⟨Q.couponPath (.inr i), rfl, fun s => ⟨_, rfl, ?_⟩⟩
    refine (Q.descent_apply (.inr i) s).imp (fun h => ?_) fun h =>
      ⟨8 - 7 * (2 * s - 1), ⟨by linarith [s.2.2], by linarith⟩, ?_⟩
    · rw [spacePoint_apply_two, h.2, neg_neg]
    · exact (congrArg (fun p : ℂ × ℝ => spacePoint Q.slots p.1 p.2) h.2).trans
        ((Q.drawn_line (.inr i) _).symm.trans (Q.drawnBox_eq (.inr i) _).symm)
  track_eq c := by
    obtain ⟨p, hp, h⟩ := Q.track_eq c
    exact ⟨p, (congrArg (LiesAlong Q.viewed · p) (funext fun s =>
      congrArg (fun y => Q.surgery (Knot.stereoInv y))
        ((Q.drawnBox_eq (.inl c) _).trans (Q.drawn_inl c _)))).mpr hp, h⟩

end FurtherTheory.GraphHQFT.PlainPresentation
