/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.Rename
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Strands
import Canon.Lemmas.FurtherNotions.GraphHQFT.DrawnPushoff

/-!
# Drawings of upright graphs

In the drawing of a surgery presentation of an upright graph all strands run down, since each of
them meets a coupon.  The drawing is one without coupons on the link.

## Main definitions

* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.plainPage`: the page without signs.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.toPlainPresentation`: the presentation
  without coupons on the link.

## Main results

* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.map_plainPage`: all strands run down.
-/

open Set DefectTQFT Braid

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing

open RibbonGraph (length_of_eq_map get_of_eq_map)
open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint drawnCoupon drawnArc LiesAlong)

theorem map_sign_injective {α β : Type*} :
    Function.Injective (List.map (Prod.map id fun a => (a, true)) : List (α × β) → _) :=
  List.map_injective_iff.2 (Function.injective_id.prodMap fun _ _ h => congrArg Prod.fst h)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} {Q : SurgeryPresentation P}
  (D : Q.Drawing φ)

/-- The first slot of a coupon. -/
abbrev first (c : Fin P.graph.coupons ⊕ Fin Q.components) : ℕ :=
  firstSlot (GGraph.labels φ D.tracks D.turn false) D.page (c.map .inl id)

variable (hP : P.graph.IsUpright)
include hP

theorem length_labels (top : Bool) (c : Fin P.graph.coupons ⊕ Fin Q.components) :
    (GGraph.labels φ D.tracks D.turn top (c.map .inl id)).length =
      (Q.stabilised.graph.legs (Q.coupon c) false).length := by
  have h : (GGraph.labels φ D.tracks D.turn false (c.map .inl id)).length =
      (Q.stabilised.graph.legs (Q.coupon c) false).length := by
    rcases c with c | i
    · rw [Q.legs_eq, List.length_map]
      exact List.length_ofFn
    · rw [Q.legs_link]
      rfl
  cases top
  exacts [h, (GGraph.length_labels φ D.tracks hP D.turn _).symm.trans h]

omit D in
/-- The graph with the link is upright. -/
theorem isUpright_stabilised : Q.stabilised.graph.IsUpright := by
  refine ⟨fun a e => ?_, fun c => ?_⟩
  · obtain ⟨r | i, rfl⟩ := Q.arc.surjective a
    · obtain ⟨c, hc⟩ := hP.1 r e
      refine ⟨Q.coupon (.inl c), ?_⟩
      rw [Q.legs_eq]
      exact List.mem_map_of_mem hc
    · exact ⟨Q.coupon (.inr i), by simp [Q.legs_link]⟩
  · obtain ⟨c | i, rfl⟩ := Q.coupon.surjective c
    · simpa [Q.legs_eq] using hP.2 c
    · simp [Q.legs_link]

/-- The coupons are drawn over their slots. -/
theorem pageBox_eq (c : Fin P.graph.coupons ⊕ Fin Q.components) (q : ℝ × ℝ × ℝ) :
    pageBox D.page (c.map .inl id) D.slots (GGraph.labels φ D.tracks D.turn) q =
      drawnCoupon D.slots (D.first c) (Q.stabilised.graph.legs (Q.coupon c) false).length q := by
  refine pageBox_eq_drawnCoupon (fun top => ?_) (fun top => D.length_labels hP top c)
    ((isUpright_stabilised hP).2 _).2 _ q
  cases top
  exacts [rfl, (firstSlot_congr (GGraph.length_labels φ D.tracks hP D.turn) _ _).symm]

theorem exists_isDrawn : ∃ slot turns, Q.stabilised.graph.IsDrawn
    (fun p => Q.ofSphere (Knot.stereoInv p)) D.word (fun c => D.first (Q.coupon.symm c))
    slot turns := by
  choose slot turns ha using fun a => Supplements.DiagramPicture.exists_drawnArc
    D.toClosedBraidDiagram (r := Q.arc.symm a) fun r _ e => hP.1 r e
  simp only [Equiv.apply_symm_apply] at ha
  refine ⟨slot, turns, isUpright_stabilised hP,
    Q.ofSphere.injective.comp Knot.stereoInv_injective, fun c => ?_, fun c q hq => ?_, ha⟩ <;>
    obtain ⟨c, rfl⟩ := Q.coupon.surjective c <;> rw [Equiv.symm_apply_apply]
  · have h := firstSlot_add_le (l := GGraph.labels φ D.tracks D.turn false)
      (D.mem_page (c.map .inl id))
    rwa [D.row_eq, List.length_ofFn, D.length_labels hP] at h
  · rw [D.coupon_eq c q hq, D.drawnBox_eq, D.pageBox_eq hP]

/-- The slot from which an arc starts. -/
def slot : Fin Q.stabilised.graph.arcs → Fin D.slots :=
  (D.exists_isDrawn hP).choose

/-- The number of turns of an arc. -/
def turns : Fin Q.stabilised.graph.arcs → ℕ :=
  (D.exists_isDrawn hP).choose_spec.choose

/-- **The graph with the link is drawn.** -/
theorem isDrawn : Q.stabilised.graph.IsDrawn (fun p => Q.ofSphere (Knot.stereoInv p)) D.word
    (fun c => D.first (Q.coupon.symm c)) (D.slot hP) (D.turns hP) :=
  (D.exists_isDrawn hP).choose_spec.choose_spec

/-- The strands at a box run down. -/
theorem sign_of_mem_labels {top : Bool} {c : P.Box Q.components}
    {a : G × (Fin P.graph.arcs ⊕ Fin Q.components) × Bool}
    (ha : a ∈ GGraph.labels φ D.tracks D.turn top c) : a.2.2 = true := by
  obtain ⟨c, rfl⟩ : ∃ c' : Fin P.graph.coupons ⊕ Fin Q.components, c'.map .inl id = c := by
    rcases c with (c | b) | i
    exacts [⟨.inl c, rfl⟩, (hP.isEmpty_turn.false b).elim, ⟨.inr i, rfl⟩]
  rw [GGraph.labels_of_isUpright φ _ hP] at ha
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
  rfl

/-- A strand that runs upwards keeps its label. -/
theorem snd_label_strandPerm (a : Fin P.graph.arcs ⊕ Fin Q.components) (k : Fin D.slots) :
    (D.label (strandPerm D.word k)).2 = (a, false) ↔ (D.label k).2 = (a, false) := by
  have hl := congrArg List.length D.wordRow_eq
  rw [PlainPresentation.length_wordRow, List.length_ofFn] at hl
  have h := PlainPresentation.getElem?_wordRow_snd
    (d := signedDegree (Q.degree φ D.tracks D.linkTrack)) D.word _ hl k
  have hb {top : Bool} {c : P.Box Q.components} {b}
      (hb : b ∈ GGraph.labels φ D.tracks D.turn top c) : b.2 ≠ (a, false) := fun h => by
    simpa [h] using D.sign_of_mem_labels hP hb
  have h' := PlainPresentation.getElem?_pageLabels_iff (GGraph.length_labels φ D.tracks hP D.turn)
    (fun c b => hb) (fun c b => hb) D.page (strandPerm D.word k)
  rw [← h, D.wordRow_eq, D.row_eq] at h'
  simpa using h'

/-- **All strands run down.** -/
theorem sign_label (k : Fin D.slots) : (D.label k).2.2 = true := by
  by_contra! hk
  obtain ⟨a, ha⟩ : ∃ a, (D.label k).2 = (a, false) :=
    ⟨_, Prod.ext rfl (Bool.eq_false_of_not_eq_true hk)⟩
  obtain ⟨r, j, -, rfl⟩ := (D.isDrawn hP).exists_slot (D.strand_mem k)
  have h (j : ℕ) : (D.label ((strandPerm D.word ^ j) (D.slot hP r))).2 = (a, false) →
      (D.label (D.slot hP r)).2 = (a, false) := by
    induction j with
    | zero => exact id
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, D.snd_label_strandPerm hP]
      exact ih
  obtain ⟨⟨c, i⟩, rfl⟩ := ((isUpright_stabilised hP).legEquiv false).surjective r
  have hs := (D.isDrawn hP).slot_eq c i
  obtain ⟨c, rfl⟩ := Q.coupon.surjective c
  rw [Equiv.symm_apply_apply] at hs
  have hi := getElem?_firstSlot (l := GGraph.labels φ D.tracks D.turn false)
    (D.mem_page (c.map .inl id)) (i := i) (by rw [D.length_labels hP]; exact i.isLt)
  have h := h j ha
  rw [← hs, D.row_eq, List.getElem?_ofFn, dif_pos (Fin.isLt _)] at hi
  exact Bool.false_ne_true
    ((congrArg Prod.snd h).symm.trans (D.sign_of_mem_labels hP (List.mem_of_getElem? hi.symm)))

/-- The page without signs. -/
def plainPage : List ((Fin P.graph.coupons ⊕ Fin Q.components) ⊕
    (G × (Fin P.graph.arcs ⊕ Fin Q.components))) :=
  D.page.map (Sum.map (Sum.map (Sum.elim id hP.isEmpty_turn.elim) id) (Prod.map id Prod.fst))

theorem map_plainPage :
    (D.plainPage hP).map (Sum.map (Sum.map .inl id) (Prod.map id fun a => (a, true))) =
      D.page := by
  rw [plainPage, List.map_map]
  refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
  rcases b with ((c | a) | i) | ⟨g, a, e⟩
  · rfl
  · exact (hP.isEmpty_turn.false a).elim
  · rfl
  · have h : (g, a, e) ∈ pageLabels (GGraph.labels φ D.tracks D.turn false) D.page :=
      List.mem_flatMap.2 ⟨_, hb, by simp⟩
    rw [D.row_eq] at h
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
    obtain rfl : e = true := (congrArg (fun b => b.2.2) hi).symm.trans (D.sign_label hP i)
    rfl

/-- The label of a slot without its sign. -/
def plainLabel (k : Fin D.slots) : G × (Fin P.graph.arcs ⊕ Fin Q.components) :=
  Prod.map id Prod.fst (D.label k)

theorem map_plainLabel (k : Fin D.slots) :
    Prod.map id (fun a => (a, true)) (D.plainLabel k) = D.label k :=
  Prod.ext rfl (Prod.ext rfl (D.sign_label hP k).symm)

theorem pageLabels_plainPage (top : Bool) :
    pageLabels (GGraph.labels φ D.tracks D.turn top) D.page =
      (pageLabels (GGraph.plainLabels φ D.tracks top) (D.plainPage hP)).map
        (Prod.map id fun a => (a, true)) := by
  conv_lhs => rw [← D.map_plainPage hP]
  exact pageLabels_map (GGraph.labels_of_isUpright φ _ hP D.turn top) _

theorem row_plainPage :
    pageLabels (GGraph.plainLabels φ D.tracks false) (D.plainPage hP) = List.ofFn D.plainLabel := by
  refine map_sign_injective ((D.pageLabels_plainPage hP false).symm.trans (D.row_eq.trans ?_))
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun k => (D.map_plainLabel hP k).symm)

theorem wordRow_plainPage : wordRow (Q.degree φ D.tracks D.linkTrack) D.word
    (pageLabels (GGraph.plainLabels φ D.tracks true) (D.plainPage hP)) =
      List.ofFn D.plainLabel := by
  refine map_sign_injective (Eq.trans ?_ (D.wordRow_eq.trans ?_))
  · rw [D.pageLabels_plainPage hP, wordRow_rename]
    rfl
  · rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => (D.map_plainLabel hP k).symm)

theorem firstSlot_plainPage (c : Fin P.graph.coupons ⊕ Fin Q.components) :
    firstSlot (GGraph.plainLabels φ D.tracks false) (D.plainPage hP) c = D.first c := by
  rw [first]
  conv_rhs => rw [← D.map_plainPage hP]
  exact (firstSlot_map (Sum.inl_injective.sumMap Function.injective_id) (fun c => by
    rw [GGraph.labels_of_isUpright φ _ hP, List.length_map]) c _).symm

/-- The slot of the coupon on a component of the link. -/
def componentSlot (i : Fin Q.components) : Fin D.slots :=
  ⟨D.first (.inr i), by
    have h := firstSlot_add_le (l := GGraph.labels φ D.tracks D.turn false) (D.mem_page (.inr i))
    rw [D.row_eq, List.length_ofFn] at h
    exact h⟩

omit hP in
theorem label_componentSlot (i : Fin Q.components) :
    D.plainLabel (D.componentSlot i) = (1, .inr i) := by
  have h := getElem?_firstSlot (l := GGraph.labels φ D.tracks D.turn false) (D.mem_page (.inr i))
    (i := 0) Nat.zero_lt_one
  have h₀ : (List.ofFn D.label)[(D.componentSlot i : ℕ)]? = some (1, .inr i, true) :=
    (congrArg (·[D.first (.inr i)]?) D.row_eq.symm).trans h
  have h₁ : D.label (D.componentSlot i) = (1, .inr i, true) := by simpa using h₀
  exact congrArg (Prod.map id Prod.fst) h₁

/-- The points above the middle of a stratum lie over one point of a page. -/
theorem exists_thick_eq (e : Q.stabilised.graph.Stratum) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (p : ℂ) (θ : ℝ), p.re < D.slots ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      Q.stabilised.graph.thick e (1 / 2, t, z) = Q.ofSphere (Knot.stereoInv
        (spacePoint D.slots (p - (z / 8 : ℝ) * Complex.I) θ)) := by
  have h := D.isDrawn hP
  rcases e with r | c
  · refine ⟨drawnPoint D.word (D.slot hP r)
      (FieldTheoryResults.SurgeryHQFT.drawnAngle (D.turns hP r) (1 - t)),
      FieldTheoryResults.SurgeryHQFT.drawnAngle (D.turns hP r) (1 - t), ?_, fun z hz => ?_⟩
    · exact (FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_re_mem _ _ _).2.trans_lt (by linarith)
    · refine (h.arc_eq r _ ⟨by norm_num, ht, hz⟩).trans ?_
      simp [drawnArc]
  · refine ⟨((D.first (Q.coupon.symm c) : ℝ) - 3 / 8 +
      1 / 2 * ((Q.stabilised.graph.legs c false).length - 1 / 4) : ℝ), Real.pi / 4 * (1 - 2 * t),
      ?_, fun z hz => h.coupon_eq c (1 / 2, t, z) ⟨by norm_num, ht, hz⟩⟩
    have hm : (1 : ℝ) ≤ (Q.stabilised.graph.legs c false).length := by
      exact_mod_cast (h.isUpright.2 c).2
    have hl : (D.first (Q.coupon.symm c) : ℝ) + (Q.stabilised.graph.legs c false).length ≤
        D.slots := by exact_mod_cast h.first_add_le c
    rw [Complex.ofReal_re]
    linarith

/-- **The framing of a component of the link** is that of its drawing. -/
theorem framing_eq (i : Fin Q.components) : (Q.tube.corePair i).sphereLinkingNumber 0 1 =
    ReshetikhinTuraev.linkingMatrix D.word
      (ReshetikhinTuraev.Component.mk D.word (D.componentSlot i))
      (ReshetikhinTuraev.Component.mk D.word (D.componentSlot i)) := by
  obtain ⟨K, h₀, hK, h⟩ := Q.framing_eq i
  obtain ⟨K', hK', h'⟩ := FieldTheoryResults.SurgeryHQFT.exists_drawnPair D.word (D.componentSlot i)
  suffices K = K' by rw [← h, ← h', this]
  refine Knot.Link.ext fun j s => ?_
  obtain ⟨e, -, t, ht, hs⟩ := hK s
  obtain ⟨p, θ, hp, he⟩ := D.exists_thick_eq hP e ht
  have key (j : Fin 2) : K j s = spacePoint D.slots (p - ((j : ℕ) / 8 : ℝ) * Complex.I) θ :=
    Knot.stereoInv_injective (Q.ofSphere.injective ((hs j).symm.trans (he _ ⟨by
      linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ _)], by exact_mod_cast Nat.lt_succ_iff.1 j.2⟩)))
  have h₁ := (key 0).symm.trans ((congrFun h₀ s).trans
    (D.link_eq i (D.componentSlot i) (D.slotsBefore_eq false _).symm s))
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, sub_zero] at h₁
  obtain ⟨rfl, m, rfl⟩ := FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq hp.le
    ((FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_re_mem _ _ _).2.trans_lt (by linarith)) h₁
  rw [key, hK', FieldTheoryResults.SurgeryHQFT.spacePoint_add_int_mul]

omit hP in
/-- The strata of the graph are drawn like those of the graph with the link. -/
theorem thick_eq_surgery (e : P.graph.Stratum) {d : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ q ∈ box, Q.stabilised.graph.thick (e.map (Q.arc ∘ .inl) (Q.coupon ∘ .inl)) q =
      Q.ofSphere (Knot.stereoInv (d q))) :
    ∀ q ∈ box, P.graph.thick e q = Q.surgery (Knot.stereoInv (d q)) := fun q hq =>
  (Q.thick_eq e q hq).trans (congrArg Q.surgery
    ((congrArg Q.ofSphere.symm (hd q hq)).trans (Q.ofSphere.symm_apply_apply _)))

/-- The page without the coupons on the link. -/
abbrev page₀ : List (Fin P.graph.coupons ⊕ (G × (Fin P.graph.arcs ⊕ Fin Q.components))) :=
  (D.plainPage hP).map (passLink fun i => (1, .inr i))

theorem firstSlot_page₀ (c : Fin P.graph.coupons) :
    firstSlot (fun c => GGraph.plainLabels φ D.tracks (l := Q.components) false (.inl c))
      (D.page₀ hP) c = D.first (.inl c) :=
  (firstSlot_passLink (fun _ => rfl) c _).trans (D.firstSlot_plainPage hP (.inl c))

/-- A component of the link starts from the slot of its coupon. -/
theorem slot_link (i : Fin Q.components) : D.slot hP (Q.arc (.inr i)) = D.componentSlot i := by
  have h := (D.isDrawn hP).slot_eq (Q.coupon (.inr i)) ⟨0, by simp [Q.legs_link]⟩
  rw [Equiv.symm_apply_apply] at h
  simpa [Q.legs_link, Fin.ext_iff, componentSlot] using h

theorem drawnCoupon_eq (c : Fin P.graph.coupons) (q : ℝ × ℝ × ℝ) :
    pageBox D.page (.inl (.inl c)) D.slots (GGraph.labels φ D.tracks D.turn) q =
      drawnCoupon D.slots (firstSlot (fun c => GGraph.plainLabels φ D.tracks (l := Q.components)
        false (.inl c)) (D.page₀ hP) c) (P.graph.legs c false).length q := by
  rw [firstSlot_page₀, ← length_of_eq_map (Q.legs_eq c false)]
  exact D.pageBox_eq hP (.inl c) q

/-- **The presentation without coupons on the link.** -/
def toPlainPresentation : PlainPresentation φ P where
  isUpright := hP
  components := Q.components
  link := Q.link
  tube := Q.tube
  surgery := Q.surgery
  isSurgeryMap := Q.isSurgeryMap
  map := Q.map
  viewed := Q.viewed
  homotopy := Q.homotopy
  viewed_high := Q.viewed_high
  slots := D.slots
  word := D.word
  tracks := D.tracks
  page := D.page₀ hP
  page_perm := by
    have h : (D.page₀ hP).filterMap Sum.getLeft? =
        (D.page.filterMap Sum.getLeft?).filterMap fun c => c.getLeft?.bind Sum.getLeft? := by
      rw [← D.map_plainPage hP, List.filterMap_filterMap, List.filterMap_map, List.filterMap_map]
      exact congrArg (List.filterMap · _) (funext fun a => by rcases a with (a | a) | a <;> rfl)
    rw [h]
    refine (List.perm_ext_iff_of_nodup (D.nodup_page.filterMap ?_) (List.nodup_finRange _)).2
      fun c => ?_
    · rintro ((a | a) | a) ((b | b) | b) c ha hb <;> simp_all
    · have hc := D.mem_page (.inl (.inl c))
      simpa using hc
  degree := Q.degree φ D.tracks D.linkTrack
  degree_arc _ := rfl
  label := D.plainLabel
  row_eq := (pageLabels_passLink (fun _ => rfl) _).trans (D.row_plainPage hP)
  wordRow_eq := (congrArg (wordRow _ _) (pageLabels_passLink (fun _ => rfl) _)).trans
    (D.wordRow_plainPage hP)
  componentSlot := D.componentSlot
  label_componentSlot := D.label_componentSlot
  link_eq c := D.link_eq c (D.componentSlot c) (D.slotsBefore_eq false _).symm
  framing_eq := D.framing_eq hP
  slot r := D.slot hP (Q.arc (.inl r))
  turns r := D.turns hP (Q.arc (.inl r))
  slot_eq c i := by
    have h := (D.isDrawn hP).slot_eq (Q.coupon (.inl c))
      (i.cast (length_of_eq_map (Q.legs_eq c false)).symm)
    rw [get_of_eq_map (Q.legs_eq c false), Equiv.symm_apply_apply] at h
    rw [firstSlot_page₀]
    exact h
  slot_end c i := by
    have h := (D.isDrawn hP).slot_end (Q.coupon (.inl c))
      (i.cast (length_of_eq_map (Q.legs_eq c true)).symm)
    rw [get_of_eq_map (Q.legs_eq c true), Equiv.symm_apply_apply] at h
    rw [firstSlot_page₀]
    exact h
  turns_pos _ := (D.isDrawn hP).turns_pos _
  slot_ne _ _ h₀ h₁ _ := (D.isDrawn hP).slot_ne h₀ h₁
  cover i := by
    obtain ⟨a, j, hj, h⟩ := (D.isDrawn hP).exists_slot (D.strand_mem i)
    obtain ⟨r | c, rfl⟩ := Q.arc.surjective a
    · exact .inl ⟨r, j, hj, h⟩
    · rw [slot_link] at h
      exact .inr ⟨c, j, h⟩
  coupon_eq c := thick_eq_surgery (.inr c) fun q hq => (D.coupon_eq (.inl c) q hq).trans
    (congrArg (fun y => Q.ofSphere (Knot.stereoInv y))
      ((D.drawnBox_eq _ q).trans (D.drawnCoupon_eq hP c q)))
  arc_eq r := thick_eq_surgery (.inl r) ((D.isDrawn hP).arc_eq _)
  meridian i := by
    obtain ⟨p, hp, h⟩ := D.meridian i
    refine ⟨p, hp, h.trans ?_⟩
    rw [← D.map_plainLabel hP]
    rfl
  track_eq c := by
    obtain ⟨p, hp, h⟩ := D.track_eq c
    refine ⟨p, ?_, h⟩
    simpa only [D.drawnBox_eq, D.drawnCoupon_eq hP] using hp

end FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing

end
