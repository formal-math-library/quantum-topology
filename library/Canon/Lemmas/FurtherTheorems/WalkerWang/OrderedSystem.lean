/-
Plaquette systems whose points are ordered but not numbered.
-/
import Canon.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.FusionTheory.WalkerWang.FusionMirror

/-!
# Plaquette systems without numbers

In a plaquette system the points on a side of a hexagon are numbered. When curves are drawn by a
construction, only the order of the points on a side is known. Numbering them gives a plaquette
system.

## Main definitions

* `FurtherTheorems.WalkerWang.OrderedSystem`: plaquette systems with ordered points.
* `FurtherTheorems.WalkerWang.OrderedSystem.point`: the numbered point.
* `FurtherTheorems.WalkerWang.OrderedSystem.numbered`: the plaquette system.

## Main results

* `FurtherTheorems.WalkerWang.OrderedSystem.joinPoint_point`,
  `FurtherTheorems.WalkerWang.OrderedSystem.numberedChord_point`: the numbered points join as the given
  ones and have their chords.
* `FurtherTheorems.WalkerWang.OrderedSystem.arcPosition_point_lt_iff`: the order round a hexagon.
-/

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB Finset FusionTheory.FusionVertex

universe u

variable {D : Type u} {V E F : Type*} [Fintype D]

/-- The way counterclockwise round a hexagon from the point `y` to the point `z`, for points that
are given by their sides, a dart with the kind of side and the sheet, and by their heights there. -/
def arc [DecidableEq D] (Γ : CombinatorialMapB D V E F) {Y : Type*} (side : Y → D × Bool × Bool)
    (height : Y → ℤ) (y z : Y) : ℕ ×ₗ (Bool ×ₗ ℤ) :=
  toLex (if (side y).1 = (side z).1 then
      if toLex ((side z).2.1, height z) < toLex ((side y).2.1, height y) then 3 else 0
    else if Γ.rot (side y).1 = (side z).1 then 1 else 2, toLex ((side z).2.1, height z))

/-- A plaquette system whose points are not numbered: each point has its side and a height that
orders the points of one side. -/
structure OrderedSystem [DecidableEq D] (Γ : CombinatorialMapB D V E F) (Y P : Type*) where
  trivalent : Γ.IsTrivalent
  /-- The side of a point: its dart, whether it is a corner, and the sheet. -/
  side : Y → D × Bool × Bool
  /-- The height of a point among those of its side. -/
  height : Y → ℤ
  /-- The same point seen from the hexagon on the other side. -/
  join : Y → Y
  /-- The other end of the chord at a point. -/
  chord : Y → Y
  /-- The point at which a curve starts. -/
  start : P → Y
  ext : ∀ {y z}, side y = side z → height y = height z → y = z
  join_join : ∀ y, join (join y) = y
  side_join : ∀ y, side (join y) = bif (side y).2.1 then ((side y).1, true, !(side y).2.2)
    else (Γ.flip (side y).1, false, (side y).2.2)
  height_join : ∀ {y z}, side y = side z → height y < height z →
    bif (side y).2.1 then height (join y) < height (join z) else height (join z) < height (join y)
  chord_chord : ∀ y, chord (chord y) = y
  chord_ne : ∀ y, chord y ≠ y
  chord_vert : ∀ y, Γ.vert (side (chord y)).1 = Γ.vert (side y).1
  chord_sheet : ∀ y, (side (chord y)).2.2 = (side y).2.2
  noncrossing : ∀ y z, Γ.vert (side z).1 = Γ.vert (side y).1 → (side z).2.2 = (side y).2.2 → z ≠ y →
    arc Γ side height y z < arc Γ side height y (chord y) →
      arc Γ side height y (chord z) < arc Γ side height y (chord y)
  start_mid : ∀ p, (side (start p)).2.1 = false
  once : ∀ p m n, let y := (fun y => join (chord y))^[m] (start p)
    let z := (fun y => join (chord y))^[n] (start p)
    (side y).2.1 = false → (side z).2.1 = false → Γ.edge (side y).1 = Γ.edge (side z).1 → y = z
  cover : ∀ y, ∃! p, ∃ n, (fun y => join (chord y))^[n] (start p) = y ∨
    (fun y => join (chord y))^[n] (start p) = chord y

namespace OrderedSystem

variable [DecidableEq D] {Γ : CombinatorialMapB D V E F} {Y P : Type*} [Fintype Y]
  (S : OrderedSystem Γ Y P)

open Classical in
/-- The points of a side. -/
noncomputable def onSide (a : D × Bool × Bool) : Finset Y := univ.filter fun y => S.side y = a

/-- The number of points on the middle of an edge. -/
noncomputable def mid (e : E) (top : Bool) : ℕ :=
  (S.onSide (Function.surjInv Γ.edge_surjective e, false, top)).card

/-- The number of points on a corner. -/
noncomputable def corner (d : D) : ℕ := (S.onSide (d, true, true)).card

variable {S}

/-- The points of a side. -/
theorem mem_onSide {a : D × Bool × Bool} {y : Y} : y ∈ S.onSide a ↔ S.side y = a := by
  simp [onSide]

/-- Two sides that meet carry equally many points. -/
theorem card_onSide_join (a : D × Bool × Bool) : (S.onSide a).card =
    (S.onSide (bif a.2.1 then (a.1, true, !a.2.2) else (Γ.flip a.1, false, a.2.2))).card := by
  refine card_nbij' S.join S.join (fun y hy => ?_) (fun y hy => ?_) (fun y _ => S.join_join y)
    fun y _ => S.join_join y
  · rw [mem_coe, mem_onSide] at hy ⊢
    rw [S.side_join, hy]
  · rw [mem_coe, mem_onSide] at hy ⊢
    obtain ⟨d, c, t⟩ := a
    rw [S.side_join, hy]
    cases c <;> simp [Γ.flip_flip]

variable (S) in
/-- The number of points of a side. -/
theorem card_onSide (d : D) (c top : Bool) :
    (S.onSide (d, c, top)).card = Γ.sidePoints S.mid S.corner d c top := by
  cases c
  · rw [sidePoints, cond_false, mid]
    generalize hr : Function.surjInv Γ.edge_surjective (Γ.edge d) = r
    rcases (Γ.edge_eq_iff r d).1 (hr ▸ Function.surjInv_eq Γ.edge_surjective (Γ.edge d)) with
      rfl | rfl
    · rfl
    · exact (card_onSide_join (r, false, top)).symm
  · rw [sidePoints, cond_true, corner]
    cases top
    · exact card_onSide_join _
    · rfl

variable (S) in
open Classical in
/-- The number of a point on its side. -/
noncomputable def index (y : Y) : ℕ :=
  ((S.onSide (S.side y)).filter fun z => S.height z < S.height y).card

/-- The numbers of the points of a side are less than their number. -/
theorem index_lt (y : Y) : S.index y < (S.onSide (S.side y)).card := by
  classical
  exact card_lt_card (filter_ssubset.2 ⟨y, mem_onSide.2 rfl, lt_irrefl _⟩)

/-- The numbers of the points of a side are in the order of their heights. -/
theorem index_lt_index_iff {y z : Y} (h : S.side y = S.side z) :
    S.index y < S.index z ↔ S.height y < S.height z := by
  classical
  have key : ∀ {y z : Y}, S.side y = S.side z → S.height y < S.height z →
      S.index y < S.index z := fun {y z} h hlt => by
    rw [index, index, h]
    refine card_lt_card ((ssubset_iff_of_subset fun w hw => ?_).2 ⟨y, ?_, ?_⟩)
    · rw [mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hlt⟩
    · exact mem_filter.2 ⟨mem_onSide.2 h, hlt⟩
    · simp
  refine ⟨fun hi => ?_, key h⟩
  rcases lt_trichotomy (S.height y) (S.height z) with h' | h' | h'
  · exact h'
  · rw [S.ext h h'] at hi
    exact absurd hi (lt_irrefl _)
  · exact absurd (key h.symm h') hi.not_gt

/-- The points of a side have different numbers. -/
theorem eq_of_index_eq {y z : Y} (h : S.side y = S.side z) (hi : S.index y = S.index z) : y = z :=
  S.ext h (le_antisymm
    (not_lt.1 fun h' => ((index_lt_index_iff h.symm).2 h').ne hi.symm)
    (not_lt.1 fun h' => ((index_lt_index_iff h).2 h').ne hi))

variable (S) in
/-- The numbered point. -/
noncomputable def point (y : Y) : Γ.SidePoint S.mid S.corner :=
  ⟨(S.side y).1, (S.side y).2.1, (S.side y).2.2, ⟨S.index y, by
    rw [← S.card_onSide]
    exact index_lt y⟩⟩

/-- Numbering keeps all points apart and leaves no gap. -/
theorem point_bijective : Function.Bijective S.point := by
  classical
  constructor
  · intro y z h
    have h₁ : (S.side y).1 = (S.side z).1 := congrArg Sigma.fst h
    have h₂ : (S.side y).2.1 = (S.side z).2.1 := congrArg (fun x => x.2.1) h
    have h₃ : (S.side y).2.2 = (S.side z).2.2 := congrArg (fun x => x.2.2.1) h
    exact eq_of_index_eq (Prod.ext h₁ (Prod.ext h₂ h₃)) (congrArg (fun x => (x.2.2.2 : ℕ)) h)
  · rintro ⟨d, c, t, i⟩
    obtain ⟨y, hy, hi⟩ := surjOn_of_injOn_of_card_le (s := S.onSide (d, c, t))
      (t := range (Γ.sidePoints S.mid S.corner d c t)) S.index
      (fun y hy => by
        have := index_lt (S := S) y
        rw [mem_onSide.1 hy, S.card_onSide] at this
        simpa using this)
      (fun y hy z hz => eq_of_index_eq ((mem_onSide.1 hy).trans (mem_onSide.1 hz).symm))
      (by rw [card_range, S.card_onSide]) (mem_coe.2 (mem_range.2 i.isLt))
    have hy := mem_onSide.1 hy
    refine ⟨y, sidePoint_ext ?_ ?_ ?_ hi⟩ <;> simp [point, hy]

omit [Fintype Y] in
/-- The order of two points of a side, seen from the other side. -/
theorem height_join_lt_iff {y z : Y} (h : S.side z = S.side y) :
    S.height (S.join z) < S.height (S.join y) ↔
      bif (S.side y).2.1 then S.height z < S.height y else S.height y < S.height z := by
  have h₁ := fun h' => S.height_join h h'
  have h₂ := fun h' => S.height_join h.symm h'
  rw [h] at h₁
  rcases lt_trichotomy (S.height y) (S.height z) with h' | h' | h'
  · have := h₂ h'
    cases hc : (S.side y).2.1
    · simpa [hc, h'] using this
    · simp only [hc, cond_true] at this ⊢
      exact iff_of_false this.not_gt h'.not_gt
  · obtain rfl := S.ext h.symm h'
    simp
  · have := h₁ h'
    cases hc : (S.side y).2.1
    · simp only [hc, cond_false] at this ⊢
      exact iff_of_false this.not_gt h'.not_gt
    · simpa [hc, h'] using this

open Classical in
/-- The number of a point, seen from the other side. -/
theorem index_join (y : Y) : S.index (S.join y) = ((S.onSide (S.side y)).filter fun z =>
    bif (S.side y).2.1 then S.height z < S.height y else S.height y < S.height z).card := by
  have hs : ∀ {y z}, S.side z = S.side y → S.side (S.join z) = S.side (S.join y) := fun h => by
    rw [S.side_join, S.side_join, h]
  refine card_nbij' S.join S.join (fun z hz => ?_) (fun z hz => ?_) (fun z _ => S.join_join z)
    fun z _ => S.join_join z
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_onSide] at hz ⊢
    have h := hs hz.1
    rw [S.join_join] at h
    refine ⟨h, (height_join_lt_iff h).1 ?_⟩
    rw [S.join_join]
    exact hz.2
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_onSide] at hz ⊢
    exact ⟨hs hz.1, (height_join_lt_iff hz.1).2 hz.2⟩

omit [DecidableEq D] in
/-- The dart, the side, the sheet and the number of a point, seen from the other side. -/
theorem joinPoint_eq {mid : E → Bool → ℕ} {corner : D → ℕ} : ∀ x : Γ.SidePoint mid corner,
    (joinPoint x).1 = (bif x.2.1 then x.1 else Γ.flip x.1) ∧ (joinPoint x).2.1 = x.2.1 ∧
      (joinPoint x).2.2.1 = (x.2.1 ^^ x.2.2.1) ∧
      ((joinPoint x).2.2.2 : ℕ) = bif x.2.1 then (x.2.2.2 : ℕ)
        else Γ.sidePoints mid corner x.1 x.2.1 x.2.2.1 - (x.2.2.2 + 1)
  | ⟨_, true, _, _⟩ => ⟨rfl, rfl, by simp [joinPoint], rfl⟩
  | ⟨_, false, _, _⟩ => ⟨rfl, rfl, by simp [joinPoint], by simp [joinPoint, Fin.val_rev]⟩

/-- The numbered points join as the given ones. -/
theorem joinPoint_point (y : Y) : joinPoint (S.point y) = S.point (S.join y) := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄⟩ := joinPoint_eq (S.point y)
  have hs := S.side_join y
  have hi := index_join (S := S) y
  have hc := S.card_onSide (S.side y).1 (S.side y).2.1 (S.side y).2.2
  refine sidePoint_ext (h₁.trans ?_) (h₂.trans ?_) (h₃.trans ?_) (h₄.trans ?_)
  iterate 3 cases h : (S.side y).2.1 <;> simp [point, hs, h]
  cases h : (S.side y).2.1
  · simp only [point, h, cond_false] at hi hc ⊢
    have ha : ((S.side y).1, false, (S.side y).2.2) = S.side y := by rw [← h]
    have hd : ((S.onSide (S.side y)).filter fun z => ¬ S.height z < S.height y) =
        insert y ((S.onSide (S.side y)).filter fun z => S.height y < S.height z) := by
      ext z
      simp only [mem_filter, mem_insert, mem_onSide, not_lt]
      refine ⟨fun hz => hz.2.eq_or_lt.imp (fun he => S.ext hz.1 he.symm) fun hl => ⟨hz.1, hl⟩, ?_⟩
      rintro (rfl | hz)
      exacts [⟨rfl, le_rfl⟩, ⟨hz.1, hz.2.le⟩]
    have hn := card_filter_add_card_filter_not (s := S.onSide (S.side y))
      fun z => S.height z < S.height y
    rw [hd, card_insert_of_notMem (by simp)] at hn
    rw [← hc, hi, index, ha]
    omega
  · simp only [point, h, cond_true] at hi ⊢
    exact hi.symm

/-- In one sheet of one dart the numbers are in the order of the heights. -/
theorem lex_index_lt_iff {y z : Y} (hd : (S.side y).1 = (S.side z).1)
    (ht : (S.side y).2.2 = (S.side z).2.2) :
    toLex ((S.side y).2.1, S.index y) < toLex ((S.side z).2.1, S.index z) ↔
      toLex ((S.side y).2.1, S.height y) < toLex ((S.side z).2.1, S.height z) := by
  simp only [Prod.Lex.toLex_lt_toLex]
  exact or_congr_right (and_congr_right fun hc => index_lt_index_iff (Prod.ext hd (Prod.ext hc ht)))

/-- The legs that a chord passes, in terms of the heights. -/
theorem legsPassed_point {y z : Y} (h : (S.side z).2.2 = (S.side y).2.2) :
    legsPassed (S.point y) (S.point z) = (ofLex (arc Γ S.side S.height y z)).1 :=
  if_ctx_congr Iff.rfl (fun hd => if_congr (lex_index_lt_iff hd.symm h) rfl rfl) fun _ => rfl

/-- The order round a hexagon in terms of the heights. -/
theorem arcPosition_point_lt_iff {x z w : Y} (vz : Γ.vert (S.side z).1 = Γ.vert (S.side x).1)
    (vw : Γ.vert (S.side w).1 = Γ.vert (S.side x).1) (hz : (S.side z).2.2 = (S.side x).2.2)
    (hw : (S.side w).2.2 = (S.side x).2.2) :
    arcPosition (S.point x) (S.point z) < arcPosition (S.point x) (S.point w) ↔
      arc Γ S.side S.height x z < arc Γ S.side S.height x w := by
  have ha : ∀ {z}, (S.side z).2.2 = (S.side x).2.2 → arc Γ S.side S.height x z =
      toLex (legsPassed (S.point x) (S.point z), toLex ((S.side z).2.1, S.height z)) :=
    fun {z} hz => congrArg (fun n => toLex (n, toLex ((S.side z).2.1, S.height z)))
      (legsPassed_point hz).symm
  rw [ha hz, ha hw]
  rw [Prod.Lex.toLex_lt_toLex (x := (legsPassed (S.point x) (S.point z), _))]
  refine Prod.Lex.toLex_lt_toLex.trans (or_congr_right (and_congr_right fun h =>
    lex_index_lt_iff ?_ (hz.trans hw.symm)))
  change (S.point z).1 = (S.point w).1
  rw [← S.trivalent.rot_pow_legsPassed (x := S.point x) (y := S.point z) vz,
    ← S.trivalent.rot_pow_legsPassed (x := S.point x) (y := S.point w) vw]
  exact congrArg (fun n => (Γ.rot ^ n) (S.side x).1) h

variable (S) in
/-- The points of an ordered system and their numbered ones. -/
noncomputable def pointEquiv : Y ≃ Γ.SidePoint S.mid S.corner :=
  Equiv.ofBijective S.point point_bijective

variable (S) in
/-- The chords between the numbered points. -/
noncomputable def numberedChord : Equiv.Perm (Γ.SidePoint S.mid S.corner) :=
  S.pointEquiv.symm.trans
    ((Function.Involutive.toPerm S.chord S.chord_chord).trans S.pointEquiv)

/-- The numbered points have the given chords. -/
theorem numberedChord_point (y : Y) : S.numberedChord (S.point y) = S.point (S.chord y) := by
  have h : S.pointEquiv.symm (S.point y) = y := S.pointEquiv.symm_apply_apply y
  simp only [numberedChord, Equiv.trans_apply, h]
  rfl

/-- The curves through the numbered points are the given ones. -/
theorem iterate_point (y : Y) (n : ℕ) :
    (fun x => joinPoint (S.numberedChord x))^[n] (S.point y) =
      S.point ((fun y => S.join (S.chord y))^[n] y) :=
  (Function.Semiconj.iterate_right (f := S.point) (fun y => by
    rw [numberedChord_point, joinPoint_point]) n y).symm

variable (S) in
/-- The plaquette system with numbered points. -/
noncomputable def numbered : Γ.PlaquetteSystem P where
  trivalent := S.trivalent
  mid := S.mid
  corner := S.corner
  chord := S.numberedChord
  start p := S.point (S.start p)
  chord_chord x := by
    obtain ⟨y, rfl⟩ := point_bijective.2 x
    rw [numberedChord_point, numberedChord_point, S.chord_chord]
  chord_ne x := by
    obtain ⟨y, rfl⟩ := point_bijective.2 x
    rw [numberedChord_point]
    exact fun h => S.chord_ne y (point_bijective.1 h)
  chord_vert x := by
    obtain ⟨y, rfl⟩ := point_bijective.2 x
    rw [numberedChord_point]
    exact S.chord_vert y
  chord_sheet x := by
    obtain ⟨y, rfl⟩ := point_bijective.2 x
    rw [numberedChord_point]
    exact S.chord_sheet y
  noncrossing x z hv ht hne hlt := by
    obtain ⟨x, rfl⟩ := point_bijective.2 x
    obtain ⟨z, rfl⟩ := point_bijective.2 z
    rw [numberedChord_point] at hlt ⊢
    rw [numberedChord_point]
    rw [arcPosition_point_lt_iff hv (S.chord_vert x) ht (S.chord_sheet x)] at hlt
    rw [arcPosition_point_lt_iff ((S.chord_vert z).trans hv) (S.chord_vert x)
      ((S.chord_sheet z).trans ht) (S.chord_sheet x)]
    exact S.noncrossing x z hv ht (fun h => hne (congrArg S.point h)) hlt
  start_mid := S.start_mid
  once p m n := by
    rw [iterate_point, iterate_point]
    exact fun h₁ h₂ h₃ => congrArg S.point (S.once p m n h₁ h₂ h₃)
  cover x := by
    obtain ⟨y, rfl⟩ := point_bijective.2 x
    simp only [iterate_point, numberedChord_point, point_bijective.1.eq_iff]
    exact S.cover y

end OrderedSystem

end FurtherTheorems.WalkerWang
