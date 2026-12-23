/-
The coupon in the box of a handle slide, with the component of colour two.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.BoxSides
import Canon.Lemmas.FurtherNotions.KirbyCable.BoxedLines
import Canon.Lemmas.FurtherNotions.KirbyCable.CouponCubes
import Canon.Lemmas.FurtherNotions.KirbyCable.JoinedSide
import Canon.Lemmas.FurtherNotions.KirbyCable.OutsideCubes

/-!
# The contents of the box of a handle slide

After a handle slide there is a coupon with three legs on each side in the box, and two of these
legs belong to the component over which the other one slides and to its parallel.  They are joined
to one leg of the colour of two strands.

## Main results

* `FurtherNotions.KirbyCable.IsLongBoxes.isCabledCoupon_box`: the contents of the box.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Skein
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.KirbyValue FurtherNotions.KirbySlide
open FurtherNotions.RelativeHandlebody FurtherNotions.RelativeHandlebody.OneHandlebody
open ShortProofs.SurgeryHQFT (straightFigure exists_straightCoupon)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

section

variable {C : Type*} [Category* C] {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {slid : Bool} {X : C} {T : Figure C}

/-- What a picture with a coupon in the box is in the box. -/
theorem inside_box_boxed (hT : ∀ w ∈ T.2, Disjoint (range w.1) (Φ '' Icc 0 1)) (a : Arrow C) :
    inside (Φ '' Icc 0 1) (boxed Φ slid X a T) =
      (boxLegs Φ slid X, {(unitSquare.domRestrict (boxPlaque Φ), a)}) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inr hz, mem_image_of_mem_boxLegs hz⟩⟩)
    (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨hz | hz, hz'⟩
    exacts [absurd hz' hz.2, hz]
  · rintro ⟨hw | hw, hw'⟩
    exacts [hw, absurd (hT w hw).inter_eq hw'.ne_empty]
  · rintro rfl
    exact ⟨Or.inl rfl, _, ⟨⟨(0, 0), by simp [unitSquare]⟩, rfl⟩, _,
      ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩, rfl⟩

end

attribute [local instance] KirbyValue.rightRigidCategory

/-- The legs of the coupon in the box when the right one has the colour of two strands. -/
def cabledBoundary (N : ℕ) : Boundary (KirbyFeet N) where
  pts := {((1 / 2, 1 / 4), (1, 0), KirbyPlug.strands 1, true),
    ((1 / 2, 3 / 4), (1, 0), KirbyPlug.strands 2, true)}
  finite := by simp
  mem_openSquare := by
    rintro _ (rfl | rfl) <;> norm_num [openSquare]
  framing_ne_zero := by
    rintro _ (rfl | rfl) <;> simp
  position_injective := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h <;> first | rfl | norm_num at h

variable {s t N : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)
  (u : AttachingMap → Bool → Arrow (KirbyFeet N)) (w : Arrow (KirbyFeet N))

/-- Of the places of the strands in the box before the slide, only `3 / 4` belongs to the component
over which the other one slides. -/
theorem box_mem_coreSet_iff {x : ℝ} (hx : (x, true) ∈ boxPlaces false) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) :
    S.box (1 / 2, x, h) ∈ V.coreSet S.before (Fin.natAdd S.count 1) ↔ x = 3 / 4 := by
  have h1 : slidePoint S.centre S.scale (1 / 2, 3 / 4, h) ∈
      V.region.trace {S.before (Fin.natAdd S.count 1) ((h - 1 / 2) / 4 + (0 : ℤ), 0)} :=
    ((followsAt_slideTube hh 0).runsAt S (c := slideCurves) (i := 1) (by fun_prop)
      ⟨⟨by norm_num, by norm_num, hh.1⟩, by norm_num, by norm_num, hh.2⟩ fun _ => rfl).mem_trace
  have h2 : slidePoint S.centre S.scale (1 / 2, 1 / 4, h) ∈
      V.region.trace {S.before (Fin.natAdd S.count 0) ((h - 1 / 2) / 4 + (0 : ℤ), 0)} :=
    ((followsAt_slideStrand hh 0).runsAt S (c := slideCurves) (i := 0) (by fun_prop)
      ⟨⟨by norm_num, by norm_num, hh.1⟩, by norm_num, by norm_num, hh.2⟩ fun _ => rfl).mem_trace
  refine toCube_mem_coreSet_iff.trans ⟨fun ⟨y, hy⟩ => ?_, ?_⟩
  · rcases hx with hx | hx
    · obtain rfl : x = 1 / 4 := congrArg Prod.fst hx
      have hg := (S.isBandFamily_append isLoopFamily_slideCurves).isBandGerm
      have h3 := (hg.2.2.2.1 _ _ _ _ (h2.2.symm.trans hy.2)).1
      simp at h3
    · exact congrArg Prod.fst hx
  · rintro rfl
    exact ⟨_, h1⟩

/-- For the coupon in the box the coordinates of a side are those of the box over its lowest or its
highest third. -/
theorem sideChart_inr (r a b : AttachingMap → Bool → ℝ) (top : Bool) :
    sideChart S r a b (.inr top) = S.box ∘ heightMap fun z => level top * (2 / 3) + 1 / 3 * z := by
  funext q
  show S.box _ = S.box (q.1, q.2.1, level top * (2 / 3) + 1 / 3 * q.2.2)
  congr 3
  ring

/-- The part of the picture in the box when the component of the tube has the colour of two
strands. -/
theorem inside_cabledFigure (r a b : AttachingMap → Bool → ℝ) :
    inside (S.box '' Icc 0 1) (cabledFigure S u w) =
      (∅, {(unitSquare.domRestrict (boxPlaque S.box), w)}) ⊔
        ⨆ x ∈ range Sum.inr, (cabledBoundary N).cylinder.map (sideChart S r a b x) := by
  classical
  have hg := (S.isBandFamily_append isLoopFamily_slideCurves).isBandGerm
  have h1 : inside (S.box '' Icc 0 1) (boxed S.box false (KirbyPlug.strands 1) w
      (V.picture S.radii S.before (KirbyPlug.strands 1) u)) =
        (boxLegs S.box false (KirbyPlug.strands 1),
          {(unitSquare.domRestrict (boxPlaque S.box), w)}) :=
    inside_box_boxed (showsCurves_slideCurves S hg _ u).disjoint w
  have hd : Differentiable ℝ S.box := (isUprightBox_box S).contDiff.differentiable (by simp)
  have h2 : ∀ top, (cabledBoundary N).cylinder.map (sideChart S r a b (.inr top)) =
      (verticalFigure {p | p.1 ∈ (cabledBoundary N).pts ∧
        (p.2 - level top * (2 / 3)) / (1 / 3) ∈ Icc (0 : ℝ) 1}).map S.box := fun top => by
    rw [sideChart_inr,
      ← Figure.map_map ((contDiff_heightMap (by fun_prop)).differentiable (by simp)) hd,
      cylinder_eq, verticalFigure_map_affine _ _ (by norm_num)]
    rfl
  have h3 : ∀ {top : Bool} {h : ℝ}, (h - level top * (2 / 3)) / (1 / 3) ∈ Icc (0 : ℝ) 1 ↔
      h ∈ Icc (if top then 2 / 3 else 0 : ℝ) (if top then 1 else 1 / 3) := by
    intro top h
    rw [mem_Icc, mem_Icc, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    cases top <;> simp only [level, if_true, Bool.false_eq_true, if_false] <;>
      constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
  have h4 : ∀ {top : Bool} {h : ℝ}, h ∈ Icc (if top then 2 / 3 else 0 : ℝ)
      (if top then 1 else 1 / 3) → ∀ {c}, c ∈ (cabledBoundary N).pts ↔ ∃ x ∈ boxPlaces false,
        c = ((1 / 2, x.1), (1, 0), KirbyPlug.strands (if S.box (1 / 2, x.1, h) ∈
          V.coreSet S.before (Fin.natAdd S.count 1) then 2 else 1), x.2) := by
    intro top h hh c
    have hh' : h ∈ Icc (0 : ℝ) 1 := by
      cases top
      exacts [⟨hh.1, hh.2.trans (by norm_num)⟩, ⟨le_trans (by norm_num) hh.1, hh.2⟩]
    have e1 := mt (box_mem_coreSet_iff S (x := 1 / 4) (Or.inl rfl) hh').1 (by norm_num)
    have e2 := (box_mem_coreSet_iff S (x := 3 / 4) (Or.inr rfl) hh').2 rfl
    constructor
    · rintro (rfl | rfl)
      exacts [⟨_, Or.inl rfl, by rw [if_neg e1]⟩, ⟨_, Or.inr rfl, by rw [if_pos e2]⟩]
    · rintro ⟨_, rfl | rfl, rfl⟩
      exacts [Or.inl (by rw [if_neg e1]), Or.inr (by rw [if_pos e2]; rfl)]
  rw [iSup_range, iSup_bool_eq, h2, h2]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
    obtain ⟨top, x, hx, h, hh, a, ha, b, hb, k, rfl⟩ := h1.le.1 ⟨hz, hz'⟩
    have h5 := mem_image_of_mem (fun z => (S.box z.1, fderiv ℝ S.box z.1 z.2.1,
      fderiv ℝ S.box z.1 z.2.2.1, z.2.2.2))
        (show _ ∈ (verticalFigure {p | p.1 ∈ (cabledBoundary N).pts ∧
          (p.2 - level top * (2 / 3)) / (1 / 3) ∈ Icc (0 : ℝ) 1}).1 from
          ⟨(_, h), ⟨(h4 hh).2 ⟨x, hx, rfl⟩, h3.2 hh⟩, a, ha, b, hb, k, rfl⟩)
    simp only [mul_one, mul_zero] at h5
    cases top
    exacts [Or.inr (Or.inr h5), Or.inr (Or.inl h5)]
  · have h5 : ∀ top : Bool, z ∈ ((verticalFigure {p | p.1 ∈ (cabledBoundary N).pts ∧
        (p.2 - level top * (2 / 3)) / (1 / 3) ∈ Icc (0 : ℝ) 1}).map S.box).1 →
          z ∈ (inside (S.box '' Icc 0 1) (cabledFigure S u w)).1 := by
      rintro top ⟨_, ⟨⟨c, h⟩, ⟨hc, hh⟩, a, ha, b, hb, k, rfl⟩, rfl⟩
      replace hh : h ∈ Icc _ _ := h3.1 hh
      obtain ⟨x, hx, rfl⟩ := (h4 hh).1 hc
      have h6 : (S.box (1 / 2, x.1, h), fderiv ℝ S.box (1 / 2, x.1, h) (0, 0, a * outward x.2),
        fderiv ℝ S.box (1 / 2, x.1, h) (b, 0, k), KirbyPlug.strands 1) ∈
          boxLegs S.box false (KirbyPlug.strands 1 : KirbyFeet N) :=
        ⟨top, x, hx, h, hh, a, ha, b, hb, k, rfl⟩
      have h7 := h1.ge.1 h6
      exact ⟨⟨_, h7.1, by simp⟩, h7.2⟩
    rintro (hz | hz | hz)
    exacts [hz.elim, h5 true hz, h5 false hz]
  · refine (congrArg Prod.snd h1).trans ?_
    simp [Figure.map, verticalFigure]

/-- In an upright box the flat coupons go upwards. -/
theorem _root_.FurtherNotions.KirbySlide.IsUprightBox.fderiv_square_pos
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsUprightBox Φ) {x y s t : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y < 1) (hs : 0 < s) (hst : s < t) (ht : t < 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (Φ ∘ fun q : ℝ × ℝ => ((1 / 2 : ℝ), x + q.1 * (y - x), s + q.2 * (t - s))) q
      (0, 1)).2.2 := by
  set p : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (1 / 2, x + q.1 * (y - x), s + q.2 * (t - s))
  have hd : Differentiable ℝ Φ := hΦ.contDiff.differentiable (by simp)
  have hp : Differentiable ℝ p := by fun_prop
  have h1 : HasDerivAt (fun x => p (q.1, x)) (fderiv ℝ p q (0, 1)) q.2 :=
    HasFDerivAt.comp_hasDerivAt (l := p) (f := fun x => (q.1, x)) q.2 (hp q).hasFDerivAt
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have h2 : HasDerivAt (fun x => p (q.1, x)) (0, 0, t - s) q.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ (x + q.1 * (y - x))).prodMk
      (by simpa only [one_mul] using ((hasDerivAt_id' q.2).mul_const (t - s)).const_add s))
  have h3 : ∀ {x y z : ℝ}, 0 < x → x < y → y < 1 → z ∈ Icc 0 1 → x + z * (y - x) ∈ Icc 0 1 :=
    fun h1 h2 h3 ⟨h4, h5⟩ => ⟨by nlinarith, by nlinarith⟩
  have h4 := h3 hx hxy hy hq.1
  have h5 := h3 hs hst ht hq.2
  have h7 := hΦ.up_pos (p q) ⟨⟨by norm_num [p], h4.1, h5.1⟩, by norm_num [p], h4.2, h5.2⟩
  rw [fderiv_comp q (hd _) (hp q), ContinuousLinearMap.comp_apply, h1.unique h2,
    show ((0 : ℝ), (0 : ℝ), t - s) = (t - s) • (0, 0, 1) by simp, map_smul]
  exact mul_pos (by linarith) h7

section

variable {κ : Type} {side : κ × Bool → CouponSide} {y η : κ × Bool → ℝ} {ε : CouponSide → ℝ}
  {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {r a b : AttachingMap → Bool → ℝ} {S}

/-- At each side of the coupon in the box there is only one long box. -/
theorem IsLongBoxes.subsingleton_side (h : IsLongBoxes S r a b side y η ε Ψ) (top : Bool) :
    Subsingleton {x // side x = .inr top} := by
  refine ⟨fun ⟨⟨k, d⟩, hx⟩ ⟨⟨k', d'⟩, hx'⟩ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.eq_not _ _ hx
  obtain ⟨h1', h2', h3'⟩ := h.eq_not _ _ hx'
  obtain rfl : d = d' := Bool.not_inj (h1.symm.trans h1')
  have hq : ((1 / 2 : ℝ), (3 / 4 : ℝ), level d) ∈ endPart d :=
    mem_endPart (by norm_num) (by cases d <;> norm_num [level])
  have e1 := (h.eq_end (k, d) _ hq).self_of_nhds
  have e2 := (h.eq_end (k', d) _ hq).self_of_nhds
  rw [hx, h2, h3] at e1
  rw [hx', h2', h3', ← e1] at e2
  exact Subtype.ext (Prod.ext (by_contra fun hne => disjoint_left.1 (h.isCubes.disjoint hne)
    ⟨_, hq.1, rfl⟩ ⟨_, hq.1, e2⟩) rfl)

/-- The legs at a side of the coupon in the box. -/
theorem IsLongBoxes.isSide_box (h : IsLongBoxes S r a b side y η ε Ψ) (top : Bool) :
    IsSide (ι := {x // side x = .inr top}) top (fun x => x.1.2) (fun x => y x) (fun x => η x)
      (cabledBoundary N) (boxBoundary (KirbyPlug.strands 1) true) := by
  have := h.subsingleton_side top
  have h1 : ∀ x : {x // side x = .inr top}, xor x.1.2 top = true ∧ y x = 3 / 4 ∧ η x = 1 / 2 :=
    fun x => ⟨(congrArg (xor x.1.2) (h.eq_not _ _ x.2).1).trans (by cases x.1.2 <;> rfl),
      (h.eq_not _ _ x.2).2⟩
  obtain ⟨k, hk⟩ := h.exists_box_side (!top)
  rw [Bool.not_not] at hk
  have : Nonempty {x // side x = .inr top} := ⟨⟨_, hk⟩⟩
  have h2 : ∀ x : {x // side x = .inr top}, endRange (xor x.1.2 top) (y x) (η x) =
      Icc (3 / 8) (7 / 8) := fun x => by
    obtain ⟨e1, e2, e3⟩ := h1 x
    rw [e1, e2, e3, endRange, if_pos rfl]
    norm_num
  refine ⟨fun x => by rw [(h1 x).2.2]; norm_num, fun x => ?_, fun x x' hx =>
    (hx (Subsingleton.elim _ _)).elim, {((1 / 2, 1 / 4), (1, 0), KirbyPlug.strands 1, true)},
    ?_, ?_, ?_⟩
  · rw [h2]
    exact Icc_subset_Ioo (by norm_num) (by norm_num)
  · rintro _ rfl x
    rw [h2]
    norm_num
  · simp only [(h1 _).1, (h1 _).2.1, iUnion_const]
    rfl
  · simp only [(h1 _).1, (h1 _).2.1, (h1 _).2.2, iUnion_const]
    show _ '' ({_, _, _} : Set _) = _
    rw [image_insert_eq, image_insert_eq, image_singleton, singleton_union, pair_comm]
    norm_num [outward]

variable (S) in
/-- **The contents of the box of a handle slide.** -/
theorem IsLongBoxes.isCabledCoupon_box (h : IsLongBoxes S r a b side y η ε Ψ) :
    IsCabledCoupon S u Ψ (fun _ => true) {x | side x ∈ range Sum.inr} S.box := by
  have hP : (cabledBoundary N).IsCentred := by
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl⟩
  have hQ := isCentred_boxBoundary (KirbyPlug.strands 1 : KirbyFeet N) true
  have h1 : ∀ top, ∃ L : List (ℝ × ℝ), IsJoined (cabledBoundary N) (boxBoundary _ true) L ∧
      ∀ x, x ∈ L ↔ ∃ x' : {x // side x = .inr top}, x = endStrip (xor x'.1.2 top) (y x') (η x') :=
    fun top => by
      have := h.subsingleton_side top
      exact (h.isSide_box top).exists_isJoined
  choose L hL hL' using h1
  obtain ⟨T, -, hT⟩ := exists_turned (E := KirbyPlug.handles KirbyValue.isRibbon_twist kirbyRings N)
    hQ (by
      show _ '' ({_, _, _} : Set _) = _
      rw [image_insert_eq, image_insert_eq, image_singleton]
      rfl)
  set f := T.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hQ hQ
  have hQy : ∀ a ∈ (boxBoundary (KirbyPlug.strands 1 : KirbyFeet N) true).pts,
      a.1.2 ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
    rintro _ ⟨x, rfl | rfl | rfl, rfl⟩ <;> norm_num
  have hPy : ∀ a ∈ (cabledBoundary N).pts, a.1.2 ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
    rintro _ (rfl | rfl) <;> norm_num
  obtain ⟨E, hE, hEf⟩ := exists_straightCoupon
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hQ hQ (lo := 1 / 8) (hi := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num) hQy hQy (s₀ := 1 / 3) (s₁ := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num) f
  obtain ⟨F, hF, hFf⟩ := exists_splitBox
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hQ hP hP hQ
    (IsJoined.symm (hL false)) (hL true) (lo := 1 / 8) (hi := 7 / 8) (s₀ := 1 / 9) (t₀ := 2 / 9)
    (s := 1 / 3) (t := 2 / 3) (s₁ := 7 / 9) (t₁ := 8 / 9)
    (by norm_num) (by norm_num) (by norm_num) hPy hPy (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) f
  rw [hT] at hEf hFf
  have hd := (isUprightBox_box S).contDiff.differentiable (by simp)
  refine ⟨_, _, hQ, hQ, E, F, ?_, ?_, hE.trans hF.symm, ?_⟩
  · have hg := (S.isBandFamily_append isLoopFamily_slidCurves).isBandGerm
    have h2 := inside_box_boxed (slid := true) (X := (KirbyPlug.strands 1 : KirbyFeet N))
      (showsCurves_slidCurves S hg (KirbyPlug.strands 1) u).disjoint
      (Arrow.mk (Enlargement.incl turnBack))
    rw [hEf]
    exact ⟨(congrArg Prod.fst h2).trans (fst_map_straightFigure ..).symm,
      (congrArg Prod.snd h2).trans (snd_map_straightFigure ..).symm⟩
  · intro c q hq
    refine fderiv_comp_plaque_pos hd (fun w hw => ?_) c hq
    obtain ⟨w, hw, rfl⟩ := hw
    rw [hFf] at hw
    obtain ⟨x, y, s, t, h2, hs, hst, ht, e⟩ : ∃ x y s t : ℝ, (0 < x ∧ x < y ∧ y < 1) ∧ 0 < s ∧
        s < t ∧ t < 1 ∧ w.1 = unitSquare.domRestrict fun q =>
          ((1 / 2 : ℝ), x + q.1 * (y - x), s + q.2 * (t - s)) := by
      rcases hw with hw | (⟨x, hx, rfl⟩ | rfl) | ⟨x, hx, rfl⟩
      · exact hw.elim
      · exact ⟨_, _, _, _, (hL false).2.1 x hx, by norm_num, by norm_num, by norm_num, rfl⟩
      · exact ⟨_, _, _, _, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      · exact ⟨_, _, _, _, (hL true).2.1 x hx, by norm_num, by norm_num, by norm_num, rfl⟩
    exact ⟨_, hd.comp (by fun_prop), congrArg (S.box ∘ ·) e, fun q hq =>
      (isUprightBox_box S).fderiv_square_pos h2.1 h2.2.1 h2.2.2 hs hst ht hq⟩
  · have h3 : ∀ top, Function.Injective fun q : ℝ × ℝ × ℝ =>
        (q.1, q.2.1, (q.2.2 + 2 * level top) / 3) := fun top q q' hq => by
      simpa [Prod.ext_iff] using hq
    have h4 : ∀ top, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        (q.1, q.2.1, (q.2.2 + 2 * level top) / 3) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
      rintro top q ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
      cases top <;> refine ⟨⟨h1, h2, ?_⟩, h4, h5, ?_⟩ <;> simp only [level] <;> norm_num <;>
        linarith
    refine (eq_outside_inside (σ := CouponSide) (S := range Sum.inr) (Θ := sideChart S r a b)
      (up := sideUp V) (P := fun _ => cabledBoundary N) (Q := fun _ => boxBoundary _ true)
      (L := Sum.elim (fun _ => []) L) (rest := (∅, {(unitSquare.domRestrict (boxPlaque S.box), _)}))
      ?_ ?_ ?_ (fun x _ => h.eq_end x) (fun s _ => h.thickness_mem s) ?_ (fun _ _ => hP)
      (fun _ _ => hQ) ?_ ?_ ?_ ?_
      (inside_cabledFigure S u (Arrow.mk (Enlargement.incl turnBack)) r a b) ?_).trans ?_
    · rintro _ ⟨top, rfl⟩
      exact hd.comp (by fun_prop)
    · rintro _ ⟨top, rfl⟩
      exact ((injective_box S).comp (h3 top)).injOn
    · rintro _ ⟨top, rfl⟩ _ ⟨top', rfl⟩ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
      have e' : (q'.2.2 + 2 * level top') / 3 = (q.2.2 + 2 * level top) / 3 :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (injective_box S e)
      have h5 : (0 ≤ q.2.2 ∧ q.2.2 ≤ 1) ∧ 0 ≤ q'.2.2 ∧ q'.2.2 ≤ 1 :=
        ⟨⟨hq.1.2.2, hq.2.2.2⟩, hq'.1.2.2, hq'.2.2.2⟩
      cases top <;> cases top' <;> first | exact hne rfl |
        (simp only [level, if_true, Bool.false_eq_true, if_false] at e'; linarith)
    · ext p
      constructor
      · rintro ⟨hp, hp'⟩
        obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨d, hd, hs⟩ := h.exists_box k q hq hp'
        exact mem_iUnion₂.2 ⟨(k, d), ⟨_, hs.symm⟩, q, hd, rfl⟩
      · intro hp
        obtain ⟨x, ⟨top, hs⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hp
        refine ⟨mem_iUnion.2 ⟨x.1, q, hq.1, rfl⟩, ?_⟩
        have h5 := h.isSide_box (N := N) top
        rw [(h.eq_end x q hq).self_of_nhds, ← hs]
        exact ⟨_, h4 top _ (endMap_mem (up := top) (h5.width_pos ⟨x, hs.symm⟩).le
          (Ioc_subset_Icc_self (h.thickness_mem _))
          (Subset.trans (h5.range_subset ⟨x, hs.symm⟩) Ioo_subset_Icc_self) hq), rfl⟩
    · rintro _ ⟨top, rfl⟩
      exact h.isSide_box top
    · rintro _ ⟨top, rfl⟩ x
      exact (hL' top x).trans ⟨fun ⟨x', e⟩ => ⟨_, x'.2, e⟩, fun ⟨x', hx', e⟩ => ⟨⟨x', hx'⟩, e⟩⟩
    · exact fun z hz => hz.elim
    · rintro _ rfl
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨p, ⟨h5, h6⟩, h7, h8⟩, rfl⟩ hk
      obtain ⟨k, q, hq, hk⟩ := mem_iUnion.1 hk
      replace hk : Ψ k q =
        S.box (1 / 2, 1 / 8 + p.1 * (7 / 8 - 1 / 8), 1 / 3 + p.2 * (2 / 3 - 1 / 3)) := hk
      obtain ⟨top, x, -, c, hc, he⟩ := h.exists_eventuallyEq_box (k := k) hq ⟨_, ⟨⟨by norm_num,
        by norm_num; linarith, by norm_num; linarith⟩, by norm_num, by norm_num; linarith,
          by norm_num; linarith⟩, hk.symm⟩
      have h9 : c + 5 / 6 * q.2.2 = 1 / 3 + p.2 * (2 / 3 - 1 / 3) :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (injective_box S (he.self_of_nhds.symm.trans hk))
      cases top <;> simp at hc <;> linarith
    · have h5 : ∀ top, sideChart S r a b (.inr top) = S.box ∘ fun q =>
          (q.1, q.2.1, (q.2.2 + 2 * level top) / 3) := fun _ => rfl
      have h6 : ∀ top, Differentiable ℝ fun q : ℝ × ℝ × ℝ =>
          (q.1, q.2.1, (q.2.2 + 2 * level top) / 3) := by fun_prop
      rw [hFf, splitBoxFigure_eq (IsJoined.symm (hL false)) (hL true), Figure.map_sup,
        Figure.map_sup, iSup_range, iSup_bool_eq, sup_assoc, h5, h5, ← Figure.map_map (h6 _) hd,
        ← Figure.map_map (h6 _) hd]
      refine congrArg₂ _ (Prod.ext (image_empty _) image_singleton) ?_
      rw [sup_comm]
      simp only [sideUp, level, if_true, Bool.false_eq_true, if_false, Sum.elim_inr, mul_zero,
        add_zero, mul_one]
    · refine congrArg _ (biSup_congr fun x hx => ?_)
      obtain ⟨top, hs⟩ := hx
      have h5 := (h.eq_not x top hs.symm).1
      rw [← hs, show (xor x.2 (sideUp V (.inr top))) = true by
        subst h5
        show xor x.2 (!x.2) = true
        cases x.2 <;> rfl]

end
end FurtherNotions.KirbyCable

end
