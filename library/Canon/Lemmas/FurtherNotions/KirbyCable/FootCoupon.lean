/-
The coupon of a foot with legs of two strands.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CouponContents
import Canon.Lemmas.FurtherNotions.KirbyCable.FootRays
import Canon.Lemmas.FurtherNotions.KirbyCable.FootSides
import Canon.Lemmas.FurtherNotions.KirbyCable.JoinedSide
import Canon.Lemmas.FurtherNotions.KirbySlide.SlidStraight
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitFoot

/-!
# The coupon of a foot with legs of two strands

After a handle slide a component and its parallel run over the 1-handles together.  In the foot of
a 1-handle they are joined to one leg of the colour of two strands.

## Main results

* `FurtherNotions.KirbyCable.exists_isCabledCoupon_foot`: the contents of the cube of a foot.
-/

open CategoryTheory Set RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.RelativeHandlebody FurtherNotions.KirbyValue
open FurtherNotions.RelativeHandlebody.OneHandlebody

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The ends of the boxes lie beyond the first sphere of the shell. -/
theorem lt_norm_shellBox_endMap {d up : Bool} {a b y η ε : ℝ} (ha : 0 < a) (hab : a < b)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ endPart d) : a < ‖shellBox up a b (endMap d up y η ε q)‖ := by
  obtain ⟨⟨⟨-, -, h1⟩, -, -, h2⟩, -⟩ := hq
  have h3 : 0 ≤ outward (!d) * (q.2.2 - level d) := by
    cases d
    · show 0 ≤ 1 * (q.2.2 - 0)
      linarith [show 0 ≤ q.2.2 from h1]
    · show 0 ≤ -1 * (q.2.2 - 1)
      linarith [show q.2.2 ≤ 1 from h2]
  rw [norm_shellBox]
  cases up
  · rw [if_neg (by simp), boxRadius_comm]
    refine (boxRadius_zero ha b).symm.trans_lt (strictMono_boxRadius ha hab ?_)
    show 0 < 1 - (1 + -1 * (1 / 6 + 5 / 2 * _))
    linarith
  · rw [if_pos rfl]
    refine (boxRadius_zero ha b).symm.trans_lt (strictMono_boxRadius ha hab ?_)
    show 0 < 0 + 1 * (1 / 6 + 5 / 2 * _)
    linarith

section Boxes

variable {s t N : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {κ : Type}
  {r a b : AttachingMap → Bool → ℝ} {side : κ × Bool → CouponSide} {y η : κ × Bool → ℝ}
  {ε : CouponSide → ℝ} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {φ : AttachingMap} {e : Bool}

/-- The ends of the boxes at a foot lie in the shell round it. -/
theorem IsLongBoxes.exists_eq_shellBox (h : IsLongBoxes S r a b side y η ε Ψ) (ha : 0 < a φ e)
    (hab : a φ e < b φ e) {x : κ × Bool} (hx : side x = .inl (φ, e)) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ endPart x.2) : ∃ v ∈ shellBox (V.legSide φ) (a φ e) (b φ e) '' Icc 0 1,
      a φ e < ‖v‖ ∧ Ψ x.1 q = toCube V.height (φ e 0 + r φ e • v) := by
  have h1 := (h.eq_end x q hq).eq_of_nhds
  rw [hx] at h1
  exact ⟨_, mem_image_of_mem _ (endMap_mem (h.width_pos x).le (Ioc_subset_Icc_self
    (h.thickness_mem _)) ((h.range_subset x φ e hx).trans fun z hz => ⟨by linarith [hz.1],
      by linarith [hz.2]⟩) hq), lt_norm_shellBox_endMap ha hab hq, h1⟩

/-- Near the centre of a foot there are no boxes. -/
theorem IsLongBoxes.toCube_notMem (h : IsLongBoxes S r a b side y η ε Ψ) (ha : 0 < a φ e)
    (hab : a φ e < b φ e) (hb : b φ e ≤ 2) (hφ : φ ∈ V.region.feet)
    (hup : IsUprightFoot φ e (r φ e)) {v : Space} (hv : ‖v‖ ≤ a φ e) :
    toCube V.height (φ e 0 + r φ e • v) ∉ ⋃ k, Ψ k '' Icc 0 1 := by
  intro hn
  obtain ⟨k, q, hq, h1⟩ := mem_iUnion.1 hn
  have hvb : ‖mirror e v‖ ≤ b φ e := (norm_mirror e v).trans_le (hv.trans hab.le)
  obtain ⟨d, hqd, hd⟩ := h.exists_foot k q hq φ hφ e (mirror e v) hvb (by
    rw [hup.2 _ (mem_closedBall_zero_iff.2 (hvb.trans hb)), mirror_mirror, h1])
  obtain ⟨w, -, hw, h2⟩ := h.exists_eq_shellBox ha hab (x := (k, d)) hd hqd
  obtain rfl : v = w := smul_right_injective _ hup.1.ne'
    (add_left_cancel (OneHandlebody.injective_toCube (V := V) (h1.symm.trans h2)))
  exact hw.not_ge hv

/-- The parts of the boxes in the cube of a foot. -/
theorem IsLongBoxes.iUnion_inter_footCube (h : IsLongBoxes S r a b side y η ε Ψ) (ha : 0 < a φ e)
    (hab : a φ e < b φ e) (hb : b φ e ≤ 2) (hφ : φ ∈ V.region.feet)
    (hup : IsUprightFoot φ e (r φ e)) {c : ℝ} {k l : ℝ → ℝ}
    (hf : IsFootProfile (V.legSide φ) c (a φ e) (b φ e) k l) :
    (⋃ k, Ψ k '' Icc 0 1) ∩ footCube V.height (φ e 0) (r φ e) k l '' Icc 0 1 =
      ⋃ x ∈ side ⁻¹' {.inl (φ, e)}, Ψ x.1 '' endPart x.2 := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun x hx => ?_)
  · rintro z ⟨hz, q', hq', rfl⟩
    obtain ⟨k, q, hq, h1⟩ := mem_iUnion.1 hz
    obtain ⟨v, hv, hvb, -⟩ := (hup.toCube_mem_footCube_iff V.height_pos hf hb).1
      (mem_image_of_mem _ hq')
    obtain ⟨d, hqd, hd⟩ := h.exists_foot k q hq φ hφ e v hvb (by rw [hv, h1]; rfl)
    exact mem_iUnion₂.2 ⟨(k, d), hd, q, hqd, h1⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨mem_iUnion.2 ⟨x.1, q, hq.1, rfl⟩, ?_⟩
    obtain ⟨v, hv, -, h1⟩ := h.exists_eq_shellBox ha hab hx hq
    rw [image_shellBox _ ha hab] at hv
    obtain ⟨q', hq', rfl⟩ := hf.mem_image_of_mem_shell ha hab hv.1 hv.2.1 hv.2.2
    exact ⟨q', hq', h1.symm⟩

attribute [local instance] KirbyValue.rightRigidCategory

/-- **The cube of a foot with the ends of the boxes.** -/
theorem IsLongBoxes.footFigure_sup_splitFigure (h : IsLongBoxes S r a b side y η ε Ψ)
    (ha : 0 < a φ e) (hab : a φ e < b φ e) (hb : b φ e ≤ 2) (hφ : φ ∈ V.region.feet)
    (hup : IsUprightFoot φ e (r φ e)) {c : ℝ} {k l : ℝ → ℝ}
    (hf : IsFootProfile (V.legSide φ) c (a φ e) (b φ e) k l) (hc : 0 < c)
    {P Q : Boundary (KirbyFeet N)} (hP : P.IsCentred) (hQ : Q.IsCentred)
    (hPQ : IsSide (ι := {x // side x = .inl (φ, e)}) (V.legSide φ) (fun x => x.1.2) (fun x => y x)
      (fun x => η x) P Q) {L : List (ℝ × ℝ)} (hL : ∀ x, x ∈ L ↔ ∃ i : {x // side x = .inl (φ, e)},
        x = endStrip (xor i.1.2 (V.legSide φ)) (y i) (η i)) {A B : Boundary (KirbyFeet N)}
    (hA : A.IsCentred) (hB : B.IsCentred) (hAB : (if V.legSide φ then B else A) = P)
    {w : Arrow (KirbyFeet N)} {D : Figure (KirbyFeet N)}
    (hD : inside (footCube V.height (φ e 0) (r φ e) k l '' Icc 0 1) D =
      footFigure V.height (φ e 0) (r φ e) c (fun d => if d = V.legSide φ then b φ e else
        outward (!V.legSide φ) * l (level !V.legSide φ)) A B w) :
    footFigure V.height (φ e 0) (r φ e) c (fun d => if d = V.legSide φ then a φ e else
        outward (!V.legSide φ) * l (level !V.legSide φ)) A B w ⊔
      (if V.legSide φ then splitFigure P Q L (1 / 3) (2 / 3) else
        splitFigure Q P L (1 / 3) (2 / 3)).map (fun q => toCube V.height
          (φ e 0 + r φ e • shellBox (V.legSide φ) (a φ e) (b φ e) q)) =
    outside (⋃ k, Ψ k '' Icc 0 1) (inside (footCube V.height (φ e 0) (r φ e) k l '' Icc 0 1) D) ⊔
      ⨆ x ∈ {x | side x = .inl (φ, e)}, (armEnd N x.2 (xor x.2 (V.legSide φ))).map (Ψ x.1) := by
  have hca := hf.mem.1.trans hf.mem.2
  refine Eq.trans (eq_outside_inside (S := {(.inl (φ, e) : CouponSide)}) (Θ := sideChart S r a b)
    (up := sideUp V) (side := side) (y := y) (η := η) (ε := ε) (D := D) (P := fun _ => P)
    (Q := fun _ => Q) (L := fun _ => L) (rest := footFigure V.height (φ e 0) (r φ e) c (fun d =>
      if d = V.legSide φ then a φ e else outward (!V.legSide φ) * l (level !V.legSide φ)) A B w)
    ?_ ?_ (pairwise_singleton _ _) (fun x _ => h.eq_end x) (fun s _ => h.thickness_mem s)
    (h.iUnion_inter_footCube ha hab hb hφ hup hf) (fun _ _ => hP) (fun _ _ => hQ) ?_ ?_ ?_ ?_ ?_
    ?_) ?_
  · rintro _ rfl
    exact ((contDiff_toCube _).comp (contDiff_const.add
      ((contDiff_shellBox _ _ _).const_smul _))).differentiable (by simp)
  · rintro _ rfl
    exact Function.Injective.injOn fun q q' h => injective_shellBox _ ha hab
      (smul_right_injective _ hup.1.ne' (add_left_cancel (V.injective_toCube h)))
  · rintro _ rfl
    exact hPQ
  · rintro _ rfl x
    exact (hL x).trans ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, h, hi⟩ => ⟨⟨i, h⟩, hi⟩⟩
  · rintro z (hz | hz)
    · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨d, j, ρ, hρ, -, -, -, -, -, rfl⟩ := hz
      show toCube V.height (φ e 0 + (r φ e * ρ) • _) ∉ _
      rw [mul_smul]
      refine h.toCube_notMem ha hab hb hφ hup ?_
      rw [norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg (hc.le.trans hρ.1)]
      refine hρ.2.trans ?_
      split_ifs
      exacts [le_rfl, hf.mem.2.le]
    · exact hz.elim
  · rintro w (hw | rfl)
    · simp [rayFigure, Prod.snd_iSup] at hw
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩
      exact h.toCube_notMem ha hab hb hφ hup ((norm_couponSquare_le hc.le false q.2).trans hca.le)
  · rw [hD, footFigure_eq_sup hup.1 hc hca.le hab hA hB, hAB]
    simp only [mem_singleton_iff, iSup_iSup_eq_left]
    rfl
  · simp only [mem_singleton_iff, iSup_iSup_eq_left]
    rfl
  · refine congrArg₂ (· ⊔ ·) rfl (biSup_congr fun x hx => ?_)
    rw [show side x = _ from hx]
    rfl

end Boxes

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t N : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- **The contents of the cube of a foot.** -/
theorem exists_isCabledCoupon_foot : ∃ δ > 0,
    ∀ r a b k l, IsSmallShells S r a b k l δ →
      ∀ {κ : Type} [Finite κ] {side : κ × Bool → CouponSide} {y η : κ × Bool → ℝ}
        {ε : CouponSide → ℝ} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, IsLongBoxes S r a b side y η ε Ψ →
      ∀ u : AttachingMap → Bool → Arrow (KirbyFeet N),
        V.IsColouring S.radii S.after (KirbyPlug.strands 1) u → ∀ φ ∈ V.region.feet, ∀ e,
          IsCabledCoupon S u Ψ (fun x => xor x.2 (V.legSide φ)) {x | side x = .inl (φ, e)}
            (footCube V.height (φ e 0) (r φ e) (k φ e) (l φ e)) := by
  obtain ⟨δ₁, hδ₁, hside⟩ := exists_isSide_foot (N := N) S
  obtain ⟨δ₂, hδ₂, hstep⟩ := S.isStraightUp_slid.exists_isShellStep
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r a b k l hs κ _ side y η ε Ψ h u hu φ hφ e => ?_⟩
  obtain ⟨P, Q, hP, hQ, -, hQp, hPQ, hin⟩ := hside r a b k l
    ⟨hs.isUprightFoot, hs.isFootProfile, hs.lt, fun φ hφ e => (hs.lt_add φ hφ e).trans_le
      (add_le_add_right (min_le_left _ _) _)⟩ h φ hφ e
  have hr := hs.isUprightFoot φ hφ e
  have hf := hs.isFootProfile φ hφ e
  have hab := hs.lt φ hφ e
  have hca : S.radii φ e < a φ e := hf.mem.1.trans hf.mem.2
  obtain ⟨hz, ρ', hst⟩ := hstep φ hφ e (a φ e) (b φ e) hca hab ((hs.lt_add φ hφ e).trans_le
    (add_le_add_right (min_le_right _ _) _))
  have hb2 : b φ e < 2 := hst.snd_lt.trans hst.lt_two
  have hc0 : 0 < S.radii φ e := hst.pos
  have ha0 : 0 < a φ e := hc0.trans hca
  have hO := V.isCentred_outerBoundary φ e (KirbyPlug.strands 1 : KirbyFeet N)
  have hO' := fun x hx => (of_mem_outerBoundary (V := V) (φ := φ) (e := e)
    (X := (KirbyPlug.strands 1 : KirbyFeet N)) x hx).2
  -- the places of the legs
  have hQI := fun x hx => (hz.mem_Ioo_of_mem_pts ⟨(hca.trans hab).le, le_rfl⟩ (ha0.trans hab)
    hQp x hx).2
  have hPI : ∀ x ∈ P.pts, x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    obtain ⟨R, -, hPp, hQp'⟩ := hPQ.exists_rest
    intro x hx
    obtain hx | hx := hPp.le hx
    · exact hQI x (hQp'.ge (Or.inl hx))
    · obtain ⟨i, rfl⟩ := mem_iUnion.1 hx
      exact h.range_subset i φ e i.2 (endStrip_subset (h.width_pos i)
        (mem_endStrip (h.width_pos i)).1)
  -- the objects at the coupon
  have hlegs : V.legs S.radii S.after φ e (!V.legSide φ) = ∅ :=
    legs_not_eq_empty fun v τ ν hv => hst.lt_cone v τ ν
      ⟨hv.ge, hv.trans_le ((hca.trans hab).le.trans hst.snd_lt.le)⟩
  have hQo : Q.evalObj = KirbyPlug.strands (V.legCount S.radii S.after φ e (V.legSide φ)) := by
    rw [evalObj_eq_strands hQp, hz.ncard_legPlaces S.isStraightUp_slid.1.isBandGerm hφ hc0
      ((hca.trans hab).trans hb2) ⟨le_rfl, (hca.trans hab).le⟩ ⟨(hca.trans hab).le, le_rfl⟩
      (ha0.trans hab), legCount_legSide]
  have hOo := evalObj_outerBoundary (N := N) hlegs (e := e)
  have hul := hu.left_eq φ hφ e
  have hur := hu.right_eq φ hφ e
  rw [tensorList_replicate] at hul hur
  set O := V.outerBoundary φ e (KirbyPlug.strands 1 : KirbyFeet N)
  -- the two boundaries of the coupon
  have hR : ∀ R : Boundary (KirbyFeet N), R.IsCentred →
      (∀ x ∈ R.pts, x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) →
        (if V.legSide φ then O else R).IsCentred ∧ (if V.legSide φ then R else O).IsCentred ∧
        (if V.legSide φ then (if V.legSide φ then R else O) else if V.legSide φ then O else R) = R ∧
          ∀ d : Bool, ∀ x ∈ (if d then (if V.legSide φ then R else O) else
            if V.legSide φ then O else R).pts,
              x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (d = !V.legSide φ → x.1.2 = 1 / 2) := by
    intro R hR hRI
    have hOI : ∀ x ∈ O.pts, x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun x hx => by
      rw [hO' x hx]
      norm_num
    generalize V.legSide φ = top
    cases top
    · refine ⟨hR, hO, rfl, fun d x hx => ?_⟩
      cases d
      exacts [⟨hRI x hx, fun h => by simp at h⟩, ⟨hOI x hx, fun _ => hO' x hx⟩]
    · refine ⟨hO, hR, rfl, fun d x hx => ?_⟩
      cases d
      exacts [⟨hOI x hx, fun _ => hO' x hx⟩, ⟨hRI x hx, fun h => by simp at h⟩]
  obtain ⟨hA, hB, e1, hAB⟩ := hR Q hQ hQI
  obtain ⟨hA', hB', e1', hAB'⟩ := hR P hP hPI
  obtain ⟨f, hfu⟩ : ∃ f : (if V.legSide φ then O else Q).evalObj ⟶
      (if V.legSide φ then Q else O).evalObj, Arrow.mk f = u φ e := by
    have key : ∀ {w : Arrow (KirbyFeet N)} {X Y}, X = w.left → Y = w.right →
        ∃ f : X ⟶ Y, Arrow.mk f = w := by
      rintro w _ _ rfl rfl
      exact ⟨w.hom, rfl⟩
    refine key ?_ ?_
    · rw [hul]
      split_ifs with h1
      · rw [hOo, h1]
        rfl
      · rw [hQo, Bool.eq_false_iff.2 h1]
    · rw [hur]
      split_ifs with h1
      · rw [hQo, h1]
      · rw [hOo, Bool.eq_false_iff.2 h1]
        rfl
  obtain ⟨L, ⟨hL, hLmem, hLout, hLends, hLobj⟩, hL'⟩ := hPQ.exists_isJoined
  obtain ⟨E, hE, hE'⟩ := hf.exists_diagram_cube (Enlargement.isRibbon_twistIso _
    KirbyValue.isRibbon_twist) hA hB hAB f V.height (φ e 0) hr.1
  obtain ⟨F, hF, hF', hF''⟩ := hf.exists_split (s := 1 / 3) (t := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num) hab (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB hA' hB' hAB
    hAB' (by split_ifs <;> rfl) hL hLmem (by
      rw [e1, e1']
      exact fun z hz => hLout z fun ⟨x, hx, hzx⟩ => hz x hx hzx) (by
      rw [e1, e1']
      exact fun z hz => hz.elim (hLends false z) (hLends true z)) (by rwa [e1, e1']) f V.height_pos
    (φ e 0) hr.1
  have hin₁ := hin u (Arrow.mk (Enlargement.incl turnBack)) true
  have hin₂ := hin u (Arrow.mk (Enlargement.incl turnBack)) false
  simp only [if_true, Bool.false_eq_true, if_false] at hin₁ hin₂
  rw [← hfu, ← hE'] at hin₁
  refine ⟨_, _, hA, hB, E, F, ⟨congrArg Prod.fst hin₁, congrArg Prod.snd hin₁⟩, hF'',
    hE.trans hF.symm, hF'.trans (Eq.trans ?_ (h.footFigure_sup_splitFigure ha0 hab hb2.le hφ hr hf
      hc0 hP hQ hPQ hL' hA' hB' e1' hin₂))⟩
  rw [hfu]
  cases V.legSide φ <;> rfl

end FurtherNotions.KirbyCable

end
