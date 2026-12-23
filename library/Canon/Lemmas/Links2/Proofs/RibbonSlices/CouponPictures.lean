import Canon.Lemmas.Links2.Proofs.RibbonSlices.ArcPictures
import Canon.Lemmas.Links2.Proofs.RibbonSlices.HorizontalMoves

/-!
# Coupons with vertical strands

A flat coupon with vertical strands below and above its places is an elementary picture, for the
proofs and officially.  All elementary pictures of coupons differ from such ones by a horizontal
move.

## Main definitions

* `Published2.Links.RibbonLayers.couponPicture`: a flat coupon with vertical strands.

## Main statements

* `Published2.Links.RibbonLayers.isPiece_couponPicture`: it is an official coupon.
* `Published2.Links.RibbonLayers.exists_isHorizontalMove_couponPicture`: other strands at a coupon
  differ from vertical ones by a horizontal move.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (CouponLabel TangleEnd)
open Canon.Skein (SpacePicture flatCoupon)
open Canon.Skein.RibbonExamples (flatCoupon_apply)
open Published2.Links.RibbonLevel (Coupon)
open Published2.RibbonSlices (IsPiece IsTransverseLevel)
open RibbonSkein.OtherBridge (IsArcFamily arcPicture ribbonSet_arcPicture)
open scoped ContDiff

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The vertical line through a place of the flat coupon with lower left corner `c` and width
`r`. -/
def legArc (l : CouponLabel V (Coupon V)) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (p : l.Port)
    (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c 0 + r * (l.portPoint p).1, y, c 2]

/-- The heights between `a` and `b` below or above a coupon. -/
def legRange (l : CouponLabel V (Coupon V)) (c : EuclideanSpace ℝ (Fin 3)) (h a b : ℝ) :
    l.Port → Set ℝ :=
  Sum.elim (fun _ => Icc a (c 1)) fun _ => Icc (c 1 + h) b

/-- The picture of a flat coupon with vertical strands between the heights `a` and `b`. -/
def couponPicture (l : CouponLabel V (Coupon V)) (c : EuclideanSpace ℝ (Fin 3)) (r h a b : ℝ) :
    SpacePicture V (Coupon V) :=
  arcPicture (legArc l c r) (legRange l c h a b) (fun p => RibbonGraphB.outward (l.portEnd p).2)
    (fun p => (l.portEnd p).1) {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p, l)}

/-- The vertical strands below and above a coupon. -/
def legStrand (l : CouponLabel V (Coupon V)) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    Fin (l.bottom.length + l.top.length) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.append (fun i => legArc l c r (.inl i)) fun j => legArc l c r (.inr j)

variable {l : CouponLabel V (Coupon V)} {c : EuclideanSpace ℝ (Fin 3)} {r h : ℝ}

/-- The vertical lines end in the places of the coupon. -/
theorem legArc_eq (p : l.Port) :
    legArc l c r p (c 1 + h * (l.portPoint p).2) = flatCoupon c r h (l.portPoint p) := by
  ext j
  fin_cases j <;> simp [legArc, flatCoupon_apply]

/-- Vertical lines are smooth. -/
theorem contDiff_legArc (p : l.Port) : ContDiff ℝ ∞ (legArc l c r p) := by
  rw [contDiff_piLp]
  intro j
  fin_cases j <;> simp [legArc] <;> fun_prop

/-- The velocity of vertical lines. -/
theorem deriv_legArc (p : l.Port) (t : ℝ) : deriv (legArc l c r p) t 1 = 1 := by
  rw [deriv_apply (contDiff_legArc p)]
  exact deriv_id t

/-- The strands below a coupon. -/
theorem legStrand_castAdd (i) : legStrand l c r (Fin.castAdd _ i) = legArc l c r (.inl i) :=
  Fin.append_left _ _ i

/-- The strands above a coupon. -/
theorem legStrand_natAdd (j) : legStrand l c r (Fin.natAdd _ j) = legArc l c r (.inr j) :=
  Fin.append_right _ _ j

/-- The strands below a coupon end in their places. -/
theorem legStrand_bottom (i) : legStrand l c r (Fin.castAdd _ i) (c 1) =
    flatCoupon c r h (l.portPoint (.inl i)) := by
  rw [legStrand_castAdd, ← legArc_eq]
  simp [CouponLabel.portPoint]

/-- The strands above a coupon end in their places. -/
theorem legStrand_top (j) : legStrand l c r (Fin.natAdd _ j) (c 1 + h) =
    flatCoupon c r h (l.portPoint (.inr j)) := by
  rw [legStrand_natAdd, ← legArc_eq]
  simp [CouponLabel.portPoint]

section Order

variable (hr : 0 < r)
include hr

/-- The strands below a coupon are ordered from left to right. -/
theorem strictMono_castAdd (y : ℝ) : StrictMono fun i => legStrand l c r (Fin.castAdd _ i) y 0 :=
  fun i j hij => by
    simpa [legStrand_castAdd, legArc, CouponLabel.portPoint, hr] using strictMono_place _ hij

/-- The strands above a coupon are ordered from left to right. -/
theorem strictMono_natAdd (y : ℝ) : StrictMono fun j => legStrand l c r (Fin.natAdd _ j) y 0 :=
  fun i j hij => by
    simpa [legStrand_natAdd, legArc, CouponLabel.portPoint, hr] using strictMono_place _ hij

end Order

section Coupon

variable {a b : ℝ} (hr : 0 < r) (hh : 0 < h)

include hr hh in
/-- A vertical line meets the coupon only in its place. -/
theorem eq_portPoint {p : l.Port} {y : ℝ} (hy : y ∈ legRange l c h a b p) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (he : flatCoupon c r h q = legArc l c r p y) :
    q = l.portPoint p := by
  have h0 := congrArg (fun z => z 0) he
  have h1 := congrArg (fun z => z 1) he
  simp only [flatCoupon_apply, legArc] at h0 h1
  simp [hr.ne'] at h0 h1
  refine Prod.ext h0 ?_
  subst h1
  have h2 := hq.1.2
  have h3 := hq.2.2
  rcases p with p | p
  · have : c 1 + h * q.2 ≤ c 1 := hy.2
    exact le_antisymm (by_contra fun h4 : ¬q.2 ≤ 0 => by nlinarith) h2
  · have : c 1 + h ≤ c 1 + h * q.2 := hy.1
    exact le_antisymm h3 (by_contra fun h4 : ¬1 ≤ q.2 => by nlinarith)

variable (ha : a < c 1) (hb : c 1 + h < b)
include hr hh ha hb

/-- The vertical lines are disjoint. -/
theorem isArcFamily_legArc : IsArcFamily (legArc l c r) (legRange l c h a b)
    fun p => RibbonGraphB.outward (l.portEnd p).2 where
  contDiff := contDiff_legArc
  interval := by
    rintro (p | p)
    exacts [⟨_, _, ha, rfl⟩, ⟨_, _, hb, rfl⟩]
  sign_ne_zero _ := left_ne_zero_of_mul_eq_one (outward_mul_self _)
  regular p t _ := .inr (by simp [deriv_legArc])
  injective p q s hs t ht he := by
    obtain rfl : s = t := congrArg (fun z => z 1) he
    have h0 : c 0 + r * (l.portPoint p).1 = c 0 + r * (l.portPoint q).1 :=
      congrArg (fun z => z 0) he
    refine ⟨l.portPoint_injective (Prod.ext (by simpa [hr.ne'] using h0) ?_), rfl⟩
    rcases p with p | p <;> rcases q with q | q
    · rfl
    · exact absurd (hs.2.trans_lt (lt_add_of_pos_right _ hh)) ht.1.not_gt
    · exact absurd (ht.2.trans_lt (lt_add_of_pos_right _ hh)) hs.1.not_gt
    · rfl

/-- The picture of a flat coupon with vertical strands is flat. -/
theorem isFlatPicture_couponPicture : IsFlatPicture (couponPicture l c r h a b) a b where
  isRegularCurve := isRegularCurve_arcPicture (isArcFamily_legArc hr hh ha hb) _ _
  isFramedLeft _ := (isArcFamily_legArc hr hh ha hb).isFramedLeft
  height_mem := by
    rintro z (hz | hz)
    · rw [couponPicture, ribbonSet_arcPicture] at hz
      obtain ⟨p | p, t, ht, rfl⟩ := mem_iUnion.1 hz
      exacts [⟨ht.1, ht.2.trans (by linarith)⟩, ⟨(by linarith : a ≤ c 1 + h).trans ht.1, ht.2⟩]
    · obtain ⟨_, rfl, q, rfl⟩ := mem_iUnion₂.1 hz
      have h1 := q.2.1.2
      have h2 := q.2.2.2
      simp [flatCoupon_apply] at h1 h2 ⊢
      constructor <;> nlinarith
  hasFlatCoupons := by
    refine ⟨injOn_singleton _ _, ?_, ?_, ?_, ?_⟩
    · rintro _ rfl
      exact ⟨c, r, h, hr, hh, fun _ => rfl⟩
    · rintro _ rfl q hq
      rw [couponPicture, ribbonSet_arcPicture] at hq
      obtain ⟨p, t, ht, he⟩ := mem_iUnion.1 hq
      exact ⟨p, eq_portPoint hr hh ht q.2 he.symm⟩
    · rintro _ rfl q p hp _ ⟨p', t, ht, s, hs, rfl⟩ he
      obtain rfl := l.portPoint_injective (hp.symm.trans (eq_portPoint hr hh ht q.2 he.symm))
      refine ⟨rfl, ?_⟩
      change 0 < _ * (s * _ * deriv (legArc l c r p) t 1)
      rw [deriv_legArc, mul_one, mul_left_comm, outward_mul_self, mul_one]
      exact hs
    · rintro _ rfl q p hp N hN
      have h1 : legArc l c r p (flatCoupon c r h q 1) = flatCoupon c r h q := by
        rw [hp, ← legArc_eq]
        rfl
      have h2 : ∀ᶠ y in 𝓝 (flatCoupon c r h q 1), legArc l c r p y ∈ N :=
        (contDiff_legArc p).continuous.continuousAt.eventually_mem (by rwa [h1])
      have h3 : ∀ y ∈ legRange l c h a b p, legArc l c r p y ∈ N →
          ∃ z ∈ (couponPicture l c r h a b).ribbonSet, z ∈ N ∧ z 1 = y := fun y hy hN =>
        ⟨_, ribbonSet_arcPicture (γ := legArc l c r) ▸ mem_iUnion.2 ⟨p, y, hy, rfl⟩, hN, rfl⟩
      rcases p with p | p
      · have h4 : flatCoupon c r h q 1 = c 1 := by
          simp [hp, flatCoupon_apply, CouponLabel.portPoint]
        rw [h4] at h2
        simp only [Sum.elim_inl, h4]
        filter_upwards [nhdsWithin_le_nhds h2, Ico_mem_nhdsLT ha] with y hy hy'
        exact h3 y (Ico_subset_Icc_self hy') hy
      · have h4 : flatCoupon c r h q 1 = c 1 + h := by
          simp [hp, flatCoupon_apply, CouponLabel.portPoint]
        rw [h4] at h2
        simp only [Sum.elim_inr, h4]
        filter_upwards [nhdsWithin_le_nhds h2, Ioc_mem_nhdsGT hb] with y hy hy'
        exact h3 y (Ioc_subset_Icc_self hy') hy

/-- The vertical lines are the strands of their picture. -/
theorem isStrands_couponPicture : Canon.Skein.IsStrands (couponPicture l c r h a b)
    (Fin.append l.bottom.get l.top.get) (Fin.append (fun _ => a) fun _ => c 1 + h)
    (Fin.append (fun _ => c 1) fun _ => b) (legStrand l c r) := by
  have : legStrand l c r = fun i y => legArc l c r (finSumFinEquiv.symm i) y := by
    refine funext (Fin.addCases (fun i => ?_) fun j => ?_) <;> simp [legStrand]
  rw [this]
  refine isStrands_arcPicture (isArcFamily_legArc hr hh ha hb) (p := finSumFinEquiv.symm)
    (τ := fun _ y => y) (fun _ => continuousOn_id) ?_ ?_ ?_ ?_
  · refine Fin.addCases (fun i y hy => ?_) fun i y hy => ?_ <;> simpa [legRange, legArc] using hy
  · rintro (p | p) y hy
    · exact ⟨Fin.castAdd _ p, y, by simpa [legRange] using hy, by simp, rfl⟩
    · exact ⟨Fin.natAdd _ p, y, by simpa [legRange] using hy, by simp, rfl⟩
  · refine Fin.addCases (fun i => ?_) fun i => ?_ <;> simp [CouponLabel.portEnd]
  · refine Fin.addCases (fun i y _ => ?_) fun i y _ => ?_
    · rw [deriv_legArc, mul_one, finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
      exact (outward_mul_self _).symm ▸ one_pos
    · rw [deriv_legArc, mul_one, finSumFinEquiv_symm_apply_natAdd, Fin.append_right]
      exact (outward_mul_self _).symm ▸ one_pos

/-- The planes below and above the coupon are transverse. -/
theorem isTransverseLevel_couponPicture {y : ℝ} (hy : y < c 1 ∨ c 1 + h < y) :
    IsTransverseLevel (pictureFigure (couponPicture l c r h a b)) y := by
  refine (isTransverseLevel_arcPicture_iff (isArcFamily_legArc hr hh ha hb)).2
    ⟨fun p t _ _ => by simp [deriv_legArc], ?_⟩
  rintro _ rfl q
  have h1 := q.2.1.2
  have h2 := q.2.2.2
  simp [flatCoupon_apply] at h1 h2 ⊢
  rcases hy with hy | hy <;> nlinarith

/-- **A flat coupon with vertical strands is an official coupon.** -/
theorem isPiece_couponPicture {s t : List (TangleEnd V)} {f : Coupon V s t} :
    IsPiece (pictureFigure (couponPicture ⟨s, t, f⟩ c r h a b)) a b (.coupon f) :=
  have hQ := isFlatPicture_couponPicture (l := ⟨s, t, f⟩) hr hh ha hb
  isPiece_of_isElementary_coupon hQ.isRegularCurve hQ.isFramedLeft ⟨c, r, h, _, hr, hh, ha, hb, rfl,
    isStrands_couponPicture (l := ⟨s, t, f⟩) hr hh ha hb, legStrand_bottom (l := ⟨s, t, f⟩),
    legStrand_top (l := ⟨s, t, f⟩), fun _ _ hi y _ => strictMono_castAdd (l := ⟨s, t, f⟩) hr y hi,
    fun _ _ hj y _ => strictMono_natAdd (l := ⟨s, t, f⟩) hr y hj⟩
    (isTransverseLevel_couponPicture hr hh ha hb (.inl ha))
    (isTransverseLevel_couponPicture hr hh ha hb (.inr hb))

/-- Strands at a coupon differ from vertical ones by a horizontal move. -/
theorem exists_isHorizontalMove_couponPicture {P : SpacePicture V (Coupon V)}
    {γ : Fin (l.bottom.length + l.top.length) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : P.coupons = {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p, l)})
    (hγ : Canon.Skein.IsStrands P (Fin.append l.bottom.get l.top.get)
      (Fin.append (fun _ => a) fun _ => c 1 + h) (Fin.append (fun _ => c 1) fun _ => b) γ)
    (h1 : ∀ i, γ (Fin.castAdd _ i) (c 1) = flatCoupon c r h (l.portPoint (.inl i)))
    (h2 : ∀ j, γ (Fin.natAdd _ j) (c 1 + h) = flatCoupon c r h (l.portPoint (.inr j)))
    (h3 : ∀ y ∈ Icc a (c 1), StrictMono fun i => γ (Fin.castAdd _ i) y 0)
    (h4 : ∀ y ∈ Icc (c 1 + h) b, StrictMono fun j => γ (Fin.natAdd _ j) y 0) :
    ∃ f, IsHorizontalMove f (couponPicture l c r h a b) P := by
  have hsep : ∀ {y}, y ∈ Icc a (c 1) → y ∉ Icc (c 1 + h) b := fun hy hy' => by
    linarith [hy.2, hy'.1]
  refine exists_isHorizontalMove (isStrands_couponPicture hr hh ha hb) hγ ?_ ?_ ?_ hc ?_
  · refine Fin.addCases (fun i => Fin.addCases (fun j => ?_) fun j => ?_)
      fun i => Fin.addCases (fun j => ?_) fun j => ?_ <;> simp <;> linarith
  · refine Fin.addCases (fun i => Fin.addCases (fun j y hy hy' => ?_) fun j y hy hy' => ?_)
      fun i => Fin.addCases (fun j y hy hy' => ?_) fun j y hy hy' => ?_ <;>
      simp only [Fin.append_left, Fin.append_right] at hy hy'
    · exact (h3 y hy).lt_iff_lt.trans (strictMono_castAdd hr y).lt_iff_lt.symm
    · exact (hsep hy hy').elim
    · exact (hsep hy' hy).elim
    · exact (h4 y hy).lt_iff_lt.trans (strictMono_natAdd hr y).lt_iff_lt.symm
  · refine Fin.addCases (fun i => Fin.addCases (fun j y hy hy' he => ?_) fun j y hy hy' => ?_)
      fun i => Fin.addCases (fun j y hy hy' => ?_) fun j y hy hy' he => ?_ <;>
      simp only [Fin.append_left, Fin.append_right] at hy hy'
    · rw [(strictMono_castAdd hr y).injective he]
      simp
    · exact (hsep hy hy').elim
    · exact (hsep hy' hy).elim
    · rw [(strictMono_natAdd hr y).injective he]
      simp
  · rintro _ rfl q
    refine Fin.addCases (fun i y hy he => ?_) fun j y hy he => ?_ <;>
      simp only [Fin.append_left, Fin.append_right] at hy
    · rw [legStrand_castAdd] at he
      have hq := eq_portPoint (b := b) (p := .inl i) hr hh hy q.2 he
      obtain rfl : c 1 = y := by
        simpa [hq, flatCoupon_apply, legArc, CouponLabel.portPoint] using congrArg (fun z => z 1) he
      exact (h1 i).trans (legStrand_bottom i).symm
    · rw [legStrand_natAdd] at he
      have hq := eq_portPoint (a := a) (p := .inr j) hr hh hy q.2 he
      obtain rfl : c 1 + h = y := by
        simpa [hq, flatCoupon_apply, legArc, CouponLabel.portPoint] using congrArg (fun z => z 1) he
      exact (h2 j).trans (legStrand_top j).symm

end Coupon

end Published2.Links.RibbonLayers
