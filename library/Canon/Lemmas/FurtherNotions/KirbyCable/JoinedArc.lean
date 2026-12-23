/-
Parallel ribbons along an arc joined to one ribbon.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Exists
import Canon.Lemmas.FurtherNotions.KirbyCable.ArchValue
import Canon.Lemmas.FurtherNotions.KirbyCable.Bend
import Canon.Lemmas.FurtherNotions.KirbyCable.FoldedRow
import Canon.Lemmas.FurtherNotions.KirbyValue.LegObjects

/-!
# Parallel ribbons along an arc

A ribbon whose colour is a product of strands is split into parallel strands by a coupon with an
identity as colour, and the strands are joined to one ribbon again by a second coupon.  The strands
may run along any arc, so that each of the two coupons may stand upright or upside down in the long
box round the arc.  One ribbon may take the place of all this, and the value of the ribbon graph
stays the same.

## Main definitions

* `FurtherNotions.KirbyCable.splitArc`: the split ribbon in the long box.

## Main results

* `FurtherNotions.KirbyCable.isJoinable`: in a part of the long box the split ribbon and the whole one
  are diagrams with equal values.
* `FurtherNotions.KirbyCable.exists_joined`: the ribbon graph with the whole ribbon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyStack (part)
open FurtherNotions.KirbyValue (arrow_mk_eqToHom contDiff_halfTurn exists_lines exists_stackedAt
  fderiv_halfTurn halfTurn halfTurn_halfTurn straightFigure_map verticalFigure verticalFigure_union)
open ShortProofs.SurgeryHQFT (exists_straightCoupon)
open LatticeConjectures.Skein (CurvesData)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The rectangle of a coupon over the places from `x.1` to `x.2` and the heights from `l.1` to
`l.2`, upright or turned by a half turn. -/
def couponBox (up : Bool) (x l : ℝ × ℝ) : unitSquare → ℝ × ℝ × ℝ :=
  unitSquare.domRestrict fun q =>
    if up then ((1 / 2 : ℝ), x.1 + q.1 * (x.2 - x.1), l.1 + q.2 * (l.2 - l.1))
    else ((1 / 2 : ℝ), x.2 - q.1 * (x.2 - x.1), l.2 - q.2 * (l.2 - l.1))

attribute [local instance] KirbyValue.rightRigidCategory

variable {N n : ℕ}

/-- A vertical ribbon of the colour of `n` strands at the place `p`, which is split into strands at
the places `q` between two coupons over the places in `x` and the heights in `l` and `r`. -/
def splitArc (up up' : Bool) (x l r : ℝ × ℝ) (p : ℝ) (d : Bool) (q : Fin n → ℝ)
    (b : Fin n → Bool) : Figure (KirbyFeet N) :=
  lineFigure p (KirbyPlug.strands n) d (Icc 0 l.1) ⊔
    lineFigure p (KirbyPlug.strands n) d (Icc r.2 1) ⊔
    (⨆ i, lineFigure (q i) (KirbyPlug.strands 1) (b i) (Icc l.2 r.1)) ⊔
    (∅, {(couponBox up x l, Arrow.mk (𝟙 (KirbyPlug.strands n : KirbyFeet N))),
      (couponBox up' x r, Arrow.mk (𝟙 (KirbyPlug.strands n : KirbyFeet N)))})

variable (N) in
/-- In some box in the long box there are a diagram of the split ribbon and one of the whole ribbon
with the same value. -/
def IsJoinable (up up' : Bool) (x l r : ℝ × ℝ) (p : ℝ) (d : Bool) (q : Fin n → ℝ)
    (b : Fin n → Bool) : Prop :=
  ∃ (Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A B : Boundary (KirbyFeet N)) (hA : A.IsCentred) (hB : B.IsCentred)
    (E F : Diagram A B), ContDiff ℝ ∞ Λ ∧ InjOn Λ (Icc 0 1) ∧
      (∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Λ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      (∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        0 < det3 (fderiv ℝ Λ q (1, 0, 0)) (fderiv ℝ Λ q (0, 1, 0)) (fderiv ℝ Λ q (0, 0, 1))) ∧
      E.figure.map Λ = splitArc up up' x l r p d q b ∧
      F.figure.map Λ = lineFigure p (KirbyPlug.strands n) d (Icc 0 1) ∧
      E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        F.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB

section

variable {x l r : ℝ × ℝ} {p : ℝ} {q : Fin n → ℝ} {b : Fin n → Bool}

/-- A bent box is folded upwards. -/
theorem IsBend.isFold {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S S' : ℝ → ℝ} {γ : ℝ → ℝ → ℝ × ℝ × ℝ}
    {ψ : ℝ → ℝ → ℝ} (h : IsBend x l r β S S' γ ψ) : IsFold false x (fun c => if c then r else l) β
      (fun c z => (if c then S' else S) (z / 2)) γ ψ where
  contDiff := h.contDiff
  injOn := h.injOn
  mem := h.mem
  det_pos := h.det_pos
  depth := h.depth
  differentiable_height c := by
    have h1 : Differentiable ℝ (if c then S' else S) := by
      cases c
      exacts [h.contDiff_left.differentiable (by simp), h.contDiff_right.differentiable (by simp)]
    exact h1.comp (differentiable_id.div_const 2)
  deriv_height c z := by
    cases c
    · have h1 := (h.contDiff_left.differentiable (by simp) (z / 2)).hasDerivAt.comp z
        ((hasDerivAt_id z).div_const 2)
      refine (mul_pos (h.deriv_left (z / 2)) one_half_pos).trans_eq ?_
      exact (one_mul _).symm.trans (congrArg (outward true * ·) h1.deriv.symm)
    · have h1 := (h.contDiff_right.differentiable (by simp) (z / 2)).hasDerivAt.comp z
        ((hasDerivAt_id z).div_const 2)
      refine (mul_pos (neg_pos.2 (h.deriv_right (z / 2))) one_half_pos).trans_eq ?_
      refine Eq.trans ?_ (congrArg (outward false * ·) h1.deriv.symm)
      simp [outward]
  strip c y hy z hz := by
    have h1 : z / 2 ∈ Icc (-(1 / 8) : ℝ) (5 / 8) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h2 : (level false + z) / 2 = z / 2 := by simp [level]
    rw [squeeze, h2]
    cases c
    exacts [h.left _ y hy _ h1, h.right _ y hy _ h1]
  coupon c z hz := by
    rw [show (1 / 3 + z * (2 / 3 - 1 / 3)) / 2 = (1 + z) / 6 by ring]
    cases c
    exacts [h.coupon_left z hz, h.coupon_right z hz]
  height_level c := by
    have h1 : level false / 2 = 0 := by simp [level]
    rw [h1]
    cases c
    exacts [h.bottom.1, h.bottom.2]
  isArch := h.isArch
  contDiff_arch y hy := (h.contDiff_arch y hy).1
  arch_fst := h.arch_fst
  arch_mem := h.arch_mem
  arch_level y hy e := by
    obtain ⟨h1, h2, h3, h4⟩ := h.arch_ends y hy
    cases e
    exacts [⟨h1, h3⟩, ⟨h2, h4⟩]
  arch_eq y hy t ht := h.arch_eq y hy t ht
  differentiable_along y hy := (h.contDiff_arch y hy).2.differentiable (by simp)
  deriv_along y hy t := (h.deriv_arch y hy t).trans_eq (one_mul _).symm
  along_level y hy e := by
    cases e
    exacts [(h.arch_bottom y hy).1, (h.arch_bottom y hy).2]

/-- **A box can be folded** to either side. -/
theorem exists_isFold (top : Bool) (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1)
    (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1) :
    ∃ u Λ H γ ψ, u top = l ∧ u (!top) = r ∧ IsFold top x u Λ H γ ψ := by
  obtain ⟨β, S, S', γ, ψ, h⟩ := exists_isBend hx hl hlr hr
  cases top
  exacts [⟨_, _, _, _, _, rfl, rfl, h.isFold⟩, ⟨_, _, _, _, _, rfl, rfl, h.isFold.turned⟩]

/-- Nested arches of strands have the value of one arch of their product. -/
theorem IsFold.arrow_mk_presentedVal_eq {top : Bool} {u : Bool → ℝ × ℝ} {Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {H : Bool → ℝ → ℝ} {γ : ℝ → ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ → ℝ} (h : IsFold top x u Λ H γ ψ)
    (hx : x.1 < x.2) {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (hinj : Function.Injective y) {Q : Boundary (KirbyFeet N)}
    (hQ : Q.pts = rowPoints y (KirbyPlug.strands 1) b) (hQc : Q.IsCentred)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (1 / 8 : ℝ) (3 / 8)) {P : Boundary (KirbyFeet N)}
    (hP : P.pts = rowPoints (fun _ : Fin 1 => y₀) (KirbyPlug.strands n) fun _ => top)
    (hPc : P.IsCentred) :
    Arrow.mk ((h.curves hx hy hinj _ b hQ).diagram.presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
        (isCentred_ite Boundary.isCentred_empty hQc top)
        (isCentred_ite hQc Boundary.isCentred_empty top)) =
      Arrow.mk ((h.curves hx (n := 1) (y := fun _ => y₀) (fun _ => hy₀)
        (Function.injective_of_subsingleton _) _ (fun _ => top) hP).diagram.presentedVal
        (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
        (isCentred_ite Boundary.isCentred_empty hPc top)
        (isCentred_ite hPc Boundary.isCentred_empty top)) := by
  have h1 := (h.curves hx hy hinj (KirbyPlug.strands 1) b hQ).inCentrePlane_diagram
    fun i s _ => h.arch_fst _ (hy i) s
  have h2 := (h.curves hx (n := 1) (y := fun _ => y₀) (fun _ => hy₀)
    (Function.injective_of_subsingleton _) _ (fun _ => top) hP).inCentrePlane_diagram
      fun i s _ => h.arch_fst _ hy₀ s
  cases top
  · exact (arrow_mk_presentedVal_maxima hQc rfl (fun _ => rfl) h1 (fun i => h.isArch _ (hy i))
      fun _ => rfl).trans (arrow_mk_presentedVal_maximum hPc rfl rfl (fun _ => rfl) h2
        (fun i => h.isArch _ hy₀) (fun _ => rfl) fun _ => rfl).symm
  · exact (arrow_mk_presentedVal_minima hQc rfl (fun _ => rfl) h1 (fun i => h.isArch _ (hy i))
      fun _ => rfl).trans (arrow_mk_presentedVal_minimum hPc rfl rfl (fun _ => rfl) h2
        (fun i => h.isArch _ hy₀) (fun _ => rfl) fun _ => rfl).symm

/-- The coupons of the row are coupons of the long box. -/
theorem IsFold.comp_square {top : Bool} {u : Bool → ℝ × ℝ} {Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {H : Bool → ℝ → ℝ} {γ : ℝ → ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ → ℝ} (h : IsFold top x u Λ H γ ψ)
    (c : Bool) : (Λ ∘ RibbonGraphB.squeeze top) ∘ (unitSquare.domRestrict fun q => ((1 / 2 : ℝ),
      (couponStrip c).1 + q.1 * ((couponStrip c).2 - (couponStrip c).1),
        1 / 3 + q.2 * (2 / 3 - 1 / 3))) = couponBox (!c) x (u c) := by
  funext ⟨q, ⟨h1, h2⟩, h3⟩
  have h4 : 1 / 3 + q.2 * (2 / 3 - 1 / 3) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [h3.1], by linarith [h3.2]⟩
  cases c
  · have h5 := h.strip false (1 / 8 + q.1 / 4) ⟨by linarith, by linarith⟩ _ h4
    rw [h.coupon false _ h3] at h5
    refine Eq.trans (congrArg (fun y => (Λ ∘ RibbonGraphB.squeeze top) (1 / 2, y, _))
      (show 1 / 8 + q.1 * (3 / 8 - 1 / 8) = side false (1 / 8 + q.1 / 4) by
        simp only [side]
        ring_nf
        simp)) (h5.trans (Prod.ext rfl (Prod.ext ?_ rfl)))
    show x.1 + (4 * (1 / 8 + q.1 / 4) - 1 / 2) * (x.2 - x.1) = x.1 + q.1 * (x.2 - x.1)
    ring
  · have h5 := h.strip true (3 / 8 - q.1 / 4) ⟨by linarith, by linarith⟩ _ h4
    rw [h.coupon true _ h3] at h5
    refine Eq.trans (congrArg (fun y => (Λ ∘ RibbonGraphB.squeeze top) (1 / 2, y, _))
      (show 5 / 8 + q.1 * (7 / 8 - 5 / 8) = side true (3 / 8 - q.1 / 4) by
        simp only [side]
        ring_nf
        simp)) (h5.trans (Prod.ext rfl (Prod.ext ?_ rfl)))
    show x.1 + (4 * (3 / 8 - q.1 / 4) - 1 / 2) * (x.2 - x.1) = x.2 - q.1 * (x.2 - x.1)
    ring

/-- **The split ribbon in a folded box.** -/
theorem isJoinable_fold (top : Bool) (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1)
    (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1)
    (hp : p ∈ Ioo x.1 x.2) (hq : ∀ i, q i ∈ Ioo x.1 x.2) (hq' : Function.Injective q) :
    IsJoinable N (!top) top x l r p top q b := by
  obtain ⟨u, Λ, H, γ, ψ, rfl, rfl, h⟩ := exists_isFold top hx hl hlr hr
  have hx' := sub_pos.2 hx.2.1
  have hy : ∀ q ∈ Ioo x.1 x.2, ∃ y ∈ Ioo (1 / 8 : ℝ) (3 / 8), place x y = q := fun q hq =>
    ⟨1 / 8 + (q - x.1) / (x.2 - x.1) / 4, by
      have h1 : 0 < (q - x.1) / (x.2 - x.1) := div_pos (by linarith [hq.1]) hx'
      have h2 : (q - x.1) / (x.2 - x.1) < 1 := (div_lt_one hx').2 (by linarith [hq.2])
      constructor <;> linarith, by
      rw [place]
      field_simp
      ring⟩
  obtain ⟨y₀, hy₀, rfl⟩ := hy p hp
  choose y hy hy' using fun i => hy (q i) (hq i)
  obtain rfl : (fun i => place x (y i)) = q := funext hy'
  have hyinj : Function.Injective y := fun i j e => hq' (congrArg (place x) e)
  obtain ⟨P, hP⟩ := exists_rowPoints (fun _ => hy₀) (Function.injective_of_subsingleton fun _ => y₀)
    (KirbyPlug.strands n : KirbyFeet N) fun _ : Fin 1 => top
  obtain ⟨Q, hQ⟩ := exists_rowPoints hy hyinj (KirbyPlug.strands 1 : KirbyFeet N) b
  have hPc := isCentred_row hP
  have hQc := isCentred_row hQ
  have hPs : ∀ c, (part P (Ioo (couponStrip c).1 (couponStrip c).2)).evalObj =
      KirbyPlug.strands n := fun c => by
    rw [Boundary.evalObj_of_pts_eq_singleton' ((part_strip (fun _ => hy₀) hP c).trans range_const)]
    exact ite_self _
  have hQs : ∀ c, (part Q (Ioo (couponStrip c).1 (couponStrip c).2)).evalObj =
      KirbyPlug.strands n := fun c => by
    rw [RelativeHandlebody.evalObj_eq_strands ((part_strip hy hQ c).trans
      (range_comp (fun x : ℝ × Bool => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2))
        fun i => (side c (y i), b i ^^ c))), ← image_univ, ncard_image_of_injective, ncard_univ,
      Nat.card_fin]
    exact fun i j e => hyinj (side_injective c (congrArg Prod.fst e))
  have hPo := fun a => exists_mem_strip (a := a) (fun _ => hy₀) hP
  have hQo := fun a => exists_mem_strip (a := a) hy hQ
  have hD := h.arrow_mk_presentedVal_eq hx.2.1 hy hyinj hQ hQc hy₀ hP hPc
  obtain ⟨R, hR, hR'⟩ := exists_twoCoupons (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (isCentred_ite hQc hPc top) (isCentred_ite hPc hQc top) (fun top' a ha => by
      cases top <;> cases top'
      exacts [hPo a ha, hQo a ha, hQo a ha, hPo a ha])
    (X := (KirbyPlug.strands n : KirbyFeet N)) fun top' c => by
      cases top <;> cases top'
      exacts [hPs c, hQs c, hQs c, hPs c]
  obtain ⟨R', hR₁, hR₁'⟩ := exists_lines (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (isCentred_ite hPc hPc top) (isCentred_ite hPc hPc top) rfl
  obtain ⟨E, hE, hE'⟩ := exists_folded (isRibbon_twistIso _ KirbyValue.isRibbon_twist) top hPc hQc R
    hR (h.curves hx.2.1 hy hyinj _ b hQ).diagram
  obtain ⟨F, hF, hF'⟩ := exists_folded (isRibbon_twistIso _ KirbyValue.isRibbon_twist) top hPc hPc
    R' hR₁ (h.curves hx.2.1 (n := 1) (y := fun _ => y₀) (fun _ => hy₀)
        (Function.injective_of_subsingleton _) _ (fun _ => top) hP).diagram
  have hd := h.contDiff.differentiable (by simp)
  have hsq : ∀ e, Differentiable ℝ (RibbonGraphB.squeeze e) := fun e =>
    (contDiff_squeeze e).differentiable (by simp)
  refine ⟨Λ, _, _, isCentred_ite Boundary.isCentred_empty hPc top,
    isCentred_ite hPc Boundary.isCentred_empty top, E, F, h.contDiff, h.injOn, h.mem, h.det_pos,
    ?_, ?_, Arrow.mk_injective _ _ (hE.trans (hD.trans hF.symm))⟩
  · have h1 : (verticalFigure (P.pts ×ˢ outer top)).map (Λ ∘ RibbonGraphB.squeeze top) =
        lineFigure (place x y₀) (KirbyPlug.strands n) top (Icc 0 (u top).1 ∪ Icc (u !top).2 1) :=
      (h.map_row (fun _ => hy₀) hP (by cases top <;> norm_num)
        (by cases top <;> norm_num) (by cases top <;> norm_num)).trans
          (iSup_const.trans (congrArg _ h.image_outer))
    have h2 : (verticalFigure (Q.pts ×ˢ inner top)).map (Λ ∘ RibbonGraphB.squeeze top) =
        ⨆ i, lineFigure (place x (y i)) (KirbyPlug.strands 1) (b i)
          (H false '' inner top ∪ H true '' inner top) :=
      h.map_row hy hQ (by cases top <;> norm_num) (by cases top <;> norm_num)
        (by cases top <;> norm_num)
    have h3 : verticalFigure ((if top then Q else P).pts ×ˢ Icc 0 (1 / 3)) ⊔
        verticalFigure ((if top then P else Q).pts ×ˢ Icc (2 / 3) 1) =
          verticalFigure (P.pts ×ˢ outer top) ⊔ verticalFigure (Q.pts ×ˢ inner top) := by
      cases top
      exacts [rfl, sup_comm _ _]
    rw [hE', Figure.map_sup, Figure.map_map (hsq _) hd, Figure.map_map (hsq _) hd, hR', h3,
      h.map_curves, Figure.map_sup, Figure.map_sup, h1, h2, sup_right_comm,
      sup_assoc (lineFigure _ _ _ _), ← iSup_sup_eq, splitArc, ← lineFigure_union]
    refine congrArg₂ _ (congrArg _ (iSup_congr fun i => ?_)) (Prod.ext (image_empty _) ?_)
    · rw [← lineFigure_union, h.image_inner (hy i)]
    · refine (range_comp _ _).symm.trans ((Bool.range_eq _).trans ?_)
      have h4 := h.comp_square
      cases top
      · exact congrArg₂ (fun v w => {(v, _), (w, _)}) (h4 false) (h4 true)
      · exact (congrArg₂ (fun v w => {(v, _), (w, _)}) (h4 false) (h4 true)).trans (pair_comm _ _)
  · have h1 : (verticalFigure (P.pts ×ˢ Icc 0 1)).map (Λ ∘ RibbonGraphB.squeeze top) =
        lineFigure (place x y₀) (KirbyPlug.strands n) top
          (H false '' Icc 0 1 ∪ H true '' Icc 0 1) :=
      (h.map_row (fun _ => hy₀) hP one_pos le_rfl le_rfl).trans iSup_const
    rw [hF', Figure.map_sup, Figure.map_map (hsq _) hd, Figure.map_map (hsq _) hd, hR₁', ite_self,
      cylinder_eq, h1, h.map_curves, iSup_const, ← lineFigure_union, h.image_all hy₀]

/-- **The split ribbon in a straight box.** -/
theorem isJoinable_straight (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1)
    (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1)
    (hp : p ∈ Ioo x.1 x.2) (d : Bool) (hq : ∀ i, q i ∈ Ioo x.1 x.2) (hq' : Function.Injective q) :
    IsJoinable N true true x l r p d q b := by
  obtain ⟨m, hm, hm'⟩ := exists_between hlr
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < 1 - m := by linarith
  have hIoo : Ioo x.1 x.2 ⊆ Ioo 0 1 := Ioo_subset_Ioo hx.1.le hx.2.2.le
  obtain ⟨P, hP⟩ := exists_row (ι := Fin 1) (y := fun _ => p) (fun _ => hIoo hp)
    (Function.injective_of_subsingleton _) (KirbyPlug.strands n : KirbyFeet N) fun _ => d
  obtain ⟨Q, hQ⟩ := exists_row (fun i => hIoo (hq i)) hq' (KirbyPlug.strands 1 : KirbyFeet N) b
  have hPc := isCentred_row hP
  have hQc := isCentred_row hQ
  have hPo : P.evalObj = KirbyPlug.strands n := by
    rw [Boundary.evalObj_of_pts_eq_singleton' (hP.trans range_const)]
    exact ite_self _
  have hQo : Q.evalObj = KirbyPlug.strands n := by
    rw [RelativeHandlebody.evalObj_eq_strands (hQ.trans (range_comp (fun x : ℝ × Bool =>
      ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) fun i => (q i, b i))), ← image_univ,
      ncard_image_of_injective, ncard_univ, Nat.card_fin]
    exact fun i j e => hq' (congrArg Prod.fst e)
  have hPx : ∀ a ∈ P.pts, a.1.2 ∈ Ioo x.1 x.2 := fun a ha => by
    obtain ⟨i, rfl⟩ := hP.le ha
    exact hp
  have hQx : ∀ a ∈ Q.pts, a.1.2 ∈ Ioo x.1 x.2 := fun a ha => by
    obtain ⟨i, rfl⟩ := hQ.le ha
    exact hq i
  obtain ⟨D, hD, hD'⟩ := exists_straightCoupon (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hPc
    hQc hx.1 hx.2.1 hx.2.2 hPx hQx (s₀ := (l.1 - 0) / m) (s₁ := (l.2 - 0) / m)
    (div_pos (by linarith) hm0) (div_lt_div_of_pos_right (by linarith) hm0)
    ((div_lt_one hm0).2 (by linarith)) (eqToHom (hPo.trans hQo.symm))
  obtain ⟨G, hG, hG'⟩ := exists_straightCoupon (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hQc
    hPc hx.1 hx.2.1 hx.2.2 hQx hPx (s₀ := (r.1 - m) / (1 - m)) (s₁ := (r.2 - m) / (1 - m))
    (div_pos (by linarith) hm1) (div_lt_div_of_pos_right (by linarith) hm1)
    ((div_lt_one hm1).2 (by linarith)) (eqToHom (hQo.trans hPo.symm))
  obtain ⟨E, hE, hE'⟩ := exists_stackedAt (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hPc hQc
    hPc D G (m := m) ⟨hm0, by linarith⟩
  obtain ⟨F, ⟨e, hF⟩, hF'⟩ := exists_lines (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hPc hPc
    rfl
  refine ⟨id, P, P, hPc, hPc, E, F, contDiff_id, injOn_id _, fun q hq => hq, fun q _ => ?_, ?_, ?_,
    ?_⟩
  · norm_num [det3]
  · have h0 : (fun z => m * z) = fun z => 0 + m * z := funext fun z => (zero_add _).symm
    have h1 : ∀ (A B : Boundary (KirbyFeet N)) (J K : Set ℝ),
        verticalFigure ({a | a.1 ∈ A.pts ∧ a.2 ∈ J} ∪ {a | a.1 ∈ B.pts ∧ a.2 ∈ K}) =
          verticalFigure (A.pts ×ˢ J) ⊔ verticalFigure (B.pts ×ˢ K) := fun A B J K =>
      verticalFigure_union _ _
    rw [Figure.map_id, hE', hD', hG', h0, straightFigure_map hPc hQc _ _ _ _ _ _ hm0,
      straightFigure_map hQc hPc _ _ _ _ _ _ hm1, h1, h1, verticalFigure_row hP,
      verticalFigure_row hP, verticalFigure_row hQ, verticalFigure_row hQ, zero_add,
      add_sub_cancel, iSup_const, iSup_const, splitArc,
      (arrow_mk_eqToHom (hPo.trans hQo.symm)).trans (congrArg (fun X => Arrow.mk (𝟙 X)) hPo),
      (arrow_mk_eqToHom (hQo.trans hPo.symm)).trans (congrArg (fun X => Arrow.mk (𝟙 X)) hQo)]
    refine (sup_sup_sup_comm _ _ _ _).trans (congrArg₂ _ ?_ (Prod.ext (union_self _) rfl))
    refine (congrArg _ (sup_comm _ _)).trans ((sup_sup_sup_comm _ _ _ _).trans (congrArg _
      (iSup_sup_eq.symm.trans (iSup_congr fun i => ?_))))
    rw [← lineFigure_union, Icc_union_Icc_eq_Icc hm.le hm'.le]
  · rw [Figure.map_id, hF', cylinder_eq, verticalFigure_row hP, iSup_const]
  · rw [hE, hF, hD, hG]
    simp

/-- A vertical ribbon after a half turn. -/
theorem lineFigure_halfTurn {C : Type*} [Category C] (y : ℝ) (X : C) (b : Bool) {s t : ℝ}
    (hst : s < t) : (lineFigure (1 - y) X (!b) (Icc (1 - t) (1 - s))).map halfTurn =
      lineFigure y X b (Icc s t) := by
  have h1 : ∀ z, HasDerivAt (fun z : ℝ => 1 - z) (-1) z := fun z => (hasDerivAt_id z).const_sub 1
  rw [lineFigure, curveFigureOn_map_eq_lineFigure (p := y) (ρ := fun z => 1 - z) (e := false)
    (contDiff_halfTurn.differentiable (by simp)) (fun _ _ => rfl) (by fun_prop) (by linarith)
    (fun z => (h1 z).differentiableAt) (fun z => by rw [(h1 z).deriv]; norm_num [outward])
    fun z _ => Prod.ext rfl (Prod.ext (sub_sub_cancel _ _) rfl)]
  have h2 : (fun z : ℝ => 1 - z) '' Icc (1 - t) (1 - s) = Icc s t := by
    rw [image_const_sub_Icc, sub_sub_cancel, sub_sub_cancel]
  rw [h2]
  cases b <;> rfl

/-- A half turn of the cube takes a turned coupon to an upright one, and conversely. -/
theorem halfTurn_comp_couponBox (up : Bool) (x l : ℝ × ℝ) :
    halfTurn ∘ couponBox (!up) (1 - x.2, 1 - x.1) (1 - l.2, 1 - l.1) =
      couponBox up x l := by
  funext q
  cases up
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show 1 - (1 - x.2 + q.1.1 * (1 - x.1 - (1 - x.2))) = x.2 - q.1.1 * (x.2 - x.1)
      ring
    · show 1 - (1 - l.2 + q.1.2 * (1 - l.1 - (1 - l.2))) = l.2 - q.1.2 * (l.2 - l.1)
      ring
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show 1 - (1 - x.1 - q.1.1 * (1 - x.1 - (1 - x.2))) = x.1 + q.1.1 * (x.2 - x.1)
      ring
    · show 1 - (1 - l.1 - q.1.2 * (1 - l.1 - (1 - l.2))) = l.1 + q.1.2 * (l.2 - l.1)
      ring

/-- The split ribbon after a half turn. -/
theorem IsJoinable.turned {up up' d : Bool} (hl : 0 < l.1) (hlr : l.2 < r.1) (hr : r.2 < 1)
    (h : IsJoinable N (!up') (!up) (1 - x.2, 1 - x.1) (1 - r.2, 1 - r.1) (1 - l.2, 1 - l.1) (1 - p)
      (!d) (fun i => 1 - q i) fun i => !b i) : IsJoinable N up up' x l r p d q b := by
  obtain ⟨Λ, A, B, hA, hB, E, F, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hd := h1.differentiable (by simp)
  have hd' := contDiff_halfTurn.differentiable (by simp)
  refine ⟨halfTurn ∘ Λ, A, B, hA, hB, E, F, contDiff_halfTurn.comp h1,
    fun q hq q' hq' e => h2 hq hq' ?_, fun q hq => halfTurn_mem (h3 q hq), fun q hq => ?_, ?_, ?_,
    h7⟩
  · have := congrArg halfTurn e
    rwa [Function.comp_apply, Function.comp_apply, halfTurn_halfTurn, halfTurn_halfTurn] at this
  · have h8 : ∀ v, fderiv ℝ (halfTurn ∘ Λ) q v =
        ((fderiv ℝ Λ q v).1, -(fderiv ℝ Λ q v).2.1, -(fderiv ℝ Λ q v).2.2) := fun v => by
      rw [fderiv_comp q (hd' _) (hd q), ContinuousLinearMap.comp_apply, fderiv_halfTurn]
    rw [h8, h8, h8]
    refine (h4 q hq).trans_eq ?_
    simp only [det3]
    ring
  · have h8 := lineFigure_halfTurn p (KirbyPlug.strands n : KirbyFeet N) d hl
    have h9 := lineFigure_halfTurn p (KirbyPlug.strands n : KirbyFeet N) d hr
    rw [sub_zero] at h8
    rw [sub_self] at h9
    rw [← Figure.map_map hd hd', h5, splitArc, splitArc, Figure.map_sup, Figure.map_sup,
      Figure.map_sup, Figure.map_iSup, h8, h9,
      sup_comm (lineFigure p (KirbyPlug.strands n : KirbyFeet N) d (Icc r.2 1))]
    refine congrArg₂ _ (congrArg _ (iSup_congr fun i => lineFigure_halfTurn _ _ _ hlr))
      (Prod.ext (image_empty _) ?_)
    refine (image_pair _ _ _).trans ((pair_comm _ _).trans ?_)
    rw [halfTurn_comp_couponBox, halfTurn_comp_couponBox]
  · rw [← Figure.map_map hd hd', h6]
    have := lineFigure_halfTurn p (KirbyPlug.strands n : KirbyFeet N) d one_pos
    rwa [sub_zero, sub_self] at this

/-- **The split ribbon can be joined.** -/
theorem isJoinable (up up' : Bool) (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1)
    (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1)
    (hp : p ∈ Ioo x.1 x.2) (d : Bool) (hq : ∀ i, q i ∈ Ioo x.1 x.2) (hq' : Function.Injective q) :
    IsJoinable N up up' x l r p d q b := by
  have hx' : 0 < 1 - x.2 ∧ 1 - x.2 < 1 - x.1 ∧ 1 - x.1 < 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hl' : 0 < 1 - r.2 ∧ 1 - r.2 < 1 - r.1 := ⟨by linarith, by linarith⟩
  have hr' : 1 - l.2 < 1 - l.1 ∧ 1 - l.1 < 1 := ⟨by linarith, by linarith⟩
  have hp' : 1 - p ∈ Ioo (1 - x.2) (1 - x.1) := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hq₁ : ∀ i, 1 - q i ∈ Ioo (1 - x.2) (1 - x.1) := fun i =>
    ⟨by linarith [(hq i).2], by linarith [(hq i).1]⟩
  have hq₂ : Function.Injective fun i => 1 - q i := fun i j e => hq' (sub_right_injective e)
  cases up <;> cases up'
  · exact (isJoinable_straight hx' hl' (by simpa using hlr) hr' hp' _ hq₁ hq₂).turned hl.1 hlr hr.2
  · cases d
    · exact (isJoinable_fold true hx' hl' (by simpa using hlr) hr' hp' hq₁ hq₂).turned hl.1 hlr hr.2
    · exact isJoinable_fold true hx hl hlr hr hp hq hq'
  · cases d
    · exact isJoinable_fold false hx hl hlr hr hp hq hq'
    · exact (isJoinable_fold false hx' hl' (by simpa using hlr) hr' hp' hq₁ hq₂).turned hl.1 hlr
        hr.2
  · exact isJoinable_straight hx hl hlr hr hp d hq hq'

end

/-- **An arc of parallel strands joined to one ribbon.** -/
theorem exists_joined {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred)
    (T : Diagram A B) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (up up' : Bool) {x l r : ℝ × ℝ} (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1)
    (hl : 0 < l.1 ∧ l.1 < l.2) (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1)
    {p : ℝ} (hp : p ∈ Ioo x.1 x.2) (d : Bool) {q : Fin n → ℝ} (hq : ∀ i, q i ∈ Ioo x.1 x.2)
    (hq' : StrictMono q) (b : Fin n → Bool)
    (hin : {z | z ∈ T.figure.1 ∧ z.1 ∈ Φ '' Icc 0 1} =
        ((splitArc up up' x l r p d q b : Figure (KirbyFeet N)).map Φ).1 ∧
      {w | w ∈ T.figure.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} =
        ((splitArc up up' x l r p d q b : Figure (KirbyFeet N)).map Φ).2) :
    ∃ T' : Diagram A B, T'.figure =
        ({z | z ∈ T.figure.1 ∧ z.1 ∉ Φ '' Icc 0 1} ∪
            ((lineFigure p (KirbyPlug.strands n : KirbyFeet N) d (Icc 0 1)).map Φ).1,
          {w | w ∈ T.figure.2 ∧ Disjoint (range w.1) (Φ '' Icc 0 1)}) ∧
      T'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        T.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  obtain ⟨Λ, X, Y, hX, hY, E, F, h1, h2, h3, h4, h5, h6, h7⟩ :=
    isJoinable (N := N) (b := b) up up' hx hl hlr hr hp d hq hq'.injective
  have hd := h1.differentiable (by simp)
  have hd' := hΦ.differentiable (by simp)
  have hsub : Φ ∘ Λ '' Icc 0 1 ⊆ Φ '' Icc 0 1 := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, h3 q hq, rfl⟩
  rw [← h5, Figure.map_map hd hd'] at hin
  have hE : ∀ z ∈ (E.figure.map (Φ ∘ Λ)).1, z.1 ∈ Φ ∘ Λ '' Icc 0 1 := by
    rintro _ ⟨_, ⟨r, s, hs, -, -, -, -, -, rfl⟩, rfl⟩
    exact ⟨_, CubeReplace.Data.strand_mem_Icc E r hs, rfl⟩
  have hE' : ∀ w ∈ (E.figure.map (Φ ∘ Λ)).2, range w.1 ⊆ Φ ∘ Λ '' Icc 0 1 := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨_, openCube_subset_Icc (E.plaque_mem_openCube c q q.2), rfl⟩
  have hF : F.figure.2 = ∅ := image_eq_empty.1 (congrArg Prod.snd h6)
  have hne : ∀ w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N), (range w.1).Nonempty :=
    fun w => ⟨_, mem_range_self ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
  have h8 : ∀ z ∈ T.figure.1, z.1 ∈ Φ '' Icc 0 1 → z ∈ (E.figure.map (Φ ∘ Λ)).1 := fun z hz hz' =>
    hin.1.le ⟨hz, hz'⟩
  have h9 : ∀ w ∈ T.figure.2, ¬ Disjoint (range w.1) (Φ '' Icc 0 1) →
      w ∈ (E.figure.map (Φ ∘ Λ)).2 := fun w hw hw' =>
    hin.2.le ⟨hw, not_disjoint_iff_nonempty_inter.1 hw'⟩
  have hdet' : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ (Φ ∘ Λ) q (1, 0, 0))
      (fderiv ℝ (Φ ∘ Λ) q (0, 1, 0)) (fderiv ℝ (Φ ∘ Λ) q (0, 0, 1)) := fun q hq =>
    Pushdown.det3_fderiv_comp_pos hd' hd q (h4 q hq) (hdet _ (h3 q hq))
  obtain ⟨T', hT', hT'v⟩ := CubeReplace.exists_replaced_presentedVal_eq
    (isRibbon_twistIso _ KirbyValue.isRibbon_twist) (hΦ.comp h1) (hinj.comp h2 h3)
    (fun q hq => hmem _ (h3 q hq)) hdet' hA hB hX hY T E F
    ⟨Set.ext fun z => ⟨fun hz => h8 z hz.1 (hsub hz.2), fun hz => ⟨(hin.1.ge hz).1, hE z hz⟩⟩,
      Set.ext fun w => ⟨fun hw => hin.2.le ⟨hw.1, hw.2.mono (inter_subset_inter_right _ hsub)⟩,
        fun hw => ⟨(hin.2.ge hw).1, by rw [inter_eq_left.2 (hE' w hw)]; exact hne w⟩⟩⟩
    (fun c => (eq_empty_iff_forall_notMem.1 hF _ ⟨c, rfl⟩).elim) h7
  refine ⟨T', hT'.trans ?_, hT'v⟩
  rw [← Figure.map_map hd hd' F.figure, h6]
  refine Prod.ext (congrArg (· ∪ _) (Set.ext fun z => ⟨fun hz => ⟨hz.1, fun h => hz.2 ?_⟩,
    fun hz => ⟨hz.1, fun h => hz.2 (hsub h)⟩⟩)) ?_
  · exact hE z (h8 z hz.1 h)
  · refine (congrArg (_ ∪ ·) (image_empty _)).trans ((union_empty _).trans
      (Set.ext fun w => ⟨fun hw => ⟨hw.1, ?_⟩, fun hw => ⟨hw.1, hw.2.mono_right hsub⟩⟩))
    by_contra h
    exact (hne w).ne_empty (disjoint_self.1 (hw.2.mono_right (hE' w (h9 w hw.1 h))))

end FurtherNotions.KirbyCable

end
