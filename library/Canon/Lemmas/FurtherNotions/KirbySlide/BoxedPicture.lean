/-
A coupon in the box of a handle slide.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Exists
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxContents
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitFoot
import Canon.Lemmas.FurtherNotions.KirbyValue.Value

/-!
# Pictures with a coupon in the box of a handle slide

In a box of the picture of a framed link two vertical strands run side by side, and in the same box
of the picture of the other framed link there are a maximum, a minimum and a vertical strand.  Both
contents are replaced by coupons.

## Main definitions

* `FurtherNotions.KirbySlide.ShowsCurves`: the contents of the box before or after a handle slide.
* `FurtherNotions.KirbySlide.boxed`: a picture with a coupon in the box.

## Main results

* `FurtherNotions.KirbySlide.ShowsCurves.exists_boxed`: a coupon takes the place of the contents of the
  box.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB hiding strands
open ShortProofs.SurgeryHQFT (straightFigure)
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The map `Φ` puts the unit cube upright into the cube of the pictures. -/
structure IsUprightBox (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  injOn : InjOn Φ (Icc 0 1)
  mem_openCube : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube
  det_pos : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1))
  up_pos : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < (fderiv ℝ Φ x (0, 0, 1)).2.2

section

variable {C : Type*} [Category* C] (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (slid : Bool) (X : C) (a : Arrow C)

/-- The coupon in the box. -/
def boxPlaque (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Φ (1 / 2, 1 / 8 + z.1 * (7 / 8 - 1 / 8), 1 / 3 + z.2 * (2 / 3 - 1 / 3))

/-- The ribbons at the coupon in the box. -/
def boxLegs : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ (top : Bool), ∃ x ∈ boxPlaces slid, ∃ h ∈ Icc (if top then 2 / 3 else 0)
    (if top then 1 else 1 / 3 : ℝ), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
      z = (Φ (1 / 2, x.1, h), fderiv ℝ Φ (1 / 2, x.1, h) (0, 0, a * outward x.2),
        fderiv ℝ Φ (1 / 2, x.1, h) (b, 0, k), X)}

/-- The figure `T` with a coupon in the box. -/
def boxed (T : Figure C) : Figure C :=
  ({z | z ∈ T.1 ∧ z.1 ∉ Φ '' Icc 0 1} ∪ boxLegs Φ slid X,
    insert (unitSquare.domRestrict (boxPlaque Φ), a) T.2)

/-- The figure `T` has the contents of a handle slide in the box. -/
structure ShowsCurves (T : Figure C) : Prop where
  fst_eq : {z | z ∈ T.1 ∧ z.1 ∈ Φ '' Icc 0 1} = ((boxFigure X slid).map Φ).1
  disjoint : ∀ w ∈ T.2, Disjoint (range w.1) (Φ '' Icc 0 1)

/-- The ribbons of the straight figure of one coupon become the ribbons at the coupon in the box. -/
theorem fst_map_straightFigure : ((straightFigure (boxBoundary X slid) (boxBoundary X slid) (1 / 8)
    (7 / 8) (1 / 3) (2 / 3) a).map Φ).1 = boxLegs Φ slid X := by
  have hc := isCentred_boxBoundary X slid
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨top, p, hp, h, hh, a, ha, b, hb, k, rfl⟩ :=
      (KirbyValue.mem_straightFigure_fst_iff hc hc).1 hy
    obtain ⟨x, hx, rfl⟩ : p ∈ (boxBoundary X slid).pts := by simpa using hp
    exact ⟨top, x, hx, h, hh, a, ha, b, hb, k, by simp⟩
  · rintro ⟨top, x, hx, h, hh, a, ha, b, hb, k, rfl⟩
    exact ⟨_, (KirbyValue.mem_straightFigure_fst_iff hc hc).2
      ⟨top, ((1 / 2, x.1), (1, 0), X, x.2), by
        cases top <;> exact ⟨x, hx, rfl⟩, h, hh, a, ha, b, hb, k,
        rfl⟩, by simp⟩

/-- The coupon of the straight figure of one coupon becomes the coupon in the box. -/
theorem snd_map_straightFigure : ((straightFigure (boxBoundary X slid) (boxBoundary X slid) (1 / 8)
    (7 / 8) (1 / 3) (2 / 3) a).map Φ).2 = {(unitSquare.domRestrict (boxPlaque Φ), a)} := by
  have h : (straightFigure (boxBoundary X slid) (boxBoundary X slid) (1 / 8) (7 / 8) (1 / 3)
      (2 / 3) a).2 = {(unitSquare.domRestrict fun z => ((1 / 2 : ℝ), 1 / 8 + z.1 * (7 / 8 - 1 / 8),
        1 / 3 + z.2 * (2 / 3 - 1 / 3)), a)} := by
    simp only [straightFigure, Prod.snd_sup, Prod.snd_iSup, curveFigureOn_snd, iSup_eq_iUnion,
      iUnion_empty, sup_eq_union, empty_union]
  exact (congrArg _ h).trans image_singleton

end

open Kirby KirbyPlug RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

/-- **The contents of the box are replaced by a coupon.** -/
theorem ShowsCurves.exists_boxed {N s t : ℕ} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsUprightBox Φ)
    {slid : Bool} {D : FeetDiagram N s t} (hD : ShowsCurves Φ slid (strands 1) D.figure) :
    ∃ D₁ : FeetDiagram N s t,
      D₁.figure = boxed Φ slid (strands 1) (boxArrow _ slid) D.figure ∧
        closedVal D₁ = closedVal D := by
  obtain ⟨E, F, hE, hF, hEF⟩ := exists_boxCoupon (KirbyPlug.handles KirbyValue.isRibbon_twist
    kirbyRings N) slid
  have hc := isCentred_boxBoundary (⟨KirbyTangleCat.strand⟩ : KirbyFeet N) slid
  have hE2 : (E.figure.map Φ).2 = ∅ := by
    rw [hE, Figure.map, snd_boxFigure, image_empty]
  have hF2 : (F.figure.map Φ).2 = {(unitSquare.domRestrict (boxPlaque Φ), boxArrow _ slid)} := by
    rw [hF]
    exact snd_map_straightFigure Φ slid _ _
  have hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2 := by
    intro c q hq
    refine fderiv_comp_plaque_pos (hΦ.contDiff.differentiable (by simp)) (fun w hw => ?_) c hq
    rw [hF2] at hw
    obtain rfl := hw
    have hd : Differentiable ℝ Φ := hΦ.contDiff.differentiable (by simp)
    let p : ℝ × ℝ → ℝ × ℝ × ℝ := fun z =>
      (1 / 2, 1 / 8 + z.1 * (7 / 8 - 1 / 8), 1 / 3 + z.2 * (2 / 3 - 1 / 3))
    have hp : Differentiable ℝ p := by fun_prop
    refine ⟨Φ ∘ p, hd.comp hp, rfl, fun z hz => ?_⟩
    have h1 : HasDerivAt (fun x => p (z.1, x)) (fderiv ℝ p z (0, 1)) z.2 :=
      HasFDerivAt.comp_hasDerivAt (l := p) (f := fun x => (z.1, x)) z.2 (hp z).hasFDerivAt
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    have h2 : HasDerivAt (fun x => p (z.1, x)) (0, 0, 1 / 3) z.2 := by
      show HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ), 1 / 8 + z.1 * (7 / 8 - 1 / 8),
        1 / 3 + x * (2 / 3 - 1 / 3))) _ _
      refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
      convert ((hasDerivAt_id z.2).mul_const (2 / 3 - 1 / 3 : ℝ)).const_add (1 / 3) using 1 <;>
        norm_num
    have h3 := hΦ.up_pos (p z) ⟨⟨by norm_num [p], by
      norm_num [p]; nlinarith [hz.1.1], by norm_num [p]; nlinarith [hz.2.1]⟩, by norm_num [p], by
      norm_num [p]; nlinarith [hz.1.2], by norm_num [p]; nlinarith [hz.2.2]⟩
    have h4 : fderiv ℝ (Φ ∘ p) z (0, 1) = (1 / 3 : ℝ) • fderiv ℝ Φ (p z) (0, 0, 1) := by
      rw [fderiv_comp z (hd _) (hp z), ContinuousLinearMap.comp_apply, h1.unique h2, ← map_smul]
      simp
    rw [h4]
    exact mul_pos (by norm_num) h3
  obtain ⟨T, hT, hTv⟩ := CubeReplace.exists_replaced_presentedVal_eq
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hΦ.contDiff hΦ.injOn hΦ.mem_openCube
    hΦ.det_pos (isCentred_footBoundary _ s) (isCentred_footBoundary _ t) hc hc D E F
    ⟨hD.fst_eq.trans (congrArg (fun f => (f.map Φ).1) hE.symm), by
      rw [hE2, eq_empty_iff_forall_notMem]
      exact fun w hw => hw.2.ne_empty (hD.disjoint w hw.1).inter_eq⟩ hup hEF
  refine ⟨T, hT.trans (Prod.ext ?_ ?_), ?_⟩
  · exact congrArg (_ ∪ ·) ((congrArg (fun f => (f.map Φ).1) hF).trans
      (fst_map_straightFigure Φ slid _ _))
  · refine (congrArg (_ ∪ ·) hF2).trans ?_
    rw [union_singleton]
    exact congrArg (insert _) (sep_eq_self_iff_mem_true.2 hD.disjoint)
  · rw [closedVal, closedVal, hTv]

end FurtherNotions.KirbySlide

end
