/-
The value of an upright coupon whose square has any parametrisation of its width.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootCoupon
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Closed.CouponLevel

/-!
# Upright coupons with any parametrisation of the width

The value of a coupon in the plane of the centres with vertical legs is its colour.  Here its square
is the product of an interval of heights and a horizontal interval with any smooth parametrisation;
a smooth family of drawings leads to the rectangle.

## Main definitions

* `FurtherNotions.RelativeHandlebody.acrossStage`: the drawings of the family.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_coupon_across`: the ribbon graph and its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB FurtherNotions.KirbyStack
open ShortProofs.SurgeryHQFT (straightFigure pts_eq_range_rowEnd exists_straightCoupon)
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section

variable {C : Type u₀} {X Y : FreeMonoidalCategory (C × Bool)}

/-- A coupon with vertical legs over the points `y`, whose square is the product of an interval of
heights and a parametrised horizontal interval: the straight one for `w = 0` and `a` for `w = 1`. -/
def acrossStage (a : ℝ → ℝ) (s₀ s₁ : ℝ) (y : Leg X Y → ℝ) (w : ℝ) : PlaneCoupon X Y where
  place p _ := y p
  height := rayHeight s₀ s₁
  across x := (1 - w) * (a 0 + (a 1 - a 0) * x) + w * a x
  half _ := (s₁ - s₀) / 2
  middle := (s₀ + s₁) / 2

variable {a : ℝ → ℝ} {s₀ s₁ w : ℝ} {y : Leg X Y → ℝ}

/-- The derivative of the horizontal parametrisation of the square. -/
theorem hasDerivAt_acrossStage (ha : ContDiff ℝ ∞ a) (x : ℝ) :
    HasDerivAt (acrossStage a s₀ s₁ y w).across ((1 - w) * (a 1 - a 0) + w * deriv a x) x := by
  have h1 := ((ha.differentiable (by simp)) x).hasDerivAt
  have h2 := ((hasDerivAt_id x).const_mul (a 1 - a 0)).const_add (a 0)
  exact ((h2.const_mul (1 - w)).add (h1.const_mul w)).congr_deriv (by simp)

/-- The drawings of the family are ribbon graphs. -/
theorem isGood_acrossStage (ha : ContDiff ℝ ∞ a) (ha' : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv a x)
    (h0 : 0 < a 0) (h1 : a 1 < 1) (hy : ∀ p, y p ∈ Ioo (a 0) (a 1))
    (hX : StrictMono fun j => y (Sum.inl j)) (hY : StrictMono fun j => y (Sum.inr j))
    (hs₀ : 0 < s₀) (hs : s₀ < s₁) (hs₁ : s₁ < 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    (acrossStage a s₀ s₁ y w).IsGood (fun j => y (Sum.inl j)) fun j => y (Sum.inr j) := by
  have hmono : StrictMonoOn a (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    ha.continuous.continuousOn fun x hx => ha' x (interior_subset hx)
  have h01 : a 0 < a 1 := hmono (by simp) (by simp) zero_lt_one
  have hd : ∀ x, deriv (acrossStage a s₀ s₁ y w).across x =
      (1 - w) * (a 1 - a 0) + w * deriv a x := fun x => (hasDerivAt_acrossStage ha x).deriv
  have hdpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (acrossStage a s₀ s₁ y w).across x := fun x hx => by
    rw [hd]
    have h2 := ha' x hx
    rcases hw.1.eq_or_lt with rfl | hw0
    · simpa using h01
    · have := mul_pos hw0 h2
      have := mul_nonneg (sub_nonneg.2 hw.2) (sub_pos.2 h01).le
      linarith
  have hcont : ContDiff ℝ ∞ (acrossStage a s₀ s₁ y w).across :=
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul ha)
  have hmono' : StrictMonoOn (acrossStage a s₀ s₁ y w).across (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont.continuous.continuousOn
      fun x hx => hdpos x (interior_subset hx)
  have e0 : (acrossStage a s₀ s₁ y w).across 0 = a 0 := by
    simp only [acrossStage]
    ring
  have e1 : (acrossStage a s₀ s₁ y w).across 1 = a 1 := by
    simp only [acrossStage]
    ring
  have hx : ∀ p, ∃ x ∈ Ioo (0 : ℝ) 1, (acrossStage a s₀ s₁ y w).across x = y p := fun p => by
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo zero_le_one hcont.continuous.continuousOn
      (show y p ∈ Ioo _ _ by rw [e0, e1]; exact hy p)
    exact ⟨x, hx, hx'⟩
  choose x hx hxy using hx
  have hlt : ∀ p q, y p < y q → x p < x q := fun p q h => by
    rw [← hxy p, ← hxy q] at h
    exact (hmono'.lt_iff_lt (Ioo_subset_Icc_self (hx p)) (Ioo_subset_Icc_self (hx q))).1 h
  exact {
    contDiff_place := fun p => contDiff_const
    contDiff_height := fun p => contDiff_rayHeight _ _ _
    contDiff_across := hcont
    contDiff_half := contDiff_const
    deriv_across_pos := hdpos
    half_pos := fun _ _ => by simp only [acrossStage]; linarith
    across_mem := fun z hz => by
      have h2 := hmono'.monotoneOn (by simp) hz hz.1
      have h3 := hmono'.monotoneOn hz (by simp) hz.2
      rw [e0] at h2
      rw [e1] at h3
      exact ⟨h0.trans_le h2, h3.trans_lt h1⟩
    half_lt := fun _ _ => by simp only [acrossStage]; constructor <;> linarith
    deriv_height_pos := fun p s _ => by
      simp only [acrossStage, (hasDerivAt_rayHeight s₀ s₁ p s).deriv]
      split_ifs <;> linarith
    place_mem := fun p _ _ => ⟨h0.trans (hy p).1, (hy p).2.trans h1⟩
    height_free := fun p => (rayHeight_level s₀ s₁ p).1
    height_side := fun p s hs => by
      simp only [acrossStage, rayHeight]
      rcases p with j | j
      · simp [side, outward]
        nlinarith [hs.1, hs.2]
      · simp [side, outward]
        nlinarith [hs.1, hs.2]
    eq_of_curve_eq := fun p p' hpp s _ s' _ he _ => by
      rcases p with j | j <;> rcases p' with j' | j'
      · exact congrArg _ (hX.injective he)
      · simp [side] at hpp
      · simp [side] at hpp
      · exact congrArg _ (hY.injective he)
    exists_attached := ⟨x, hx, fun i j hij => hlt _ _ (hX hij), fun i j hij => hlt _ _ (hY hij),
      fun p => ⟨(hxy p).symm, by
        refine (rayHeight_level s₀ s₁ p).2.trans ?_
        rcases p with j | j
        · simp [side, outward, acrossStage]
          ring
        · simp [side, outward, acrossStage]
          ring, by
        have h2 := hdpos (x p) (Ioo_subset_Icc_self (hx p))
        have h3 : deriv (acrossStage a s₀ s₁ y w).half (x p) = 0 := deriv_const _ _
        have h4 : 0 < deriv ((acrossStage a s₀ s₁ y w).height p) (level !(side p)) := by
          simp only [acrossStage, (hasDerivAt_rayHeight s₀ s₁ p _).deriv]
          split_ifs <;> linarith
        rw [h3, mul_zero, mul_zero]
        exact mul_pos h4 h2⟩⟩
    eq_level := fun p s hs z hz _ h => by
      simp only [acrossStage, rayHeight] at h
      obtain ⟨h2, h3⟩ := abs_le.1 h
      rcases p with j | j
      · simp only [side, Sum.isRight_inl, Bool.false_eq_true, if_false] at h2 h3
        exact le_antisymm (by simpa [side, level] using hs.2) (by
          simp only [side, Sum.isRight_inl, Bool.not_false, level, if_true]
          nlinarith)
      · simp only [side, Sum.isRight_inr, if_true] at h2 h3
        exact le_antisymm (by
          simp only [side, Sum.isRight_inr, Bool.not_true, level, Bool.false_eq_true, if_false]
          nlinarith) (by simpa [side, level] using hs.1)
    place_free := fun p => by
      rcases p with j | j <;> exact Filter.Eventually.of_forall fun _ => rfl }

end

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A B : Boundary C}

/-- **The value of an upright coupon with vertical legs** is its colour, for every parametrisation
of the width of its square. -/
theorem exists_coupon_across (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha' : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv a x) (h0 : 0 < a 0)
    (h1 : a 1 < 1) (hAy : ∀ x ∈ A.pts, x.1.2 ∈ Ioo (a 0) (a 1))
    (hBy : ∀ x ∈ B.pts, x.1.2 ∈ Ioo (a 0) (a 1)) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁)
    (hs₁ : s₁ < 1) (f : A.evalObj ⟶ B.evalObj) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧
      D.figure = ((straightFigure A B 0 1 s₀ s₁ (Arrow.mk f)).1,
        {(unitSquare.domRestrict fun z => (1 / 2, a z.1, s₀ + z.2 * (s₁ - s₀)), Arrow.mk f)}) := by
  have hw0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hw1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set X := listRow A.colWord
  set Y := listRow B.colWord
  set eA : Fin (ends X).length ≃ Fin A.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord A)
  set eB : Fin (ends Y).length ≃ Fin B.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord B)
  set g : obj X ⟶ obj Y := (rowEval X).inv ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord A)).symm ≫ f ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord B)) ≫ (rowEval Y).hom
  have harr : Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv) = Arrow.mk f :=
    LatticeConjectures.Skein.arrow_mk_rowIso_conj _ _ f
  set y : Leg X Y → ℝ := Sum.elim (fun j => (A.pointList.get (eA j)).1.2)
    fun j => (B.pointList.get (eB j)).1.2
  have hgood : ∀ w ∈ Icc (0 : ℝ) 1, (acrossStage a s₀ s₁ y w).IsGood (fun j => y (Sum.inl j))
      fun j => y (Sum.inr j) := fun w hw => isGood_acrossStage ha ha' h0 h1 (by
        rintro (j | j)
        · exact hAy _ (A.get_pointList_mem _)
        · exact hBy _ (B.get_pointList_mem _))
      (fun i j hij => hA.get_pointList_lt (show eA i < eA j from hij))
      (fun i j hij => hB.get_pointList_lt (show eB i < eB j from hij)) hs₀ hs hs₁ hw
  have hAp := pts_eq_range_rowEnd hA
  have hBp := pts_eq_range_rowEnd hB
  obtain ⟨D₀, hD₀⟩ := (hgood 0 hw0).exists_diagram (A := A) (B := B) g hAp hBp
  obtain ⟨D₁, hD₁⟩ := (hgood 1 hw1).exists_diagram (A := A) (B := B) g hAp hBp
  have e1 : D₀.presentedVal hθ hA hB = D₁.presentedVal hθ hA hB := by
    refine PlaneCoupon.presentedVal_eq_of_family hθ (fun w => acrossStage a s₀ s₁ y w)
      (fun p => contDiff_const) (fun p => (contDiff_rayHeight s₀ s₁ p).comp contDiff_snd) ?_
      contDiff_const contDiff_const hgood g hAp hBp hA hB hD₀ hD₁
    exact ((contDiff_const.sub contDiff_fst).mul (contDiff_const.add
      (contDiff_const.mul contDiff_snd))).add (contDiff_fst.mul (ha.comp contDiff_snd))
  have hrA : ∀ j, rowEnd X j = ((A.pointList.get (eA j)).2.2.1,
      (A.pointList.get (eA j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord A (eA j)]
    exact congrArg _ (Fin.ext rfl)
  have hrB : ∀ j, rowEnd Y j = ((B.pointList.get (eB j)).2.2.1,
      (B.pointList.get (eB j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord B (eB j)]
    exact congrArg _ (Fin.ext rfl)
  have h01 : a 0 < a 1 := strictMonoOn_of_deriv_pos (convex_Icc 0 1) ha.continuous.continuousOn
    (fun x hx => ha' x (interior_subset hx)) hw0 hw1 zero_lt_one
  obtain ⟨E, hE, hEf⟩ := exists_straightCoupon hθ hA hB h0 h01 h1 hAy hBy hs₀ hs hs₁ f
  -- the legs of the drawings
  have hlen : ∀ p : Leg X Y, 0 < if side p then 1 - s₁ else s₀ := fun p => by
    split_ifs <;> linarith
  have hend : ∀ p : Leg X Y, (if side p then 1 - s₁ else s₀) + (if side p then s₁ else 0) =
      if side p then 1 else s₀ := fun p => by
    cases side p <;> simp
  have vertical : ∀ (w : ℝ) (p : Leg X Y) (σ : ℝ) (Z : C),
      curveFigure ((acrossStage a s₀ s₁ y w).curve p) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z =
        curveFigureOn (Icc (if side p then s₁ else 0) (if side p then 1 else s₀))
          (fun z => ((1 / 2 : ℝ), y p, z)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
    intro w p σ Z
    refine LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (hlen p) rfl (hend p)
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_rayHeight s₀ s₁ p)) |>.differentiable
        (n := ∞) (by simp)) (by fun_prop) (fun s _ => ?_) _ _ _
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (if side p then s₁ + (1 - s₁) * s else s₀ * s) =
      (if side p then 1 - s₁ else s₀) * s + if side p then s₁ else 0
    cases side p <;> simp [add_comm]
  have hfig : ∀ (w : ℝ) (D : Diagram A B), D.shape = (acrossStage a s₀ s₁ y w).shape g →
      D.figure = ((straightFigure A B 0 1 s₀ s₁ (Arrow.mk f)).1,
        {(unitSquare.domRestrict (acrossStage a s₀ s₁ y w).square, Arrow.mk f)}) := fun w D hD => by
    rw [PlaneCoupon.figure_of_shape g hD, harr, iSup_sum, straightFigure, iSup_bool_eq,
      sup_comm (⨆ j : _, _)]
    refine Prod.ext (congrArg (fun F : Figure C => F.1 ∪ ∅)
      (congrArg₂ (· ⊔ ·) (Eq.trans (iSup_congr fun j => ?_) eB.iSup_comp)
        (Eq.trans (iSup_congr fun j => ?_) eA.iSup_comp))) ?_
    · simp only [legDir, legCol, hrB j]
      exact vertical w (Sum.inr j) _ _
    · simp only [legDir, legCol, hrA j]
      exact vertical w (Sum.inl j) _ _
    · simp only [Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd, Set.sup_eq_union,
        Set.iSup_eq_iUnion, iUnion_empty, empty_union]
  have hsq : ∀ w, unitSquare.domRestrict (acrossStage a s₀ s₁ y w).square =
      unitSquare.domRestrict fun z => (1 / 2, (1 - w) * (a 0 + (a 1 - a 0) * z.1) + w * a z.1,
        s₀ + z.2 * (s₁ - s₀)) := fun w =>
    congrArg _ (funext fun z => Prod.ext rfl (Prod.ext rfl (by
      simp only [PlaneCoupon.square, acrossStage]
      ring)))
  have hfig₀ : D₀.figure = E.figure := by
    rw [hfig 0 D₀ hD₀, hEf, hsq]
    refine Prod.ext rfl ?_
    simp only [straightFigure, Prod.snd_sup, Prod.snd_iSup, curveFigureOn_snd, Set.sup_eq_union,
      Set.iSup_eq_iUnion, iUnion_empty, empty_union]
    refine congrArg (fun u => ({(unitSquare.domRestrict u, Arrow.mk f)} : Set _))
      (funext fun z => Prod.ext rfl (Prod.ext ?_ rfl))
    simp only
    ring
  refine ⟨D₁, by rw [← e1, Diagram.presentedVal_eq_of_figure_eq hθ hA hB hfig₀, hE], ?_⟩
  rw [hfig 1 D₁ hD₁, hsq]
  simp

end FurtherNotions.RelativeHandlebody

end
