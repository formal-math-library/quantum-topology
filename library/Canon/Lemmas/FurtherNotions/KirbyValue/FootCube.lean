/-
The value of a coupon in a foot with radial legs.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootLegs
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Closed.CouponLevel

/-!
# The value of a coupon with radial legs

In the picture of a framed link that runs over 1-handles the coupon in a foot has radial legs.  The
chart of the foot (`KirbyValue.FootChart`) carries a ribbon graph in the cube to this coupon with
its legs, and the value of this ribbon graph is the colour of the coupon.

## Main definitions

* `FurtherNotions.RelativeHandlebody.footFigure`: the coupon and its legs.

## Main results

* `FurtherNotions.RelativeHandlebody.IsCouponProfile.exists_diagram`: the ribbon graph.
* `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_diagram`: the ribbon graph in one half of the
  cube, when the other half is a part of a shell.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB FurtherNotions.KirbyStack
open ShortProofs.SurgeryHQFT (straightFigure pts_eq_range_rowEnd exists_straightCoupon)
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {C : Type u₀} [Category.{v₀} C]

/-- **A coupon of radius `c` and colour `a`** round the point `p`, in units of length `r`, with
radial legs that belong to the points of the boundaries `A`, below, and `B`, above, and reach up to
the distance `b`. -/
def footFigure (h : ℝ) (p : Space) (r c : ℝ) (b : Bool → ℝ) (A B : Boundary C) (a : Arrow C) :
    Figure C :=
  (⨆ top : Bool, ⨆ j, rayFigure h p r
      (boxDirection top (1 / 2, ((if top then B else A).pointList.get j).1.2)) (Icc c (b top))
      (outward top * outward ((if top then B else A).pointList.get j).2.2.2)
      ((if top then B else A).pointList.get j).2.2.1) ⊔
    (∅, {(unitSquare.domRestrict fun q => toCube h (p + r • couponSquare c false q), a)})

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A B : Boundary C} {k l : ℝ → ℝ} {c u v : ℝ}

/-- **The value of a coupon with radial legs** is its colour. -/
theorem IsCouponProfile.exists_diagram (h : IsCouponProfile c u v k l) (hθ : TensorCat.IsRibbon θ)
    (hA : A.IsCentred) (hB : B.IsCentred) (hAB : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
      a.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧
        (a.1.2 = 1 / 2 ∨ ∀ᶠ t in 𝓝 (level top), radiusRatio k l top t = 1))
    (f : A.evalObj ⟶ B.evalObj) (H : ℝ) (p : Space) {r : ℝ} (hr : 0 < r) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧ D.figure.map (footCube H p r k l) =
      footFigure H p r c (fun top => outward top * l (level top)) A B (Arrow.mk f) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set X := listRow A.colWord with hX
  set Y := listRow B.colWord with hY
  set eA : Fin (ends X).length ≃ Fin A.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord A) with heA
  set eB : Fin (ends Y).length ≃ Fin B.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord B) with heB
  set g : obj X ⟶ obj Y := (rowEval X).inv ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord A)).symm ≫ f ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord B)) ≫ (rowEval Y).hom with hg
  have harr : Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv) = Arrow.mk f :=
    LatticeConjectures.Skein.arrow_mk_rowIso_conj _ _ f
  set y : Leg X Y → ℝ := Sum.elim (fun j => (A.pointList.get (eA j)).1.2)
    fun j => (B.pointList.get (eB j)).1.2 with hy
  have hends : IsFootEnds k l y :=
    { mem := by
        rintro (j | j)
        · exact (hAB false _ (A.get_pointList_mem _)).1
        · exact (hAB true _ (B.get_pointList_mem _)).1
      strictMono_inl := fun i j hij => hA.get_pointList_lt (show eA i < eA j from hij)
      strictMono_inr := fun i j hij => hB.get_pointList_lt (show eB i < eB j from hij)
      eventually_eq := by
        rintro (j | j)
        · exact (hAB false _ (A.get_pointList_mem _)).2
        · exact (hAB true _ (B.get_pointList_mem _)).2 }
  have hAp := pts_eq_range_rowEnd hA
  have hBp := pts_eq_range_rowEnd hB
  obtain ⟨D₀, hD₀⟩ := (hends.isGood_footStage h h0).exists_diagram (A := A) (B := B) g hAp hBp
  obtain ⟨D₁, hD₁⟩ := (hends.isGood_footStage h h1).exists_diagram (A := A) (B := B) g hAp hBp
  have e1 : D₀.presentedVal hθ hA hB = D₁.presentedVal hθ hA hB := by
    refine PlaneCoupon.presentedVal_eq_of_family hθ (fun w => footStage k l u v y w)
      (fun p => ?_) (fun p => ?_) ?_ contDiff_const contDiff_const
      (fun w hw => hends.isGood_footStage h hw) g hAp hBp hA hB hD₀ hD₁
    · exact ((contDiff_const.sub contDiff_fst).mul (contDiff_const.add (contDiff_const.mul
        ((h.contDiff_radiusRatio _).comp ((contDiff_rayHeight u v p).comp contDiff_snd))))).add
          (contDiff_fst.mul contDiff_const)
    · exact (contDiff_rayHeight u v p).comp contDiff_snd
    · exact ((contDiff_const.sub contDiff_fst).mul (contDiff_const.add
        ((contDiff_slope.comp contDiff_snd).div_const 4))).add
          (contDiff_fst.mul (contDiff_const.add (contDiff_snd.div_const 2)))
  have hrA : ∀ j, rowEnd X j = ((A.pointList.get (eA j)).2.2.1,
      (A.pointList.get (eA j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord A (eA j)]
    exact congrArg _ (Fin.ext rfl)
  have hrB : ∀ j, rowEnd Y j = ((B.pointList.get (eB j)).2.2.1,
      (B.pointList.get (eB j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord B (eB j)]
    exact congrArg _ (Fin.ext rfl)
  obtain ⟨E, hE, hEf⟩ := exists_straightCoupon hθ hA hB (lo := 1 / 4) (hi := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (fun a ha => (hAB false a ha).1)
    (fun a ha => (hAB true a ha).1) h.zero_lt h.lt h.lt_one f
  -- the legs of the two drawings
  have hlen : ∀ p : Leg X Y, 0 < if side p then 1 - v else u := fun p => by
    have := h.zero_lt
    have := h.lt_one
    split_ifs <;> linarith
  have hend : ∀ p : Leg X Y, (if side p then 1 - v else u) + (if side p then v else 0) =
      if side p then 1 else u := fun p => by
    cases side p <;> simp
  have hheight : ∀ (p : Leg X Y) (s : ℝ), rayHeight u v p s =
      (if side p then 1 - v else u) * s + if side p then v else 0 := fun p s => by
    rw [rayHeight]
    cases side p <;> simp [add_comm]
  have hcurve : ∀ {w : ℝ} (_ : w ∈ Icc (0 : ℝ) 1) (p : Leg X Y),
      Differentiable ℝ ((footStage k l u v y w).curve p) := fun hw p =>
    (contDiff_const.prodMk (((hends.isGood_footStage h hw).contDiff_place p).prodMk
      ((hends.isGood_footStage h hw).contDiff_height p))).differentiable (n := ∞) (by simp)
  have vertical : ∀ (p : Leg X Y) (σ : ℝ) (Z : C),
      curveFigure ((footStage k l u v y 1).curve p) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z =
        curveFigureOn (Icc (if side p then v else 0) (if side p then 1 else u))
          (fun z => ((1 / 2 : ℝ), y p, z)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
    intro p σ Z
    refine LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (hlen p) rfl (hend p)
      (hcurve h1 p) (by fun_prop) (fun s _ => ?_) _ _ _
    rw [← hheight, PlaneCoupon.curve]
    simp [footStage]
  have radial : ∀ (p : Leg X Y) (σ : ℝ) (Z : C),
      curveFigure ((footStage k l u v y 0).curve p) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z =
        curveFigureOn (Icc (if side p then v else 0) (if side p then 1 else u))
          (rayPoint k l (side p) (y p)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
    intro p σ Z
    refine LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (hlen p) rfl (hend p)
      (hcurve h0 p) (h.differentiable_rayPoint _ _) (fun s _ => ?_) _ _ _
    rw [← hheight, PlaneCoupon.curve]
    simp [footStage, rayPoint]
  have hfig₁ : D₁.figure = E.figure := by
    rw [PlaneCoupon.figure_of_shape g hD₁, hEf, straightFigure, harr, iSup_sum, iSup_bool_eq,
      sup_comm (⨆ j : _, _)]
    refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
    · refine Eq.trans ?_ eB.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrB j]
      exact vertical (Sum.inr j) _ _
    · refine Eq.trans ?_ eA.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrA j]
      exact vertical (Sum.inl j) _ _
    · refine congrArg (fun w => ((∅ : Set _), ({(unitSquare.domRestrict w, Arrow.mk f)} : Set _)))
        (funext fun z => ?_)
      simp only [PlaneCoupon.square, footStage]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp
        ring
      · simp
        ring
  refine ⟨D₀, by rw [e1, Diagram.presentedVal_eq_of_figure_eq hθ hA hB hfig₁, hE], ?_⟩
  have hleg : ∀ (q : Leg X Y) (σ : ℝ) (Z : C),
      (curveFigure ((footStage k l u v y 0).curve q) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        σ Z).map (footCube H p r k l) = rayFigure H p r (boxDirection (side q) (1 / 2, y q))
          (Icc c (outward (side q) * l (level (side q)))) (outward (side q) * σ) Z := by
    intro q σ Z
    rw [radial, h.map_rayPoint H p hr, h.image_legRadius
      ((hends.eventually_eq q).imp_right fun h2 => h2.self_of_nhds)]
  rw [PlaneCoupon.figure_of_shape g hD₀, footFigure, harr, Figure.map_sup, Figure.map_iSup,
    iSup_sum, iSup_bool_eq, sup_comm (⨆ j : _, _)]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
  · refine Eq.trans ?_ eB.iSup_comp
    refine iSup_congr fun j => ?_
    simp only [legDir, legCol, hrB j]
    exact hleg (Sum.inr j) _ _
  · refine Eq.trans ?_ eA.iSup_comp
    refine iSup_congr fun j => ?_
    simp only [legDir, legCol, hrA j]
    exact hleg (Sum.inl j) _ _
  · rw [Figure.map, image_empty, image_singleton]
    refine congrArg (fun w => ((∅ : Set _), ({(w, Arrow.mk f)} : Set _))) (funext fun z => ?_)
    exact h.footCube_square H p r y z.2

/-- **The half of the chart that contains the coupon.**  The legs on the side `top` reach up to the
shell, and on the other side there is at most a vertical leg. -/
theorem IsFootProfile.exists_diagram {top : Bool} {a b : ℝ} (h : IsFootProfile top c a b k l)
    (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hAB : ∀ e : Bool, ∀ x ∈ (if e then B else A).pts,
      x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (e = !top → x.1.2 = 1 / 2))
    (f : A.evalObj ⟶ B.evalObj) (H : ℝ) (p : Space) {r : ℝ} (hr : 0 < r) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧
      D.figure.map (footCube H p r k l ∘ squeeze !top) = footFigure H p r c
        (fun e => if e = top then a else outward (!top) * l (level !top)) A B (Arrow.mk f) := by
  obtain ⟨u, v, h1, h2, h3⟩ := h.exists_isCouponProfile
  obtain ⟨δ, hδ, h4⟩ := h.exists_radius
  have hl := level_mem_Icc (!top)
  have e1 : ∀ t, (level top + (t + (level (!top) - level top))) / 2 = (level (!top) + t) / 2 :=
    fun t => by ring
  have h5 : ∀ᶠ t in 𝓝 (level top), radiusRatio (fun t => k ((level (!top) + t) / 2))
      (fun t => l ((level (!top) + t) / 2)) top t = 1 := by
    have h6 : ContinuousAt (fun t => t + (level (!top) - level top)) (level top) := by fun_prop
    filter_upwards [h6.preimage_mem_nhds (Ioo_mem_nhds (a := -δ) (b := 1 + δ)
      (by linarith [hl.1]) (by linarith [hl.2]))] with t ht
    have h7 := (h4 _ ht).2
    rw [e1] at h7
    rw [radiusRatio, h7, ← mul_assoc, outward_mul_self, one_mul, div_self (h1.pos _).ne']
  obtain ⟨D, hD, hD'⟩ := (h1.half h2 h3).exists_diagram hθ hA hB (fun e x hx => ⟨(hAB e x hx).1, by
    rcases eq_or_ne e top with rfl | he
    · exact Or.inr h5
    · exact Or.inl ((hAB e x hx).2 (Bool.eq_not_of_ne he))⟩) f H p hr
  refine ⟨D, hD, hD'.trans ?_⟩
  congr 1
  funext e
  rcases eq_or_ne e top with rfl | he
  · have h6 := h4 (level !e) ⟨by linarith [hl.1], by linarith [hl.2]⟩
    have h7 : 0 < a := h1.radius_pos.trans (h.mem.1.trans h.mem.2)
    rw [if_pos rfl, add_comm (level !e), h6.2, ← mul_assoc, outward_mul_self, one_mul, h6.1]
    cases e
    · exact boxRadius_one b h7
    · exact boxRadius_zero h7 b
  · obtain rfl := Bool.eq_not_of_ne he
    rw [if_neg he, add_self_div_two]

end FurtherNotions.RelativeHandlebody

end
