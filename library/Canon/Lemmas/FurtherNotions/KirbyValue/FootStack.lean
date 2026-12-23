/-
A coupon in an upright foot together with a tangle in a shell round it.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootFrames
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# A coupon in an upright foot and a tangle in a shell

The chart of a foot (`KirbyValue.FootChart`) contains the coupon in one half of the cube and a part
of a shell in the other half.  A tangle in the shell is stacked with the coupon.

## Main results

* `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_wholeDiagram`: the coupon alone.
* `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_stackDiagram_top`,
  `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_stackDiagram_bottom`: the coupon below and
  above a tangle.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Metric
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The ribbons of a union of sets of frames. -/
theorem frameFigure_or {C : Type*} {h : ℝ} {X : C} {S S' : Space → Space → Space → Prop} :
    (frameFigure h X fun p τ ν => S p τ ν ∨ S' p τ ν) =
      frameFigure h X S ∪ frameFigure h X S' := by
  ext z
  constructor
  · rintro ⟨p, τ, ν, hS | hS, hz⟩
    · exact Or.inl ⟨p, τ, ν, hS, hz⟩
    · exact Or.inr ⟨p, τ, ν, hS, hz⟩
  · rintro (⟨p, τ, ν, hS, hz⟩ | ⟨p, τ, ν, hS, hz⟩)
    · exact ⟨p, τ, ν, Or.inl hS, hz⟩
    · exact ⟨p, τ, ν, Or.inr hS, hz⟩

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : C} {A B P : Boundary C} {φ : AttachingMap} {e top : Bool} {r c a b : ℝ} {k l : ℝ → ℝ}

/-- The smaller radius of the shell. -/
theorem IsFootProfile.radius_le (h : IsFootProfile top c a b k l) : a ≤ b := by
  obtain ⟨u, v, h1, -⟩ := h.exists_isCouponProfile
  obtain ⟨δ, hδ, h2⟩ := h.exists_radius
  have ha := h1.radius_pos.trans (h.mem.1.trans h.mem.2)
  have hl := level_mem_Icc top
  have hl' := level_mem_Icc !top
  have h3 := (h.le ((level top + level !top) / 2) ⟨by linarith [hl.1, hl'.1],
    by linarith [hl.2, hl'.2]⟩).1
  rw [(h2 (level !top) ⟨by linarith [hl'.1], by linarith [hl'.2]⟩).1] at h3
  refine (Eq.le ?_).trans h3
  cases top
  · exact (boxRadius_one b ha).symm
  · exact (boxRadius_zero ha b).symm

/-- The half of the chart that lies over a shell carries a tangle to this shell. -/
theorem IsFootProfile.map_squeeze (h : IsFootProfile top c a b k l) (hb : b < 2)
    (hφ : IsUprightFoot φ e r) (H : ℝ) (T : Diagram A B) :
    T.figure.map (footCube H (φ e 0) r k l ∘ squeeze top) =
      T.figure.map (toCube H ∘ footShell φ e top a b) := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_eq_shellBox
  obtain ⟨δ', hδ', h2⟩ := h.exists_radius
  have hl := level_mem_Icc top
  have key : ∀ q ∈ T.support, footCube H (φ e 0) r k l ∘ squeeze top =ᶠ[𝓝 q]
      toCube H ∘ footShell φ e top a b := fun q hq => by
    have h3 := (T.mem_openSquare_and_mem_Icc_of_mem_support hq).2
    have h4 : ‖shellBox top a b q‖ < 2 := by
      rw [norm_shellBox, ← (h2 q.2.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩).1]
      exact (h.le _ ⟨by linarith [h3.1, hl.1], by linarith [h3.2, hl.2]⟩).1.trans_lt hb
    filter_upwards [footShell_eventuallyEq hφ h4,
      (continuous_snd.snd.continuousAt (x := q)).preimage_mem_nhds
        (Ioo_mem_nhds (a := -δ) (b := 1 + δ) (by linarith [h3.1]) (by linarith [h3.2]))]
      with q' h5 h6
    rw [Function.comp_apply, Function.comp_apply, h5, footCube, h1 q' h6]
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · have h3 := key _ (T.fst_mem_support_of_mem_figure hz)
    rw [h3.fderiv_eq, h3.self_of_nhds]
  · exact Prod.ext (funext fun q => (key _ (T.apply_mem_support_of_mem_figure hw q)).self_of_nhds)
      rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The coupon in the whole chart**, with radial legs up to the boundary of the chart. -/
theorem IsFootProfile.exists_wholeDiagram (h : IsFootProfile top c a b k l) (hb : b ≤ 2)
    (hφ : IsUprightFoot φ e r) (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hX : ∀ d : Bool, ∀ x ∈ (if d then B else A).pts, x.2.2.1 = X ∧
      x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (d = !top → x.1.2 = 1 / 2))
    (f : A.evalObj ⟶ B.evalObj) (H : ℝ) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧
      D.figure.map (footCube H (φ e 0) r k l) =
        (frameFigure H X fun p τ ν => ∃ d : Bool,
          IsRadialLeg φ e d (endPlaces X (if d then B else A))
            (Icc c (if d = top then b else outward (!top) * l (level !top))) p τ ν,
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare c e q)), Arrow.mk f)}) := by
  obtain ⟨u, v, h1, -⟩ := h.exists_isCouponProfile
  obtain ⟨δ, hδ, h2⟩ := h.exists_radius
  have h3 := h.mem
  have hl := level_mem_Icc top
  have h4 : ∀ᶠ t in 𝓝 (level top), radiusRatio k l top t = 1 := by
    have h5 : ContinuousAt (fun t => 2 * t - level top) (level top) := by fun_prop
    filter_upwards [h5.preimage_mem_nhds (Ioo_mem_nhds (a := -δ) (b := 1 + δ)
      (by linarith [hl.1]) (by linarith [hl.2]))] with t ht
    have h6 := (h2 _ ht).2
    rw [add_sub_cancel, mul_div_cancel_left₀ t two_ne_zero] at h6
    rw [radiusRatio, h6, ← mul_assoc, outward_mul_self, one_mul, div_self (h1.pos _).ne']
  obtain ⟨D, hD, hD'⟩ := h1.exists_diagram hθ hA hB (fun d x hx => ⟨(hX d x hx).2.1, by
    rcases eq_or_ne d top with rfl | hd
    · exact Or.inr h4
    · exact Or.inl ((hX d x hx).2.2 (Bool.eq_not_of_ne hd))⟩) f H (φ e 0) hφ.1
  have hb0 : 0 < b := by
    have h5 := h2 (level top) ⟨by linarith [hl.1], by linarith [hl.2]⟩
    exact (h1.pos (level top)).trans_le (h.le _ hl).1
  have h5 : (fun d => outward d * l (level d)) =
      fun d => if d = top then b else outward (!top) * l (level !top) := by
    funext d
    rcases eq_or_ne d top with rfl | hd
    · have h6 := h2 (level d) ⟨by linarith [hl.1], by linarith [hl.2]⟩
      rw [add_self_div_two] at h6
      rw [if_pos rfl, h6.2, ← mul_assoc, outward_mul_self, one_mul, h6.1]
      cases d
      · exact boxRadius_zero hb0 a
      · exact boxRadius_one a hb0
    · obtain rfl := Bool.eq_not_of_ne hd
      rw [if_neg hd]
  rw [h5] at hD'
  have h6 : outward (!top) * l (level !top) ≤ 2 := by
    have h7 := (h.le _ (level_mem_Icc !top)).2.trans hb
    refine ((le_abs_self _).trans_eq ?_).trans h7
    cases top <;> simp [outward]
  refine ⟨D, hD, hD'.trans (footFigure_eq hφ hA hB (fun d x hx => (hX d x hx).1)
    ⟨h1.radius_pos.le, h3.1.le.trans h6⟩ fun d => ?_)⟩
  split_ifs
  · exact hb
  · exact h6

/-- **The coupon below a tangle** in the shell. -/
theorem IsFootProfile.exists_stackDiagram_top (h : IsFootProfile true c a b k l) (hb : b < 2)
    (hφ : IsUprightFoot φ e r) (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hP : P.IsCentred)
    (hXA : ∀ x ∈ A.pts, x.2.2.1 = X ∧ x.1.2 = 1 / 2)
    (hXP : ∀ x ∈ P.pts, x.2.2.1 = X ∧ x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (f : A.evalObj ⟶ P.evalObj) (H : ℝ) (T : Diagram P B) {S : Space → Space → Space → Prop}
    (hT : T.figure.map (toCube H ∘ footShell φ e true a b) = (frameFigure H X S, ∅)) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ≫ T.presentedVal hθ hP hB ∧
      D.figure.map (footCube H (φ e 0) r k l) =
        (frameFigure H X fun p τ ν => (∃ d : Bool,
          IsRadialLeg φ e d (endPlaces X (if d then P else A))
            (Icc c (if d = true then a else outward false * l (level false))) p τ ν) ∨ S p τ ν,
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare c e q)), Arrow.mk f)}) := by
  have ha := h.radius_le.trans hb.le
  obtain ⟨F, hF, hF'⟩ := h.exists_footDiagram ha hφ hθ hA hP (fun d x hx => by
    cases d
    · exact ⟨(hXA x hx).1, by rw [(hXA x hx).2]; norm_num, fun _ => (hXA x hx).2⟩
    · exact ⟨(hXP x hx).1, (hXP x hx).2, fun h => by simp at h⟩) f H
  obtain ⟨D, hD⟩ := F.exists_isStack T
  obtain ⟨u, v, h1, -⟩ := h.exists_isCouponProfile
  have hc := (h1.contDiff_footCube H (φ e 0) r).differentiable (by simp)
  refine ⟨D, by rw [hD.presentedVal_eq hθ hA hP hB, hF], ?_⟩
  rw [show D.figure = F.figure.map (squeeze false) ⊔ T.figure.map (squeeze true) from
    Prod.ext hD.1 hD.2, Figure.map_sup,
    Figure.map_map ((contDiff_squeeze false).differentiable (by simp)) hc,
    Figure.map_map ((contDiff_squeeze true).differentiable (by simp)) hc,
    h.map_squeeze hb hφ, hT, frameFigure_or]
  refine (congrArg (· ⊔ _) hF').trans ?_
  exact Prod.ext rfl (union_empty _)

/-- **The coupon above a tangle** in the shell. -/
theorem IsFootProfile.exists_stackDiagram_bottom (h : IsFootProfile false c a b k l) (hb : b < 2)
    (hφ : IsUprightFoot φ e r) (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hP : P.IsCentred)
    (hXB : ∀ x ∈ B.pts, x.2.2.1 = X ∧ x.1.2 = 1 / 2)
    (hXP : ∀ x ∈ P.pts, x.2.2.1 = X ∧ x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (f : P.evalObj ⟶ B.evalObj) (H : ℝ) (T : Diagram A P) {S : Space → Space → Space → Prop}
    (hT : T.figure.map (toCube H ∘ footShell φ e false a b) = (frameFigure H X S, ∅)) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = T.presentedVal hθ hA hP ≫ f ∧
      D.figure.map (footCube H (φ e 0) r k l) =
        (frameFigure H X fun p τ ν => (∃ d : Bool,
          IsRadialLeg φ e d (endPlaces X (if d then B else P))
            (Icc c (if d = false then a else outward true * l (level true))) p τ ν) ∨ S p τ ν,
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare c e q)), Arrow.mk f)}) := by
  have ha := h.radius_le.trans hb.le
  obtain ⟨F, hF, hF'⟩ := h.exists_footDiagram ha hφ hθ hP hB (fun d x hx => by
    cases d
    · exact ⟨(hXP x hx).1, (hXP x hx).2, fun h => by simp at h⟩
    · exact ⟨(hXB x hx).1, by rw [(hXB x hx).2]; norm_num, fun _ => (hXB x hx).2⟩) f H
  obtain ⟨D, hD⟩ := T.exists_isStack F
  obtain ⟨u, v, h1, -⟩ := h.exists_isCouponProfile
  have hc := (h1.contDiff_footCube H (φ e 0) r).differentiable (by simp)
  refine ⟨D, by rw [hD.presentedVal_eq hθ hA hP hB, hF], ?_⟩
  rw [show D.figure = F.figure.map (squeeze true) ⊔ T.figure.map (squeeze false) from
    Prod.ext (hD.1.trans (union_comm _ _)) (hD.2.trans (union_comm _ _)), Figure.map_sup,
    Figure.map_map ((contDiff_squeeze true).differentiable (by simp)) hc,
    Figure.map_map ((contDiff_squeeze false).differentiable (by simp)) hc,
    h.map_squeeze hb hφ, hT, frameFigure_or]
  refine (congrArg (· ⊔ _) hF').trans ?_
  exact Prod.ext rfl (union_empty _)

end FurtherNotions.RelativeHandlebody

end
