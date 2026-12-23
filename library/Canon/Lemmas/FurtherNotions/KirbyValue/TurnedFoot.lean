/-
The lower leg of the coupon in a foot is turned up.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Exists
import Canon.Lemmas.FurtherNotions.KirbyRoute.Stage
import Canon.Lemmas.FurtherNotions.KirbyValue.AxisCoupon
import Canon.Lemmas.FurtherNotions.KirbyValue.FootStack
import Canon.Lemmas.FurtherNotions.KirbyValue.HookFrames
import Canon.Lemmas.FurtherNotions.KirbyValue.HookPlug

/-!
# A lower leg turned up

In the picture of a framed link over 1-handles the coupon in a foot has one leg below and one leg
above.  The lower leg may be turned round the coupon to its upper side, if the coupon is replaced by
the one of two legs above; the value of the picture does not change.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHookAngle.exists_replaced`: a coupon with two vertical legs is
  replaced by one with a turned leg, in any ribbon category.
* `FurtherNotions.RelativeHandlebody.IsUprightFoot.exists_turned`: the replacement for the coupons of
  the feet.
-/

open CategoryTheory MonoidalCategory Set Function Metric RibbonGraphB
open ShortProofs.SurgeryHQFT (straightFigure)
open FurtherNotions.KirbyPlug (KirbyFeet plug Enlargement.isRibbon_twistIso)
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {C : Type u₀} [Category.{v₀} C] {φ : AttachingMap} {e : Bool} {r₀ H : ℝ} {β : ℝ → ℝ}
  {μ : ℝ} {d : Bool → Bool}

/-- **The coupon with two vertical legs**, in the ball of an upright foot. -/
theorem map_footBox_straightFigure (hφ : IsUprightFoot φ e r₀) (H : ℝ) {X : C} {A B : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d false)})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d true)}) (a : Arrow C) :
    ((straightFigure A B 0 1 (41 / 282) (241 / 282) a).map (footBox H (φ e 0) r₀)).1 =
      frameFigure H X (IsCrossFrame φ e d (Icc 1 (141 / 100))) := by
  have hpt : ∀ (top : Bool) (j : Fin (if top then B else A).pointList.length),
      (if top then B else A).pointList.get j = ((1 / 2, 1 / 2), (1, 0), X, d top) := fun top j => by
    have h1 := (if top then B else A).get_pointList_mem j
    cases top
    · exact mem_singleton_iff.1 (hA ▸ h1)
    · exact mem_singleton_iff.1 (hB ▸ h1)
  have hj : ∀ top : Bool, Nonempty (Fin (if top then B else A).pointList.length) := fun top => by
    have h1 : ((1 / 2, 1 / 2), (1, 0), X, d top) ∈ (if top then B else A).pts := by
      cases top
      · exact hA ▸ rfl
      · exact hB ▸ rfl
    obtain ⟨j, -⟩ := List.get_of_mem ((if top then B else A).mem_pointList.2 h1)
    exact ⟨j⟩
  have h2 : ∀ top : Bool, ((curveFigureOn (Icc (if top then 241 / 282 else 0)
      (if top then 1 else 41 / 282)) (fun s => ((1 / 2 : ℝ), (1 / 2 : ℝ), s))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (d top)) X).map
          (footBox H (φ e 0) r₀)).1 = frameFigure H X fun p τ ν => ∃ x ∈ Icc (1 : ℝ) (141 / 100),
            p = φ e (EuclideanSpace.single 2 (outward top * x)) ∧
              τ = EuclideanSpace.single 2 (outward (d top)) ∧
                ν = EuclideanSpace.single 1 (-1) := fun top => by
    have hv : ∀ a : ℝ, (EuclideanSpace.single 2 a : Space) = a • EuclideanSpace.single 2 1 :=
      fun a => by
        ext j
        simp
    have hd : ∀ s : ℝ, deriv (fun s : ℝ => footBoxPoint (1 / 2, 1 / 2, s)) s =
        (141 / 50 : ℝ) • EuclideanSpace.single 2 1 := fun s => by
      have h3 := ((((hasDerivAt_id s).const_mul 2).sub_const 1).const_mul (141 / 100)).smul_const
        (EuclideanSpace.single 2 1 : Space)
      refine (h3.congr_of_eventuallyEq (.of_forall fun s =>
        (footBoxPoint_middle s).trans (hv _))).deriv.trans ?_
      norm_num
    rw [map_footBox_curve (γ := fun s => (1 / 2, s)) hφ (by fun_prop) fun s hs => by
      have h3 : s ∈ Icc (0 : ℝ) 1 := by
        cases top
        · exact ⟨hs.1, hs.2.trans (by norm_num)⟩
        · exact ⟨le_trans (by norm_num) hs.1, hs.2⟩
      rw [footBoxPoint_middle, PiLp.norm_single, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h3.1, h3.2]]
    have ho := outward_mul_self top
    refine (frameFigure_subset ?_).antisymm (frameFigure_subset ?_)
    · rintro _ _ _ ⟨s, hs, rfl, rfl, rfl⟩
      refine ⟨50 / 141, by norm_num, 1, one_pos, 0, outward top * (141 / 100 * (2 * s - 1)), ?_, ?_,
        ?_, by simp⟩
      · cases top
        · simp only [Bool.false_eq_true, if_false] at hs
          constructor <;> simp only [outward] <;> norm_num <;> linarith [hs.1, hs.2]
        · simp only [if_true] at hs
          constructor <;> simp only [outward] <;> norm_num <;> linarith [hs.1, hs.2]
      · rw [footBoxPoint_middle, mirror_single_two, ← mul_assoc, ho, one_mul]
      · rw [hd, hv (outward _)]
        match_scalars
        ring
    · rintro _ _ _ ⟨x, hx, rfl, rfl, rfl⟩
      refine ⟨141 / 50, by norm_num, 1, one_pos, 0, 1 / 2 + 50 / 141 * (outward top * x), ?_, ?_,
        ?_, by simp⟩
      · cases top
        · simp only [Bool.false_eq_true, if_false, outward]
          constructor <;> linarith [hx.1, hx.2]
        · simp only [if_true, outward]
          constructor <;> linarith [hx.1, hx.2]
      · rw [footBoxPoint_middle, mirror_single_two]
        congr 2
        ring
      · rw [hd, hv (outward _)]
        match_scalars
        ring
  have h3 : (straightFigure A B 0 1 (41 / 282) (241 / 282) a).1 = ⋃ top : Bool,
      (curveFigureOn (Icc (if top then 241 / 282 else 0) (if top then 1 else 41 / 282))
        (fun s => ((1 / 2 : ℝ), (1 / 2 : ℝ), s)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (outward (d top)) X).1 := by
    simp only [straightFigure, hpt, Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union,
      Set.iSup_eq_iUnion, union_empty]
    refine iUnion_congr fun top => ?_
    have := hj top
    exact iUnion_const _
  show _ '' (straightFigure A B 0 1 (41 / 282) (241 / 282) a).1 = _
  rw [h3, image_iUnion]
  refine (iUnion_congr h2).trans (Set.ext fun z => mem_iUnion.trans ?_)
  constructor
  · rintro ⟨top, p, τ, ν, hS, hz⟩
    exact ⟨p, τ, ν, ⟨top, hS⟩, hz⟩
  · rintro ⟨p, τ, ν, ⟨top, hS⟩, hz⟩
    exact ⟨top, p, τ, ν, hS, hz⟩

/-- The width of the coupon in the box. -/
private theorem width_mem {C : Type*} {D : Boundary C} {X : C} {σ : Bool}
    (hD : D.pts = {((1 / 2, 1 / 2), (1, 0), X, σ)}) : ∀ x ∈ D.pts, x.1.2 ∈
      Ioo (1 / 2 + 50 / 141 * Real.sin ((2 * 0 - 1) * (Real.pi / 4)))
        (1 / 2 + 50 / 141 * Real.sin ((2 * 1 - 1) * (Real.pi / 4))) := by
  have h1 : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  intro x hx
  rw [hD] at hx
  obtain rfl := mem_singleton_iff.1 hx
  rw [show (2 * 0 - 1) * (Real.pi / 4) = -(Real.pi / 4) by ring,
    show (2 * 1 - 1) * (Real.pi / 4) = Real.pi / 4 by ring, Real.sin_neg]
  constructor <;> linarith

section

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {X : C} {A B P Q : Boundary C}

/-- **The coupon with two vertical legs** is a ribbon graph in the box, and its value is its
colour. -/
theorem exists_crossDiagram (hθ : TensorCat.IsRibbon θ) (hφ : IsUprightFoot φ e r₀) (H : ℝ)
    (hP : P.IsCentred) (hQ : Q.IsCentred) (hP' : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d false)})
    (hQ' : Q.pts = {((1 / 2, 1 / 2), (1, 0), X, d true)}) (f : P.evalObj ⟶ Q.evalObj) :
    ∃ E : Diagram P Q, E.presentedVal hθ hP hQ = f ∧ E.figure.map (footBox H (φ e 0) r₀) =
      (frameFigure H X (IsCrossFrame φ e d (Icc 1 (141 / 100))),
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare 1 e q)), Arrow.mk f)}) := by
  have h1 := Real.sin_le_one ((2 * 1 - 1) * (Real.pi / 4))
  have h2 := Real.neg_one_le_sin ((2 * 0 - 1) * (Real.pi / 4))
  obtain ⟨E, hE, hEf⟩ := exists_coupon_across hθ hP hQ
    (a := fun x => 1 / 2 + 50 / 141 * Real.sin ((2 * x - 1) * (Real.pi / 4))) (by fun_prop)
    (fun x hx => by
      have h5 := (((((hasDerivAt_id x).const_mul 2).sub_const 1).mul_const
        (Real.pi / 4)).sin.const_mul (50 / 141)).const_add (1 / 2)
      have h6 := cos_angle_pos hx
      have h7 := Real.pi_pos
      refine lt_of_lt_of_eq ?_ h5.deriv.symm
      simp only [id]
      positivity)
    (by linarith) (by linarith) (width_mem hP') (width_mem hQ') (s₀ := 41 / 282)
    (s₁ := 241 / 282) (by norm_num) (by norm_num) (by norm_num) f
  refine ⟨E, hE, Prod.ext ?_ ?_⟩
  · show _ '' E.figure.1 = _
    rw [hEf]
    exact map_footBox_straightFigure hφ H hP' hQ' _
  · show _ '' E.figure.2 = _
    rw [hEf, image_singleton]
    refine singleton_eq_singleton_iff.2 (Prod.ext (funext fun q => ?_) rfl)
    have h3 : 41 / 282 + q.1.2 * (241 / 282 - 41 / 282) = 41 / 282 + 100 / 141 * q.1.2 := by ring
    show footBox H (φ e 0) r₀ (1 / 2, 1 / 2 + 50 / 141 * Real.sin ((2 * q.1.1 - 1) * (Real.pi / 4)),
      41 / 282 + q.1.2 * (241 / 282 - 41 / 282)) = _
    rw [h3]
    exact footBox_square hφ H (fun _ => 0) (fun _ => true) q.2

/-- **The contents of a foot replaced.**  A diagram consists in the ball of an upright foot of a
coupon with two vertical legs, whose colour is the value of the coupon with a turned leg. -/
theorem IsHookAngle.exists_replaced (hθ : TensorCat.IsRibbon θ) (hβ : IsHookAngle β μ)
    (hφ : IsUprightFoot φ e r₀) (hH : 0 < H)
    (hmem : ∀ v ∈ closedBall (0 : Space) 2, toCube H (φ e v) ∈ openCube)
    (hA : A.IsCentred) (hB : B.IsCentred) (hP : P.IsCentred) (hQ : Q.IsCentred)
    (hP' : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d false)})
    (hQ' : Q.pts = {((1 / 2, 1 / 2), (1, 0), X, d true)})
    {col : (crownGraph (hookDirection e d)).Colouring C} (hcol : ∀ i : Fin 2, col.ribbon i = X)
    {F : Diagram P Q} (hF : F.shape = (hookCurves β e (hookDirection e d)).shape col)
    (hgood : (hookCurves β e (hookDirection e d)).IsGood col P Q) (T : Diagram A B)
    (h₁ : {z | z ∈ T.figure.1 ∧ z.1 ∈ toCube H '' (φ e '' ball 0 2)} =
      frameFigure H X (IsCrossFrame φ e d (Ico 1 2)))
    (h₂ : {w | w ∈ T.figure.2 ∧ (range w.1 ∩ toCube H '' (φ e '' ball 0 2)).Nonempty} =
      {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare 1 e q)),
        Arrow.mk (F.presentedVal hθ hP hQ))}) :
    ∃ T' : Diagram A B, T'.figure =
      ({z | z ∈ T.figure.1 ∧ z.1 ∉ toCube H '' (φ e '' ball 0 2)} ∪
        frameFigure H X (IsHookFrame φ e β d (Ico 1 2)),
      {w | w ∈ T.figure.2 ∧ Disjoint (range w.1) (toCube H '' (φ e '' ball 0 2))} ∪
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare 1 e q)),
          Arrow.mk (col.coupon (0 : Fin 1)))}) ∧
      T'.presentedVal hθ hA hB = T.presentedVal hθ hA hB := by
  obtain ⟨E, hE, hE'⟩ := exists_crossDiagram hθ hφ H hP hQ hP' hQ' (F.presentedVal hθ hP hQ)
  have hF' := hβ.map_footBox hφ H hcol hF
  generalize hw₀ : (unitSquare.domRestrict fun q => toCube H (φ e (couponSquare 1 e q))) = w₀
    at h₂ hE' hF' ⊢
  set R := toCube H '' (φ e '' ball 0 2) with hR
  set K := footBox H (φ e 0) r₀ '' Icc 0 1 with hK
  have hKR : K ⊆ R := by
    rintro _ ⟨q, hq, rfl⟩
    have h3 := norm_footBoxPoint_lt hq
    exact ⟨_, ⟨mirror e (footBoxPoint q), mem_ball_zero_iff.2 ((norm_mirror e _).trans_lt h3), rfl⟩,
      (footBox_eq hφ H h3.le).symm⟩
  have hw₀K : range w₀ ⊆ K := by
    rintro _ ⟨q, rfl⟩
    rw [← hw₀]
    refine ⟨_, ?_, footBox_square hφ H β (hookDirection e d) q.2⟩
    have h3 := (hgood.square_mem (0 : Fin 1) q q.2)
    exact ⟨⟨by norm_num, h3.1.1.le, h3.2.1.le⟩, by norm_num, h3.1.2.le, h3.2.2.le⟩
  have e1 : ∀ z, z ∈ frameFigure H X (IsCrossFrame φ e d (Ico 1 2)) ↔ z ∈ T.figure.1 ∧ z.1 ∈ R :=
    fun z => (Set.ext_iff.1 h₁ z).symm
  have e2 : ∀ w, w ∈ T.figure.2 ∧ (range w.1 ∩ R).Nonempty ↔
      w = (w₀, Arrow.mk (F.presentedVal hθ hP hQ)) := fun w => Set.ext_iff.1 h₂ w
  have hne : (range w₀).Nonempty := range_nonempty_iff_nonempty.2
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
  have hin : {z | z ∈ T.figure.1 ∧ z.1 ∈ K} = (E.figure.map (footBox H (φ e 0) r₀)).1 ∧
      {w | w ∈ T.figure.2 ∧ (range w.1 ∩ K).Nonempty} =
        (E.figure.map (footBox H (φ e 0) r₀)).2 := by
    rw [hE']
    refine ⟨Eq.trans (Set.ext fun z => ?_) (frameFigure_isCrossFrame hφ hH).1,
      Set.ext fun w => ⟨fun h => (e2 w).1 ⟨h.1, h.2.mono (inter_subset_inter_right _ hKR)⟩, ?_⟩⟩
    · exact ⟨fun h => ⟨(e1 z).2 ⟨h.1, hKR h.2⟩, h.2⟩, fun h => ⟨((e1 z).1 h.1).1, h.2⟩⟩
    · rintro rfl
      exact ⟨((e2 _).2 rfl).1, hne.mono fun x hx => ⟨hx, hw₀K hx⟩⟩
  have hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (fun q => footBox H (φ e 0) r₀ (F.plaque c q)) q (0, 1)).2.2 := by
    rw [← F.ofShape_eq _ hF]
    intro c q hq
    exact fderiv_footBox_square_pos hφ hH β (hookDirection e d) hq
  obtain ⟨T', hT', hv⟩ := CubeReplace.exists_replaced_presentedVal_eq hθ
    (contDiff_footBox H (φ e 0) r₀) (injective_footBox hH _ hφ.1.ne').injOn
    (fun q hq => by
      have h3 := (norm_footBoxPoint_lt hq).le
      rw [footBox_eq hφ H h3]
      exact hmem _ (mem_closedBall_zero_iff.2 ((norm_mirror e _).trans_le h3)))
    (fun q _ => det3_fderiv_footBox_pos hH _ hφ.1 q) hA hB hP hQ T E F hin hup hE
  refine ⟨T', hT'.trans ?_, hv⟩
  rw [hF']
  refine Prod.ext ?_ (congrArg (· ∪ _) (Set.ext fun w => and_congr_right fun hw =>
    ⟨fun h => ?_, fun h => h.mono_right hKR⟩))
  · have e3 : {z | z ∈ T.figure.1 ∧ z.1 ∉ K} = {z | z ∈ T.figure.1 ∧ z.1 ∉ R} ∪
        frameFigure H X (IsCrossFrame φ e d (Ioo (141 / 100) 2)) := by
      rw [← (frameFigure_isCrossFrame hφ hH).2]
      ext z
      constructor
      · intro h
        by_cases hz : z.1 ∈ R
        · exact Or.inr ⟨(e1 z).2 ⟨h.1, hz⟩, h.2⟩
        · exact Or.inl ⟨h.1, hz⟩
      · rintro (h | h)
        · exact ⟨h.1, fun hz => h.2 (hKR hz)⟩
        · exact ⟨((e1 z).1 h.1).1, h.2⟩
    have e4 : IsHookFrame φ e β d (Ico 1 2) = fun p τ ν =>
        IsCrossFrame φ e d (Ioo (141 / 100) 2) p τ ν ∨
          IsHookFrame φ e β d (Icc 1 (141 / 100)) p τ ν := by
      funext p τ ν
      rw [← isHookFrame_iff_isCrossFrame hβ Ioo_subset_Ioi_self]
      refine propext ⟨?_, ?_⟩
      · rintro ⟨x, hx, h⟩
        rcases lt_or_ge (141 / 100) x with h3 | h3
        · exact Or.inl ⟨x, ⟨h3, hx.2⟩, h⟩
        · exact Or.inr ⟨x, ⟨hx.1, h3⟩, h⟩
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · exact ⟨x, ⟨le_trans (by norm_num) hx.1.le, hx.2⟩, h⟩
        · exact ⟨x, ⟨hx.1, hx.2.trans_lt (by norm_num)⟩, h⟩
    rw [e4, frameFigure_or, ← union_assoc, ← e3]
  · by_contra hd
    obtain rfl := (e2 w).1 ⟨hw, not_disjoint_iff_nonempty_inter.1 hd⟩
    exact hne.ne_empty (disjoint_self.1 (h.mono_right hw₀K))

end

attribute [local instance] KirbyValue.rightRigidCategory

/-- **A lower leg is turned up.**  A picture consists in the ball of an upright foot of a 1-handle
of the coupon of this foot with one vertical leg below and one above.  Then the lower leg can be
turned round the coupon to its upper side, and the coupon is replaced by the one with two legs
above. -/
theorem IsUprightFoot.exists_turned {N : ℕ} (j : Fin N) (hφ : IsUprightFoot φ e r₀) (hH : 0 < H)
    (hmem : ∀ v ∈ closedBall (0 : Space) 2, toCube H (φ e v) ∈ openCube) (hβ : IsHookAngle β μ)
    (d : Bool → Bool) {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred)
    (T : Diagram A B)
    (h₁ : {z | z ∈ T.figure.1 ∧ z.1 ∈ toCube H '' (φ e '' ball 0 2)} =
      frameFigure H (KirbyPlug.strands 1) fun p τ ν => ∃ top : Bool, ∃ x ∈ Ico (1 : ℝ) 2,
        p = φ e (EuclideanSpace.single 2 (outward top * x)) ∧
        τ = EuclideanSpace.single 2 (outward (d top)) ∧ ν = EuclideanSpace.single 1 (-1))
    (h₂ : {w | w ∈ T.figure.2 ∧ (range w.1 ∩ toCube H '' (φ e '' ball 0 2)).Nonempty} =
      {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare 1 e q)),
        Arrow.mk (plug j e 1 1))}) :
    ∃ T' : Diagram A B, T'.figure =
      ({z | z ∈ T.figure.1 ∧ z.1 ∉ toCube H '' (φ e '' ball 0 2)} ∪
        frameFigure H (KirbyPlug.strands 1) fun p τ ν => ∃ x ∈ Ico (1 : ℝ) 2,
          ν = EuclideanSpace.single 1 (-1) ∧
          (p = φ e (EuclideanSpace.single 2 x) ∧
            τ = EuclideanSpace.single 2 (outward (d true)) ∨
          p = φ e (turnedLeg β x) ∧ τ = -outward (d false) • mirror e (deriv (turnedLeg β) x)),
      {w | w ∈ T.figure.2 ∧ Disjoint (range w.1) (toCube H '' (φ e '' ball 0 2))} ∪
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare 1 e q)),
          Arrow.mk (plug j e 0 2))}) ∧
      T'.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        T.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have hm : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  let P (σ : Bool) : Boundary (KirbyFeet N) :=
    Boundary.point (1 / 2, 1 / 2) hm (KirbyPlug.strands 1) σ
  have hP : ∀ σ, (P σ).IsCentred := fun σ => by
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  let col : (crownGraph (hookDirection e d)).Colouring (KirbyFeet N) :=
    KirbyRoute.bundleColouring (fun _ => 1) fun _ => plug j e 0 2
  have hc : Arrow.mk (col.coupon (0 : Fin 1)) = Arrow.mk (plug j e 0 2) :=
    KirbyRoute.arrow_mk_coupon_bundleColouring _ _ _
  have hgood : (hookCurves β e (hookDirection e d)).IsGood col (P (d false)) (P (d true)) :=
    hβ.isGood_hookCurves e (fun _ => rfl)
      (by rw [hookDirection, if_pos rfl, Bool.not_not]; rfl)
      (by rw [hookDirection, if_neg (ne_turnedRibbon_iff.2 rfl)]; rfl)
  obtain ⟨F, hF⟩ := hgood.exists_diagram (hP _) (hP _)
  have hv := hβ.arrow_presentedVal j e (fun _ => rfl) hc (hP _) (hP _) hgood hF
  obtain ⟨T', hT', hT'v⟩ := hβ.exists_replaced (Enlargement.isRibbon_twistIso _
    KirbyValue.isRibbon_twist) hφ hH hmem hA hB (hP _) (hP _) rfl rfl (fun _ => rfl) hF hgood T h₁
    (by rw [hv, h₂])
  exact ⟨T', by rw [hT', hc]; rfl, hT'v⟩

end FurtherNotions.RelativeHandlebody

end
