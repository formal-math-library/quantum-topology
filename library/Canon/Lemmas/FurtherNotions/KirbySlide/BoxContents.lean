/-
What stands in the box of a handle slide before and after the slide.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.SlideBox
import Canon.Lemmas.FurtherNotions.KirbyStack.Row
import Canon.Lemmas.FurtherNotions.KirbyValue.ReadValue
import Canon.Lemmas.Skein.SLnCounit.WallTurns

/-!
# The contents of the box of a handle slide

In a box of the picture of a framed link two vertical strands run side by side.  After a handle
slide the first strand turns back at the height of the second one: in the box there are a maximum,
a minimum and a vertical strand.  Both contents have the same value as one coupon.

## Main definitions

* `FurtherNotions.KirbySlide.boxFigure`: the contents of the box before and after the slide.
* `FurtherNotions.KirbySlide.boxArrow`: the colour of the coupon that takes their place.

## Main results

* `FurtherNotions.KirbySlide.exists_boxCoupon`: the contents of the box have the value of the coupon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Skein.SLnCounit (IsTurnCurve)
open ShortProofs.SurgeryHQFT (straightFigure exists_straightCoupon)
open FurtherNotions.KirbyStack (part isCentred_part exists_tensorListAppend_eq)
open scoped ContDiff

universe w v u

noncomputable section

namespace FurtherNotions.KirbySlide

/-- An arc over the places `a` and `b` of the centre line: a minimum for `top = true`, a maximum
for `top = false`. -/
def turnArc (a b : ℝ) (top : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, a + smoothStep (1 / 3) (2 / 3) t * (b - a), level top - outward top * arcHeight t)

/-- The arcs have one turning point. -/
theorem isTurnCurve_turnArc (top : Bool) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IsTurnCurve top ![a, b] (turnArc a b top) := by
  have hm := contDiff_smoothStep (1 / 3) (2 / 3)
  have h1 : ∀ s, deriv (fun t => (turnArc a b top t).2.1) s =
      deriv (smoothStep (1 / 3) (2 / 3)) s * (b - a) := fun s =>
    (((hm.differentiable (by simp) s).hasDerivAt.mul_const (b - a)).const_add a).deriv
  have h2 : ∀ s, deriv (fun t => (turnArc a b top t).2.2) s =
      -(outward top * (1 - 2 * smoothStep (1 / 3) (2 / 3) s -
        (2 * s - 1) * deriv (smoothStep (1 / 3) (2 / 3)) s)) := fun s => by
    have h := ((hasDerivAt_arcHeight s).const_mul (outward top)).const_sub (level top)
    exact h.deriv
  have hq : outward top * outward top = 1 := by cases top <;> simp [outward]
  refine ⟨contDiff_const.prodMk ((contDiff_const.add (hm.mul contDiff_const)).prodMk
    (contDiff_const.sub (contDiff_const.mul contDiff_arcHeight))), ?_, ?_, fun s hs => ?_,
    fun s _ => ?_, ?_⟩
  · constructor
    · simp [turnArc, arcHeight_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    · simp [turnArc, arcHeight_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
  · refine ⟨1 / 3, by norm_num, fun s => ⟨fun h => ⟨rfl, ?_⟩, fun h => ⟨rfl, ?_⟩⟩⟩
    · show a + smoothStep (1 / 3) (2 / 3) s * (b - a) = a
      rw [smoothStep_of_le (by norm_num) h, zero_mul, add_zero]
    · show a + smoothStep (1 / 3) (2 / 3) s * (b - a) = b
      rw [smoothStep_of_ge (by norm_num) (by linarith), one_mul, add_sub_cancel]
  · have h3 := smoothStep_nonneg (1 / 3) (2 / 3) s
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) s
    have h5 := arcHeight_pos hs
    have h6 := arcHeight_le_half s
    refine ⟨⟨⟨by norm_num [turnArc], by norm_num [turnArc]⟩, ?_, ?_⟩, ?_⟩
    · show 0 < a + _
      nlinarith
    · show a + _ < 1
      nlinarith
    · cases top
      · show 0 - -1 * arcHeight s ∈ Ioo (0 : ℝ) 1
        constructor <;> linarith
      · show 1 - 1 * arcHeight s ∈ Ioo (0 : ℝ) 1
        constructor <;> linarith
  · rw [h1]
    exact mul_nonneg (deriv_smoothStep_nonneg (by norm_num) s) (by linarith)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, fun s _ hs => ?_⟩
    · rw [h1]
      exact mul_pos (deriv_smoothStep_pos (by norm_num) ⟨by norm_num, by norm_num⟩) (by linarith)
    · rw [h2, show outward top * ((s - 1 / 2) * -(outward top * (1 - 2 *
        smoothStep (1 / 3) (2 / 3) s - (2 * s - 1) * deriv (smoothStep (1 / 3) (2 / 3)) s))) =
          (outward top * outward top) * ((s - 1 / 2) * (2 * smoothStep (1 / 3) (2 / 3) s - 1) +
            2 * (s - 1 / 2) ^ 2 * deriv (smoothStep (1 / 3) (2 / 3)) s) by ring, hq, one_mul]
      have h3 : 0 ≤ 2 * (s - 1 / 2) ^ 2 * deriv (smoothStep (1 / 3) (2 / 3)) s :=
        mul_nonneg (by positivity) (deriv_smoothStep_nonneg (by norm_num) s)
      rcases lt_or_gt_of_ne hs with h | h
      · have h4 := smoothStep_third_lt_half h
        have h5 : 0 < (s - 1 / 2) * (2 * smoothStep (1 / 3) (2 / 3) s - 1) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith
      · have h4 := half_lt_smoothStep_third h
        have h5 : 0 < (s - 1 / 2) * (2 * smoothStep (1 / 3) (2 / 3) s - 1) :=
          mul_pos (by linarith) (by linarith)
        linarith

open Kirby Kirby.KirbyTangleCat KirbyPlug KirbyPlug.Enlargement KirbyValue

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- Two diagrams on the two sides of a plane, as one diagram. -/
theorem exists_sides {A B A' B' X Y : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hXp : X.pts = A.pts ∪ A'.pts) (hYp : Y.pts = B.pts ∪ B'.pts) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (D : Diagram A B) (D' : Diagram A' B') (hD : ∀ p ∈ D.support, p.2.1 < c)
    (hD' : ∀ p ∈ D'.support, c < p.2.1) :
    ∃ H : Diagram X Y, H.figure = D.figure ⊔ D'.figure ∧ Arrow.mk (H.presentedVal hθ hX hY) =
      Arrow.mk (D.presentedVal hθ hA hB) * Arrow.mk (D'.presentedVal hθ hA' hB') := by
  obtain ⟨H, h1, h2, h3, h4⟩ := FieldTheoryResults.Orbifold.exists_juxtaposed hθ hA hB hA' hB' hX hY hXp hYp
    hc.1 hc.2 D D' hD hD'
  obtain ⟨e1, e2⟩ := exists_tensorListAppend_eq (A.pointList.map Boundary.ptObj)
    (A'.pointList.map Boundary.ptObj)
  obtain ⟨e3, e4⟩ := exists_tensorListAppend_eq (B.pointList.map Boundary.ptObj)
    (B'.pointList.map Boundary.ptObj)
  refine ⟨H, h3, ?_⟩
  rw [h4, e2, e4]
  simp
  rfl

end

variable {E : Enlargement.{w} kirbyRings}

/-- The isomorphism that reads the object of a boundary point by point comes from an equality of
objects. -/
theorem exists_evalObjIso_eq (A : Boundary E.Obj) : ∃ h, A.evalObjIso = eqToIso h := by
  obtain ⟨h, e⟩ := exists_tensorListIso_eq (TangleB.RibbonCat.signedObj (C := E.Obj)) A.colWord
  exact ⟨_, by rw [Boundary.evalObjIso, e, eqToIso_trans]⟩

/-- When the value of a tangle coloured by the strand is the value of its class, it is the included
morphism that is read from the tangle. -/
theorem arrow_mk_cval {v w : List Bool} {f : TangleB.FramedHom v w} {vb wb : List (E.Obj × Bool)}
    (hv : vb = v.map (Prod.mk (⟨strand⟩ : E.Obj))) (hw : wb = w.map (Prod.mk (⟨strand⟩ : E.Obj)))
    (h : HEq (f.cval (E.isRibbon_twistIso isRibbon_twist)
      (v.map (Prod.mk (⟨strand⟩ : E.Obj))) (w.map (Prod.mk (⟨strand⟩ : E.Obj))))
      (classVal (E.isRibbon_twistIso isRibbon_twist) (⟨strand⟩ : E.Obj) f)) :
    Arrow.mk (f.cval (E.isRibbon_twistIso isRibbon_twist) vb wb) =
      Arrow.mk (incl (readClass f) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  subst hv hw
  have h1 : ∀ u : List Bool, Autonomous.listObj TangleB.RibbonCat.signedObj
      (u.map (Prod.mk (⟨strand⟩ : E.Obj))) = ⟨KirbyTangleCat.mk u.length⟩ := fun u =>
    (listObj_map_mk _ u).trans (listObj_strand u)
  have key {X Y X' Y' : E.Obj} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
      (h : HEq f g) : Arrow.mk f = Arrow.mk g := by
    subst hX hY
    rw [eq_of_heq h]
  exact key (h1 v) (h1 w) (h.trans (classVal_heq f))

variable {q : Fin 2 → ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {A B : Boundary E.Obj}

/-- The value of a maximum or a minimum of a strand, in either direction. -/
theorem arrow_mk_turn {top : Bool} (h : IsTurnCurve top q γ) (hq : q 0 < q 1) {k : Bool}
    (hfar : (if top then A else B).pts = ∅) (hnear : (if top then B else A).pts =
      {(((1 / 2 : ℝ), q 0), ((1 : ℝ), (0 : ℝ)), ⟨strand⟩, k), ((1 / 2, q 1), (1, 0), ⟨strand⟩, !k)})
    (hA : A.IsCentred) (hB : B.IsCentred) :
    Arrow.mk ((h.diagram k hfar hnear).presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB) =
      if top then Arrow.mk (incl cupOne : (⟨𝟙_ _⟩ : E.Obj) ⟶ ⟨strand ⊗ strand⟩) else
        Arrow.mk (incl capOne) := by
  obtain ⟨hA', eA⟩ := exists_evalObjIso_eq A
  obtain ⟨hB', eB⟩ := exists_evalObjIso_eq B
  have hf : ∀ {P : Boundary E.Obj}, P.pts = ∅ → P.colWord = [] := fun {P} h => by
    rw [Boundary.colWord, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    intro a ha
    simpa [h] using P.mem_pointList.1 ha
  have hn : ∀ {P : Boundary E.Obj}, P.pts = {(((1 / 2 : ℝ), q 0), ((1 : ℝ), (0 : ℝ)), ⟨strand⟩, k),
      ((1 / 2, q 1), (1, 0), ⟨strand⟩, !k)} → P.colWord = [(⟨strand⟩, k), (⟨strand⟩, !k)] :=
    fun {P} h => by
      rw [Boundary.colWord, ← P.eq_pointList (l := [(((1 / 2 : ℝ), q 0), ((1 : ℝ), (0 : ℝ)),
        ⟨strand⟩, k), ((1 / 2, q 1), (1, 0), ⟨strand⟩, !k)]) (List.pairwise_pair.2 (Or.inl hq))
        fun a => by rw [h]; simp]
      rfl
  rw [h.presentedVal_diagram, eA, eB, eqToIso.hom, eqToIso.inv]
  have key : ∀ {X Y X' Y' : E.Obj} (h : X = X') (h' : Y = Y') (f : X' ⟶ Y'),
      Arrow.mk (eqToHom h ≫ f ≫ eqToHom h'.symm) = Arrow.mk f := by
    rintro _ _ _ _ rfl rfl f
    simp
  have hθ := E.isRibbon_twistIso isRibbon_twist
  rw [key hA' hB']
  cases top
  · rw [if_neg Bool.false_ne_true, ← readClass_cap (!k)]
    refine arrow_mk_cval (f := TangleB.FramedHom.cap (!k)) ?_ (hf hfar) ?_
    · rw [hn (P := A) hnear]
      simp
    · rw [classVal_cap]
      exact heq_of_eq ((TangleB.FramedHom.cval_cap hθ (!k) _).trans
        ((TangleB.RibbonCat.valuation _ _).functor_map_genHom _).symm)
  · rw [if_pos rfl, ← readClass_cup k]
    refine arrow_mk_cval (f := TangleB.FramedHom.cup k) (hf hfar) (hn hnear) ?_
    rw [classVal_cup]
    exact heq_of_eq ((TangleB.FramedHom.cval_cup hθ k _).trans
      ((TangleB.RibbonCat.valuation _ _).functor_map_genHom _).symm)

omit E in
/-- A vertical line consists of its two halves. -/
theorem squeeze_line {C : Type*} [Category* C] (x σ : ℝ) (X : C) :
    (curveFigure (fun t => (1 / 2, x, t)) (fun _ => (1, 0, 0)) σ X).map (squeeze false) ⊔
      (curveFigure (fun t => (1 / 2, x, t)) (fun _ => (1, 0, 0)) σ X).map (squeeze true) =
        curveFigure (fun t => (1 / 2, x, t)) (fun _ => (1, 0, 0)) σ X := by
  have hd : Differentiable ℝ fun t : ℝ => ((1 / 2 : ℝ), x, t) := by fun_prop
  have h : ∀ top, (curveFigure (fun t => (1 / 2, x, t)) (fun _ => (1, 0, 0)) σ X).map
      (squeeze top) = curveFigureOn (Icc (level top / 2) (level top / 2 + 1 / 2))
        (fun t => (1 / 2, x, t)) (fun _ => (1, 0, 0)) σ X := fun top => by
    rw [curveFigure, curveFigureOn_map_squeeze top hd,
      ← curveFigure_comp_affine (show level top / 2 < level top / 2 + 1 / 2 by linarith)]
    simp only [zero_div, curveFigure]
    congr 1
    funext t
    exact Prod.ext rfl (Prod.ext rfl (by simp only [squeeze, Function.comp_apply]; ring))
  rw [h, h, ← curveFigureOn_union, curveFigure]
  congr 1
  have e : level false / 2 + 1 / 2 = level true / 2 := by norm_num [level]
  rw [← e, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  norm_num [level]

/-- Three strands side by side: the first two turn back. -/
theorem exists_turned {P : Boundary E.Obj} (hP : P.IsCentred) (h : P.pts =
    {((1 / 2, 1 / 4), (1, 0), ⟨strand⟩, true), ((1 / 2, 1 / 2), (1, 0), ⟨strand⟩, false),
      ((1 / 2, 3 / 4), (1, 0), ⟨strand⟩, true)}) :
    ∃ T : Diagram P P, T.figure =
      curveFigure (squeeze false ∘ turnArc (1 / 4) (1 / 2) false) (fun _ => (1, 0, 0)) 1 ⟨strand⟩ ⊔
      curveFigure (squeeze true ∘ turnArc (1 / 4) (1 / 2) true) (fun _ => (1, 0, 0)) (-1) ⟨strand⟩ ⊔
      curveFigure (fun t => (1 / 2, 3 / 4, t)) (fun _ => (1, 0, 0)) 1 ⟨strand⟩ ∧
      Arrow.mk (T.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hP) =
        Arrow.mk (incl turnBack : (⟨strand ⊗ (strand ⊗ strand)⟩ : E.Obj) ⟶ ⟨_⟩) := by
  have hθ := E.isRibbon_twistIso isRibbon_twist
  have hL : (part P (Iio (5 / 8))).pts = {((1 / 2, 1 / 4), (1, 0), ⟨strand⟩, true),
      ((1 / 2, 1 / 2), (1, 0), ⟨strand⟩, false)} := by
    ext a
    show a ∈ P.pts ∧ a.1.2 < 5 / 8 ↔ _
    rw [h]
    constructor
    · rintro ⟨rfl | rfl | rfl, ha⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at ha
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
  have hR : (part P (Ioi (5 / 8))).pts = {((1 / 2, 3 / 4), (1, 0), ⟨strand⟩, true)} := by
    ext a
    show a ∈ P.pts ∧ 5 / 8 < a.1.2 ↔ _
    rw [h]
    constructor
    · rintro ⟨rfl | rfl | rfl, ha⟩
      · norm_num at ha
      · norm_num at ha
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), by norm_num⟩
  have hPp : P.pts = (part P (Iio (5 / 8))).pts ∪ (part P (Ioi (5 / 8))).pts := by
    rw [hL, hR, h, insert_union, singleton_union]
  have hcl := isCentred_part hP (Iio (5 / 8))
  have hcr := isCentred_part hP (Ioi (5 / 8))
  have htop : ∀ top : Bool, IsTurnCurve top ![1 / 4, 1 / 2] (turnArc (1 / 4) (1 / 2) top) :=
    fun top => isTurnCurve_turnArc top (by norm_num) (by norm_num) (by norm_num)
  have hturn : ∀ (top : Bool) {A B : Boundary E.Obj} (D : Diagram A B) {σ : ℝ} {X : E.Obj},
      D.figure = curveFigure (turnArc (1 / 4) (1 / 2) top) (fun _ => (1, 0, 0)) σ X →
        ∀ p ∈ D.support, p.2.1 < 5 / 8 := by
    intro top A B D σ X hD p hp
    obtain ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩ := D.mem_support_iff_figure.1 hp
    · rw [hD] at hz
      obtain ⟨s, hs, x, hx, y, hy, e, rfl⟩ := hz
      have h := smoothStep_le_one (1 / 3) (2 / 3) s
      show 1 / 4 + smoothStep (1 / 3) (2 / 3) s * (1 / 2 - 1 / 4) < 5 / 8
      linarith
    · rw [hD] at hw
      exact hw.elim
  have hline : (part P (Ioi (5 / 8))).cylinder =
      curveFigure (fun t => (1 / 2, 3 / 4, t)) (fun _ => (1, 0, 0)) 1 ⟨strand⟩ := by
    rw [Boundary.cylinder_eq_iSup_curveFigure, hR]
    simp [outward]
  have hsupp : ∀ p ∈ (part P (Ioi (5 / 8))).cylinderDiagram.support, 5 / 8 < p.2.1 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩ := Diagram.mem_support_iff_figure _ |>.1 hp
    · rw [Boundary.figure_cylinderDiagram, hline] at hz
      obtain ⟨s, hs, x, hx, y, hy, e, rfl⟩ := hz
      norm_num
    · rw [Boundary.figure_cylinderDiagram, hline] at hw
      exact hw.elim
  have hline' : Arrow.mk ((part P (Ioi (5 / 8))).cylinderDiagram.presentedVal hθ hcr hcr) =
      Arrow.mk (𝟙 (⟨strand⟩ : E.Obj)) := by
    have ho : (part P (Ioi (5 / 8))).evalObj = ⟨strand⟩ := by
      rw [Boundary.evalObj, ← Boundary.eq_pointList _
        (l := [((1 / 2, 3 / 4), (1, 0), ⟨strand⟩, true)])
        (List.pairwise_singleton _ _) fun a => by rw [hR]; simp]
      rfl
    rw [(isCentredEvaluation_presentedVal hθ).vertical hcr (Boundary.isVertical_cylinderDiagram _),
      ho]
  obtain ⟨C, hC, eC⟩ : ∃ C : Diagram (part P (Iio (5 / 8))) Boundary.empty, C.figure =
      curveFigure (turnArc (1 / 4) (1 / 2) false) (fun _ => (1, 0, 0)) 1 ⟨strand⟩ ∧
      Arrow.mk (C.presentedVal hθ hcl Boundary.isCentred_empty) =
        Arrow.mk (incl capOne : (⟨strand ⊗ strand⟩ : E.Obj) ⟶ ⟨𝟙_ _⟩) :=
    ⟨_, (htop false).figure_diagram true rfl hL, arrow_mk_turn (htop false) (by norm_num) ..⟩
  obtain ⟨C', hC', eC'⟩ : ∃ C : Diagram Boundary.empty (part P (Iio (5 / 8))), C.figure =
      curveFigure (turnArc (1 / 4) (1 / 2) true) (fun _ => (1, 0, 0)) (-1) ⟨strand⟩ ∧
      Arrow.mk (C.presentedVal hθ Boundary.isCentred_empty hcl) =
        Arrow.mk (incl cupOne : (⟨𝟙_ _⟩ : E.Obj) ⟶ ⟨strand ⊗ strand⟩) :=
    ⟨_, (htop true).figure_diagram true rfl hL, arrow_mk_turn (htop true) (by norm_num) ..⟩
  obtain ⟨D, hD, eD⟩ := exists_sides hθ hcl Boundary.isCentred_empty hcr hcr hP hcr hPp
    (empty_union _).symm (c := 5 / 8) ⟨by norm_num, by norm_num⟩ C
    (part P (Ioi (5 / 8))).cylinderDiagram (hturn false _ hC) hsupp
  obtain ⟨D', hD', eD'⟩ := exists_sides hθ Boundary.isCentred_empty hcl hcr hcr hcr hP
    (empty_union _).symm hPp (c := 5 / 8) ⟨by norm_num, by norm_num⟩ C'
    (part P (Ioi (5 / 8))).cylinderDiagram (hturn true _ hC') hsupp
  obtain ⟨T, hT⟩ := D.exists_isStack D'
  refine ⟨T, ?_, ?_⟩
  · have e : T.figure = D.figure.map (squeeze false) ⊔ D'.figure.map (squeeze true) :=
      Prod.ext hT.1 hT.2
    have hd : ∀ top, Differentiable ℝ (turnArc (1 / 4) (1 / 2) top) := fun top =>
      (htop top).contDiff.differentiable (by simp)
    rw [e, hD, hD', Boundary.figure_cylinderDiagram, hline, Figure.map_sup, Figure.map_sup,
      sup_sup_sup_comm, squeeze_line, hC, hC', curveFigure, curveFigure,
      curveFigureOn_map_squeeze _ (hd _), curveFigureOn_map_squeeze _ (hd _)]
    simp [curveFigure]
  · rw [hT.presentedVal_eq hθ hP hcr hP]
    rw [hline', eC] at eD
    rw [hline', eC'] at eD'
    refine (arrow_mk_comp_congr eD eD').trans ?_
    have key : ∀ {A B A' B' : KirbyTangleCat} (h : A = A') (h' : B' = B) (f : A' ⟶ B'),
        Arrow.mk (incl (eqToHom h ≫ f ≫ eqToHom h') : (⟨A⟩ : E.Obj) ⟶ ⟨B⟩) =
          Arrow.mk (incl f : (⟨A'⟩ : E.Obj) ⟶ ⟨B'⟩) := by
      rintro _ _ _ _ rfl rfl f
      simp
    obtain ⟨h, e⟩ := IsStrict.exists_associator_eq strand strand strand
    rw [turnBack, e]
    refine Eq.trans (congrArg Arrow.mk ?_) (key h.symm h _).symm
    have kw : ∀ {A B : KirbyTangleCat} (f : A ⟶ B),
        ((incl f : (⟨A⟩ : E.Obj) ⟶ ⟨B⟩) ⊗ₘ 𝟙 (⟨strand⟩ : E.Obj)) = incl (f ▷ strand) := fun f =>
      (tensorHom_id _ _).trans (incl_whiskerRight f _)
    rw [comp_whiskerRight]
    exact (congrArg₂ (· ≫ ·) (kw capOne) (kw cupOne)).trans (incl_comp _ _)

/-- The places and directions of the strands in the box of a handle slide, after the slide for
`slid = true`. -/
def boxPlaces (slid : Bool) : Set (ℝ × Bool) :=
  if slid then {(1 / 4, true), (1 / 2, false), (3 / 4, true)} else {(1 / 4, true), (3 / 4, true)}

/-- The points in which the strands of the box of a handle slide end. -/
def boxBoundary {C : Type*} (X : C) (slid : Bool) : Boundary C where
  pts := (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' boxPlaces slid
  finite := by
    refine Finite.image _ ?_
    cases slid <;> simp [boxPlaces]
  mem_openSquare := by
    rintro _ ⟨x, hx, rfl⟩
    cases slid
    · rcases hx with rfl | rfl <;> norm_num [openSquare]
    · rcases hx with rfl | rfl | rfl <;> norm_num [openSquare]
  framing_ne_zero := by
    rintro _ ⟨x, -, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have h1 : x.1 = y.1 := (Prod.mk.inj h).2
    cases slid
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | norm_num at h1
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | rfl | norm_num at h1

/-- The strands in the box of a handle slide end on the middle line, framed towards the viewer. -/
theorem isCentred_boxBoundary {C : Type*} (X : C) (slid : Bool) :
    (boxBoundary X slid).IsCentred := by
  rintro _ ⟨x, -, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The curves in the box of a handle slide, with their directions: two vertical strands, and after
the slide a maximum, a minimum and a vertical strand. -/
def boxCurves (slid : Bool) : Set ((ℝ → ℝ × ℝ × ℝ) × ℝ) :=
  if slid then {(squeeze false ∘ turnArc (1 / 4) (1 / 2) false, 1),
    (squeeze true ∘ turnArc (1 / 4) (1 / 2) true, -1), (fun t => (1 / 2, 3 / 4, t), 1)}
  else {(fun t => (1 / 2, 1 / 4, t), 1), (fun t => (1 / 2, 3 / 4, t), 1)}

/-- The contents of the box of a handle slide: ribbons of colour `X` which are framed towards the
viewer. -/
def boxFigure {C : Type*} [Category* C] (X : C) (slid : Bool) : Figure C :=
  ⨆ x ∈ boxCurves slid, curveFigure x.1 (fun _ => (1, 0, 0)) x.2 X

/-- The contents of the box of a handle slide have no coupons. -/
theorem snd_boxFigure {C : Type*} [Category* C] (X : C) (slid : Bool) :
    (boxFigure X slid).2 = ∅ := by
  simp only [boxFigure, Prod.snd_iSup, curveFigure, curveFigureOn_snd, iSup_eq_iUnion, iUnion_empty]

/-- The points of the contents of the box are those of its curves, with a direction along the curve
and a framing towards the viewer. -/
theorem mem_boxFigure {C : Type*} [Category* C] {X : C} {slid : Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} : z ∈ (boxFigure X slid).1 ↔
      ∃ x ∈ boxCurves slid, ∃ r ∈ Icc (0 : ℝ) 1, ∃ a > 0, ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = (x.1 r, (a * x.2) • deriv x.1 r, b • (1, 0, 0) + e • deriv x.1 r, X) := by
  simp only [boxFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, exists_prop]
  rfl

/-- The colour of a coupon that takes the place of the contents of the box. -/
def boxArrow (E : Enlargement.{w} kirbyRings) (slid : Bool) : Arrow E.Obj :=
  if slid then Arrow.mk (incl turnBack : (⟨strand ⊗ (strand ⊗ strand)⟩ : E.Obj) ⟶ ⟨_⟩) else
    Arrow.mk (𝟙 (⟨strand ⊗ strand⟩ : E.Obj))

variable (E) in
/-- **The contents of the box of a handle slide** have the same value as one coupon. -/
theorem exists_boxCoupon (slid : Bool) :
    ∃ F G : Diagram (boxBoundary (⟨strand⟩ : E.Obj) slid) (boxBoundary ⟨strand⟩ slid),
      F.figure = boxFigure ⟨strand⟩ slid ∧
      G.figure = straightFigure (boxBoundary ⟨strand⟩ slid) (boxBoundary ⟨strand⟩ slid) (1 / 8)
        (7 / 8) (1 / 3) (2 / 3) (boxArrow E slid) ∧
      F.presentedVal (E.isRibbon_twistIso isRibbon_twist) (isCentred_boxBoundary _ slid)
        (isCentred_boxBoundary _ slid) =
      G.presentedVal (E.isRibbon_twistIso isRibbon_twist) (isCentred_boxBoundary _ slid)
        (isCentred_boxBoundary _ slid) := by
  have hc := isCentred_boxBoundary (⟨strand⟩ : E.Obj) slid
  have hθ := E.isRibbon_twistIso isRibbon_twist
  have h : ∀ a ∈ (boxBoundary (⟨strand⟩ : E.Obj) slid).pts, a.1.2 ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
    rintro _ ⟨x, hx, rfl⟩
    cases slid
    · rcases hx with rfl | rfl <;> norm_num
    · rcases hx with rfl | rfl | rfl <;> norm_num
  obtain ⟨F, hF, hFv⟩ : ∃ F : Diagram (boxBoundary (⟨strand⟩ : E.Obj) slid)
      (boxBoundary ⟨strand⟩ slid), F.figure = boxFigure ⟨strand⟩ slid ∧
        Arrow.mk (F.presentedVal hθ hc hc) = boxArrow E slid := by
    cases slid
    · have hp : (boxBoundary (⟨strand⟩ : E.Obj) false).pts =
          {((1 / 2, 1 / 4), (1, 0), ⟨strand⟩, true),
            ((1 / 2, 3 / 4), (1, 0), ⟨strand⟩, true)} := by
        show _ '' ({_, _} : Set _) = _
        rw [image_insert_eq, image_singleton]
      have ho : (boxBoundary (⟨strand⟩ : E.Obj) false).evalObj = ⟨strand ⊗ strand⟩ := by
        rw [Boundary.evalObj, ← Boundary.eq_pointList _
          (l := [((1 / 2, 1 / 4), (1, 0), ⟨strand⟩, true),
            ((1 / 2, 3 / 4), (1, 0), ⟨strand⟩, true)])
          (List.pairwise_pair.2 (Or.inl (by norm_num))) fun a => by rw [hp]; simp]
        rfl
      refine ⟨Boundary.cylinderDiagram _, ?_, ?_⟩
      · rw [Boundary.figure_cylinderDiagram, Boundary.cylinder_eq_iSup_curveFigure, hp, iSup_insert,
          iSup_singleton, boxFigure, boxCurves, if_neg Bool.false_ne_true, iSup_insert,
          iSup_singleton]
        simp [outward]
      · rw [(isCentredEvaluation_presentedVal hθ).vertical hc
          (Boundary.isVertical_cylinderDiagram _), ho]
        rfl
    · rw [boxFigure, boxCurves, if_pos rfl, iSup_insert, iSup_insert, iSup_singleton, ← sup_assoc]
      refine exists_turned hc ?_
      show _ '' ({_, _, _} : Set _) = _
      rw [image_insert_eq, image_insert_eq, image_singleton]
  obtain ⟨G, hG, hGf⟩ := exists_straightCoupon hθ hc hc (by norm_num) (by norm_num) (by norm_num)
    h h (s₀ := 1 / 3) (s₁ := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (F.presentedVal hθ hc hc)
  exact ⟨F, G, hF, by rw [hGf, hFv], hG.symm⟩

end FurtherNotions.KirbySlide

end
