/-
Parallel legs of a foot that are joined to one leg.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootCube
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitLeg
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFigure

/-!
# Parallel legs of a foot

In the picture of a framed link that runs over 1-handles, parallel legs of the coupon in a foot may
be joined to one leg, whose colour is the product of their colours.

## Main results

* `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_diagram_cube`: the ribbon graph in the cube of
  the foot.
* `FurtherNotions.RelativeHandlebody.IsFootProfile.exists_split`: the ribbon graph with joined legs.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyStack (part)
open FurtherNotions.KirbyValue (splitFigure exists_splitRow)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A differentiable square stays differentiable when it is scaled, moved and drawn in the
picture. -/
theorem differentiable_toCube_smul (H : ℝ) (p : Space) (r : ℝ) {w : ℝ × ℝ → Space}
    (hw : Differentiable ℝ w) : Differentiable ℝ fun q => toCube H (p + r • w q) :=
  ((contDiff_toCube H).differentiable (by simp)).comp ((hw.const_smul r).const_add p)

/-- A square in space that runs upwards does so in the picture. -/
theorem fderiv_toCube_pos {H : ℝ} (hH : 0 < H) (p : Space) {r : ℝ} (hr : 0 < r) {w : ℝ × ℝ → Space}
    (hw : Differentiable ℝ w) {q : ℝ × ℝ} {d : ℝ} (hd : 0 < d)
    (h : HasDerivAt (fun z => w (q.1, z) 2) d q.2) :
    0 < (fderiv ℝ (fun q => toCube H (p + r • w q)) q (0, 1)).2.2 := by
  have h1 := differentiable_toCube_smul H p r hw
  have h2 : HasDerivAt (fun z => (toCube H (p + r • w (q.1, z))).2.2) _ q.2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt q.2
        ((h1 q).hasFDerivAt.comp_hasDerivAt (f := fun z => (q.1, z)) q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)))
  have h3 : (fderiv ℝ (fun q => toCube H (p + r • w q)) q (0, 1)).2.2 = _ :=
    h2.unique ((((h.const_mul r).const_add (p 2)).add_const 1).div_const (H + 2))
  rw [h3]
  positivity

/-- The square of a coupon runs upwards. -/
theorem fderiv_toCube_smul_couponSquare_pos {H : ℝ} (hH : 0 < H) (p : Space) {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => toCube H (p + r • couponSquare c false q)) q (0, 1)).2.2 := by
  have h1 := cos_angle_pos hq.1
  refine fderiv_toCube_pos hH p hr ((contDiff_couponSquare c false).differentiable (by simp))
    (d := 2 * (c * Real.cos ((2 * q.1 - 1) * (Real.pi / 4)))) (by positivity) ?_
  show HasDerivAt (fun z : ℝ => (2 * z - 1) * (c * Real.cos ((2 * q.1 - 1) * (Real.pi / 4)))) _ _
  simpa using (((hasDerivAt_id q.2).const_mul 2).sub_const 1).mul_const
    (c * Real.cos ((2 * q.1 - 1) * (Real.pi / 4)))

/-- A rectangle in the coordinates of a shell is a differentiable square. -/
theorem differentiable_shellBox_square (top : Bool) (a b : ℝ) (x : ℝ × ℝ) (s t : ℝ) :
    Differentiable ℝ fun q : ℝ × ℝ =>
      shellBox top a b (1 / 2, x.1 + q.1 * (x.2 - x.1), s + q.2 * (t - s)) :=
  ((contDiff_shellBox top a b).differentiable (by simp)).comp (by fun_prop)

/-- The rectangles in the coordinates of a shell run upwards. -/
theorem fderiv_toCube_shellBox_pos {top : Bool} {a b : ℝ} (ha : 0 < a) (hab : a < b) {H : ℝ}
    (hH : 0 < H) (p : Space) {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} {s t : ℝ} (hst : s < t) (q : ℝ × ℝ) :
    0 < (fderiv ℝ (fun q : ℝ × ℝ => toCube H (p + r • shellBox top a b
      (1 / 2, x.1 + q.1 * (x.2 - x.1), s + q.2 * (t - s)))) q (0, 1)).2.2 := by
  have hw := differentiable_shellBox_square top a b x s t
  have hab' := sub_pos.2 (Real.log_lt_log ha hab)
  set N := (√((4 * (x.1 + q.1 * (x.2 - x.1)) - 2) ^ 2 + (2 - 4 * (1 / 2)) ^ 2 + 1))⁻¹
  have hN : 0 < N := inv_pos.2 (sqrt_box_pos (1 / 2, x.1 + q.1 * (x.2 - x.1)))
  have h1 : HasDerivAt (fun z : ℝ => s + z * (t - s)) (t - s) q.2 := by
    simpa using ((hasDerivAt_id q.2).mul_const (t - s)).const_add s
  cases top
  · refine fderiv_toCube_pos hH p hr hw (d := boxRadius b a (s + q.2 * (t - s)) *
      (Real.log b - Real.log a) * (t - s) * N) ?_ ?_
    · have := boxRadius_pos b a (s + q.2 * (t - s))
      have := sub_pos.2 hst
      positivity
    · refine (((hasDerivAt_boxRadius b a _).comp q.2 h1).mul_const
        (N * outward false)).congr_deriv ?_
      simp [outward]
      ring
  · refine fderiv_toCube_pos hH p hr hw (d := boxRadius a b (s + q.2 * (t - s)) *
      (Real.log b - Real.log a) * (t - s) * N) ?_ ?_
    · have := boxRadius_pos a b (s + q.2 * (t - s))
      have := sub_pos.2 hst
      positivity
    · refine (((hasDerivAt_boxRadius a b _).comp q.2 h1).mul_const
        (N * outward true)).congr_deriv ?_
      simp [outward]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [IsStrict V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {top : Bool} {c a b : ℝ} {k l : ℝ → ℝ}

omit [IsStrict V] in
/-- **The value of a coupon with radial legs** that reach up to the radius `b` on the side `top`. -/
theorem IsFootProfile.exists_diagram_cube (h : IsFootProfile top c a b k l)
    (hθ : TensorCat.IsRibbon θ) {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAB : ∀ e : Bool, ∀ x ∈ (if e then B else A).pts,
      x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (e = !top → x.1.2 = 1 / 2))
    (f : A.evalObj ⟶ B.evalObj) (H : ℝ) (p : Space) {r : ℝ} (hr : 0 < r) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧
      D.figure.map (footCube H p r k l) = footFigure H p r c
        (fun e => if e = top then b else outward (!top) * l (level !top)) A B (Arrow.mk f) := by
  obtain ⟨u, v, h1, -, -⟩ := h.exists_isCouponProfile
  obtain ⟨δ, hδ, h4⟩ := h.exists_radius
  have hl := level_mem_Icc top
  have h5 : ∀ᶠ t in 𝓝 (level top), radiusRatio k l top t = 1 := by
    have h6 : ContinuousAt (fun t => 2 * t - level top) (level top) := by fun_prop
    filter_upwards [h6.preimage_mem_nhds (Ioo_mem_nhds (a := -δ) (b := 1 + δ)
      (by linarith [hl.1]) (by linarith [hl.2]))] with t ht
    have h7 := (h4 _ ht).2
    rw [show (level top + (2 * t - level top)) / 2 = t by ring] at h7
    rw [radiusRatio, h7, ← mul_assoc, outward_mul_self, one_mul, div_self (h1.pos _).ne']
  obtain ⟨D, hD, hD'⟩ := h1.exists_diagram hθ hA hB (fun e x hx => ⟨(hAB e x hx).1, by
    rcases eq_or_ne e top with rfl | he
    · exact Or.inr h5
    · exact Or.inl ((hAB e x hx).2 (Bool.eq_not_of_ne he))⟩) f H p hr
  refine ⟨D, hD, hD'.trans ?_⟩
  congr 1
  funext e
  rcases eq_or_ne e top with rfl | he
  · have h6 := h4 (level e) ⟨by linarith [hl.1], by linarith [hl.2]⟩
    rw [add_self_div_two] at h6
    rw [if_pos rfl, h6.2, ← mul_assoc, outward_mul_self, one_mul, h6.1]
    have h7 : 0 < b := (h1.pos _).trans_le (h.le 0 (left_mem_Icc.2 zero_le_one)).1
    cases e
    exacts [boxRadius_zero h7 a, boxRadius_one a h7]
  · obtain rfl := Bool.eq_not_of_ne he
    rw [if_neg he]

omit [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The coupons of a diagram run upwards in the picture when its image is known. -/
theorem fderiv_comp_plaque_pos {A B : Boundary V} {D : Diagram A B} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : Differentiable ℝ Φ) (h : ∀ w ∈ (D.figure.map Φ).2, ∃ κ : ℝ × ℝ → ℝ × ℝ × ℝ,
      Differentiable ℝ κ ∧ w.1 = unitSquare.domRestrict κ ∧
        ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2)
    (i : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (Φ ∘ D.plaque i) q (0, 1)).2.2 := by
  obtain ⟨κ, h1, h2, h3⟩ := h _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [Diagram.fderiv_eq_of_eqOn_unitSquare
    (hΦ.comp ((D.plaque_contDiff i).differentiable (by simp))) h1
      (fun q hq => congrFun h2 ⟨q, hq⟩) hq]
  exact h3 q hq

variable {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1)

include hs hst ht in
/-- **Parallel legs of a foot joined to one leg.**  The legs over a strip of `L` end at a coupon
between the radii `a` and `b`, whose colour is an identity, and fewer legs lead from there to the
coupon of the foot.  The value is still the colour of the coupon of the foot. -/
theorem IsFootProfile.exists_split (h : IsFootProfile top c a b k l) (hab : a < b)
    (hθ : TensorCat.IsRibbon θ) {A B A' B' : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) (hAB : ∀ e : Bool, ∀ x ∈ (if e then B else A).pts,
      x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (e = !top → x.1.2 = 1 / 2))
    (hAB' : ∀ e : Bool, ∀ x ∈ (if e then B' else A').pts,
      x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (e = !top → x.1.2 = 1 / 2))
    (hbase : if top then A' = A else B' = B) {L : List (ℝ × ℝ)}
    (hL : L.Pairwise fun x y => x.2 < y.1) (hmem : ∀ x ∈ L, 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1)
    (hout : ∀ z, (∀ x ∈ L, z.1.2 ∉ Ioo x.1 x.2) →
      (z ∈ (if top then B' else A').pts ↔ z ∈ (if top then B else A).pts))
    (hends : ∀ z ∈ (if top then B' else A').pts ∪ (if top then B else A).pts, ∀ x ∈ L,
      z.1.2 ≠ x.1 ∧ z.1.2 ≠ x.2)
    (hobj : ∀ x ∈ L, (part (if top then B' else A') (Ioo x.1 x.2)).evalObj =
      (part (if top then B else A) (Ioo x.1 x.2)).evalObj)
    (f : A.evalObj ⟶ B.evalObj) {H : ℝ} (hH : 0 < H) (p : Space) {r : ℝ} (hr : 0 < r) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧ D.figure.map (footCube H p r k l) =
      footFigure H p r c (fun e => if e = top then a else outward (!top) * l (level !top)) A' B'
          (Arrow.mk f) ⊔
        (if top then splitFigure B' B L s t else splitFigure A A' L s t).map
          (fun q => toCube H (p + r • shellBox top a b q)) ∧
      ∀ i, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (footCube H p r k l ∘ D.plaque i) q (0, 1)).2.2 := by
  obtain ⟨δ, hδ, h4⟩ := h.exists_eq_shellBox
  have hshell : ∀ {P Q : Boundary V} (T : Diagram P Q),
      T.figure.map (footCube H p r k l ∘ squeeze top) =
        T.figure.map fun q => toCube H (p + r • shellBox top a b q) := fun T => by
    have h5 : ∀ q ∈ T.support, footCube H p r k l ∘ squeeze top =ᶠ[𝓝 q]
        fun q => toCube H (p + r • shellBox top a b q) := fun q hq => by
      have h6 := (T.mem_openSquare_and_mem_Icc_of_mem_support hq).2
      filter_upwards [continuous_snd.snd.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (a := -δ) (b := 1 + δ) (by linarith [h6.1]) (by linarith [h6.2]))] with q' hq'
      rw [Function.comp_apply, footCube, h4 q' hq']
    exact Figure.map_congr (fun z hz => h5 _ (T.mem_support_iff_figure.2 (Or.inl ⟨z, hz, rfl⟩)))
      fun w hw q => (h5 _ (T.mem_support_iff_figure.2 (Or.inr ⟨w, hw, q, rfl⟩))).eq_of_nhds
  obtain ⟨u, v, h1, -, -⟩ := h.exists_isCouponProfile
  have hd : Differentiable ℝ (footCube H p r k l) :=
    (h1.contDiff_footCube H p r).differentiable (by simp)
  have hsq : ∀ e, Differentiable ℝ (squeeze e) := fun e =>
    (contDiff_squeeze e).differentiable (by simp)
  have stack : ∀ {P Q R : Boundary V} (F : Diagram P Q) (G : Diagram Q R), ∃ D : Diagram P R,
      F.IsStack G D ∧ D.figure.map (footCube H p r k l) =
        F.figure.map (footCube H p r k l ∘ squeeze false) ⊔
          G.figure.map (footCube H p r k l ∘ squeeze true) := fun F G => by
    obtain ⟨D, hD⟩ := F.exists_isStack G
    refine ⟨D, hD, ?_⟩
    rw [show D.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) from
      Prod.ext hD.1 hD.2, Figure.map_sup, Figure.map_map (hsq _) hd, Figure.map_map (hsq _) hd]
  have key : ∀ {X Y Z : V} (f : X ⟶ Y) (e : Y = Z), Arrow.mk (f ≫ eqToHom e) = Arrow.mk f := by
    rintro X Y _ f rfl
    simp
  have key' : ∀ {X Y Z : V} (f : X ⟶ Y) (e : Z = X), Arrow.mk (eqToHom e ≫ f) = Arrow.mk f := by
    rintro X Y _ f rfl
    simp
  suffices h2 : ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧ D.figure.map (footCube H p r k l) =
      footFigure H p r c (fun e => if e = top then a else outward (!top) * l (level !top)) A' B'
          (Arrow.mk f) ⊔
        (if top then splitFigure B' B L s t else splitFigure A A' L s t).map
          (fun q => toCube H (p + r • shellBox top a b q)) by
    obtain ⟨D, hD, e⟩ := h2
    refine ⟨D, hD, e, fun i q hq => fderiv_comp_plaque_pos hd (fun w hw => ?_) i hq⟩
    rw [e] at hw
    obtain hw | ⟨w, hw, rfl⟩ := hw
    · obtain rfl : w = _ := by simpa [footFigure, rayFigure, Prod.snd_iSup] using hw
      exact ⟨_, differentiable_toCube_smul H p r
        ((contDiff_couponSquare c false).differentiable (by simp)), rfl,
        fun q hq => fderiv_toCube_smul_couponSquare_pos hH p hr h1.radius_pos hq⟩
    · obtain ⟨x, hx⟩ : ∃ x : ℝ × ℝ, w.1 = unitSquare.domRestrict fun q : ℝ × ℝ =>
          ((1 / 2 : ℝ), x.1 + q.1 * (x.2 - x.1), s + q.2 * (t - s)) := by
        cases top <;> obtain ⟨x, -, rfl⟩ := hw <;> exact ⟨x, rfl⟩
      refine ⟨_, differentiable_toCube_smul H p r (differentiable_shellBox_square top a b x s t),
        ?_, fun q _ => fderiv_toCube_shellBox_pos (h1.radius_pos.trans (h.mem.1.trans h.mem.2)) hab
          hH p hr hst q⟩
      exact congrArg (fun v => (fun q => toCube H (p + r • shellBox top a b q)) ∘ v) hx
  cases top
  · obtain rfl : B' = B := hbase
    obtain ⟨T, e, hT, hT'⟩ := exists_splitRow hθ hs hst ht L hL hmem hA hA'
      (fun z hz => (hout z hz).symm)
      (fun e z hz => hends z (by cases e; exacts [Or.inr hz, Or.inl hz]))
      fun x hx => (hobj x hx).symm
    obtain ⟨F, hF, hF'⟩ := h.exists_diagram hθ hA' hB hAB' (eqToHom e.symm ≫ f) H p hr
    obtain ⟨D, hD, hD'⟩ := stack T F
    refine ⟨D, ?_, ?_⟩
    · rw [hD.presentedVal_eq hθ hA hA' hB, hT, hF, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · rw [hD', hshell, hT', sup_comm]
      exact congrArg (· ⊔ _) (hF'.trans (by rw [key']))
  · obtain rfl : A' = A := hbase
    obtain ⟨T, e, hT, hT'⟩ := exists_splitRow hθ hs hst ht L hL hmem hB' hB hout
      (fun e z hz => hends z (by cases e; exacts [Or.inl hz, Or.inr hz])) hobj
    obtain ⟨F, hF, hF'⟩ := h.exists_diagram hθ hA hB' hAB' (f ≫ eqToHom e.symm) H p hr
    obtain ⟨D, hD, hD'⟩ := stack F T
    refine ⟨D, ?_, ?_⟩
    · rw [hD.presentedVal_eq hθ hA hB' hB, hT, hF, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    · rw [hD', hshell, hT']
      exact congrArg (· ⊔ _) (hF'.trans (by rw [key]))

end FurtherNotions.RelativeHandlebody

end
