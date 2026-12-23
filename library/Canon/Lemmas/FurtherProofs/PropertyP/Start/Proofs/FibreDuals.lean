/-
Three dual pairs on the fibre of the angle of the closed manifold of a knot.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetGenus
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.WaistCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Start.SurfaceDual
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleDegree

/-!
# Dual curves on the fibre

The fibre over one of the angle of the closed manifold of a knot is a Seifert surface closed by a
punctured torus.  The two coordinates of the torus are dual to two curves, and if the genus of the
surface is positive there is a third dual pair on it.

## Main results

* `FurtherProofs.PropertyP.hasDualCurves_fibre`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {L : _root_.Knot.Link (𝓡 3) SphereThree 1} {T : _root_.Knot.Tube L}

/-- On the exterior the function of the second coordinate is `1`. -/
theorem waistDual_inclM (x : Shell T) : waistDual T (inclM x) = 1 := by
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, hx⟩
  · rw [inclM, dif_pos h]
    rfl
  · rw [inclM_of_norm_eq hw hx, waistDual_inr, hx, coe_toPiece_boundary hw, squareInTorus,
      torusCoord_one]
    refine waist_of_re_nonneg ?_
    obtain ⟨h0, h1⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1
      (squarePoint_mem one_pos le_rfl (circle_re_sq_add (Circle.exp t))).1)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- The function dual to the surface outside the open square. -/
theorem surfaceDual_inr_of_notMem {y : piece} (hy : y.1 ∉ openSquare) :
    surfaceDual T ((gluing T).inr y) = -(torusCoord 2 y.1 : ℂ) := by
  rw [surfaceDual, glueFun_inr T fun x hx => innerDual_toPiece T hx, innerDual, if_neg hy]

/-- The function dual to the surface on the exterior. -/
theorem surfaceDual_inclM (x : Shell T) :
    surfaceDual T (inclM x) = -(Circle.exp (Real.pi * squareHeight T x.val) : ℂ) := by
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, hx⟩
  · rw [inclM, dif_pos h]
    rfl
  · rw [inclM_of_norm_eq hw hx, surfaceDual_inr_of_notMem (hx ▸ toPiece_boundary_notMem hw), hx,
      coe_toPiece_boundary hw, squareInTorus, torusCoord_two, squareHeight, (shell_data T).1,
      (shell_data T).2, hw, one_pow, inv_one, levelCut_of_ge (by norm_num), one_mul]

/-- The height in the square is continuous up to the boundary of the exterior. -/
theorem continuous_squareHeight_val : Continuous fun x : Shell T => squareHeight T x.val := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, hx⟩
  · exact (contMDiffAt_squareHeight T h).continuousAt.comp
      Shell.isEmbedding_val.continuous.continuousAt
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ one_pos)
    have h : ContinuousAt (squareHeight T) x.val := by
      rw [hx]
      have hq : ContinuousAt (fun y => (angleCoord T y : ℂ)) (T 0 (t, w)) :=
        continuous_subtype_val.continuousAt.comp
          (contMDiffAt_angleCoord T (y := T 0 (t, w)) (mem_range_self _)).continuousAt
      have hl := (contMDiffAt_shellLevel T (t := t) hw0).continuousAt
      have hr : ContinuousAt (fun y => squareRadius (shellLevel T y) (angleCoord T y : ℂ))
          (T 0 (t, w)) := by
        refine Real.continuous_sqrt.continuousAt.comp
          ((continuousAt_const.mul hl).div ?_ (by positivity))
        exact continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub ((continuousAt_const.mul hl).mul
            (((Complex.continuous_re.continuousAt.comp hq).pow 2).mul
              ((Complex.continuous_im.continuousAt.comp hq).pow 2)))))
      exact (contDiff_levelCut.continuous.continuousAt.comp hl).mul
        (Complex.continuous_im.continuousAt.comp
          ((Complex.continuous_ofReal.continuousAt.comp hr).mul hq))
    exact h.comp Shell.isEmbedding_val.continuous.continuousAt

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}

variable (T) in
/-- A map to the circle on the Seifert surface that is `1` on its boundary extends by `1` over the
rest of the fibre. -/
theorem exists_extend_fibre (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (u : C(E.sheet φ, Circle)) (hu : ∀ x : E.sheet φ, E.height x = 0 → u x = 1) :
    ∃ (J : E.sheet φ → Closed T) (W : Closed T → ℂ), Continuous J ∧
      (∀ x, closedAngle T φ (J x) = 1 ∧ waistDual T (J x) = 1) ∧
      (∃ h : E.sheet φ → ℝ, Continuous h ∧
        ∀ x, surfaceDual T (J x) = -(Circle.exp (Real.pi * h x) : ℂ)) ∧
      ContinuousOn W {p | closedAngle T φ p = 1} ∧ (∀ p, ‖W p‖ = 1) ∧ (∀ x, W (J x) = u x) ∧
      ∀ p ∉ range (gluing T).inl, W p = 1 := by
  let s : E.sheet φ → Shell T := fun x => ⟨x.1, (mem_exterior_iff_height T hX hT _).2 x.2.1⟩
  have hs : Continuous s := Shell.isEmbedding_val.continuous_iff.2 continuous_subtype_val
  let J : E.sheet φ → Closed T := fun x => inclM (s x)
  have hJ : Continuous J := continuous_inclM.comp hs
  have hin : ∀ x : E.sheet φ, x.1 ∈ exteriorInterior T ∨ E.height x = 0 := fun x => by
    rw [mem_exteriorInterior_iff T hX hT]
    exact (x.2.1.lt_or_eq).imp_right Eq.symm
  have hval : ∀ {x : E.sheet φ} (h : x.1 ∈ exteriorInterior T), J x = (gluing T).inl ⟨x.1, h⟩ :=
    fun {x} h => dif_pos h
  have hbd : ∀ {x : E.sheet φ}, x.1 ∉ exteriorInterior T → J x ∉ range (gluing T).inl := by
    intro x h
    obtain ⟨t, w, hw, hx⟩ := (mem_exteriorInterior_or (s x)).resolve_left h
    rw [show J x = _ from inclM_of_norm_eq hw hx]
    exact inr_notMem_range_inl T (hx ▸ toPiece_boundary_notMem hw)
  have hfac : (fun x => (u x : ℂ)).FactorsThrough J := fun x y h => by
    by_cases hx : x.1 ∈ exteriorInterior T
    · by_cases hy : y.1 ∈ exteriorInterior T
      · rw [hval hx, hval hy] at h
        have := congrArg (fun a : exteriorInterior T => a.1) ((gluing T).inl_injective h)
        exact congrArg (fun x => (u x : ℂ)) (Subtype.ext this)
      · exact absurd ⟨_, (hval hx).symm.trans h⟩ (hbd hy)
    · by_cases hy : y.1 ∈ exteriorInterior T
      · exact absurd ⟨_, (hval hy).symm.trans h.symm⟩ (hbd hx)
      · simp only [hu x ((hin x).resolve_left hx), hu y ((hin y).resolve_left hy)]
  set W : Closed T → ℂ := extend J (fun x => (u x : ℂ)) fun _ => 1
  have hW : ∀ x, W (J x) = u x := fun x => hfac.extend_apply _ x
  have hW' : ∀ p ∉ range J, W p = 1 := fun p hp => extend_apply' _ _ _ hp
  have hW1 : ∀ p ∉ range (gluing T).inl, W p = 1 := fun p hp => by
    by_cases h : p ∈ range J
    · obtain ⟨x, rfl⟩ := h
      have hx : x.1 ∉ exteriorInterior T := fun h => hp ⟨_, (hval h).symm⟩
      rw [hW, hu x ((hin x).resolve_left hx), Circle.coe_one]
    · exact hW' p h
  have : CompactSpace (E.sheet φ) := isCompact_iff_compactSpace.1
    ((E.isCompactSide.isCompact).inter_right
      (isClosed_eq hX.isSheet.contMDiff.continuous continuous_const))
  refine ⟨J, W, hJ, fun x => ⟨(closedAngle_inclM T hX hT _).trans x.2.2, waistDual_inclM _⟩,
    ⟨_, continuous_squareHeight_val.comp hs, fun x => surfaceDual_inclM _⟩, ?_, fun p => ?_, hW,
    hW1⟩
  · have h1 : ContinuousOn W (range J) := by
      have hq : IsQuotientMap (rangeFactorization J) :=
        (hJ.rangeFactorization.isClosedMap).isQuotientMap hJ.rangeFactorization
          rangeFactorization_surjective
      rw [continuousOn_iff_continuous_domRestrict]
      exact hq.continuous_iff.2 ((continuous_subtype_val.comp u.continuous).congr fun x =>
        (hW x).symm)
    have h2 : ContinuousOn W (range (gluing T).inl)ᶜ :=
      continuousOn_const.congr fun p hp => hW1 p hp
    refine (h1.union_of_isClosed h2 (isCompact_range hJ).isClosed
      (gluing T).isOpenEmbedding_inl.isOpen_range.isClosed_compl).mono fun p hp => ?_
    by_cases h : p ∈ range (gluing T).inl
    · obtain ⟨x, rfl⟩ := h
      exact Or.inl ⟨⟨x.1, ((mem_exteriorInterior_iff T hX hT _).1 x.2).le, hp⟩, hval x.2⟩
    · exact Or.inr h
  · by_cases h : p ∈ range J
    · obtain ⟨x, rfl⟩ := h
      rw [hW, Circle.norm_coe]
    · rw [hW' p h, norm_one]

variable (T) in
/-- **Dual curves on the fibre.** If the genus of the surface is positive, the fibre over one of the
angle has three closed curves with dual maps to the circle. -/
theorem hasDualCurves_fibre (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {g : ℕ} (hF : F.HasGenus g) (hg : 0 < g) :
    HasDualCurves {p | closedAngle T φ p = 1} 3 := by
  have hτ := hX.isSeifertFramedTube.1.isOpenEmbedding
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  let b : C(Circle, E.sheet φ) := ⟨fun z => ⟨toSphereThree (τ (z, 1)), by
      rw [hX.height_tube z 1 (by rw [h1]; norm_num), h1]; norm_num, by
      rw [hX.angle_tube z 1 (by rw [h1]; norm_num) (by rw [h1]; norm_num), h1]; norm_num⟩,
    (hτ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hb : Injective b := fun z z' h =>
    (Prod.ext_iff.1 (hτ.injective (congrArg Subtype.val h))).1
  obtain ⟨u, c, hu, hc⟩ := exists_dualPair (hX.isOfType_sheet hF) hg b hb
  have hu' : ∀ x : E.sheet φ, E.height x = 0 → u x = 1 := fun x hx => by
    obtain ⟨z, w, e, -, hw⟩ := exists_tube_of_height_lt hX x.2.1 (by rw [hx]; exact one_pos)
    rw [e, hX.height_tube z w hw] at hx
    have h2 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have h3 := hX.angle_tube z w (by rw [h2]; norm_num) hw
    rw [← e, x.2.2, h2, Complex.ofReal_one, div_one] at h3
    rw [show x = b z from Subtype.ext (by rw [e, ← h3]; rfl), hu]
  obtain ⟨J, W, hJ, hJ1, ⟨h, hh, hJh⟩, hW, hWn, hWJ, hW1⟩ := exists_extend_fibre T hX hT u hu'
  have hexp : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hc0 : ∀ t, closedAngle T φ (waistCurve T 1 t) = 1 ∧ surfaceDual T (waistCurve T 1 t) = 1 :=
    fun t => by
      have := range_waistCurve T hX hT 1 ▸ mem_range_self t
      simpa using this
  let y : ℝ → piece := fun t => ⟨torusPoint 1 (Circle.exp Real.pi) (Circle.exp (2 * Real.pi * t)),
    mem_piece_of_re_nonpos (by rw [torusCoord_one, hexp]; norm_num)⟩
  have hy : ∀ t, (y t).1 ∉ openSquare := fun t ht => by
    have := ht.1
    rw [torusCoord_one, hexp] at this
    norm_num at this
  have hyc : Continuous y := (continuous_torusPoint.comp
    (f := fun t : ℝ => (1, Circle.exp Real.pi, Circle.exp (2 * Real.pi * t)))
    (by fun_prop)).subtype_mk _
  have hconst : ∀ {f : Closed T → ℂ} {c : ℝ → Closed T}, (∀ t, f (c t) = -1) → HasDegree f c 0 :=
    fun {f c} h => ⟨fun _ => 1 / 2, continuous_const, fun t => by simp, fun t => by
      rw [h t, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring⟩
  have hone : ∀ {f : Closed T → ℂ} {c : ℝ → Closed T}, (∀ t, f (c t) = 1) → HasDegree f c 0 :=
    fun {f c} h => ⟨fun _ => 0, continuous_const, fun t => by simp, fun t => by simp [h t]⟩
  refine ⟨![waistDual T, fun p => -(surfaceDual T p), W],
    ![waistCurve T 1, fun t => (gluing T).inr (y t), fun t => J (c (Circle.exp (2 * Real.pi * t)))],
    fun i => ?_, fun i j => ?_⟩
  · fin_cases i
    · exact ⟨(contMDiff_waistDual T).continuous.continuousOn, fun p _ => norm_waistDual T p,
        continuous_waistCurve T 1, periodic_waistCurve T 1, fun t => (hc0 t).1⟩
    · refine ⟨(contMDiff_surfaceDual T).continuous.neg.continuousOn, fun p _ =>
        (norm_neg _).trans (norm_surfaceDual T p), (gluing T).continuous_inr.comp hyc, fun t => ?_,
        fun t => (closedAngle_inr T hX hT _).trans (by rw [torusCoord_zero, Circle.coe_one])⟩
      show (gluing T).inr (y (t + 1)) = (gluing T).inr (y t)
      simp only [y, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
    · refine ⟨hW, fun p _ => hWn p, hJ.comp (c.continuous.comp (by fun_prop)), fun t => ?_,
        fun t => (hJ1 _).1⟩
      show J (c _) = J (c _)
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · fin_cases i <;> fin_cases j
    · exact hasDegree_waistCurve T 1
    · exact hconst fun t => (waistDual_inr T _).trans
        ((waist_eq_neg_one_iff _).2 (torusCoord_one _ _ _))
    · exact hone fun t => (hJ1 _).2
    · exact hconst fun t => congrArg Neg.neg (hc0 t).2
    · refine ⟨fun t => t, continuous_id, fun t => by simp, fun t => ?_⟩
      show -(surfaceDual T ((gluing T).inr (y t))) = _
      rw [surfaceDual_inr_of_notMem (hy t), neg_neg, torusCoord_two, Circle.coe_exp]
      push_cast
      rfl
    · refine ⟨fun t => h (c (Circle.exp (2 * Real.pi * t))) / 2, by fun_prop, fun t => ?_,
        fun t => ?_⟩
      · simp [mul_add, Circle.exp_add]
      · show -(surfaceDual T (J _)) = _
        rw [hJh, neg_neg, Circle.coe_exp]
        congr 1
        push_cast
        ring
    · refine hone fun t => hW1 _ (inr_notMem_range_inl T fun ht => ?_)
      have := ht.2
      rw [torusCoord_two, hexp] at this
      norm_num [Complex.mem_slitPlane_iff] at this
    · exact hone fun t => hW1 _ (inr_notMem_range_inl T (hy t))
    · obtain ⟨θ, h2, h3, h4⟩ := hc ▸ hasDegree_circle u c
      exact ⟨θ, h2, h3, fun t => (hWJ _).trans (h4 t)⟩

end FurtherProofs.PropertyP

end
