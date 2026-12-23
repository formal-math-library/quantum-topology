/-
The ball of the cut.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Bend
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Field
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The ball of the cut

The bent chart of the model, followed by the coordinates of the sheets, parametrises a ball about
the middle of the tube; one of the two signs of the height makes it positive.

## Main definitions and results

* `Lasagna.TwistModel.modelInv`: the inverse of `modelCoord`.
* `Lasagna.TwistModel.exists_cutBall`: the ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The inverse of the coordinates of the model. -/
def modelInv : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 3)))

theorem modelInv_apply (e : EuclideanSpace ℝ (Fin 4)) :
    modelInv e = (⟨e 1, e 2⟩, ⟨e 0, e 3⟩) := rfl

theorem modelCoord_apply (p : ℂ × ℂ) :
    modelCoord p 0 = p.2.re ∧ modelCoord p 1 = p.1.re ∧ modelCoord p 2 = p.1.im ∧
      modelCoord p 3 = p.2.im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [modelCoord]

theorem modelInv_modelCoord (p : ℂ × ℂ) : modelInv (modelCoord p) = p := by
  obtain ⟨a, b, c, d⟩ := modelCoord_apply p
  rw [modelInv_apply, a, b, c, d]

theorem modelCoord_modelInv (e : EuclideanSpace ℝ (Fin 4)) : modelCoord (modelInv e) = e := by
  obtain ⟨a, b, c, d⟩ := modelCoord_apply (modelInv e)
  ext i
  fin_cases i <;> simp_all [modelInv_apply]

theorem norm_sq_modelCoord (p : ℂ × ℂ) :
    ‖modelCoord p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  obtain ⟨a, b, c, d⟩ := modelCoord_apply p
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, a, b, c, d, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}

/-- **The ball of the cut.** -/
theorem exists_cutBall (T : Knot.Tube L) (hΦ : IsPairChart a Φ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ b : Ball (Manifold.Orientation.euclidean 4),
      b.toFun = sheetMap T a.1 a.direction Φ ∘ cutCoord ε ∘ cutBend ∘ modelInv := by
  set S := sheetMap T a.1 a.direction Φ
  set U : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 (21 / 20)
  set B : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := cutBend ∘ modelInv
  have hy : ∀ e ∈ U, ‖(B e).1‖ < 3 / 2 := fun e he => by
    set p := modelInv e
    have h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 441 / 400 := by
      have h := norm_sq_modelCoord p
      rw [modelCoord_modelInv] at h
      have he' := mem_ball_zero_iff.1 he
      nlinarith [norm_nonneg e]
    set u := ‖p.1‖ ^ 2 with hu
    set g := bendFactor u p.2.re with hg
    have hg0 : 101 / 110 ≤ g := (bendFactor_bounds u p.2.re).1
    have hx : p.2.re ^ 2 ≤ 441 / 400 - u := by
      have : p.2.re ^ 2 ≤ ‖p.2‖ ^ 2 := by
        rw [← sq_abs p.2.re]; gcongr; exact Complex.abs_re_le_norm _
      linarith
    have hg1 : g ≤ 8 / 5 - 29 / 50 * u ∨ g ≤ 1 := by
      rcases le_or_gt (p.2.re ^ 2) (9 / 64) with h' | h'
      · exact Or.inr ((bendFactor_bounds u _).2 h')
      · refine Or.inl ?_
        rw [hg, bendFactor]
        nlinarith [mul_le_of_le_one_left (sub_nonneg.2 h'.le)
          (rise_mem_Icc (a := 3 / 10) (w := 1 / 2) (u := u)).2, sq_nonneg ‖p.2‖,
          sq_nonneg ‖p.1‖]
    show ‖g • p.1‖ < 3 / 2
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hu1 : u ≤ 441 / 400 := by nlinarith [sq_nonneg p.2.re]
    have hr : ‖p.1‖ ≤ 21 / 20 := by nlinarith [norm_nonneg p.1]
    rcases hg1 with hg1 | hg1
    · nlinarith [mul_le_mul_of_nonneg_right hg1 (norm_nonneg p.1),
        mul_nonneg (norm_nonneg p.1) (sq_nonneg (‖p.1‖ - 19 / 20)),
        sq_nonneg (‖p.1‖ - 19 / 20)]
    · nlinarith [mul_le_mul_of_nonneg_right hg1 (norm_nonneg p.1)]
  have hdom : ∀ (ε : ℝ), ∀ e ∈ U, cutCoord ε (B e) ∈ radialDomain := fun ε e he => by
    obtain ⟨hl, hu, -, -⟩ := neck_bounds (hy e he)
    have hn := norm_sq_neckPoint (hy e he)
    refine ⟨fun h => ?_, ?_⟩
    · rw [show neckPoint (B e).1 = 0 from h, norm_zero] at hn
      norm_num at hn
      linarith
    · show ‖neckPoint (B e).1‖ < 2
      nlinarith [norm_nonneg (neckPoint (B e).1)]
  have hsm : ∀ (ε : ℝ), ∀ e ∈ U, ContDiffAt ℝ ∞ (S ∘ cutCoord ε ∘ B) e := fun ε e he => by
    have hi : ContDiffAt ℝ ∞ B e := (contDiff_cutBend.comp modelInv.contDiff).contDiffAt
    have hC : ContDiffAt ℝ ∞ (cutCoord ε ∘ B) e :=
      ((contDiffAt_neckPoint (hy e he)).comp e (contDiffAt_fst.comp e hi)).prodMk
        (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp e
          (((contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp e
            (contDiffAt_snd.comp e hi))).sub contDiffAt_const).prodMk (contDiffAt_const.mul
              (Complex.imCLM.contDiff.contDiffAt.comp e (contDiffAt_snd.comp e hi)))))
    exact (contDiffAt_sheetMap a.direction_eq hΦ.contDiff (hdom ε e he)).comp e hC
  have hinj : ∀ ε : ℝ, ε ≠ 0 → InjOn (S ∘ cutCoord ε ∘ B) U := fun ε hε e he e' he' h => by
    have h' := injOn_sheetMap a.direction_eq hΦ.injective (hdom ε e he) (hdom ε e' he') h
    have h1 : (B e).1 = (B e').1 := by
      rw [← neckCoord_neckPoint (hy e he), ← neckCoord_neckPoint (hy e' he')]
      exact congrArg neckCoord (congrArg Prod.fst h')
    have h2 := congrArg Prod.snd h'
    simp only [cutCoord, Complex.ext_iff] at h2
    have h3 : (B e).2 = (B e').2 :=
      Complex.ext (by linarith [h2.1]) (mul_left_cancel₀ hε h2.2)
    rw [← modelCoord_modelInv e, ← modelCoord_modelInv e',
      injective_cutBend (Prod.ext h1 h3 : cutBend (modelInv e) = cutBend (modelInv e'))]
  have hdne : ∀ ε : ℝ, ε ≠ 0 → ∀ e ∈ U,
      (fderiv ℝ (S ∘ cutCoord ε ∘ B) e).det ≠ 0 := fun ε hε e he => by
    have hy' := hy e he
    have hne := (det_fderiv_neckPoint_pos hy').ne'
    set M : ℂ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((4 / 3 : ℝ) • Complex.reCLM).prod (ε • Complex.imCLM))
    have hcc : HasFDerivAt (cutCoord ε)
        (((fderiv ℝ neckPoint (B e).1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
          (M.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (B e) := by
      refine (((contDiffAt_neckPoint hy').differentiableAt (by simp)).hasFDerivAt.comp _
        hasFDerivAt_fst).prodMk ?_
      exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp _
        (((((Complex.reCLM.hasFDerivAt).comp _ hasFDerivAt_snd).const_mul (4 / 3 : ℝ)).sub_const
          (1 / 2)).prodMk (((Complex.imCLM.hasFDerivAt).comp _ hasFDerivAt_snd).const_mul ε))
    have hB : HasFDerivAt B ((fderiv ℝ cutBend (modelInv e)).comp modelInv) e :=
      (contDiff_cutBend.differentiable (by simp) _).hasFDerivAt.comp e modelInv.hasFDerivAt
    have hS := ((contDiffAt_sheetMap (T := T) (i := a.1) a.direction_eq hΦ.contDiff
      (hdom ε e he)).differentiableAt (by simp)).hasFDerivAt
    rw [(hS.comp e (hcc.comp e hB)).fderiv]
    set A := fderiv ℝ S (cutCoord ε (B e))
    have hA : Injective A :=
      (bijective_fderiv_sheetMap a.direction_eq hΦ.contDiff hΦ.det_ne (hdom ε e he)).1
    intro h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    set X := fderiv ℝ cutBend (modelInv e) (modelInv v) with hX
    have hv' : (((fderiv ℝ neckPoint (B e).1) X.1, M X.2) : ℂ × ℂ)
        = 0 := hA (by rw [map_zero]; exact LinearMap.mem_ker.1 hv)
    have e1 : X.1 = 0 :=
      ((fderiv ℝ neckPoint (B e).1).toContinuousLinearEquivOfDetNeZero hne).injective
        ((congrArg Prod.fst hv').trans (map_zero _).symm)
    have e2 : M X.2 = 0 := congrArg Prod.snd hv'
    have e2' : X.2 = 0 := by
      simp [M] at e2
      exact Complex.ext e2.1 (e2.2.resolve_left hε)
    have hv1 : modelInv v = 0 :=
      bendDiff_eq_zero ((fderiv_cutBend _ _).symm.trans (Prod.ext e1 e2' : X = 0))
    exact hv0 (by rw [← modelCoord_modelInv v, hv1, map_zero])
  have hsign : ∀ ε : ℝ, ε ≠ 0 → 0 < (fderiv ℝ (S ∘ cutCoord ε ∘ B) 0).det →
      ∃ b : Ball (Manifold.Orientation.euclidean 4), b.toFun = S ∘ cutCoord ε ∘ B := by
    intro ε hε h0
    refine ⟨⟨_, U, isOpen_ball, closedBall_subset_ball (by norm_num),
      fun e he => (contMDiffAt_iff_contDiffAt.2 (hsm ε e he)).contMDiffWithinAt, hinj ε hε,
      fun e he => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩, rfl⟩
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    by_contra hneg
    rw [not_lt] at hneg
    have hon : ContDiffOn ℝ ∞ (S ∘ cutCoord ε ∘ B) U := fun x hx =>
      (hsm ε x hx).contDiffWithinAt
    obtain ⟨z, hz, hz0⟩ := (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) (21 / 20)).isPreconnected
      |>.intermediate_value he (mem_ball_self (by norm_num))
        (ContinuousLinearMap.continuous_det.comp_continuousOn
          (hon.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))) ⟨hneg, h0.le⟩
    exact hdne ε hε z hz hz0
  have h0U : (0 : EuclideanSpace ℝ (Fin 4)) ∈ U := mem_ball_self (by norm_num)
  rcases lt_or_gt_of_ne (hdne 1 one_ne_zero 0 h0U) with hneg | hpos
  swap
  · exact ⟨1, Or.inl rfl, hsign 1 one_ne_zero hpos⟩
  refine ⟨-1, Or.inr rfl, hsign (-1) (by norm_num) ?_⟩
  set K : (ℂ × ℂ) →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap Complex.conjCLE.toContinuousLinearMap
  set J := modelCoord.comp (K.comp modelInv)
  have hJ : S ∘ cutCoord (-1) ∘ B = (S ∘ cutCoord 1 ∘ B) ∘ J := funext fun e => by
    simp only [Function.comp_apply, B, J, ContinuousLinearMap.comp_apply, modelInv_modelCoord]
    congr 1
    simp [cutCoord, cutBend, K]
  have hd1 : DifferentiableAt ℝ (S ∘ cutCoord 1 ∘ B) (J 0) := by
    rw [map_zero]; exact (hsm 1 0 h0U).differentiableAt (by simp)
  rw [hJ, (hd1.hasFDerivAt.comp 0 J.hasFDerivAt).fderiv, map_zero, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos_of_neg_of_neg hneg ?_
  let e : (ℂ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearEquiv.ofLinearMap modelCoord.toLinearMap modelInv.toLinearMap
      (LinearMap.ext modelCoord_modelInv) (LinearMap.ext modelInv_modelCoord)
  have hconj : (J : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      (e : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ (K : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ
        (e.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ) := rfl
  rw [hconj, LinearMap.det_conj,
    show (K : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = LinearMap.prodMap LinearMap.id Complex.conjAe.toLinearMap from
      rfl, LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe]
  norm_num

end Lasagna.TwistModel

end
