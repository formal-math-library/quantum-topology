/-
The turns of the second vector of a pair of a slice.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseAssembly
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Turns
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SlicePair
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Turn

/-!
# Turns of the second vector

Along a loop a primitive of a Chern cocycle has a value on two independent fields of a slice.  If
the second field is changed, the value changes by minus the winding of the new one about the old
one.

## Main results

* `FurtherNotions.QuadraticCorrection.loopValue_slicePair_sub`: the change of the value.
-/

open Module Set Function AlgebraicTopology FloerAnalysis FloerAnalysis.LoopSurgery PoleDegree Canon
  FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}

/-- A winding over a unit of time is one over a turn of the circle. -/
theorem winds_of_hasLogShift {f : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) :
    Winds (fun θ => f (θ / (2 * π))) k := by
  obtain ⟨l, hl, he, hs⟩ := h
  refine ⟨fun θ => l (θ / (2 * π)), hl.comp (continuous_id.div_const _), fun θ => he _, ?_⟩
  have := hs 0
  rw [zero_add] at this
  simp only [div_self Real.two_pi_pos.ne', zero_div, this, add_sub_cancel_left]

/-- The determinant of two vectors of the slice and two others. -/
theorem tubeBasis_det_eq (x y : E3) (p q : TubeVector) :
    tubeBasis.det ![(x, (0 : ℝ)), p, (y, 0), q] =
      p.2 * tripleProduct x y q.1 - q.2 * tripleProduct x y p.1 := by
  rw [Basis.det_apply, Matrix.det_succ_row _ 3]
  simp [Basis.toMatrix_apply, tubeBasis_repr, Fin.sum_univ_four, Matrix.det_fin_three,
    Fin.succAbove, tripleProduct]
  ring

/-- A vector of the slice that is moved upwards and an independent one make with the part of the
image of the latter in the slice a positive basis. -/
theorem tripleProduct_slice_pos {M : TubeVector →L[ℝ] TubeVector} (hsq : ∀ v, M (M v) = -v)
    (hM : IsPositiveTubeMap M) {x y : E3} (hx : 0 < (M (x, 0)).2)
    (hxy : LinearIndependent ℝ ![x, y]) :
    0 < tripleProduct x y ((M (y, 0)).1 - ((M (y, 0)).2 / (M (x, 0)).2) • (M (x, 0)).1) := by
  have hli : LinearIndependent ℝ ![((x, (0 : ℝ)) : TubeVector), M (x, 0), (y, 0), M (y, 0)] := by
    refine linearIndependent_quadruple (J := (M : TubeVector →ₗ[ℝ] TubeVector)) hsq
      (fun h => hxy.ne_zero 0 (congrArg Prod.fst h)) fun c d h => ?_
    have h2 : d = 0 := by
      have := congrArg Prod.snd h
      simp only [ContinuousLinearMap.coe_coe, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero,
        zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hx.ne'
    have h3 := congrArg Prod.fst h
    simp only [h2, zero_smul, add_zero, Prod.smul_fst] at h3
    exact absurd (LinearIndependent.pair_iff.1 hxy c (-1) (by
      rw [h3, neg_one_smul, add_neg_cancel])).2 (by norm_num)
  have h0 : 0 < tubeBasis.det ![((x, (0 : ℝ)) : TubeVector), M (x, 0), (y, 0), M (y, 0)] := by
    refine (hM _ _).lt_of_ne' fun e => ?_
    let B := basisOfLinearIndependentOfCardEqFinrank hli (finrank_eq_card_basis tubeBasis).symm
    have hB := (tubeBasis.isUnit_det B).ne_zero
    rw [show (B : Fin 4 → TubeVector) = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
      at hB
    exact hB e
  rw [tubeBasis_det_eq] at h0
  have e : tripleProduct x y ((M (y, 0)).1 - ((M (y, 0)).2 / (M (x, 0)).2) • (M (x, 0)).1) =
      ((M (x, 0)).2 * tripleProduct x y (M (y, 0)).1 -
        (M (y, 0)).2 * tripleProduct x y (M (x, 0)).1) / (M (x, 0)).2 := by
    rw [eq_div_iff hx.ne']
    simp only [tripleProduct, Matrix.det_fin_three]
    simp
    field_simp
    ring
  rw [e]
  exact div_pos h0 hx

/-- **The change of the second field.**  The value of a primitive by pairs on the pairs of two
fields along a loop changes by minus the winding of the second field. -/
theorem loopValue_slicePair_sub {ψ : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}
    (h : IsPairPrimitive S ψ η) {b : Circle → X}
    {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b z)} (hA : IsTubeReading oX b A)
    (hb : ∀ z, b z ∉ S.punctures) {x y y' : C(Circle, E3)}
    (hx : ∀ z, 0 < upwards (A z) (S.J (b z)) (x z)) (hxy : ∀ z, LinearIndependent ℝ ![x z, y z])
    {k : ℤ} (hk : HasLogShift (fun t => acrossCoord (x (Circle.exp (2 * π * t)))
      (y (Circle.exp (2 * π * t))) (y' (Circle.exp (2 * π * t)))) k) :
    loopValue η (slicePair S hA hb x y') - loopValue η (slicePair S hA hb x y) = -(k : ℚ) := by
  set M : Circle → TubeVector →L[ℝ] TubeVector := fun z => tubeRead (A z) (S.J (b z)) with hM
  have hMc : Continuous M := continuous_tubeRead hA hb
  have hMx : ∀ z, 0 < (M z (x z, 0)).2 := hx
  let yJ : Circle → E3 := fun z =>
    (M z (y z, 0)).1 - ((M z (y z, 0)).2 / (M z (x z, 0)).2) • (M z (x z, 0)).1
  have hMv : ∀ v : C(Circle, E3), Continuous fun z => M z (v z, 0) := fun v =>
    hMc.clm_apply (v.continuous.prodMk continuous_const)
  have hyJ : Continuous yJ := (continuous_fst.comp (hMv y)).sub
    (((continuous_snd.comp (hMv y)).div (continuous_snd.comp (hMv x)) fun z => (hMx z).ne').smul
      (continuous_fst.comp (hMv x)))
  let r : Circle → ℂ := fun z => acrossCoord (x z) (y z) (y z)
  have hr : ∀ z, 0 < (r z).re := fun z => re_acrossCoord_self_pos (hxy z)
  have hr' : ∀ z, r z = ((r z).re : ℂ) := fun z => acrossCoord_self _ _
  have hr0 : ∀ z, r z ≠ 0 := fun z e => (hr z).ne' (by rw [e, Complex.zero_re])
  have hrc : Continuous r := continuous_acrossCoord x.continuous y.continuous y.continuous
  let μ : Circle → ℂ := fun z => acrossCoord (x z) (y z) (yJ z) / r z
  have hμc : Continuous μ := (continuous_acrossCoord x.continuous y.continuous hyJ).div hrc hr0
  have hdiv : ∀ z (c : ℂ), (c / r z).im = c.im / (r z).re := fun z c => by
    rw [hr' z, Complex.div_ofReal_im, Complex.ofReal_re]
  have hμ0 : ∀ z, 0 < (μ z).im := fun z => by
    rw [hdiv, im_acrossCoord]
    exact div_pos (mul_pos (norm_pos_iff.2 (by simpa using (hxy z).ne_zero 0))
      (tripleProduct_slice_pos (tubeRead_pair_sq hA (hb z)) (isPositiveTubeMap_tubeRead hA (hb z))
        (hMx z) (hxy z))) (hr z)
  let q : Circle → ℂ := fun z => acrossCoord (x z) (y z) (y' z) / r z
  have hqc : Continuous q :=
    (continuous_acrossCoord x.continuous y.continuous y'.continuous).div hrc hr0
  -- the coefficient of the second field
  let c : Circle → ℂ := fun z =>
    (((q z).re - (q z).im / (μ z).im * (μ z).re : ℝ) : ℂ) +
      (((q z).im / (μ z).im : ℝ) : ℂ) * Complex.I
  have hcc : Continuous c := by
    have h1 : Continuous fun z => (q z).im / (μ z).im := (Complex.continuous_im.comp hqc).div
      (Complex.continuous_im.comp hμc) fun z => (hμ0 z).ne'
    exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hqc).sub
      (h1.mul (Complex.continuous_re.comp hμc)))).add
        ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  have hcre : ∀ z, (c z).re = (q z).re - (q z).im / (μ z).im * (μ z).re ∧
      (c z).im = (q z).im / (μ z).im := fun z => by simp [c]
  have hqcz : ∀ z, ((c z).re : ℂ) + ((c z).im : ℂ) * μ z = q z := fun z => by
    rw [(hcre z).1, (hcre z).2]
    apply Complex.ext
    · simp
    · simp [div_mul_cancel₀ _ (hμ0 z).ne']
  have hper : ∀ f : Circle → ℂ, Periodic (fun θ => f (Circle.exp θ)) (2 * π) := fun f θ => by
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- its winding
  have hqw : Winds (fun θ => q (Circle.exp θ)) k := by
    have h1 := winds_of_hasLogShift hk
    have h2 : ∀ θ : ℝ, 2 * π * (θ / (2 * π)) = θ := fun θ => by field_simp
    simp only [h2] at h1
    obtain ⟨l, hl, he, hs⟩ := h1
    have hlog : Continuous fun θ => Real.log (r (Circle.exp θ)).re :=
      (Complex.continuous_re.comp (hrc.comp Circle.exp.continuous)).log fun θ => (hr _).ne'
    refine ⟨fun θ => l θ - (Real.log (r (Circle.exp θ)).re : ℝ),
      hl.sub (Complex.continuous_ofReal.comp hlog), fun θ => ?_, ?_⟩
    · rw [Complex.exp_sub, he, ← Complex.ofReal_exp, Real.exp_log (hr _), ← hr']
    · simp only [Circle.exp_two_pi, Circle.exp_zero, sub_sub_sub_cancel_right, hs]
  have hq0 : ∀ θ, q (Circle.exp θ) ≠ 0 := fun θ => by
    obtain ⟨l, -, hl, -⟩ := hqw
    exact fun e => Complex.exp_ne_zero _ ((hl θ).trans e)
  have hc0 : ∀ θ, c (Circle.exp θ) ≠ 0 := fun θ e => hq0 θ (by rw [← hqcz, e]; simp)
  obtain ⟨k', hk'⟩ := SpinClass.exists_winds (hcc.comp Circle.exp.continuous) hc0 (hper c)
  have hkk : k' = k := by
    have h1 := winds_re_add_im_mul (hμc.comp Circle.exp.continuous) (hper μ) (fun θ => hμ0 _)
      (hcc.comp Circle.exp.continuous) (hper c) hk'
    refine Winds.unique (g := fun θ => q (Circle.exp θ)) ?_ hqw
    exact (funext fun θ => hqcz (Circle.exp θ)) ▸ h1
  -- the second field in terms of the first pair
  have hcomb : ∀ z, ∃ a : ℂ, ((y' z, (0 : ℝ)) : TubeVector) = a.re • (x z, (0 : ℝ)) +
      a.im • M z (x z, 0) + (c z).re • (y z, (0 : ℝ)) + (c z).im • M z (y z, 0) := fun z => by
    obtain ⟨t, ht⟩ := exists_eq_smul_of_acrossCoord_eq_zero (hxy z)
      (d := y' z + (-(c z).re) • y z + (-(c z).im) • yJ z) (by
        rw [acrossCoord_add, acrossCoord_add, acrossCoord_smul, acrossCoord_smul]
        have := hqcz z
        simp only [q, μ] at this
        have h2 : acrossCoord (x z) (y z) (y z) = r z := rfl
        rw [h2]
        field_simp [hr0 z] at this
        push_cast
        linear_combination -this)
    refine ⟨⟨t, -((c z).im * ((M z (y z, 0)).2 / (M z (x z, 0)).2))⟩, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst]
      have e : y' z = t • x z + (c z).re • y z + (c z).im • yJ z := by
        rw [← ht]
        module
      rw [e]
      simp only [yJ]
      module
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, add_zero]
      have := (hMx z).ne'
      field_simp
      ring
  choose a ha using hcomb
  have hturn := h.turn (slicePair S hA hb x y) (slicePair S hA hb x y')
    (fun z => slicePair_mem hA hb (hx z).ne' (hxy z))
    (fun θ => ((1, 0), (a (Circle.exp θ), c (Circle.exp θ)))) (fun θ => ?_) k
    (by simpa [coordDet] using hkk ▸ hk')
  · exact hturn
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · show A (Circle.exp θ) (x (Circle.exp θ), 0) = S.complexComb _ _ ((1 : ℂ), (0 : ℂ))
      simp [combThrough, slicePair, pairSection]
    · show A (Circle.exp θ) (y' (Circle.exp θ), 0) = S.complexComb _ _ (_, _)
      rw [ha, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hA.apply_tubeRead, hA.apply_tubeRead]
      rfl

end FurtherNotions.QuadraticCorrection

end
