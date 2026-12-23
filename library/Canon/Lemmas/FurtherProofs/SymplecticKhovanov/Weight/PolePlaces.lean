/-
The residue of a holomorphic disc with one pole, and the place of the pole in the strip, are means.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ResidueMeans

/-!
# The place of a pole in the strip

Near a holomorphic disc with one pole the residue `r`, and its product with the place `a` of the
pole in the strip, are the integrals of `1 / f` and `z / f` along the disc over a small circle.  So
they are means of linear forms in the submersion `1 / f`.

## Main definitions and results

* `SeidelSmith.IsPoleFunction.placeMean`: the mean.
* `SeidelSmith.IsPoleFunction.exists_placeMean`: its value at the discs nearby.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace SeidelSmith.IsPoleFunction

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {a : ℂ} {R : ℝ}
  (hf : IsPoleFunction J O f)

include hf in
/-- The function `1 / f` is a submersion. -/
theorem isNumerator_one : IsNumerator J O f univ fun _ => 1 where
  isOpen := isOpen_univ
  contMDiffOn := contMDiffOn_const
  holomorphic s _ x _ v := by
    have h : derivAt (E := Fin d → ℂ) (fun _ : X => (1 : ℂ)) x = 0 := mfderiv_const
    rw [h, zero_apply, zero_apply, mul_zero]
  surjective_div x hx h0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f x :=
      (hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have h2 := ((hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp x
      h1.hasMFDerivAt
    intro c
    obtain ⟨v, hv⟩ := hf.surjective x hx.1 (-f x ^ 2 * c)
    refine ⟨v, ?_⟩
    have h3 : derivAt (E := Fin d → ℂ) (fun x => 1 / f x) x v = derivAt f x v * -(f x ^ 2)⁻¹ := by
      simp only [one_div]
      exact DFunLike.congr_fun h2.mfderiv v
    rw [h3, hv]
    field_simp

/-- The mean over the circle about `a` whose value is the form `L` in the residue `r` and the number
`r * b`, if there is one pole `b` in the disc. -/
def placeMean (hR : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1) (hR0 : 0 < R)
    (L : ℂ × ℂ →L[ℝ] (Fin k → ℝ)) : MeanCondition d X k where
  __ := hf.isNumerator_one.circleMean hf.toIsHolomorphicFunction hR hR0
    (0 : ℂ →L[ℝ] (Fin k → ℝ))
  coeff q := L.comp (((ContinuousLinearMap.mul ℝ ℂ ((2 * π : ℂ)⁻¹ *
    (Complex.equivRealProdCLM.symm q - a))).prod (ContinuousLinearMap.mul ℝ ℂ ((2 * π : ℂ)⁻¹ *
      (Complex.equivRealProdCLM.symm q - a) * Complex.equivRealProdCLM.symm q))).comp
        (Complex.basisOneI.equivFunL.symm : (Fin 2 → ℝ) →L[ℝ] ℂ))
  continuous_coeff := continuous_clm_apply.2 fun y => by
    have h := Complex.equivRealProdCLM.symm.continuous
    exact L.continuous.comp (((continuous_const.mul (h.sub continuous_const)).mul
      continuous_const).prodMk (((continuous_const.mul (h.sub continuous_const)).mul h).mul
        continuous_const))

variable (hR : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1) (hR0 : 0 < R)
  (L : ℂ × ℂ →L[ℝ] (Fin k → ℝ)) {u : C(closedBall (0 : ℂ) 1, X)} {b s : ℂ}

/-- The mean is defined at a disc with one pole, which lies in the circle. -/
theorem isDefinedAt_placeMean (h : HasResidue O f (stripForm u) b s) (hb : b ∈ ball a R)
    (hu : ∀ z ∈ closedBall a R, stripForm u (Complex.equivRealProdCLM z) ∈ O) :
    (hf.placeMean hR hR0 L).IsDefinedAt (stripForm u) :=
  hf.isNumerator_one.isDefinedAt_circleMean hf.toIsHolomorphicFunction hR hR0
    (0 : ℂ →L[ℝ] (Fin k → ℝ)) h hb fun z hz => ⟨hu z hz, mem_univ _⟩

/-- **The value of the mean.** -/
theorem value_placeMean (h : HasResidue O f (stripForm u) b s) (hb : b ∈ ball a R)
    (hu : ∀ z ∈ closedBall a R, stripForm u (Complex.equivRealProdCLM z) ∈ O)
    (hd : DiffContOnCl ℂ (planeForm f (stripForm u)) (ball a R)) :
    (hf.placeMean hR hR0 L).value (stripForm u) = L (s, s * b) := by
  set F := planeForm f (stripForm u) with hF
  have hF0 : ∀ z ∈ closedBall a R, F z = 0 ↔ z = b := fun z hz => by
    rw [← h.eq_zero_iff z (Ioo_subset_Icc_self (hR z hz))]
    exact (and_iff_right (hu z hz)).symm
  have hFd : deriv F b = s⁻¹ := h.hasDerivAt.deriv
  have hint := MeanCondition.integrable_value (hf.isDefinedAt_placeMean hR hR0 L h hb hu)
  have key {p : ℂ → ℂ} (hp : Differentiable ℂ p) :
      (Continuous fun θ : ℝ => (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
        (p (circleMap a R θ) / F (circleMap a R θ))) ∧
      ∫ θ in Ioc 0 (2 * π), (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
        (p (circleMap a R θ) / F (circleMap a R θ)) = s * p b := by
    refine ⟨(continuous_const.mul ((continuous_circleMap a R).sub continuous_const)).mul
      ((hp.continuous.comp (continuous_circleMap a R)).div ((closure_ball a hR0.ne' ▸
        hd.continuousOn).comp_continuous (continuous_circleMap a R) fun θ =>
          circleMap_mem_closedBall a hR0.le θ) fun θ h0 => ?_), ?_⟩
    · have h2 := (hF0 _ (circleMap_mem_closedBall a hR0.le θ)).1 h0
      exact (mem_ball.1 hb).ne (h2 ▸ circleMap_mem_sphere a hR0.le θ)
    · have h1 := circleIntegral_div_eq hd hp.diffContOnCl hb hF0
        (by rw [hFd]; exact inv_ne_zero h.ne_zero)
      rw [hFd, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h1
      have h2 : ∀ θ : ℝ, (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
          (p (circleMap a R θ) / F (circleMap a R θ)) = (2 * π * Complex.I : ℂ)⁻¹ *
            (deriv (circleMap a R) θ • (p (circleMap a R θ) / F (circleMap a R θ))) := fun θ => by
        rw [deriv_circleMap, smul_eq_mul, circleMap_sub_center, mul_inv]
        field_simp
      simp only [h2]
      rw [integral_const_mul, h1, div_inv_eq_mul]
      have : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      field_simp
  obtain ⟨hc1, h1⟩ := key (differentiable_const 1)
  obtain ⟨hc2, h2⟩ := key differentiable_id
  have hval : ∀ θ : ℝ, (hf.placeMean hR hR0 L).coeff (Complex.equivRealProdCLM
      (circleMap a R θ)) ((hf.placeMean hR hR0 L).toFun (Complex.equivRealProdCLM
        (circleMap a R θ), stripForm u (Complex.equivRealProdCLM (circleMap a R θ)))) =
      L ((2 * π : ℂ)⁻¹ * (circleMap a R θ - a) * (1 / F (circleMap a R θ)),
        (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) * (id (circleMap a R θ) / F (circleMap a R θ))) :=
    fun θ => by
      change L (_ * Complex.basisOneI.equivFunL.symm (Complex.basisOneI.equivFunL
          (1 / F (circleMap a R θ))), _ * Complex.basisOneI.equivFunL.symm
            (Complex.basisOneI.equivFunL (1 / F (circleMap a R θ)))) = _
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      congr 2
      simp only [id]
      ring
  refine (integral_map (by fun_prop) hint.aestronglyMeasurable).trans ?_
  have hi {g : ℝ → ℂ} (hg : Continuous g) : IntegrableOn g (Ioc 0 (2 * π)) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [hval]
  rw [L.integral_comp_comm ((hi hc1).prodMk (hi hc2)), integral_pair (hi hc1) (hi hc2), h1, h2]
  simp

include hf in
/-- **The residue and the place of the pole are means**: near a holomorphic disc with one pole the
discs have one pole `b` with a residue `s`, and the mean has the value `L (s, s * b)`. -/
theorem exists_placeMean [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w)
    (hwb : ¬(w StripPath.bottomPoint ∈ O ∧ f (w StripPath.bottomPoint) = 0))
    (hwt : ¬(w StripPath.topPoint ∈ O ∧ f (w StripPath.topPoint) = 0)) {r : ℂ}
    (h : HasResidue O f (stripForm w) a r) :
    ∃ g : MeanCondition d X k, g.IsDefinedAt (stripForm w) ∧
      ∀ᶠ u in 𝓝 w, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → g.IsDefinedAt (stripForm u) ∧
        ∃ b s, HasResidue O f (stripForm u) b s ∧ g.value (stripForm u) = L (s, s * b) := by
  have hO : (fun z => stripForm w (Complex.equivRealProdCLM z)) ⁻¹' O ∈ 𝓝 a := by
    refine ContinuousAt.preimage_mem_nhds ?_ (hf.isOpen.mem_nhds
      ((h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl).1)
    exact ContinuousAt.comp (f := Complex.equivRealProdCLM) (g := stripForm w)
      ((StripDisc.continuousOn_stripForm w).continuousAt (prod_mem_nhds
        (Icc_mem_nhds h.re_mem.1 h.re_mem.2) univ_mem))
          Complex.equivRealProdCLM.continuous.continuousAt
  obtain ⟨R, hR0, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h.re_mem) hO)
  have hR1 : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1 := fun z hz => (hR hz).1
  refine ⟨hf.placeMean hR1 hR0 L, hf.isDefinedAt_placeMean hR1 hR0 L h (mem_ball_self hR0)
    fun z hz => (hR hz).2, ?_⟩
  filter_upwards [hf.eventually_exists_hasResidue hJ hw (isNearOff_nhds hf.isClosed hwb hwt) h hR0
    (fun z hz => hR hz) one_pos] with u hu huJ
  obtain ⟨huO, b, hb, s, hs, -, -⟩ := hu huJ
  refine ⟨hf.isDefinedAt_placeMean hR1 hR0 L hs hb huO, b, s, hs,
    hf.value_placeMean hR1 hR0 L hs hb huO (DifferentiableOn.diffContOnCl ?_)⟩
  rw [closure_ball a hR0.ne']
  exact fun z hz => (hf.differentiableAt_planeForm hJ huJ (hR1 z hz)
    (huO z hz)).differentiableWithinAt

end SeidelSmith.IsPoleFunction
