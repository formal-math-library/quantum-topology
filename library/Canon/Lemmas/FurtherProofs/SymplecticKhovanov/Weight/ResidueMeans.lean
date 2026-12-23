/-
The residue and the place of the pole of a holomorphic disc are means.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Residues as means

Near a holomorphic disc `w` with one pole `a`, with the residue `r`, real linear forms in the number
`r * p (w a)`, for holomorphic functions `p`, are means of linear forms in the submersion `p / f`
over a small circle about the pole.  So real conditions of this kind are conditions on a mean.

## Main definitions

* `SeidelSmith.IsNumerator J O f U p`: the functions `p`.
* `SeidelSmith.IsNumerator.circleMean`: the mean.

## Main results

* `SeidelSmith.IsNumerator.value_circleMean`: its value at a disc.
* `SeidelSmith.IsNumerator.exists_isGermOff`: the conditions near a disc.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O U : Set X} {f p : X → ℂ} {a : ℂ} {R : ℝ}

/-- The function `p` is holomorphic on the open subset `U`, and `p / f` is a submersion where it is
defined. -/
structure IsNumerator (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set X) (f : X → ℂ) (U : Set X)
    (p : X → ℂ) : Prop extends IsHolomorphicFunction J U p where
  surjective_div : ∀ x ∈ O ∩ U, f x ≠ 0 →
    Function.Surjective (derivAt (E := Fin d → ℂ) (fun x => p x / f x) x)

namespace IsNumerator

theorem contMDiffAt_div (hp : IsNumerator J O f U p) (hf : IsHolomorphicFunction J O f) {x : X}
    (hx : x ∈ O ∩ U) (h0 : f x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => p x / f x) x := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2⁻¹) (p x, f x) :=
    contDiffAt_fst.mul (ContDiffAt.comp (p x, f x) (contDiffAt_inv ℝ h0) contDiffAt_snd)
  simp only [div_eq_mul_inv]
  exact h.contMDiffAt.comp x ((hp.contMDiffOn.contMDiffAt (hp.isOpen.mem_nhds hx.2)).prodMk_space
    (hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hx.1)))

/-- The mean over the circle about `a` whose value is the form `L` in the residue of `p / f`, if
there is one pole in the disc. -/
def circleMean (hp : IsNumerator J O f U p) (hf : IsHolomorphicFunction J O f)
    (hR : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1) (hR0 : 0 < R) (L : ℂ →L[ℝ] (Fin k → ℝ)) :
    MeanCondition d X k where
  card := 2
  support := Complex.equivRealProdCLM '' sphere a R
  weight := (volume.restrict (Ioc 0 (2 * π))).map fun θ =>
    Complex.equivRealProdCLM (circleMap a R θ)
  source := univ ×ˢ ((O ∩ U) ∩ f ⁻¹' {0}ᶜ)
  toFun q := Complex.basisOneI.equivFunL (p q.2 / f q.2)
  coeff q := L.comp ((ContinuousLinearMap.mul ℝ ℂ ((2 * π : ℂ)⁻¹ *
    (Complex.equivRealProdCLM.symm q - a))).comp
      (Complex.basisOneI.equivFunL.symm : (Fin 2 → ℝ) →L[ℝ] ℂ))
  isCompact_support := (isCompact_sphere a R).image Complex.equivRealProdCLM.continuous
  support_subset := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hR z (sphere_subset_closedBall hz), mem_univ _⟩
  weight_univ_lt_top := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  weight_compl_support := by
    rw [Measure.map_apply (by fun_prop)
      ((isCompact_sphere a R).image Complex.equivRealProdCLM.continuous).measurableSet.compl]
    refine measure_mono_null (fun θ hθ => ?_) measure_empty
    exact hθ ⟨_, circleMap_mem_sphere a hR0.le θ, rfl⟩
  isOpen_source := isOpen_univ.prod ((hf.contMDiffOn.continuousOn.mono
    inter_subset_left).isOpen_inter_preimage (hf.isOpen.inter hp.isOpen) isOpen_compl_singleton)
  contMDiffOn_toFun q hq := (Complex.basisOneI.equivFunL.contDiff.contMDiff.contMDiffAt.comp q
    ((hp.contMDiffAt_div hf hq.2.1 hq.2.2).comp q contMDiffAt_snd)).contMDiffWithinAt
  surjective_mfderiv q hq := by
    rw [show (fun x => Complex.basisOneI.equivFunL (p x / f x)) =
      Complex.basisOneI.equivFunL ∘ fun x => p x / f x from rfl, mfderiv_comp q.2
        Complex.basisOneI.equivFunL.differentiableAt.mdifferentiableAt
          ((hp.contMDiffAt_div hf hq.2.1 hq.2.2).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
        ContinuousLinearEquiv.fderiv]
    exact Complex.basisOneI.equivFunL.surjective.comp (hp.surjective_div q.2 hq.2.1 hq.2.2)
  continuous_coeff := continuous_clm_apply.2 fun y => L.continuous.comp
    ((continuous_const.mul (Complex.equivRealProdCLM.symm.continuous.sub continuous_const)).mul
      continuous_const)

variable (hp : IsNumerator J O f U p) (hf : IsHolomorphicFunction J O f)
  (hR : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1) (hR0 : 0 < R) (L : ℂ →L[ℝ] (Fin k → ℝ))
  {u : C(closedBall (0 : ℂ) 1, X)} {b s : ℂ}

/-- The mean is defined at a disc with one pole, which lies in the circle. -/
theorem isDefinedAt_circleMean (h : HasResidue O f (stripForm u) b s) (hb : b ∈ ball a R)
    (hu : ∀ z ∈ closedBall a R, stripForm u (Complex.equivRealProdCLM z) ∈ O ∩ U) :
    (hp.circleMean hf hR hR0 L).IsDefinedAt (stripForm u) := by
  rintro _ ⟨z, hz, rfl⟩
  have hzR := sphere_subset_closedBall hz
  refine ⟨mem_univ _, hu z hzR, fun h0 => ?_⟩
  obtain rfl := (h.eq_zero_iff z (Ioo_subset_Icc_self (hR z hzR))).1 ⟨(hu z hzR).1, h0⟩
  exact (mem_ball.1 hb).ne hz

/-- **The value of the mean** is the form in the residue of `p / f`. -/
theorem value_circleMean (h : HasResidue O f (stripForm u) b s) (hb : b ∈ ball a R)
    (hu : ∀ z ∈ closedBall a R, stripForm u (Complex.equivRealProdCLM z) ∈ O ∩ U)
    (hd : DiffContOnCl ℂ (planeForm f (stripForm u)) (ball a R))
    (hd' : DiffContOnCl ℂ (planeForm p (stripForm u)) (ball a R)) :
    (hp.circleMean hf hR hR0 L).value (stripForm u) =
      L (s * p (stripForm u (Complex.equivRealProdCLM b))) := by
  set F := planeForm f (stripForm u) with hF
  set P := planeForm p (stripForm u) with hP
  have hF0 : ∀ z ∈ closedBall a R, F z = 0 ↔ z = b := fun z hz => by
    rw [← h.eq_zero_iff z (Ioo_subset_Icc_self (hR z hz))]
    exact (and_iff_right (hu z hz).1).symm
  have hFd : deriv F b = s⁻¹ := h.hasDerivAt.deriv
  have hdef := hp.isDefinedAt_circleMean hf hR hR0 L h hb hu
  have hint := MeanCondition.integrable_value hdef
  -- the residue as an integral over the interval
  have hcont : Continuous fun θ : ℝ => (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
      (P (circleMap a R θ) / F (circleMap a R θ)) := by
    have h1 : ∀ {G : ℂ → ℂ}, DiffContOnCl ℂ G (ball a R) →
        Continuous fun θ => G (circleMap a R θ) := fun hG =>
      (closure_ball a hR0.ne' ▸ hG.continuousOn).comp_continuous (continuous_circleMap a R)
        fun θ => circleMap_mem_closedBall a hR0.le θ
    refine (continuous_const.mul ((continuous_circleMap a R).sub continuous_const)).mul
      ((h1 hd').div (h1 hd) fun θ h0 => ?_)
    have h2 := (hF0 _ (circleMap_mem_closedBall a hR0.le θ)).1 h0
    exact (mem_ball.1 hb).ne (h2 ▸ circleMap_mem_sphere a hR0.le θ)
  have hres : ∫ θ in Ioc 0 (2 * π), (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
      (P (circleMap a R θ) / F (circleMap a R θ)) = s * P b := by
    have h1 := circleIntegral_div_eq hd hd' hb hF0 (by rw [hFd]; exact inv_ne_zero h.ne_zero)
    rw [hFd, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h1
    have h2 : ∀ θ : ℝ, (2 * π : ℂ)⁻¹ * (circleMap a R θ - a) *
        (P (circleMap a R θ) / F (circleMap a R θ)) = (2 * π * Complex.I : ℂ)⁻¹ *
          (deriv (circleMap a R) θ • (P (circleMap a R θ) / F (circleMap a R θ))) := fun θ => by
      rw [deriv_circleMap, smul_eq_mul, circleMap_sub_center, mul_inv]
      field_simp
    simp only [h2]
    rw [integral_const_mul, h1, div_inv_eq_mul]
    have : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    field_simp
  have hval : ∀ θ : ℝ, (hp.circleMean hf hR hR0 L).coeff (Complex.equivRealProdCLM
      (circleMap a R θ)) ((hp.circleMean hf hR hR0 L).toFun (Complex.equivRealProdCLM
        (circleMap a R θ), stripForm u (Complex.equivRealProdCLM (circleMap a R θ)))) =
      L ((2 * π : ℂ)⁻¹ * (circleMap a R θ - a) * (P (circleMap a R θ) / F (circleMap a R θ))) :=
    fun θ => by
      change L ((2 * π : ℂ)⁻¹ * (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM
        (circleMap a R θ)) - a) * Complex.basisOneI.equivFunL.symm (Complex.basisOneI.equivFunL
          (P (circleMap a R θ) / F (circleMap a R θ)))) = _
      simp only [ContinuousLinearEquiv.symm_apply_apply]
  refine (integral_map (by fun_prop) hint.aestronglyMeasurable).trans ?_
  simp only [hval]
  rw [L.integral_comp_comm (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self), hres]
  rfl

omit hp hf hR hR0 L in
/-- **Residues near a disc are means**: near a holomorphic disc with one pole the real linear forms
in the residue of `p / f` are the mean of conditions over a small circle. -/
theorem exists_isGermOff [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hp : IsNumerator J O f U p)
    (hf : IsPoleFunction J O f) (L : ℂ →L[ℝ] (Fin k → ℝ))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w) {r : ℂ} (h : HasResidue O f (stripForm w) a r)
    (haU : stripForm w (Complex.equivRealProdCLM a) ∈ U) {W : Set (ℝ × ℝ)}
    (hW : W ∈ 𝓝 (Complex.equivRealProdCLM a)) :
    ∃ g : MeanCondition d X k, g.card = 2 ∧ g.support ⊆ W \ {Complex.equivRealProdCLM a} ∧
      g.IsGermOff J {x | x ∈ O ∧ f x = 0} (fun u => L (residueAlong O f p (stripForm u))) w := by
  have hWa := Complex.equivRealProdCLM.continuous.continuousAt.preimage_mem_nhds hW
  have hre : Complex.re ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 a :=
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h.re_mem
  have hO : (fun z => stripForm w (Complex.equivRealProdCLM z)) ⁻¹' (O ∩ U) ∈ 𝓝 a := by
    refine ContinuousAt.preimage_mem_nhds ?_ ((hf.isOpen.inter hp.isOpen).mem_nhds
      ⟨((h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl).1, haU⟩)
    exact ContinuousAt.comp (f := Complex.equivRealProdCLM) (g := stripForm w)
      ((StripDisc.continuousOn_stripForm w).continuousAt (prod_mem_nhds
        (Icc_mem_nhds h.re_mem.1 h.re_mem.2) univ_mem))
          Complex.equivRealProdCLM.continuous.continuousAt
  obtain ⟨R, hR0, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hWa (inter_mem hre hO))
  have hR1 : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1 := fun z hz => (hR hz).2.1
  refine ⟨hp.circleMean hf.toIsHolomorphicFunction hR1 hR0 L, rfl, ?_,
    hp.isDefinedAt_circleMean _ hR1 hR0 L h (mem_ball_self hR0) fun z hz => (hR hz).2.2,
    fun l hl => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hR (sphere_subset_closedBall hz)).1, fun h0 => ?_⟩
    rw [Complex.equivRealProdCLM.injective h0] at hz
    exact hR0.ne (by simpa using hz)
  filter_upwards [hf.eventually_exists_hasResidue hJ hw hl h hR0 (fun z hz => ⟨hR1 z hz,
      (hR hz).2.2.1⟩) one_pos, hl.eventually_forall_mem hp.isOpen
        ((isCompact_closedBall a R).image Complex.equivRealProdCLM.continuous)
          (by rintro _ ⟨z, hz, rfl⟩; exact ⟨Ioo_subset_Icc_self (hR1 z hz), mem_univ _⟩)
            (by rintro _ ⟨z, hz, rfl⟩; exact (hR hz).2.2.2)] with u hu huU huJ
  obtain ⟨huO, b, hb, s, hs, -, -⟩ := hu huJ
  have huOU := fun z hz => (⟨huO z hz, huU _ ⟨z, hz, rfl⟩⟩ :
    stripForm u (Complex.equivRealProdCLM z) ∈ O ∩ U)
  have hd : ∀ {V : Set X} {g : X → ℂ}, IsHolomorphicFunction J V g →
      (∀ z ∈ closedBall a R, stripForm u (Complex.equivRealProdCLM z) ∈ V) →
        DiffContOnCl ℂ (planeForm g (stripForm u)) (ball a R) := fun hg hgV =>
    DifferentiableOn.diffContOnCl (by
      rw [closure_ball a hR0.ne']
      exact fun z hz => (hg.differentiableAt_planeForm hJ huJ (hR1 z hz)
        (hgV z hz)).differentiableWithinAt)
  rw [hs.residueAlong_eq, hp.value_circleMean _ hR1 hR0 L hs hb huOU
    (hd hf.toIsHolomorphicFunction huO) (hd hp.toIsHolomorphicFunction fun z hz => (huOU z hz).2)]

end IsNumerator

end SeidelSmith
