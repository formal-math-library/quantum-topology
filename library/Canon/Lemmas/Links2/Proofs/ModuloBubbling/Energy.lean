/-
The energy of a map of the strip and the Dirichlet integral read in a normed space.
-/
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration
import Canon.Lemmas.Links2.ModuloBubbling.SmallEnergy
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy

/-!
# The energy for a metric and the Dirichlet integral

The energy of a map of the strip is measured by a Riemannian metric on the target, its Dirichlet
integral in a normed space in which the target is embedded.  On a compact manifold each is at most
a constant times the other.

## Main results

* `Published2.Links.ModuloBubbling.exists_energy_comparison`: the constant.
-/

open Bundle Set Filter MeasureTheory Metric FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace Published2.Links.ModuloBubbling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T₀ T₁ : Set X} {e : X → W}

/-- A Riemannian metric on a compact manifold is bounded by the length of the image under an
immersion into a normed space. -/
theorem exists_forall_inner_le [FiniteDimensional ℝ W] [CompactSpace X]
    (T : IsStripTarget (E := E) T₀ T₁ e)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      G.inner x v v ≤ C * ‖(show W from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x v)‖ ^ 2 := by
  have hloc : ∀ x₀ : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      G.inner x v v ≤ C * ‖(show W from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x v)‖ ^ 2 := by
    intro x₀
    obtain ⟨C, hC, hg⟩ := Published2.ModuloBubbling.exists_inner_le G x₀
    obtain ⟨V, U, L, hV, hxV, hVs, hU, hVU, hL, hLe⟩ := T.exists_leftInverse x₀
    set B := ‖fderiv ℝ L (e x₀)‖ + 1
    have hB : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ L (e x)‖ < B :=
      (((hL.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
        (hU.mem_nhds (hVU hxV))).comp T.contMDiff.continuous.continuousAt).norm.eventually_lt
          continuousAt_const (lt_add_one _)
    refine ⟨C * B ^ 2, by positivity, ?_⟩
    filter_upwards [hg, hB, hV.mem_nhds hxV] with x hx hxB hxV v
    refine (hx v).trans ?_
    have h1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ x v =
        fderiv ℝ L (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x v) := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (hVs hxV)]
      have h2 : extChartAt 𝓘(ℝ, E) x₀ =ᶠ[𝓝 x] L ∘ e := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        exact (hLe y hy).symm
      rw [h2.mfderiv_eq, mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.2
        ((hL.contDiffAt (hU.mem_nhds (hVU hxV))).differentiableAt (by simp)))
          (T.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    rw [h1, mul_assoc, ← mul_pow]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hxB.le (norm_nonneg (E := W) _))
  choose C hC0 hC using hloc
  obtain ⟨s, hs, hcov⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ => hC x
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg fun i _ => hC0 i, fun x v => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
  exact (hxi v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC0 j) hi) (by positivity))

omit [FiniteDimensional ℝ E] in
/-- The energy of a map of the strip as an integral over the open strip in real coordinates. -/
theorem energy_strip_eq
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)
    {v : ℝ × ℝ → X} (hv : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (Ioo (0 : ℝ) 1 ×ˢ univ))
    (A : Set (ℝ × ℝ)) :
    energy G (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ ∩ A))
        (fun z => v (Complex.equivRealProd z)) =
      2⁻¹ * ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, ENNReal.ofReal
        (G.inner (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (1, 0)) +
          G.inner (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (0, 1))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (0, 1))) := by
  have hae : (Icc (0 : ℝ) 1 ×ˢ univ ∩ A : Set (ℝ × ℝ)) =ᵐ[volume] (Ioo (0 : ℝ) 1 ×ˢ univ ∩ A :) :=
    ae_eq_set_inter (Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm (ae_eq_refl _)) (ae_eq_refl _)
  have hS : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod MeasurableSet.univ)
  rw [energy, ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  congr 1
  refine (setLIntegral_congr
    (Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq hae)).trans
      (lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (preimage_mono inter_subset_left) (ae_restrict_of_forall_mem hS fun z hz => ?_)))
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (Complex.equivRealProdCLM z) :=
    (hv _ hz).mdifferentiableAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
  have h2 : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => v (Complex.equivRealProd z)) z a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM a) := by
    intro a
    have h3 := mfderiv_comp z h1
      (Complex.equivRealProdCLM.differentiableAt (x := z)).mdifferentiableAt
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at h3
    exact DFunLike.congr_fun h3 a
  simp only [h2, Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.measurableEquivRealProd_apply]
  rfl

/-- **Energy and Dirichlet integral.**  On maps of the strip into a compact manifold the energy for
a Riemannian metric and the Dirichlet integral, read in the normed space in which the manifold is
embedded, bound each other up to one constant factor. -/
theorem exists_energy_comparison [FiniteDimensional ℝ W] [CompactSpace X]
    (T : IsStripTarget (E := E) T₀ T₁ e)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ v : ℝ × ℝ → X,
      MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (Ioo (0 : ℝ) 1 ×ˢ univ) → ∀ A : Set (ℝ × ℝ),
        ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) p‖ ^ 2) ≤
          C * energy G (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ ∩ A))
            (fun z => v (Complex.equivRealProd z)) ∧
        energy G (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ ∩ A))
            (fun z => v (Complex.equivRealProd z)) ≤
          C * ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) p‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_sq_norm_mfderiv_le G T.contMDiff isCompact_univ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_inner_le T G
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  refine ⟨(4 * C₁ + C₂ + 1).toNNReal, Real.toNNReal_pos.2 (by positivity), fun v hv A => ?_⟩
  rw [energy_strip_eq G hv A]
  set Q : ℝ × ℝ → ℝ := fun p => G.inner (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (1, 0)) +
    G.inner (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (0, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (0, 1)) with hQ
  -- the two densities
  have hpt : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderiv ℝ (e ∘ v) p‖ ^ 2 ≤ 2 * C₁ * Q p ∧ Q p ≤ 2 * C₂ * ‖fderiv ℝ (e ∘ v) p‖ ^ 2 := by
    intro p hp
    have hvp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p :=
      (hv _ hp).mdifferentiableAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    set L := fderiv ℝ (e ∘ v) p with hL
    have hLa : ∀ a : ℝ × ℝ, L a = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e (v p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p a) := fun a => by
      rw [hL, ← mfderiv_eq_fderiv, mfderiv_comp p (T.contMDiff.mdifferentiableAt (by simp)) hvp]
      rfl
    have h1 : ‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2 ≤ C₁ * Q p := by
      rw [hLa, hLa, hQ, mul_add]
      exact add_le_add (h₁ _ (mem_univ _) _) (h₁ _ (mem_univ _) _)
    have h2 : Q p ≤ C₂ * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) := by
      rw [hLa, hLa, hQ, mul_add]
      exact add_le_add (h₂ _ _) (h₂ _ _)
    have h3 : ‖L (1, 0)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (1, 0)
    have h4 : ‖L (0, 1)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (0, 1)
    constructor
    · linarith [Symplectic.GromovCompactness.sq_norm_le_of_basis L]
    · refine h2.trans ?_
      rw [mul_comm 2 C₂, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₂
      nlinarith [norm_nonneg (L (1, 0)), norm_nonneg (L (0, 1))]
  have hmono : ∀ f g : ℝ × ℝ → ℝ, ∀ c : ℝ, 0 ≤ c → (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      f p ≤ c * g p) → ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, ENNReal.ofReal (f p) ≤
        ENNReal.ofReal c * ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ univ ∩ A, ENNReal.ofReal (g p) := by
    intro f g c hc h
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_of_forall_mem hS fun p hp => ?_))
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h p hp)
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  constructor
  · refine (hmono _ Q _ (by positivity) fun p hp => (hpt p hp).1).trans ?_
    rw [← mul_assoc]
    gcongr
    rw [← ENNReal.ofReal, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (mul_le_mul_right (hmono Q _ _ (by positivity) fun p hp => (hpt p hp).2) _).trans ?_
    rw [← mul_assoc]
    gcongr
    rw [← ENNReal.ofReal, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
      mul_comm 2⁻¹, h2, one_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end Published2.Links.ModuloBubbling
