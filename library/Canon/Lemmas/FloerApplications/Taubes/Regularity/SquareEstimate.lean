/-
Functions of class L²_1 on a punctured surface are bounded by their images under an operator.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Functions
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareSpaces
import Canon.Lemmas.FloerAnalysis.TRI.RegularIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Jets

/-!
# Estimates in `L²`

An operator of Cauchy-Riemann type on a punctured surface, together with finitely many functions
that span its cokernel, is a map onto `L²` with a kernel of finite dimension.  So the size of a
function of class `L²_1` and of the coefficients is bounded by the size of their image, by one
integral against a density that is not zero on the kernel, and by a projection to the remaining
directions of the kernel.  The functions that are smooth off a finite set and bounded there with
their derivatives by a square integrable function are of class `L²_1`.

## Main results

* `FarFloer.Taubes.exists_norm_le_of_finrank_ker`: the bound for a map with a kernel of finite
  dimension.
* `FarFloer.Taubes.exists_chartPairing_eq`: integrals in a chart are continuous in `L²`.
* `FarFloer.Taubes.exists_jetValue_of_jetSize_le`: functions of class `L²_1`.
* `FarFloer.Taubes.exists_norm_le_of_forall_eq_add_sum`: the bound on a surface.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

/-- **The size of an unknown** of an operator with a kernel of finite dimension that is onto: by its
image, one functional and a projection in a larger space. -/
theorem exists_norm_le_of_finrank_ker {H G L : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {Φ : H →L[ℝ] G} (hΦ : Function.Surjective Φ) {d : ℕ}
    (hd : finrank ℝ Φ.ker = d + 1) {ν : H →L[ℝ] ℝ} {h₀ : H} (h0 : Φ h₀ = 0) (hν : ν h₀ ≠ 0)
    {ι : H →L[ℝ] L} (hι : Function.Injective ι) :
    ∃ (P : L →L[ℝ] EuclideanSpace ℝ (Fin d)) (C : ℝ), 0 < C ∧
      ∀ h, ‖h‖ ≤ C * (‖Φ h‖ + |ν h| + ‖P (ι h)‖) := by
  have : FiniteDimensional ℝ Φ.ker := Module.finite_of_finrank_eq_succ hd
  let μ : Φ.ker →ₗ[ℝ] ℝ := ν.toLinearMap ∘ₗ Φ.ker.subtype
  have h1 : finrank ℝ μ.ker = finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    have h1 : Function.Surjective μ := LinearMap.surjective fun h =>
      hν (LinearMap.congr_fun h (⟨h₀, h0⟩ : Φ.ker))
    have h2 := μ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 h1, finrank_top, finrank_self, hd] at h2
    simp
    lia
  let e := LinearEquiv.ofFinrankEq _ _ h1
  let j : μ.ker →ₗ[ℝ] L := ι.toLinearMap ∘ₗ Φ.ker.subtype ∘ₗ μ.ker.subtype
  have hj : Function.Injective j := hι.comp (Subtype.val_injective.comp Subtype.val_injective)
  obtain ⟨P, hP⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range
    (LinearMap.toContinuousLinearMap
      (e.toLinearMap ∘ₗ (LinearEquiv.ofInjective j hj).symm.toLinearMap))
  have hP' (n : μ.ker) : P (ι n) = e n := by
    have h2 := DFunLike.congr_fun hP (LinearEquiv.ofInjective j hj n)
    simpa [j] using h2.symm
  let Ψ := Φ.prod (ν.prod (P ∘L ι))
  have h2 : Ψ.ker = ⊥ := (Submodule.eq_bot_iff _).2 fun h hh => by
    have h2 : Φ h = 0 := congrArg Prod.fst hh
    have h3 : μ ⟨h, h2⟩ = 0 := congrArg (fun y => y.2.1) hh
    have h4 : e ⟨⟨h, h2⟩, h3⟩ = 0 := (hP' ⟨⟨h, h2⟩, h3⟩).symm.trans (congrArg (fun y => y.2.2) hh)
    exact congrArg (fun n : μ.ker => (n : H)) (e.map_eq_zero_iff.1 h4)
  have h3 : Ψ.range = ⊤ := Submodule.eq_top_iff'.2 fun ⟨y, c, w⟩ => by
    obtain ⟨h, rfl⟩ := hΦ y
    set h' := h + ((c - ν h) / ν h₀) • h₀
    have h3 (n : μ.ker) : Φ n = 0 := n.1.2
    have h4 (n : μ.ker) : ν n = 0 := n.2
    refine ⟨h' + e.symm (w - P (ι h')), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Ψ, h', h3, h0]
    · simp [Ψ, h', h4, div_mul_cancel₀ _ hν]
    · simp [Ψ, hP']
  let E := ContinuousLinearEquiv.ofBijective Ψ h2 h3
  refine ⟨P, ‖E.symm.toContinuousLinearMap‖ + 1, by positivity, fun h => ?_⟩
  have h4 : E.symm (Ψ h) = h := E.symm_apply_apply h
  refine (congrArg norm h4).symm.trans_le ((E.symm.toContinuousLinearMap.le_opNorm (Ψ h)).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (norm_nonneg _) (by positivity)))
  have h5 := norm_nonneg (Φ h)
  have h6 := abs_nonneg (ν h)
  have h7 := norm_nonneg (P (ι h))
  exact max_le (show ‖Φ h‖ ≤ _ by linarith) (max_le (show |ν h| ≤ _ by linarith)
    (show ‖P (ι h)‖ ≤ _ by linarith))

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ}
  [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- **The integral against a density in a chart** is continuous in `L²`. -/
theorem exists_chartPairing_eq {z₀ : v.Domain} {θ : ℂ → ℂ} (hθ : Continuous θ)
    (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior) :
    ∃ ν : SquareField hX →L[ℝ] ℝ, ∀ (G : SquareField hX) (f : v.Domain → ℂ),
      G =ᵐ[(surfaceMetric hX).volume] (fun z => f z) → ν G = chartPairing z₀ θ f := by
  have h := isCoordinate_chart hX z₀
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_surfaceFrame hX)
  set Ψ := (chartAt ℂ z₀).symm
  set a := fieldInChart v X z₀
  set K := tsupport θ
  have hK : MeasurableSet K := (isClosed_tsupport θ).measurableSet
  have hKt : K ⊆ (chartAt ℂ z₀).target := hθs.trans inter_subset_left
  have ha (w : ℂ) (hw : w ∈ K) : a w ≠ 0 := fun h0 => h.ne_zero (hθs hw) (by simp [h0])
  set K' : Set (surface v) := {z | (z : v.Domain) ∈ Ψ '' K}
  have hK' : IsCompact K' := by
    refine Subtype.isCompact_iff.2 ((congrArg IsCompact ?_).mpr
      (hθc.isCompact.image_of_continuousOn ((chartAt ℂ z₀).continuousOn_symm.mono hKt)))
    refine (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 ?_)
    exact image_subset_iff.2 (hθs.trans inter_subset_right)
  set κ : v.Domain → ℂ := fun z => ‖a (chartAt ℂ z₀ z)‖ ^ 2 • conj (θ (chartAt ℂ z₀ z))
  have hκ : ContinuousOn (fun z : surface v => κ z) K' := by
    have h1 : ContinuousOn (fun w => ‖a w‖ ^ 2 • conj (θ w)) K :=
      (((hX.contDiffOn z₀).continuousOn.mono hθs).norm.pow 2).smul
        (continuous_conj.comp hθ).continuousOn
    refine h1.comp (f := fun z : surface v => chartAt ℂ z₀ z) ?_ ?_
    · refine (chartAt ℂ z₀).continuousOn.comp continuous_subtype_val.continuousOn ?_
      rintro z ⟨w, hw, e⟩
      exact e ▸ (chartAt ℂ z₀).map_target (hKt hw)
    · rintro z ⟨w, hw, e⟩
      show chartAt ℂ z₀ (z : v.Domain) ∈ K
      rwa [← e, (chartAt ℂ z₀).right_inv (hKt hw)]
  have h1 : MemLp (K'.indicator fun z => κ z) 2 (surfaceMetric hX).volume := by
    obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hκ
    have : IsFiniteMeasure ((surfaceMetric hX).volume.restrict K') := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK'.measure_lt_top⟩
    exact (memLp_indicator_iff_restrict hK'.measurableSet).2
      (.of_bound (hκ.aestronglyMeasurable hK'.measurableSet) C
        (ae_restrict_of_forall_mem hK'.measurableSet hC))
  refine ⟨innerSL ℝ h1.toLp, fun G f hG => ?_⟩
  rw [innerSL_apply_apply, L2.inner_def]
  refine Eq.trans ?_ ((h.setIntegral_image hX hK hθs ((chartAt ℂ z₀).symm.injOn.mono hKt)
    fun z => ⟪κ z, f z⟫_ℝ).trans ?_)
  · rw [← integral_indicator hK'.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, hG] with z h3 h4
    rw [h3, h4]
    by_cases hz : z ∈ K' <;> simp [hz]
  · refine (setIntegral_congr_fun (g := fun w => (θ w * f (Ψ w)).re) hK fun w hw => ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_)
    · have h3 : ‖a w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (ha w hw))
      simp only [κ, Ψ, (chartAt ℂ z₀).right_inv (hKt hw), real_inner_smul_left, Complex.inner,
        conj_conj, norm_inv, RCLike.norm_conj, inv_pow, mul_comm (f _)]
      exact inv_mul_cancel_left₀ h3 _
    · simp [image_eq_zero_of_notMem_tsupport hw]

/-- Finite sets are null sets. -/
theorem ae_notMem_of_finite [CompactSpace v.Domain] {Z : Set v.Domain} (hZ : Z.Finite) :
    ∀ᵐ z : surface v ∂(surfaceMetric hX).volume, (z : v.Domain) ∉ Z :=
  measure_eq_zero_iff_ae_notMem.1 (isThin_of_finite (T := surfaceMetric hX)
    (S := {z : surface v | (z : v.Domain) ∈ Z}) (by simp)
    (hZ.preimage Subtype.val_injective.injOn)).measure_eq_zero

/-- **Functions that are smooth off a finite set** are of class `L²_1` if they and their derivatives
are bounded there by a square integrable function. -/
theorem exists_jetValue_of_jetSize_le [CompactSpace v.Domain]
    (hT : MemLp (fun z : surface v => T z) ⊤ (surfaceMetric hX).volume) {g : v.Domain → ℝ}
    (hg : ContinuousOn g v.interior)
    (hg2 : MemLp (fun z : surface v => g z) 2 (surfaceMetric hX).volume) {Z : Set v.Domain}
    (hZ : Z.Finite) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (v.interior \ Z))
    (h : ∀ z ∈ v.interior \ Z, jetSize X f z ≤ g z) : ∃ K : SobolevField hX,
      (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K =ᵐ[(surfaceMetric hX).volume]
        (fun z => f z) ∧
      surfaceMap hX hT K =ᵐ[(surfaceMetric hX).volume] (fun z => surfaceOperator v X T f z) ∧
      ∃ J : Lp ℝ 2 (surfaceMetric hX).volume, ‖J‖ ≤ 3 * ‖K‖ ∧
        ∀ᵐ z : surface v ∂(surfaceMetric hX).volume, jetSize X f z ≤ J z := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hS : IsThin (surfaceMetric hX) {z : surface v | (z : v.Domain) ∈ Z} :=
    isThin_of_finite (by simp) (hZ.preimage Subtype.val_injective.injOn)
  have hS0 := ae_notMem_of_finite hX hZ
  have h1 (z : surface v) (hz : (z : v.Domain) ∉ Z) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z :=
    hf.contMDiffAt ((isOpen_punctured.sdiff hZ.isClosed).mem_nhds ⟨z.2, hz⟩)
  have h2 (z : surface v) (hz : (z : v.Domain) ∉ Z) (i : Fin 2) :
      F.gradient (fun z : surface v => f z) z i =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (![1, I] i * X z) :=
    (MetricBundle.deriv_trivial i _ z).trans
      (frameDeriv_surfaceFrame ((h1 z hz).mdifferentiableAt (by simp)) i)
  have h3 (z : surface v) (hz : (z : v.Domain) ∉ Z) : jetSize X f z = ‖f z‖ +
      ‖F.gradient (fun z : surface v => f z) z 0‖ +
        ‖F.gradient (fun z : surface v => f z) z 1‖ := by
    rw [h2 z hz, h2 z hz]
    simp [jetSize]
  have h4 (z : surface v) (hz : (z : v.Domain) ∉ Z) : ‖f z‖ ≤ g z := by
    have := h z ⟨z.2, hz⟩
    rw [h3 z hz] at this
    linarith [norm_nonneg (F.gradient (fun z : surface v => f z) z 0),
      norm_nonneg (F.gradient (fun z : surface v => f z) z 1)]
  have h5 (z : surface v) (hz : (z : v.Domain) ∉ Z) :
      ‖F.gradient (fun z : surface v => f z) z‖ ≤ g z := by
    have := h z ⟨z.2, hz⟩
    rw [h3 z hz] at this
    have h6 := norm_nonneg (F.gradient (fun z : surface v => f z) z 0)
    have h7 := norm_nonneg (F.gradient (fun z : surface v => f z) z 1)
    refine (abs_le_of_sq_le_sq' ?_ ((norm_nonneg _).trans (h4 z hz))).2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (f z)]
  obtain ⟨K, hK, hK'⟩ := hS.exists_jet (hN.isExhaustion hX) (F := F) (u := fun z => f z)
    (fun z hz => MetricBundle.isSmoothAt_trivial.2 (contMDiffAt_subtype_iff.2 (h1 z hz)))
    hg.domRestrict hg2 h4 h5
  have h6 : surfaceMap hX hT K = _ := F.diracOperator_eq_add K
  refine ⟨K, hK, h6 ▸ ?_, ?_⟩
  · filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI]) K,
      coeFn_fieldMulL hT (F.jetValue K), hK, hK', hS0, Lp.coeFn_add
        (F.diracOperator ![.id ℝ ℂ, mulI] 0 K)
        (fieldMulL _ (fun z : surface v => T z) hT (F.jetValue K))] with z h4 h5 h6 h7 h8 h9
    rw [h9, Pi.add_apply, h4, h5, h6, h7, Fin.sum_univ_two, h2 z h8, h2 z h8,
      surfaceOperator_eq z.2 ((h1 z h8).mdifferentiableAt (by simp)).hasMFDerivAt]
    simp
    rfl
  · set N₀ := (Lp.memLp (F.jetValue K)).norm.toLp
    set N₁ := (Lp.memLp (F.jetGradient K)).norm.toLp
    refine ⟨N₀ + (2 : ℝ) • N₁, ?_, ?_⟩
    · have h7 : ‖N₀‖ ≤ ‖K‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm]
        exact WithLp.norm_fst_le _ K.1
      have h8 : ‖N₁‖ ≤ ‖K‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm]
        exact WithLp.norm_snd_le _ K.1
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_two]
      linarith
    · filter_upwards [hK, hK', hS0, Lp.coeFn_add N₀ ((2 : ℝ) • N₁), Lp.coeFn_smul (2 : ℝ) N₁,
        (Lp.memLp (F.jetValue K)).norm.coeFn_toLp, (Lp.memLp (F.jetGradient K)).norm.coeFn_toLp]
        with z h4 h5 h6 h7 h8 h9 h10
      rw [h7, Pi.add_apply, h8, Pi.smul_apply, h9, h10, h4, h5, h3 z h6, smul_eq_mul]
      linarith [PiLp.norm_apply_le (F.gradient (fun z : surface v => f z) z) 0,
        PiLp.norm_apply_le (F.gradient (fun z : surface v => f z) z) 1]

variable [CompactSpace v.Domain] (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
include hA

/-- **The size of a function and of parameters**, by the image under an operator onto `L²`, one
integral and a projection. -/
theorem exists_norm_le_of_forall_eq_add_sum {n : ℤ} (hn : HasSurfaceIndex v σ X T n)
    {q : ℕ} {Y : Fin q → v.Domain → ℂ} (hY : ∀ i, Y i ∈ surfaceTests v)
    (hYs : ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, ∃ c : Fin q → ℝ,
      ∀ z, surfaceOperator v X T f z + ∑ i, c i • Y i z = g z)
    {z₀ : v.Domain} {θ : ℂ → ℂ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior)
    {τ : v.Domain → ℂ} (hτ : τ ∈ surfaceFields v σ) (hτ0 : surfaceOperator v X T τ = 0)
    (hτθ : chartPairing z₀ θ τ ≠ 0) :
    ∃ d : ℕ, (d : ℤ) + 1 = n + q ∧
      ∃ (P : EuclideanSpace ℝ (Fin q) × SquareField hX →L[ℝ] EuclideanSpace ℝ (Fin d)) (C : ℝ),
        0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin q)) (K : SobolevField hX) (f : v.Domain → ℂ)
          (J : Lp ℝ 2 (surfaceMetric hX).volume),
          (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K =ᵐ[(surfaceMetric hX).volume]
            (fun z => f z) → chartPairing z₀ θ f = 0 →
          (∀ᵐ z : surface v ∂(surfaceMetric hX).volume,
            ‖surfaceMap hX (hT.memLp hX) K z + ∑ i, x i • Y i z‖ ≤ J z) →
          ‖(x, K)‖ ≤ C * (‖J‖ +
            ‖P (x, (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K)‖) := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  set D := surfaceMap hX (hT.memLp hX)
  have hD : ContinuousLinearMap.IsFredholm D := hT.isFredholm_surfaceMap hX hA
  let S : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] surfaceTests v :=
    ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).toLinearMap.smulRight
      ⟨Y i, hY i⟩
  have hS (x : EuclideanSpace ℝ (Fin q)) (z : v.Domain) : (S x).1 z = ∑ i, x i • Y i z := by
    simp [S]
  let Φ := (LinearMap.toContinuousLinearMap (squareTest hX ∘ₗ S)).coprod D
  have hΦ (x : EuclideanSpace ℝ (Fin q)) (K : SobolevField hX) :
      Φ (x, K) =ᵐ[(surfaceMetric hX).volume] fun z => D K z + ∑ i, x i • Y i z := by
    filter_upwards [Lp.coeFn_add (squareTest hX (S x)) (D K), coeFn_squareTest hX (S x)]
      with z h2 h3
    rw [← hS, add_comm, ← h3]
    exact h2
  have h1 : Function.Surjective Φ := fun G => by
    obtain ⟨g, hg⟩ := (squareSpaces hX).surjective_mkQ_value hD (D.range.mkQ G)
    obtain ⟨K₁, hK₁⟩ := (Submodule.Quotient.eq D.range).1 hg.symm
    obtain ⟨f, hf, c, hc⟩ := hYs g (surfaceSpace_one_le σ g.2)
    have h2 : surfaceOperator v X T f = g - ∑ i, c i • Y i := by
      ext z
      simp [← hc z]
    have h3 : surfaceOperator v X T f ∈ surfaceSpace v 1 := h2 ▸ sub_mem g.2 (sum_mem fun i _ =>
      (surfaceSpace v 1).smul_mem _ (surfaceTests_le_surfaceSpace 1 (hY i)))
    obtain ⟨K, hK⟩ := hT.exists_isJet hX hA hf ((mem_surfaceSpace_one σ).1 h3).2.2
    have h4 : Φ (WithLp.toLp 2 c, K) = (squareSpaces hX).value g := Lp.ext <| by
      filter_upwards [hΦ (WithLp.toLp 2 c) K, surfaceMap_ae_eq hX (hT.memLp hX) hK,
        coeFn_value_squareSpaces hX g] with z h4 h5 h6
      rw [h4, h5, h6]
      exact hc z
    refine ⟨(WithLp.toLp 2 c, K) + (0, K₁), ?_⟩
    rw [map_add, h4]
    simp [Φ, show D K₁ = G - _ from hK₁]
  have h2 : Φ.comp (.inr ℝ _ _) = D := by simp [Φ]
  obtain ⟨h3, h4⟩ := FloerAnalysis.finrank_ker_of_surjective Φ h1 (h2 ▸ hD)
  rw [h2, (hasSurfaceIndex_iff_index_surfaceMap hX hT hA).1 hn, finrank_euclideanSpace_fin] at h4
  obtain ⟨Kτ, hKτ⟩ := hT.exists_isJet hX hA hτ fun p _ => ⟨1, one_pos, hτ0 ▸ isBigO_zero _ _⟩
  obtain ⟨ν, hν⟩ := exists_chartPairing_eq hX hθ hθc hθs
  have h5 : ν (F.jetValue Kτ) ≠ 0 := hν _ _ hKτ.fst_ae_eq ▸ hτθ
  have h6 : Φ (0, Kτ) = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 <| by
    filter_upwards [hΦ 0 Kτ, surfaceMap_ae_eq hX (hT.memLp hX) hKτ] with z h6 h7
    simp [h6, h7, D, hτ0]
  have h7 : Nontrivial Φ.ker := ⟨⟨(0, Kτ), h6⟩, 0, fun h => h5 (by
    rw [show Kτ = 0 from congrArg (fun y : Φ.ker => y.1.2) h, map_zero, map_zero])⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero (finrank_pos (R := ℝ) (M := Φ.ker)).ne'
  obtain ⟨P, C, hC, h8⟩ := exists_norm_le_of_finrank_ker h1 hd (ν := ν ∘L F.jetValue ∘L .snd ℝ _ _)
    h6 h5 (ι := (ContinuousLinearMap.id ℝ _).prodMap F.jetValue)
      (Function.injective_id.prodMap (MetricBundle.injective_jetValue _))
  refine ⟨d, ?_, P, C, hC, fun x K f J hK hf hJ => (h8 (x, K)).trans ?_⟩
  · rw [← h4, hd]
    simp
  · have h9 : ν (F.jetValue K) = 0 := (hν _ _ hK).trans hf
    have h10 : ‖Φ (x, K)‖ ≤ ‖J‖ := Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [hΦ x K, hJ] with z h10 h11
      exact h10 ▸ h11.trans (le_abs_self _)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC.le
    simpa [h9] using h10

end FarFloer.Taubes
