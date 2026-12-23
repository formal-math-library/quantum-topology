/-
Weak gauge transformations over a bifold in the charts.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.LinearSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartDerivatives
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartMeasure
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalJetError
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge

/-!
# Weak gauge transformations in the charts of a bifold

A weak gauge transformation over a bifold is a section of local class `L²_1`.  Let it carry a
continuous connection to a smooth one.  Then it is of class `C¹` in the frames of the charts, after
a change on a set of measure zero.

## Main result

* `FurtherProofs.Orbifold.Official.exists_contDiffOn_of_isWeakGauge`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open FarTopology.Excision.CovariantNorm (volume_setOf_not_isFree)
open FarTopology.Excision.ParallelFrame (spinCLM spinCLM_apply)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul)
open FurtherProofs.PropertyP (ConvergesLocally)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ}

/-- A linear map is bounded by its values at the vectors of the coordinates. -/
private theorem opNorm_le_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Coord n →L[ℝ] V) : ‖T‖ ≤ ∑ μ, ‖T (EuclideanSpace.single μ 1)‖ := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  have h1 : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext ν
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v μ) (norm_nonneg _)

/-- Bounded weak solutions of a linear system for the partial derivatives. -/
private theorem exists_contDiffOn_of_tendsto_pderiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {O : Set (Coord n)} (hO : IsOpen O)
    {w : ℕ → Coord n → V} (hw : ∀ k, ContDiffOn ℝ 1 (w k) O) {u : Coord n → V}
    (hum : AEStronglyMeasurable u (volume.restrict O)) {C : ℝ} (hu : ∀ x ∈ O, ‖u x‖ ≤ C)
    {R : Fin n → Coord n → V →L[ℝ] V} (hR : ∀ μ, ContinuousOn (R μ) O)
    (h0 : ∀ K ⊆ O, IsCompact K →
      Tendsto (fun k => eLpNorm (fun x => w k x - u x) 2 (volume.restrict K)) atTop (𝓝 0))
    (h1 : ∀ K ⊆ O, IsCompact K → Tendsto (fun k => eLpNorm
      (fun x => ∑ μ, ‖pderiv μ (w k) x - R μ x (u x)‖) 2 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ v : Coord n → V, ContDiffOn ℝ 1 v O ∧ v =ᵐ[volume.restrict O] u ∧
      ∀ x ∈ O, ∀ μ, pderiv μ v x = R μ x (v x) := by
  let L (x : Coord n) : V →L[ℝ] Coord n →L[ℝ] V :=
    ∑ μ, (ContinuousLinearMap.smulRightL ℝ (Coord n) V (EuclideanSpace.proj μ)).comp (R μ x)
  have hL (x : Coord n) (q : V) (μ : Fin n) : L x q (EuclideanSpace.single μ 1) = R μ x q := by
    simp [L]
  have h2 (K : Set (Coord n)) (hKO : K ⊆ O) (hK : IsCompact K) : Tendsto (fun k =>
      eLpNorm (fun x => fderiv ℝ (w k) x - L x (u x)) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 K hKO hK)
      (fun _ => zero_le) fun k => eLpNorm_mono_real fun x => (opNorm_le_sum _).trans_eq
        (Finset.sum_congr rfl fun μ _ => ?_)
    rw [_root_.sub_apply, hL, pderiv]
  obtain ⟨v, hv, hvu, hvd⟩ := Manifold.SobolevEmbedding.exists_contDiffOn_of_tendsto (k := 0)
    (L := L) hO hw hum hu (contDiffOn_zero.2 (continuousOn_finsetSum _ fun μ _ =>
      continuousOn_const.clm_comp (hR μ))) h0 h2
  refine ⟨v, by simpa using hv, hvu, fun x hx μ => ?_⟩
  rw [pderiv, hvd x hx, hL]

/-- The right hand side of the equation of a gauge transformation. -/
private def gaugeDeriv (b c : End3) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (spinCLM c) - ContinuousLinearMap.mul ℝ ℍ[ℝ] (spinCLM b)

private theorem gaugeDeriv_apply (b c : End3) (q : ℍ[ℝ]) :
    gaugeDeriv b c q = q * spinValue c - spinValue b * q := by
  simp [gaugeDeriv, spinCLM_apply]

private theorem continuousOn_gaugeDeriv {b c : Coord n → End3} {O : Set (Coord n)}
    (hb : ContinuousOn b O) (hc : ContinuousOn c O) :
    ContinuousOn (fun x => gaugeDeriv (b x) (c x)) O :=
  ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp_continuousOn
    (spinCLM.continuous.comp_continuousOn hc)).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp_continuousOn
        (spinCLM.continuous.comp_continuousOn hb))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {P : BifoldBundle A}
  {B C D : FrameOneForm A} (hD : P.IsConnection D) {u f : Bifold A → ℍ[ℝ]} {x : Coord n}
  {p : Bifold A}

/-- The derivative in a chart of a section which is near a weak gauge transformation. -/
private theorem pderiv_sub (hf : (quaternionBundle g ho hA hD).IsSmooth f)
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) {μ : Fin n}
    (hB : spinValue ((B - D) i x μ) =
      sectionTurn P i x (∑ j, coframe g i x μ j • toForm g hA (B - D) p j))
    (hC : spinValue ((C - D) i x μ) =
      sectionTurn P i x (∑ j, coframe g i x μ j • toForm g hA (C - D) p j)) :
    pderiv μ (chartValue P f i) x - (sectionValue P u i x * spinValue (C i x μ) -
      spinValue (B i x μ) * sectionValue P u i x) =
      sectionTurn P i x (∑ j, coframe g i x μ j • ((quaternionBundle g ho hA hD).deriv j f p -
        (u p * toForm g hA (C - D) p j - toForm g hA (B - D) p j * u p))) -
      (spinValue (D i x μ) * (chartValue P f i x - sectionValue P u i x) -
        (chartValue P f i x - sectionValue P u i x) * spinValue (D i x μ)) := by
  have hm (q r : ℍ[ℝ]) : sectionTurn P i x (q * r) = sectionTurn P i x q * sectionTurn P i x r :=
    quaternionTurn_mul _ q r
  have h1 : sectionTurn P i x (∑ j, coframe g i x μ j • ((quaternionBundle g ho hA hD).deriv j f p -
      (u p * toForm g hA (C - D) p j - toForm g hA (B - D) p j * u p))) =
      sectionTurn P i x (∑ j, coframe g i x μ j • (quaternionBundle g ho hA hD).deriv j f p) -
        (sectionValue P u i x * spinValue ((C - D) i x μ) -
          spinValue ((B - D) i x μ) * sectionValue P u i x) := by
    rw [hB, hC, sectionValue_eq u hp, ← hm, ← hm, ← map_sub, ← map_sub, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_sub, smul_sub, mul_smul_comm, smul_mul_assoc]
  have hs (b : FrameOneForm A) : spinValue ((b - D) i x μ) =
      spinValue (b i x μ) - spinValue (D i x μ) := map_sub spinCLM _ _
  rw [h1, pderiv_chartValue g hA ho hD hf hx hp μ, hs, hs]
  noncomm_ring

include hD in
/-- Bounds for the coefficients in a chart. -/
private theorem exists_forall_abs_le {K : Set (Coord n)} (hK : IsCompact K)
    (hKd : K ⊆ A.domain i) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, ∀ μ, ‖spinValue (D i x μ)‖ ≤ c ∧
      ∀ j, |coframe g i x μ j| ≤ c := by
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn
    (f := fun x μ => (g.gram i x μ μ, spinCLM (D i x μ))) (continuousOn_pi.2 fun μ =>
      ((g.contDiffOn_gram i μ μ).continuousOn.mono hKd).prodMk
        (spinCLM.continuous.comp_continuousOn ((hD.1 i μ).continuousOn.mono hKd)))
  refine ⟨|c| + 1, by positivity, fun x hx μ => ?_⟩
  have h1 := ((norm_le_pi_norm _ μ).trans (hc x hx)).trans (le_abs_self c)
  refine ⟨((norm_snd_le _).trans h1).trans (by linarith), fun j => ?_⟩
  have h2 := (le_abs_self _).trans ((norm_fst_le _).trans h1)
  have h3 := congrFun (congrFun (coframe_mul_transpose g (hKd hx)) μ) μ
  have h4 : coframe g i x μ j * coframe g i x μ j ≤ g.gram i x μ μ :=
    (Finset.single_le_sum (f := fun j => coframe g i x μ j * coframe g i x μ j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq h3
  refine abs_le_of_sq_le_sq (sq (coframe g i x μ j) ▸ ?_) (by positivity)
  have h5 := abs_nonneg c
  nlinarith

private theorem norm_chartValue_sub (hf : (quaternionBundle g ho hA hD).IsSmooth f)
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) :
    ‖chartValue P f i x - sectionValue P u i x‖ = ‖f p - u p‖ := by
  rw [chartValue_eq g hA ho hD hf hx, sectionValue_eq _ hp, sectionValue_eq _ hp, ← map_sub,
    LinearIsometryEquiv.norm_map]

/-- The derivative of a section near a weak gauge transformation is near the right one. -/
private theorem norm_pderiv_sub_le (hf : (quaternionBundle g ho hA hD).IsSmooth f)
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) {μ : Fin n}
    (hB : spinValue ((B - D) i x μ) =
      sectionTurn P i x (∑ j, coframe g i x μ j • toForm g hA (B - D) p j))
    (hC : spinValue ((C - D) i x μ) =
      sectionTurn P i x (∑ j, coframe g i x μ j • toForm g hA (C - D) p j))
    {c : ℝ} (hcD : ‖spinValue (D i x μ)‖ ≤ c) (hc : ∀ j, |coframe g i x μ j| ≤ c) :
    ‖pderiv μ (chartValue P f i) x - gaugeDeriv (B i x μ) (C i x μ) (sectionValue P u i x)‖ ≤
      2 * c * (‖f p - u p‖ + ∑ j, ‖(quaternionBundle g ho hA hD).deriv j f p -
        (u p * toForm g hA (C - D) p j - toForm g hA (B - D) p j * u p)‖) := by
  rw [gaugeDeriv_apply, pderiv_sub g ho hA hD hf hx hp hB hC]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  set e : Fin n → ℍ[ℝ] := fun j => (quaternionBundle g ho hA hD).deriv j f p -
    (u p * toForm g hA (C - D) p j - toForm g hA (B - D) p j * u p)
  have h1 : ‖∑ j, coframe g i x μ j • e j‖ ≤ c * ∑ j, ‖e j‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)
  have h2 (q : ℍ[ℝ]) : ‖spinValue (D i x μ) * q - q * spinValue (D i x μ)‖ ≤ 2 * c * ‖q‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖q‖, ← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcD (norm_nonneg _)) zero_le_two
  have h3 := h2 (chartValue P f i x - sectionValue P u i x)
  rw [norm_chartValue_sub g ho hA hD hf hx hp] at h3
  have h4 : 0 ≤ ∑ j, ‖e j‖ := by positivity
  nlinarith [mul_nonneg ((norm_nonneg _).trans hcD) h4]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- A weak gauge transformation is measurable in a chart. -/
private theorem aestronglyMeasurable_sectionValue {w : ℕ → Bifold A → ℍ[ℝ]}
    (hw : ∀ k, (quaternionBundle g ho hA hD).IsSmooth (w k))
    (h0 : ConvergesLocally 2 (metricFrame g ho hA).volume w u) :
    AEStronglyMeasurable (sectionValue P u i) (volume.restrict (A.domain i)) := by
  have : LocallyCompactSpace (Bifold A) := locallyCompactSpace_quotient 𝓘(ℝ, Coord n) (Bifold A)
  have : SigmaCompactSpace (Bifold A) := sigmaCompactSpace_quotient 𝓘(ℝ, Coord n) (Bifold A)
  have hO := A.isOpen_domain i
  obtain ⟨φ, -, hφ⟩ := h0.exists_subseq_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k =>
    (contDiffOn_chartValue g hA ho hD (hw (φ k)) i).continuousOn.aestronglyMeasurable
      hO.measurableSet) ?_
  filter_upwards [ae_comp_chart g ho hA hφ i, ae_restrict_mem hO.measurableSet,
    ae_restrict_of_ae (ae_iff.2 (volume_setOf_not_isFree (A.axes i)))] with x hx hxO hxf
  simp only [chartValue_eq g hA ho hD (hw _) ⟨hxO, hxf⟩]
  exact ((sectionTurn P i x).continuous.tendsto _).comp hx

/-- Functions in a chart which are bounded by functions on the bifold that tend to zero. -/
private theorem tendsto_eLpNorm_of_le {e : ℕ → Bifold A → ℝ}
    (hem : ∀ k, AEStronglyMeasurable (e k) (metricFrame g ho hA).volume)
    (he : ∀ K, IsCompact K → Tendsto
      (fun k => eLpNorm (e k) 2 ((metricFrame g ho hA).volume.restrict K)) atTop (𝓝 0))
    {K : Set (Coord n)} (hK : IsCompact K) (hKd : K ⊆ A.domain i) {W : Type*}
    [NormedAddCommGroup W] {T : ℕ → Coord n → W} {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ k, ∀ x ∈ K, A.IsRegularPoint i x → ∀ p : Bifold A, A.chart i x = p →
      ‖T k x‖ ≤ c * e k p) :
    Tendsto (fun k => eLpNorm (T k) 2 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_comp_chart_le (W := ℝ) g ho hA hK hKd
  have h1 := he _ (hK.image_of_continuousOn (f := fun x => (A.chart i x : Bifold A))
    ((A.continuousOn_chart i).mono hKd))
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c * C) h1
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top))
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun k => ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => e k (A.chart i x)) (c := c) ?_ 2).trans
    ((mul_le_mul_right (hC _ (hem k).restrict) _).trans_eq (mul_assoc _ _ _).symm)
  filter_upwards [ae_restrict_mem hK.measurableSet,
    ae_restrict_of_ae (ae_iff.2 (volume_setOf_not_isFree (A.axes i)))] with x hx hxf
  exact (hT k x hx ⟨hKd hx, hxf⟩ _ rfl).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

/-- **Weak gauge transformations are of class `C¹`** in the charts if they carry a continuous
connection to a smooth one. -/
theorem exists_contDiffOn_of_isWeakGauge (hC : P.IsConnection C) {ψ : ℕ → FrameOneForm A}
    (hψ : ∀ k, P.IsConnection (ψ k)) (hB : ∀ i, ∀ K ⊆ A.domain i, IsCompact K →
      TendstoUniformlyOn (fun k => ψ k i) (B i) atTop K)
    (hu : (quaternionBundle g ho hA hD).IsWeakGauge (toForm g hA (B - D)) (toForm g hA (C - D)) u)
    (i : A.Index) : ∃ v : Coord n → ℍ[ℝ], ContDiffOn ℝ 1 v (A.domain i) ∧
      v =ᵐ[volume.restrict (A.domain i)] sectionValue P u i ∧ ∀ x ∈ A.domain i, ∀ μ,
        pderiv μ v x = v x * spinValue (C i x μ) - spinValue (B i x μ) * v x := by
  obtain ⟨w, e, hw, h0, hem, he, hle⟩ := hu.isLocalJet.exists_error
  have hO := A.isOpen_domain i
  have hBt (i : A.Index) (x : Coord n) (hx : x ∈ A.domain i) :
      Tendsto (fun k => (ψ k - D) i x) atTop (𝓝 ((B - D) i x)) :=
    ((hB i {x} (singleton_subset_iff.2 hx) isCompact_singleton).tendsto_at rfl).sub_const _
  have hBc : ContinuousOn (B i) (A.domain i) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hO).2 (hB i)).continuousOn
      (.of_forall fun k => continuousOn_pi.2 fun μ => ((hψ k).1 i μ).continuousOn)
  have h1 (K : Set (Coord n)) (hKO : K ⊆ A.domain i) (hK : IsCompact K) : Tendsto (fun k =>
      eLpNorm (fun x => chartValue P (w k) i x - sectionValue P u i x) 2 (volume.restrict K))
        atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le g ho hA hem he hK hKO zero_le_one fun k x hx hxr p hp => ?_
    rw [norm_chartValue_sub g ho hA hD (hw k) hxr hp, one_mul, ← hle]
    exact le_add_of_nonneg_right (by positivity)
  have h2 (K : Set (Coord n)) (hKO : K ⊆ A.domain i) (hK : IsCompact K) : Tendsto (fun k =>
      eLpNorm (fun x => ∑ μ, ‖pderiv μ (chartValue P (w k) i) x - gaugeDeriv (B i x μ) (C i x μ)
        (sectionValue P u i x)‖) 2 (volume.restrict K)) atTop (𝓝 0) := by
    obtain ⟨c, hc, hcK⟩ := exists_forall_abs_le g hD hK hKO
    refine tendsto_eLpNorm_of_le g ho hA hem he hK hKO (c := n * (2 * c)) (by positivity)
      fun k x hx hxr p hp => ?_
    rw [Real.norm_of_nonneg (by positivity), ← hle]
    have h2 (μ : Fin n) := norm_pderiv_sub_le g ho hA hD (u := u) (hw k) hxr hp
      (spinValue_eq_sectionTurn_of_tendsto g hA (fun k => isOneForm_sub (hψ k) hD) hBt hxr hp μ)
        (spinValue_eq_sectionTurn g hA (isOneForm_sub hC hD) hxr hp μ) (hcK x hx μ).1 (hcK x hx μ).2
    refine (Finset.sum_le_card_nsmul _ _ _ fun μ _ => h2 μ).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_assoc _ _ _).symm
  obtain ⟨v, hv, hvu, hvd⟩ := exists_contDiffOn_of_tendsto_pderiv (C := 1) hO
    (fun k => (contDiffOn_chartValue g hA ho hD (hw k) i).of_le (by simp))
    (aestronglyMeasurable_sectionValue g ho hA hD hw h0)
    (fun x _ => ((LinearIsometryEquiv.norm_map _ _).trans (hu.norm_eq_one _)).le)
    (fun μ => continuousOn_gaugeDeriv (continuousOn_pi.1 hBc μ) (hC.1 i μ).continuousOn) h1 h2
  exact ⟨v, hv, hvu, fun x hx μ => (hvd x hx μ).trans (gaugeDeriv_apply _ _ _)⟩

end FurtherProofs.Orbifold.Official
