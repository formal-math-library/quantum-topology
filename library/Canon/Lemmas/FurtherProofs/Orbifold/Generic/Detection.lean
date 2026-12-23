/-
Slice terms on a neck which detect the cokernel of the linearised equation of anti-self-duality,
over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Bumps
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CoclosedSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SmoothCokernel
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Derivative
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Equation

/-!
# Detection of the cokernel over orbifolds

The range of the linearised equation of anti-self-duality at a solution need not be everything.  Let
a form be orthogonal to the range and to further perturbations on a neck or an end, slice terms with
functions of the time as weights.  It is smooth where the linearised equation is symmetric, and its
restrictions to the slices are coclosed and orthogonal to the gradients of the slice terms.  If the
slice terms detect such forms, the restrictions are zero, and the form is zero on the neck by unique
continuation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.DependsOn.ae_eq_zero_of_detects`: the theorem.
* `FurtherProofs.Orbifold.QuaternionBundle.End.ae_eq_zero_of_detects`: the case of an end.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot
  (DeterminesOn ImaginaryForm imaginaryBracket imaginaryPart imaginarySymbol imaginarySymbol_zero
  integrable_inner_of_memLp isDiracSymbol_imaginarySymbol timeSlice toForm)
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

open QuaternionBundle
  (isConnection_toForm isParallel_toForm_values isParallelSymbol_imaginarySymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A a : M → FormSpace} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

section Neck

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame J N 3} {G : QuaternionBundle T'}
  {j : OpenPartialHomeomorph (ℝ × N) M} {O : Set ℝ} {c d : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The product of the gradient of a slice term with a form depends continuously on the slice. -/
private theorem continuousOn_integral_inner
    (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hcd : Ioo c d ⊆ O) (S : SliceTerm G) (hA : F.IsConnection A)
    (ha : F.IsConnection a) : ContinuousOn
      (fun t => ∫ y, ⟪S.toFun (timeSlice (A ∘ j) t) y, timeSlice (a ∘ j) t y⟫ ∂T'.volume)
        (Ioo c d) := fun t ht => by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht
  have hK : Metric.closedBall t (r / 2) ⊆ O :=
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrO).trans hcd
  obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_cylinder hj hO hA
    Metric.isClosed_closedBall hK
  obtain ⟨b, hb, hba⟩ := QuaternionBundle.exists_isConnection_cylinder hj hO ha
    Metric.isClosed_closedBall hK
  have h1 := continuous_parametric_integral_of_continuous (μ := T'.volume)
    (f := fun t y => ⟪S.toFun (timeSlice B t) y, timeSlice b t y⟫)
      ((S.isConnectionPath hB.isConnectionPath_timeSlice).isSmooth.contMDiff_inner
        hb.isConnectionPath_timeSlice.isSmooth).continuous isCompact_univ
  refine (h1.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Metric.closedBall_mem_nhds t (half_pos hr)] with s hs
  have h2 : timeSlice B s = timeSlice (A ∘ j) s := funext fun y => by
    rw [timeSlice, (hBA (s, y) hs).eq_of_nhds, timeSlice]
  have h3 : timeSlice b s = timeSlice (a ∘ j) s := funext fun y => by
    rw [timeSlice, (hba (s, y) hs).eq_of_nhds, timeSlice]
  rw [Measure.restrict_univ, h2, h3]

variable [T2Space M] {C : ℝ≥0}

/-- The derivative of a perturbation has values in the self-dual forms. -/
theorem Perturbation.ae_valueDeriv_apply_zero (P : Perturbation F) (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    ∀ᵐ x ∂T.volume, toForm (P.valueDeriv hA hC f x) 0 = 0 := by
  set L : ImaginaryForm 4 →L[ℝ] ℍ[ℝ] := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 ∘L
    toForm.toContinuousLinearMap
  have h1 : L.compLpL 2 T.volume (P.valueDeriv hA hC f) = 0 := by
    refine F.imaginaryForms.denseRange_jetValue.induction_on f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun K => ?_
    refine MetricBundle.jets_induction (P := fun K => L.compLpL 2 T.volume (P.valueDeriv hA hC
      (F.imaginaryForms.jetValue K)) = 0) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun K u _ hK => Lp.ext ?_) K
    filter_upwards [L.coeFn_compLpL (p := 2) (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)),
      P.toForm_valueDeriv hA hC hK, P.ae_majorant_toForm_ne_top hK,
      Lp.coeFn_zero ℍ[ℝ] 2 T.volume] with x h1 h2 h3 h4
    rw [h1, h4]
    refine (congrArg (fun a : FormSpace => a 0) h2).trans ?_
    exact Perturbation.apply_deriv_eq_zero hA (isConnection_toForm hK.isSmooth) x
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0) (fun B hB => P.apply_zero x hB) h3
  filter_upwards [L.coeFn_compLpL (p := 2) (P.valueDeriv hA hC f), h1 ▸
    Lp.coeFn_zero ℍ[ℝ] 2 T.volume] with x h2 h3
  exact h2.symm.trans h3

variable {t : M → ℝ} {L : Set M} {J' : Set ℝ} {Z : M → Set M} {P : Perturbation F}
  {p : Lp (ImaginaryForm 4) 2 T.volume} {χ : ℝ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space M] in
/-- The symbol at the gradient of the time. -/
theorem sum_frameDeriv_smul (hL : T.IsProduct t L J')
    (hj : T'.cylinder.IsIdentification T j) (hk : L = j.target)
    (htk : ∀ q ∈ j.source, t (j q) = q.1) {x : M} (hx : x ∈ L) (p : ImaginaryForm 4) :
    ∑ i, T.frameDeriv i t x • imaginarySymbol i p = p := by
  obtain ⟨q, hq, rfl⟩ := (j.image_source_eq_target.trans hk.symm).superset hx
  have h1 : t ∘ j =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [j.open_source.mem_nhds hq] with q hq using htk q hq
  have h2 (i : Fin 4) : T.frameDeriv i t (j q) = if i = 0 then 1 else 0 := by
    rw [← hj.frameDeriv_comp hq i (IsSmoothFunctionAt.isDiffFunctionAt (hL.isSmoothFunctionAt hx)),
      ← T'.frameDeriv_fst i q, ← MetricBundle.deriv_trivial, ← MetricBundle.deriv_trivial,
      MetricBundle.deriv_congr_of_eventuallyEq h1]
  simp [h2, imaginarySymbol_zero]

omit [CompactSpace N] in
/-- A self-dual form orthogonal to the range of the linearised equation is smooth on the neck, with
coclosed slices. -/
private theorem exists_isSmooth_coclosed [Nonempty M] (hP : F.DependsOn Z P.toFun)
    (hL : T.IsProduct t L J')
    (hZ : ∀ x, ∀ y ∈ Z x, x ∈ L ∨ y ∈ L → x ∈ L ∧ y ∈ L ∧ t y = t x)
    (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hk : L = j.target) (htk : ∀ q ∈ j.source, t (j q) = q.1)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hp : ∀ K, ⟪p, P.sliceDeriv hA hb hC 0 K⟫ = 0) (hp0 : ∀ᵐ x ∂T.volume, toForm (p x) 0 = 0)
    (hcdJ : Ioo c d ⊆ J') (hPO : P.IsSymmetricOn (j '' (Prod.fst ⁻¹' Ioo c d)))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ Ioo c d) :
    ∃ w : M → ImaginaryForm 4, F.imaginaryForms.IsSmooth w ∧
      (∀ᵐ x ∂T.volume, w x = L.indicator (fun x => χ (t x)) x • p x) ∧
      (∀ x, toForm (w x) 0 = 0) ∧ ∀ᵐ t, t ∈ O → ∀ y,
        G.divergence (timeSlice (fun q => toForm (w (j q))) t) y +
          ∑ i, ⁅timeSlice (A ∘ j) t y i, timeSlice (fun q => toForm (w (j q))) t y i⁆ = 0 := by
  have := secondCountableTopology_quotient J N
  have hid := hj.toIsIdentification
  obtain ⟨hm, he⟩ := P.exists_sliceDeriv_eq hA hC hb
  obtain ⟨f, w, hfw, hw, hw', hwp, hwa⟩ :=
    isParallelSymbol_imaginarySymbol.exists_isSmooth_indicator isDiracSymbol_imaginarySymbol
      hL (fun x hx => sum_frameDeriv_smul hL hid hk htk hx) hm
      (fun {χ} hχ => hP.valueDeriv_lpSmul hA hC hχ fun x y hy => by
        by_cases hxy : x ∈ L ∨ y ∈ L
        · obtain ⟨hx, hy, h⟩ := hZ x y hy hxy
          rw [indicator_of_mem hx, indicator_of_mem hy, h]
        · rw [indicator_of_notMem fun h => hxy (.inl h), indicator_of_notMem fun h => hxy (.inr h)])
      (fun K => by rw [← he]; exact hp K) (fun u hu =>
        InstantonKnot.QuaternionBundle.isSmooth_imaginaryBracket (F := F.onCover)
          (QuaternionBundle.isConnection_comp_proj_iff.2 hA) hu) isOpen_Ioo
      hcdJ (fun m f hf => Perturbation.memLoc_valueDeriv hA hC hf)
      (fun {ψ} hψ hψ' hψc hψO f g => by
        obtain ⟨-, h2, h3⟩ := hL.contMDiff_indicator hψ' hψc (hψO.trans hcdJ)
        refine hPO.inner_valueDeriv hA hC hψ h2 (h3.trans fun x hx => ?_) f g
        obtain ⟨q, hq, rfl⟩ := (j.image_source_eq_target.trans hk.symm).superset hx.1
        exact ⟨q, by rw [mem_preimage, ← htk q hq]; exact hψO hx.2, rfl⟩)
      hχ hχc hχO
  have hw0 (x : M) : toForm (w x) 0 = 0 := by
    have h1 : F.IsSmooth fun x => toForm (w x) 0 :=
      (F.isParallel_values_proj.comp isParallel_toForm_values).isSmooth hw'
    have h2 : (fun x => ‖toForm (w x) 0‖) =ᵐ[T.volume] fun _ => 0 := by
      filter_upwards [hp0, hwp] with x h3 h4
      rw [h4, map_smul, PiLp.smul_apply, h3, smul_zero, norm_zero]
    exact norm_eq_zero.1 (congrFun ((h1.continuous_norm.ae_eq_iff_eq _ continuous_const).1 h2) x)
  refine ⟨w, hw, hwp, hw0, ?_⟩
  have h1 : ∀ᵐ x ∂T.volume, ∃ v : ImaginaryForm 4, toForm v 0 = 0 ∧
      ∑ i, ContinuousLinearMap.adjoint (imaginarySymbol i) (F.imaginaryValues.deriv i w x) =
        ContinuousLinearMap.adjoint (imaginaryBracket (imaginaryPart (A x))) (w x) + v := by
    filter_upwards [hwa, P.ae_valueDeriv_apply_zero hA hC f, hp0] with x h1 h2 h3
    refine ⟨_, ?_, h1.trans (add_assoc _ _ _)⟩
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, h2, h3, smul_zero, add_zero]
  have h2 := hid.ae_comp h1
  rw [MetricFrame.volume_cylinder] at h2
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with t h3 h4
  have h5 (y : N) : (t, y) ∈ j.source := hO ▸ ⟨h4, mem_univ y⟩
  exact QuaternionBundle.divergence_timeSlice_add hj hA hw hw' hw0 h5
    (h3.mono fun y hy => hy (h5 y))

omit [CompactSpace N] in
/-- Integrals of the products with a weighted slice term. -/
private theorem integral_mul_integral_inner [Nonempty N] (hj : T'.cylinder.IsIdentification T j)
    (hO : j.source = O ×ˢ univ) (hk : L = j.target) (htk : ∀ q ∈ j.source, t (j q) = q.1)
    (hA : F.IsConnection A) {w : M → ImaginaryForm 4}
    (hw : ∀ᵐ x ∂T.volume, w x = L.indicator (fun x => χ (t x)) x • p x) {S : SliceTerm G}
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ tsupport φ, t ∈ O ∧ χ t = 1) {Q : Perturbation F}
    (hQ : ∀ q ∈ j.source, Q.toFun A (j q) = φ q.1 • liftForm (S.toFun (timeSlice (A ∘ j) q.1) q.2))
    {K : Set M} (hK : IsCompact K) (hQ0 : ∀ x ∉ K ∩ j.target, Q.toFun A x = 0) :
    ∫ t, φ t * ∫ y, ⟪S.toFun (timeSlice (A ∘ j) t) y,
        timeSlice (fun q => toForm (w (j q))) t y⟫ ∂T'.volume =
      ∫ x, ⟪toForm (p x), Q.toFun A x⟫ ∂T.volume := by
  have := secondCountableTopology_quotient J N
  have hOm : MeasurableSet O := by
    have h1 : O = (fun t => (t, Classical.arbitrary N)) ⁻¹' j.source := by ext t; simp [hO]
    exact h1 ▸ (j.open_source.preimage (Continuous.prodMk_left _)).measurableSet
  have h1 : Integrable (fun x => ⟪toForm (p x), Q.toFun A x⟫) T.volume :=
    integrable_inner_of_memLp (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp p))
      ((Q.isSmooth hA).memLp 2 (.intro hK fun x hx => hQ0 x fun h => hx h.1))
  have h2 := (integrable_indicator_iff j.open_source.measurableSet).1
    (memLp_one_iff_integrable.1 (hj.memLp_indicator_comp (memLp_one_iff_integrable.2 h1)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.target) fun x hx => by
    rw [hQ0 x fun h => hx h.2, inner_zero_right], ← hj.integral_comp h1.aestronglyMeasurable,
      hO, MetricFrame.volume_cylinder, setIntegral_prod _ (by
        rwa [hO, MetricFrame.volume_cylinder] at h2)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun t ht => by
    rw [image_eq_zero_of_notMem_tsupport fun h => ht (hφ t h).1, zero_mul]]
  refine setIntegral_congr_ae hOm ?_
  have h3 := hj.ae_comp hw
  rw [MetricFrame.volume_cylinder] at h3
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with t h4 ht
  rw [Measure.restrict_univ, ← integral_const_mul]
  refine integral_congr_ae (h4.mono fun y hy => ?_)
  have hs : (t, y) ∈ j.source := hO ▸ ⟨ht, mem_univ y⟩
  dsimp only
  rw [hQ _ hs]
  by_cases ht' : t ∈ tsupport φ
  · have h5 := hy hs
    rw [indicator_of_mem (hk.superset (j.map_source hs)), htk _ hs, (hφ t ht').2, one_smul] at h5
    rw [← h5, inner_smul_right, real_inner_comm (liftForm _), QuaternionBundle.End.inner_liftForm]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport ht', zero_smul, zero_mul, inner_zero_right]

/-- **Detection.**  At a connection a self-dual form which is orthogonal to the range of the
linearised equation and to the slice terms in `𝓣` with the weights `β i` is zero on the neck, if the
slice terms in `𝓣` detect the coclosed forms on the slices. -/
theorem QuaternionBundle.DependsOn.ae_eq_zero_of_detects (hP : F.DependsOn Z P.toFun)
    (hL : T.IsProduct t L J')
    (hZ : ∀ x, ∀ y ∈ Z x, x ∈ L ∨ y ∈ L → x ∈ L ∧ y ∈ L ∧ t y = t x)
    (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hk : L = j.target) (htk : ∀ q ∈ j.source, t (j q) = q.1)
    {τ : M → ℝ} {R : ℝ} (hτ : T.IsExhaustion τ) (hR : F.imaginaryValues.IsCurvatureBound R)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hp : ∀ K, ⟪p, P.sliceDeriv hA hb hC 0 K⟫ = 0) (hp0 : ∀ᵐ x ∂T.volume, toForm (p x) 0 = 0)
    (hcd : c < d) (hcdO : Ioo c d ⊆ O) (hPO : P.IsSymmetricOn (j '' (Prod.fst ⁻¹' Ioo c d)))
    {𝓣 : Set (SliceTerm G)}
    (h𝓣 : ∀ t ∈ Ioo c d, ∀ b, G.IsConnection b →
      (∀ y, G.divergence b y + ∑ i, ⁅timeSlice (A ∘ j) t y i, b y i⁆ = 0) →
      (∀ S ∈ 𝓣, ∫ y, ⟪S.toFun (timeSlice (A ∘ j) t) y, b y⟫ ∂T'.volume = 0) → b = 0)
    {β : ℕ → ℝ → ℝ} (hβ : DeterminesOn β (Ioo c d))
    (h0 : ∀ S ∈ 𝓣, ∀ i, ∃ Q : Perturbation F,
      (∀ q ∈ j.source, Q.toFun A (j q) =
        β i q.1 • liftForm (S.toFun (timeSlice (A ∘ j) q.1) q.2)) ∧
        (∃ K, IsCompact K ∧ ∀ x ∉ K ∩ j.target, Q.toFun A x = 0) ∧
          ∫ x, ⟪toForm (p x), Q.toFun A x⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, x ∈ L → p x = 0 := by
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hcd
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 isOpen_Ioo t₀ ht₀
  set χ : ContDiffBump t₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hs {t : ℝ} (ht : t ∈ O) (y : N) : (t, y) ∈ j.source := hO ▸ ⟨ht, mem_univ y⟩
  cases isEmpty_or_nonempty N with
  | inl _ => exact .of_forall fun x => isEmptyElim (j.symm x).2
  | inr hN =>
  have : Nonempty M := hN.map fun y => j (t₀, y)
  have hcdJ : Ioo c d ⊆ J' := fun t ht => by
    have h1 := hs (hcdO ht) (Classical.arbitrary N)
    have h2 := hL.mapsTo (hk.superset (j.map_source h1))
    rwa [htk _ h1] at h2
  obtain ⟨w, hw, hwp, hw0, hco⟩ := exists_isSmooth_coclosed hP hL hZ hj hO hk htk hA hb hC hp hp0
    hcdJ hPO χ.contDiff χ.hasCompactSupport (χ.tsupport_eq.trans_subset
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrO))
  set B := Metric.ball t₀ (r / 4)
  have hBO : B ⊆ Ioo c d := (Metric.ball_subset_ball (by linarith)).trans hrO
  have hor (S) (hS : S ∈ 𝓣) : ∀ t ∈ B, ∫ y, ⟪S.toFun (timeSlice (A ∘ j) t) y,
      timeSlice (fun q => toForm (w (j q))) t y⟫ ∂T'.volume = 0 := by
    refine hβ B Metric.isOpen_ball hBO _ ((continuousOn_integral_inner hj hO hcdO S hA
      (isConnection_toForm hw)).mono hBO) fun i hi => ?_
    obtain ⟨Q, hQ, ⟨K, hK, hQ0⟩, h1⟩ := h0 S hS i
    exact (integral_mul_integral_inner hj.toIsIdentification hO hk htk hA hwp (fun t ht =>
      ⟨hcdO (hBO (hi ht)), χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hi ht))⟩)
        hQ hK hQ0).trans h1
  have hz : ∀ᵐ t, t ∈ B → ∀ y, w (j (t, y)) = 0 := by
    filter_upwards [hco] with t h1 ht y
    have h2 := h𝓣 t (hBO ht) _ (QuaternionBundle.isConnection_slice hj (hs (hcdO (hBO ht)))
      (a := fun x => toForm (w x)) (isConnection_toForm hw)) (h1 (hcdO (hBO ht)))
        fun S hS => hor S hS t ht
    refine toForm.injective ((PiLp.ext fun i => ?_).trans (map_zero toForm).symm)
    refine Fin.cases (hw0 _) (fun i => ?_) i
    exact congrArg (fun b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => b i) (congrFun h2 y)
  obtain ⟨g, hg⟩ := hP.exists_isSolutionAlong hA hC hτ hR hb hp
  refine hg.ae_eq_zero_of_isProduct isParallelSymbol_imaginarySymbol.adjoint
    isDiracSymbol_imaginarySymbol.adjoint hL hZ (O := B) Metric.isOpen_ball
      ⟨t₀, hcdJ ht₀, Metric.mem_ball_self (by positivity)⟩ ?_
  have h1 : ∀ᵐ q ∂T'.cylinder.volume, q.1 ∈ B → w (j q) = 0 := by
    have := OrbifoldSpace.secondCountableTopology_quotient J N
    rw [MetricFrame.volume_cylinder]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with q hq hqB using hq hqB q.2
  filter_upwards [hwp, hj.toIsIdentification.symm.ae_comp h1] with x h2 h3 hx hxB
  have h4 := h3 (hk.subset hx)
  have h5 := htk _ (j.map_target (hk.subset hx))
  rw [j.right_inv (hk.subset hx)] at h4 h5
  rw [h2, indicator_of_mem hx, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxB),
    one_smul] at h4
  exact h4 (h5 ▸ hxB)

end Neck

variable [T2Space M] {C : ℝ≥0}

/-- **Detection on an end.**  At a solution a form which is orthogonal to the range of the
linearised equation and to the slice terms in `𝓣` with the weights `β j` is zero on the end, if the
slice terms in `𝓣` detect the coclosed forms on the slices. -/
theorem QuaternionBundle.End.ae_eq_zero_of_detects (e : F.End J) {Z : M → Set M}
    (hZ : ∀ x, ∀ y ∈ Z x, x ∈ e.toEnd.map.target ∨ y ∈ e.toEnd.map.target →
      x ∈ e.toEnd.map.target ∧ y ∈ e.toEnd.map.target ∧
        (e.toEnd.map.symm y).1 = (e.toEnd.map.symm x).1)
    {P : Perturbation F} {τ : M → ℝ} {R : ℝ} (hP : F.DependsOn Z P.toFun)
    (hτ : T.IsExhaustion τ) (hR : F.imaginaryValues.IsCurvatureBound R)
    (hM : ∀ S : Set M, IsClopen S → S.Nonempty → T.volume S = ⊤) (hA : F.IsSolution P.toFun A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    {p : Lp (ImaginaryForm 4) 2 T.volume}
    (hp : ∀ K, ⟪p, P.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0) {a b : ℝ} (hab : a < b)
    (hO' : ∀ t ∈ Ioo a b, 0 < e.toEnd.sign * t)
    (hPO : P.IsSymmetricOn (e.toEnd.map '' (Prod.fst ⁻¹' Ioo a b))) {𝓣 : Set (SliceTerm e.bundle)}
    (h𝓣 : ∀ t ∈ Ioo a b, ∀ c, e.bundle.IsConnection c →
      (∀ y, e.bundle.divergence c y + ∑ i, ⁅e.slice A t y i, c y i⁆ = 0) →
      (∀ S ∈ 𝓣, ∫ y, ⟪S.toFun (e.slice A t) y, c y⟫ ∂e.toEnd.frame.volume = 0) → c = 0)
    {β : ℕ → ℝ → ℝ} (hβ : DeterminesOn β (Ioo a b))
    (h0 : ∀ S ∈ 𝓣, ∀ j, ∃ Q : Perturbation F,
      e.IsWeightedTerm S (β j) {t | 0 < e.toEnd.sign * t} Q.toFun ∧
        (∃ K, IsCompact K ∧ ∀ x ∉ K ∩ e.toEnd.map.target, Q.toFun A x = 0) ∧
          ∫ x, ⟪toForm (p x), Q.toFun A x⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, x ∈ e.toEnd.map.target → p x = 0 :=
  hP.ae_eq_zero_of_detects e.toEnd.isProduct hZ e.isIdentification
    (O := {t | 0 < e.toEnd.sign * t}) (by ext q; simp [e.toEnd.mem_source_map]) rfl
    (fun q hq => congrArg Prod.fst (e.toEnd.map.left_inv hq)) hτ hR hA.isConnection hb hC hp
    (hA.ae_apply_zero_eq_zero hb hC hτ hR hp hM) hab hO' hPO h𝓣 hβ
    fun S hS j => (h0 S hS j).imp fun Q hQ => hQ.imp_left fun h q hq =>
      h A hA.isConnection q.1 ((e.toEnd.mem_source_map q).1 hq) q.2

end FurtherProofs.Orbifold
