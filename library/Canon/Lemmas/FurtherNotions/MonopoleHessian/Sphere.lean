/-
A reducible monopole with invertible Hessian on the round three-sphere.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereSpectrum
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.FurtherNotions.MonopoleHessian

/-!
# A reducible monopole with invertible Hessian

At a solution of the Dirac equation the Hessian is invertible if it is injective, also where the
configuration is reducible.  On the round three-sphere, for the spin-c structure of the field
`p ↦ p i`, the configuration with spinor zero and the base gauge field is a solution, and a formula
of Bochner shows that its Hessian is injective.

## Main results

In the namespace `FurtherNotions.MonopoleHessian`:

* `isInvertible_hessian_of_forall`: an injective Hessian is invertible.
* `integral_inner_sum_unitMul`: the formula of Bochner for `q ↦ i (X₀ q) + j (X₁ q) + k (X₂ q)`.
* `isInvertible_hessian_sphere`: the reducible monopole of the three-sphere.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherNotions.MonopoleHessian

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (c : Configuration he)

/-- **The Hessian at a solution of the Dirac equation is invertible if it is injective**, also at a
reducible configuration. -/
theorem isInvertible_hessian_of_forall
    (hc : ∀ᵐ x ∂frameVolume e,
      dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0)
    (h0 : ∀ h ∈ slice hE he hu c, differential hE he hu c h = 0 → h = 0) :
    (hessian hE he hu c).IsInvertible := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ)) he
  have := completeSpace_weakSlice hE he hu c
  have : CompleteSpace (slice hE he hu c) :=
    (gaugeCodirection hE he hu c).isClosed_ker.completeSpace_coe
  have hker : (hessian hE he hu c).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun h hh =>
    Subtype.ext (h0 h h.2 ((coe_hessian hE he hu c hc h).symm.trans (congrArg Subtype.val hh)))
  -- a value of `F + G` in the kernel of `G^*` is a value of `F`
  have hFG : ∀ (h : Configuration he) (f : ↥(frameSobolevJets ℝ he)),
      differential hE he hu c h + gaugeDirection hE he hu c f ∈ weakSlice hE he hu c →
        gaugeDirection hE he hu c f = 0 := fun h f hy => by
    have h1 := (Submodule.add_mem_iff_right _ (differential_mem_weakSlice hE he hu c hc h)).1 hy
    exact inner_self_eq_zero.1 (h1 _ ⟨f, rfl⟩)
  have hrange : (hessian hE he hu c).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨p, hp1, hp2⟩ := exists_triplePair_eq (y : Lp PairSpace 2 (frameVolume e))
    obtain ⟨J, hJ, -⟩ := (compactResolvent_linearizationL hE he hu
      (configurationFour hE he c)).exists_apply_eq (y := p) fun v hv => by
        obtain ⟨h, f, rfl⟩ := exists_eq_pairToTriple_add he v
        obtain ⟨h3, h4⟩ := linearizationL_eq_blocks hE he hu c h f
        rw [hv, map_zero] at h3 h4
        have hG := hFG h f (h3 ▸ zero_mem _)
        rw [hG, add_zero] at h3
        rw [h0 h h4.symm h3.symm, map_zero, zero_add, inner_tripleLp,
          triplePair_tripleIncl_functionTriple, hp2, inner_zero_left, inner_zero_right, add_zero]
    obtain ⟨h, f, rfl⟩ := exists_eq_pairToTriple_add he J
    obtain ⟨h3, h4⟩ := linearizationL_eq_blocks hE he hu c h f
    rw [hJ, hp1] at h3
    rw [hJ, hp2] at h4
    have hG := hFG h f (h3 ▸ y.2)
    rw [hG, add_zero] at h3
    exact ⟨⟨h, h4.symm⟩, Subtype.ext ((coe_hessian hE he hu c hc _).trans h3.symm)⟩
  exact ⟨.ofBijective (𝕜 := ℝ) (E := slice hE he hu c) (F := weakSlice hE he hu c)
    (hessian hE he hu c) hker hrange, rfl⟩

section Quaternion

open FrameHodge

/-- The symbol of the operator `q ↦ i (X₀ q) + j (X₁ q) + k (X₂ q)` on jets. -/
def quatSymbol : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  (∑ a, unitMul a ∘L ContinuousLinearMap.proj a) ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])

/-- The value of the symbol. -/
theorem quatSymbol_apply (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    quatSymbol v = ∑ a, unitMul a (v.2 a) := by
  simp [quatSymbol]

/-- The operator `q ↦ i (X₀ q) + j (X₁ q) + k (X₂ q)` of a frame, from `L²_1` to `L²`. -/
def quatDirac : ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e) :=
  quatSymbol.compLpL 2 (frameVolume e) ∘L (frameSobolevJets ℍ[ℝ] he).subtypeL

/-- A derivative of a jet. -/
def derivSymbol (a : Fin 3) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.proj a ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])

/-- The derivative along a field of a frame, from `L²_1` to `L²`. -/
def quatDeriv (a : Fin 3) : ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e) :=
  (derivSymbol a).compLpL 2 (frameVolume e) ∘L (frameSobolevJets ℍ[ℝ] he).subtypeL

omit [T2Space M] [CompactSpace M] in
/-- The values of the operator. -/
theorem coeFn_quatDirac (J : ↥(frameSobolevJets ℍ[ℝ] he)) :
    quatDirac he J =ᵐ[frameVolume e] fun p => ∑ a, unitMul a ((J.1 p).2 a) := by
  filter_upwards [quatSymbol.coeFn_compLp J.1] with p hp
  exact hp.trans (quatSymbol_apply _)

omit [T2Space M] [CompactSpace M] in
/-- The values of the derivative. -/
theorem coeFn_quatDeriv (a : Fin 3) (J : ↥(frameSobolevJets ℍ[ℝ] he)) :
    quatDeriv he a J =ᵐ[frameVolume e] fun p => (J.1 p).2 a :=
  (derivSymbol a).coeFn_compLp J.1

/-- A formula of Bochner for smooth functions holds on `L²_1`. -/
theorem inner_quatDirac (hB : ∀ q : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q →
      ∫ p, ⟪∑ a, unitMul a (frameDeriv e a q p), ∑ a, unitMul a (frameDeriv e a q p)⟫
          ∂frameVolume e =
        ∑ a, ∫ p, ⟪frameDeriv e a q p, frameDeriv e a q p⟫ ∂frameVolume e +
          2 * ∫ p, ⟪q p, ∑ a, unitMul a (frameDeriv e a q p)⟫ ∂frameVolume e)
    (J : ↥(frameSobolevJets ℍ[ℝ] he)) :
    ⟪quatDirac he J, quatDirac he J⟫ =
      ∑ a, ⟪quatDeriv he a J, quatDeriv he a J⟫ + 2 * ⟪jetValue he ℍ[ℝ] J, quatDirac he J⟫ := by
  obtain ⟨q, hq, hlim⟩ := exists_seq_smoothJet_tendsto he J
  have hc : ∀ A B : ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e),
      Tendsto (fun n => ⟪A (smoothJet he (hq n)), B (smoothJet he (hq n))⟫) atTop
        (𝓝 ⟪A J, B J⟫) := fun A B =>
    ((A.continuous.tendsto _).comp hlim).inner ((B.continuous.tendsto _).comp hlim)
  refine tendsto_nhds_unique (hc (quatDirac he) (quatDirac he)) (((tendsto_finsetSum _ fun a _ =>
    hc (quatDeriv he a) (quatDeriv he a)).add
      ((hc (jetValue he ℍ[ℝ]) (quatDirac he)).const_mul 2)).congr fun n => ?_)
  have h1 : quatDirac he (smoothJet he (hq n)) =ᵐ[frameVolume e]
      fun p => ∑ a, unitMul a (frameDeriv e a (q n) p) := by
    filter_upwards [coeFn_quatDirac he (smoothJet he (hq n)), coeFn_smoothJet he (hq n)]
      with p h1 h2
    rw [h1, h2]
  simp only [L2.inner_def]
  refine Eq.symm (Eq.trans (integral_congr_ae ?_) ((hB (q n) (hq n)).trans
    (congrArg₂ _ (Finset.sum_congr rfl fun a _ => integral_congr_ae ?_)
      (congrArg _ (integral_congr_ae ?_)))))
  · filter_upwards [h1] with p h1
    rw [h1]
  · filter_upwards [coeFn_quatDeriv he a (smoothJet he (hq n)), coeFn_smoothJet he (hq n)]
      with p h1 h2
    rw [h1, h2]
  · filter_upwards [h1, coeFn_jetValue he (smoothJet he (hq n)), coeFn_smoothJet he (hq n)]
      with p h1 h2 h3
    rw [h1, h2, h3]

/-- **The gap around one**: if the formula of Bochner holds, the operator has no eigenvalue `μ`
with `0 < μ ≤ 2`. -/
theorem eq_zero_of_quatDirac_eq_smul {J : ↥(frameSobolevJets ℍ[ℝ] he)}
    (hB : ⟪quatDirac he J, quatDirac he J⟫ =
      ∑ a, ⟪quatDeriv he a J, quatDeriv he a J⟫ + 2 * ⟪jetValue he ℍ[ℝ] J, quatDirac he J⟫)
    {μ : ℝ} (h0 : 0 < μ) (h2 : μ ≤ 2) (hJ : quatDirac he J = μ • jetValue he ℍ[ℝ] J) : J = 0 := by
  rw [hJ, real_inner_smul_left, real_inner_smul_right] at hB
  have hn : 0 ≤ ⟪jetValue he ℍ[ℝ] J, jetValue he ℍ[ℝ] J⟫ := real_inner_self_nonneg
  have hg : ∀ a ∈ Finset.univ, 0 ≤ ⟪quatDeriv he a J, quatDeriv he a J⟫ := fun a _ =>
    real_inner_self_nonneg
  have hg0 : ∑ a, ⟪quatDeriv he a J, quatDeriv he a J⟫ = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hg)
    nlinarith [mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h2)) hn]
  have hd : ∀ a, quatDeriv he a J = 0 := fun a =>
    inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hg).1 hg0 a (Finset.mem_univ a))
  have hD : quatDirac he J = 0 := Lp.ext (by
    filter_upwards [coeFn_quatDirac he J, Lp.coeFn_zero ℍ[ℝ] 2 (frameVolume e),
      ae_all_iff.2 fun a => coeFn_quatDeriv he a J] with p h1 h2 h3
    rw [h1, h2]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← h3 a, hd a, h2]
    exact map_zero _)
  rw [hD, eq_comm, smul_eq_zero_iff_right h0.ne'] at hJ
  exact injective_jetValue he (hJ.trans (map_zero _).symm)

/-- **A reducible monopole with invertible Hessian.**  Let the frame have no divergence, the
brackets `[X₀, X₁] = 2 X₂` and cyclically, and hence the spin connection `i, j, k`, as the frame
`p i, p j, p k` of the three-sphere does.  If the formula of Bochner holds, the Hessian at the
configuration with spinor zero and the base gauge field of the field `X₀` is invertible. -/
theorem isInvertible_hessian_zero (hB : ∀ J : ↥(frameSobolevJets ℍ[ℝ] he),
      ⟪quatDirac he J, quatDirac he J⟫ =
        ∑ a, ⟪quatDeriv he a J, quatDeriv he a J⟫ + 2 * ⟪jetValue he ℍ[ℝ] J, quatDirac he J⟫)
    (hdiv : ∀ i x, frameDivergence he i x = 0)
    (hs : ∀ k m x, structureFunction he (k + 1) (k + 2) m x = if m = k then 2 else 0)
    (hspin : ∀ i x, spinCoeff he i x = FrameHodge.unit i)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, e 0 x⟩ : TangentBundle I M)) ∧ ∀ x, e 0 x ≠ 0) :
    (hessian hE he hu 0).IsInvertible := by
  have h0 : ∀ᵐ x ∂frameVolume e, (0 : Configuration he).1 x = 0 := Lp.coeFn_zero _ 2 _
  have hn : ∀ i x, frameDeriv e i (fun y => imQ (direction he (e 0) y)) x = 0 := fun i x => by
    rw [direction_frame_eq]
    exact frameDeriv_constant _ _ _
  have hdir : ∀ x φ (dφ : Fin 3 → ℍ[ℝ]), dirac he (e 0) x 0 φ dφ =
      ∑ i, unitMul i (dφ i) - (3 / 2 : ℝ) • φ := fun x φ dφ => by
    have hsq : ∀ i, FrameHodge.unit i * (FrameHodge.unit i * φ) = -φ := fun i => by
      have h := unitMul_comp i i φ
      rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h
      exact smul_right_injective ℍ[ℝ] (two_ne_zero' ℝ) h
    have h1 : ∀ i, clifford (Pi.single i 1) (spinorDeriv he (e 0) x 0 φ dφ i) =
        unitMul i (dφ i) + (1 / 2 : ℝ) • -φ := fun i => by
      rw [spinorDeriv, hspin, hn, mul_zero, zero_mul, smul_zero, sub_zero, Pi.zero_apply, zero_div,
        zero_smul, sub_zero, clifford, mul_add, mul_smul_comm, ← hsq i]
      rfl
    simp only [dirac, h1, Fin.sum_univ_three]
    module
  refine isInvertible_hessian_of_forall hE he hu 0 ?_ fun h hh hh0 => ?_
  · filter_upwards [h0] with x hx
    rw [hx]
    exact (hdir x _ _).trans (by simp)
  · have hF := coeFn_differential hE he hu 0 h
    have hG := coeFn_gaugeCodirection hE he hu 0 h
    rw [hh0] at hF
    rw [show gaugeCodirection hE he hu 0 h = 0 from hh] at hG
    have hall : ∀ᵐ x ∂frameVolume e,
        ∑ i, unitMul i ((h.1 x).2 i).1 = (3 / 2 : ℝ) • (h.1 x).1.1 ∧
        ∑ i, unitMul i (imQ ((h.1 x).2 i).2) = (2 : ℝ) • imQ (h.1 x).1.2 := by
      filter_upwards [hF, hG, h0, Lp.coeFn_zero PairSpace 2 (frameVolume e),
        Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h1 h2 h3 h4 h5
      rw [h4, h3, Pi.zero_apply, eq_comm, pairEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at h1
      rw [h5, h3, Pi.zero_apply] at h2
      have hz : ∀ n φ k, (quadraticPolar n 0 φ (Pi.single k 1)).im = 0 := fun n φ k => by
        simp [quadraticPolar, quadratic, spinorInner, clifford, spinorSMul]
      have hb : ∀ k, ((h.1 x).2 (k + 1)).2 (k + 2) - ((h.1 x).2 (k + 2)).2 (k + 1) =
          2 * (h.1 x).1.2 k := fun k => by
        have h6 := congrFun h1.2 k
        simp only [hs, Prod.fst_zero, Pi.zero_apply, hz, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at h6
        linarith
      have hd : ∑ i, ((h.1 x).2 i).2 i = 0 := by
        simpa [hdiv, spinorInner, spinorSMul] using h2
      refine ⟨?_, ?_⟩
      · have h6 := h1.1
        rw [Prod.fst_zero, Prod.snd_zero, hdir] at h6
        simpa [clifford, spinorSMul, sub_eq_zero] using h6
      · have b0 : ((h.1 x).2 1).2 2 - ((h.1 x).2 2).2 1 = 2 * (h.1 x).1.2 0 := hb 0
        have b1 : ((h.1 x).2 2).2 0 - ((h.1 x).2 0).2 2 = 2 * (h.1 x).1.2 1 := hb 1
        have b2 : ((h.1 x).2 0).2 1 - ((h.1 x).2 1).2 0 = 2 * (h.1 x).1.2 2 := hb 2
        rw [Fin.sum_univ_three] at hd
        ext <;> simp [Fin.sum_univ_three, unitMul_apply, FrameHodge.unit, imQ_re, imQ_imI, imQ_imJ,
          imQ_imK] <;> linarith
    have hφ : jetCompL he (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) h = 0 := by
      refine eq_zero_of_quatDirac_eq_smul he (hB _) (μ := 3 / 2) (by norm_num) (by norm_num)
        (Lp.ext ?_)
      set J := jetCompL he (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) h
      filter_upwards [coeFn_quatDirac he J, Lp.coeFn_smul (3 / 2 : ℝ) (jetValue he ℍ[ℝ] J),
        coeFn_jetValue he J, coeFn_jetCompL he (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) h, hall]
        with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.smul_apply, h3, h4]
      exact h5.1
    have hb : jetCompL he (imQCLM ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) h = 0 := by
      refine eq_zero_of_quatDirac_eq_smul he (hB _) (μ := 2) (by norm_num) le_rfl (Lp.ext ?_)
      set J := jetCompL he (imQCLM ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) h
      filter_upwards [coeFn_quatDirac he J, Lp.coeFn_smul (2 : ℝ) (jetValue he ℍ[ℝ] J),
        coeFn_jetValue he J,
        coeFn_jetCompL he (imQCLM ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) h, hall]
        with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.smul_apply, h3, h4]
      exact h5.2
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he h ?_
    have hz := Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 (frameVolume e)
    filter_upwards [coeFn_jetCompL he (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) h,
      coeFn_jetCompL he (imQCLM ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) h, hz]
      with x h1 h2 h3
    rw [hφ, Submodule.coe_zero, h3] at h1
    rw [hb, Submodule.coe_zero, h3] at h2
    have h4 : (h.1 x).1.1 = 0 := (congrArg Prod.fst h1).symm
    have h5 : imQ (h.1 x).1.2 = 0 := (congrArg Prod.fst h2).symm
    refine Prod.ext h4 (funext fun k => ?_)
    fin_cases k
    · exact congrArg QuaternionAlgebra.imI h5
    · exact congrArg QuaternionAlgebra.imJ h5
    · exact congrArg QuaternionAlgebra.imK h5

end Quaternion

end General

section Sphere

open InstantonFloer.Closed FarTopology.InstantonClosed FrameHodge

/-- The products of the units on a quaternion. -/
theorem unitMul_succ (a : Fin 3) (q : ℍ[ℝ]) :
    unitMul a (unitMul (a + 1) q) = unitMul (a + 2) q ∧
      unitMul (a + 1) (unitMul a q) = -unitMul (a + 2) q := by
  fin_cases a <;> constructor <;> ext <;>
    simp [unitMul_apply, FrameHodge.unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- **The formula of Bochner** for the operator `D q = i (X₀ q) + j (X₁ q) + k (X₂ q)` of the
three-sphere: `|D q|² = |X₀ q|² + |X₁ q|² + |X₂ q|² + 2 ⟨q, D q⟩` for the scalar products of
`L²`. -/
theorem integral_inner_sum_unitMul {q : RoundThree → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ∫ p, ⟪∑ a, unitMul a (frameDeriv sphereModel.toFun a q p),
          ∑ a, unitMul a (frameDeriv sphereModel.toFun a q p)⟫
        ∂frameVolume sphereModel.toFun =
      ∑ a, ∫ p, ⟪frameDeriv sphereModel.toFun a q p, frameDeriv sphereModel.toFun a q p⟫
          ∂frameVolume sphereModel.toFun +
        2 * ∫ p, ⟪q p, ∑ a, unitMul a (frameDeriv sphereModel.toFun a q p)⟫
          ∂frameVolume sphereModel.toFun := by
  set μ := frameVolume sphereModel.toFun
  set X : Fin 3 → RoundThree → ℍ[ℝ] := fun a => frameDeriv sphereModel.toFun a q
  have hX : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X a) := fun a =>
    contMDiff_frameDeriv_sphereModel a hq
  have hU : ∀ (a : Fin 3) {f : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => unitMul a (f p) := fun a _ hf =>
    (unitMul a).contMDiff.comp hf
  have hint : ∀ {f g : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g → Integrable (fun p => ⟪f p, g p⟫) μ :=
    fun hf hg => integrable_sphereModel (hf.continuous.inner hg.continuous)
  -- the mixed terms
  have hmix : ∀ a, 2 * ∫ p, ⟪unitMul a (X a p), unitMul (a + 1) (X (a + 1) p)⟫ ∂μ =
      2 * ∫ p, ⟪q p, unitMul (a + 2) (X (a + 2) p)⟫ ∂μ := fun a => by
    have hd : ∀ b c p, frameDeriv sphereModel.toFun b (fun q => unitMul (a + 2) (X c q)) p =
        unitMul (a + 2) (frameDeriv sphereModel.toFun b (X c) p) := fun b c p =>
      frameDeriv_clm_apply sphereModel.toFun b _ ((hX c).mdifferentiableAt (by simp))
    have h1 : ∫ p, ⟪unitMul a (X a p), unitMul (a + 1) (X (a + 1) p)⟫ ∂μ =
        ∫ p, ⟪q p, unitMul (a + 2) (frameDeriv sphereModel.toFun a (X (a + 1)) p)⟫ ∂μ := by
      have h := integral_inner_frameDeriv_sphereModel a hq (hU (a + 2) (hX (a + 1)))
      simp only [hd] at h
      rw [← neg_eq_iff_eq_neg.2 h, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [inner_unitMul, (unitMul_succ a _).1]
      rfl
    have h2 : ∫ p, ⟪unitMul a (X a p), unitMul (a + 1) (X (a + 1) p)⟫ ∂μ =
        -∫ p, ⟪q p, unitMul (a + 2) (frameDeriv sphereModel.toFun (a + 1) (X a) p)⟫ ∂μ := by
      have h := integral_inner_frameDeriv_sphereModel (a + 1) hq (hU (a + 2) (hX a))
      simp only [hd] at h
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      rw [real_inner_comm, inner_unitMul, (unitMul_succ a _).2, inner_neg_right, neg_neg]
    have h3 : ∫ p, ⟪q p, unitMul (a + 2) (frameDeriv sphereModel.toFun a (X (a + 1)) p)⟫ ∂μ -
        ∫ p, ⟪q p, unitMul (a + 2) (frameDeriv sphereModel.toFun (a + 1) (X a) p)⟫ ∂μ =
          2 * ∫ p, ⟪q p, unitMul (a + 2) (X (a + 2) p)⟫ ∂μ := by
      rw [← integral_sub (hint hq (hU _ (contMDiff_frameDeriv_sphereModel _ (hX _))))
        (hint hq (hU _ (contMDiff_frameDeriv_sphereModel _ (hX _)))), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      rw [← inner_sub_right, ← map_sub, frameDeriv_sphereModel_comm a hq p, map_smul,
        real_inner_smul_right]
    linarith
  have hsq : ∀ a v, ⟪unitMul a v, unitMul a v⟫ = ⟪v, v⟫ := fun a v => by
    have h := unitMul_comp a a v
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h
    rw [inner_unitMul, smul_right_injective ℍ[ℝ] (two_ne_zero' ℝ) h, inner_neg_right, neg_neg]
  have hexp : ∀ p, ⟪∑ a, unitMul a (X a p), ∑ a, unitMul a (X a p)⟫ = ∑ a, ⟪X a p, X a p⟫ +
      2 * ∑ a, ⟪unitMul a (X a p), unitMul (a + 1) (X (a + 1) p)⟫ := fun p => by
    simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, hsq]
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, zero_add]
    linarith [real_inner_comm (unitMul 1 (X 1 p)) (unitMul 0 (X 0 p)),
      real_inner_comm (unitMul 2 (X 2 p)) (unitMul 1 (X 1 p)),
      real_inner_comm (unitMul 2 (X 2 p)) (unitMul 0 (X 0 p))]
  change ∫ p, ⟪∑ a, unitMul a (X a p), ∑ a, unitMul a (X a p)⟫ ∂μ =
    ∑ a, ∫ p, ⟪X a p, X a p⟫ ∂μ +
      2 * ∫ p, ⟪q p, ∑ a, unitMul a (X a p)⟫ ∂μ
  simp only [hexp]
  rw [integral_add (integrable_finsetSum _ fun a _ => hint (hX a) (hX a))
    ((integrable_finsetSum _ fun a _ => hint (hU _ (hX a)) (hU _ (hX _))).const_mul 2),
    integral_finsetSum _ fun a _ => hint (hX a) (hX a), integral_const_mul,
    integral_finsetSum _ fun a _ => hint (hU _ (hX a)) (hU _ (hX _)), Finset.mul_sum]
  simp only [hmix, inner_sum]
  rw [integral_finsetSum _ fun a _ => hint hq (hU _ (hX a)), Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (2 : Fin 3))
    fun a => 2 * ∫ p, ⟪q p, unitMul a (X a p)⟫ ∂μ

/-- **The round three-sphere has a reducible monopole with invertible Hessian**: the configuration
with spinor zero and the base gauge field of the field `p i`. -/
theorem isInvertible_hessian_sphere (hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, roundQuatField 0 p⟩ : TangentBundle (𝓡 3) RoundThree)) ∧
        ∀ p, roundQuatField 0 p ≠ 0) :
    (hessian hE isLocalFrameOn_quatFrame hu 0).IsInvertible := by
  refine isInvertible_hessian_zero hE isLocalFrameOn_quatFrame
    (inner_quatDirac isLocalFrameOn_quatFrame fun q hq => integral_inner_sum_unitMul hq)
    frameDivergence_sphereModel (fun k m p => ?_) (fun i p => ?_) hu
  · rw [structureFunction_quatFrame]
    fin_cases k <;> fin_cases m <;> simp [epsVec]
  · rw [spinCoeff, frameLeviCivitaCoeff_quatFrame, frameLeviCivitaCoeff_quatFrame,
      frameLeviCivitaCoeff_quatFrame]
    fin_cases i <;> ext <;>
      simp [epsVec, FrameHodge.unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

end Sphere

end FurtherNotions.MonopoleHessian
