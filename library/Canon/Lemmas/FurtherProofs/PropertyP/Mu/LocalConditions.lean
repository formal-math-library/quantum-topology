/-
The conditions of insertions at solutions near a given one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Convergence
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.LinearConvergence
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number

/-!
# Conditions at nearby solutions

Let connections and points converge to a solution of the equation of anti-self-duality with points,
where the connections solve the equation in the slice only on the regions of the insertions.  If the
scaled differences of two such families converge to an element of the kernel of the linearised
equation, then those of the values of the conditions converge to the linearised conditions.  The
same holds for the derivatives of the conditions on the kernels.

## Main definition

* `FurtherProofs.PropertyP.IsLocalSolution he A O w`: solutions in the slice on an open set.

## Main results

* `FurtherProofs.PropertyP.IsInsertionLinearization.tendsto_smul_value_sub`: the values.
* `FurtherProofs.PropertyP.IsInsertionLinearization.tendsto_smul_deriv`: the derivatives.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {O : Set M} {w w' : M → FormSpace}

variable (he A O) in
/-- On the open set `O`, on which `A` is anti-self-dual, the imaginary form `w` solves the equation
of anti-self-duality in the slice through `A`. -/
structure IsLocalSolution (w : M → FormSpace) : Prop where
  isFrameSolution : IsFrameSolution deformationSymbol e O (fun _ => 0)
    (fun x => -deformationPotential he A x) (fun _ => -(1 / 2 : ℝ) • formBracket) w
  re_eq_zero (x : M) : x ∈ O → ∀ j, (w x j).re = 0

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The coefficients of the equation in the slice are smooth. -/
theorem isQuadraticEquation_slice (hA : IsConnection I q A) (hO : IsOpen O) :
    IsQuadraticEquation I O (fun _ => (0 : FormSpace)) (fun x => -deformationPotential he A x)
      fun _ => -(1 / 2 : ℝ) • formBracket where
  isOpen := hO
  contMDiffOn_zero := contMDiffOn_const
  contMDiffOn_one := (contMDiff_deformationPotential he fun i => (hA i).1).neg.contMDiffOn
  contMDiffOn_two := contMDiffOn_const

/-- Solutions in the slice are solutions where the perturbation vanishes. -/
theorem isLocalSolution_of_sliceEquation (hA : IsConnection I q A)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hre : ∀ x ∈ O, ∀ j, (w x j).re = 0)
    (h : ∀ x ∈ O, sliceEquation he P A w x = 0) (hP : Disjoint O P.support)
    (hA0 : ∀ x ∈ O, ∀ i, selfDualCurvature he A i x = 0) : IsLocalSolution he A O w := by
  refine ⟨⟨hw.contMDiffOn, fun x hx => ?_⟩, hre⟩
  have hP0 : ∀ {B : Fin 4 → M → ℍ[ℝ]} i, P.toFun B i x = 0 := fun {B} i =>
    P.eq_zero i (disjoint_left.1 hP hx)
  have h1 : sliceEquation he P A 0 x = 0 := by
    rw [sliceEquation_zero]
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    show selfDualCurvature he A i x + P.toFun A i x = 0
    rw [hA0 x hx, hP0, add_zero]
  have h2 : variation P A w x = 0 := by
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    show P.toFun (A + components w) i x - P.toFun A i x = 0
    rw [hP0, hP0, sub_zero]
  have h3 := sliceEquation_eq (he := he) (P := P) hA hw x
  rw [h x hx, h1, h2, add_zero, zero_add, add_assoc, eq_comm, add_eq_zero_iff_eq_neg] at h3
  rw [h3, neg_add, zero_add]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The zero form. -/
theorem isLocalSolution_zero : IsLocalSolution he A O 0 where
  isFrameSolution := ⟨contMDiffOn_const, fun x _ => by
    have h : ∀ k, frameDeriv e k (0 : M → FormSpace) x = 0 := fun k => frameDeriv_fun_const e k 0 x
    simp [h]⟩
  re_eq_zero _ _ _ := rfl

section Families

variable [BoundarylessManifold I M] [T2Space M] {D : Type*} {𝓕 : Filter D}
  {w w' : D → M → FormSpace}

/-- **Solutions in the slice which are small in `L⁴`** are small on compact sets with their
derivatives. -/
theorem eventually_norm_le_of_isLocalSolution (hA : IsConnection I q A) (hO : IsOpen O)
    (h : ∀ᶠ n in 𝓕, IsLocalSolution he A O (w n))
    (h4 : Tendsto (fun n => eLpNorm (w n) 4 ((frameVolume e).restrict O)) 𝓕 (𝓝 0)) {K : Set M}
    (hK : IsCompact K) (hKO : K ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓕, ∀ x ∈ K, ‖w n x‖ ≤ ε ∧ ∀ j, ‖frameDeriv e j (w n) x‖ ≤ ε := by
  have h0 : IsLocalSolution he A O 0 := isLocalSolution_zero
  obtain ⟨δ, hδ, h1⟩ := h0.isFrameSolution.exists_norm_sub_le isDiracSymbol_deformationSymbol he
    (isQuadraticEquation_slice hA hO) hK hKO hε
  filter_upwards [h, h4.eventually_le_const (ENNReal.coe_pos.2 hδ)] with n hn hn4 x hx
  obtain ⟨h2, h3⟩ := h1 _ hn.isFrameSolution (by rwa [sub_zero]) x hx
  have h6 : ∀ j, frameDeriv e j (0 : M → FormSpace) x = 0 := fun j => frameDeriv_fun_const e j 0 x
  exact ⟨by simpa using h2, fun j => by simpa [h6] using h3 j⟩

theorem isSmallFamily_of_isLocalSolution (hA : IsConnection I q A) (hO : IsOpen O)
    (h : ∀ᶠ n in 𝓕, IsLocalSolution he A O (w n))
    (h4 : Tendsto (fun n => eLpNorm (w n) 4 ((frameVolume e).restrict O)) 𝓕 (𝓝 0)) :
    IsSmallFamily 𝓕 e O fun n => components (w n) where
  contMDiffOn := h.mono fun n hn i => ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ])
    i).contMDiff.comp_contMDiffOn hn.isFrameSolution.contMDiffOn).of_le (by simp)
  re_eq_zero := h.mono fun n hn i x hx => hn.re_eq_zero x hx i
  norm_le {K} hK hKO ε hε := by
    filter_upwards [h, eventually_norm_le_of_isLocalSolution hA hO h h4 hK hKO hε]
      with n hn h1 i x hx
    have h5 : ∀ j, frameDeriv e j (components (w n) i) x = frameDeriv e j (w n) x i := fun j =>
      frameDeriv_clm_apply e j (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
        ((hn.isFrameSolution.contMDiffOn.contMDiffAt (hO.mem_nhds (hKO hx))).mdifferentiableAt
          (by simp))
    exact ⟨(PiLp.norm_apply_le (w n x) i).trans (h1 x hx).1, fun j => by
      rw [h5]
      exact (PiLp.norm_apply_le _ i).trans ((h1 x hx).2 j)⟩

/-- **The differences of solutions in the slice** converge uniformly on compact sets, if they
converge in the mean to a solution of the linearised equation. -/
theorem isVanishingFamily_of_isLocalSolution (hA : IsConnection I q A) (hO : IsOpen O)
    (h : ∀ᶠ n in 𝓕, IsLocalSolution he A O (w n)) (h' : ∀ᶠ n in 𝓕, IsLocalSolution he A O (w' n))
    (h4 : Tendsto (fun n => eLpNorm (w n) 4 ((frameVolume e).restrict O)) 𝓕 (𝓝 0))
    (h4' : Tendsto (fun n => eLpNorm (w' n) 4 ((frameVolume e).restrict O)) 𝓕 (𝓝 0)) {t : D → ℝ}
    {K : TwistedJets (twistForm q) imaginaryForms he} {k : M → FormSpace}
    (hk : IsKernelValue he A O K k) (h2 : Tendsto (fun n => eLpNorm (fun x => t n •
      (w n x - w' n x) - k x) 2 ((frameVolume e).restrict O)) 𝓕 (𝓝 0)) :
    IsVanishingFamily 𝓕 O fun n i x =>
      t n • (components (w n) i x - components (w' n) i x) - components k i x := by
  intro L hL hLO ε hε
  refine (isDiracSymbol_deformationSymbol.eventually_norm_sub_le he hO
    (B := deformationPotential he A) (l := k)
    (contMDiff_deformationPotential he fun i => (hA i).1).continuous.continuousOn
    (hk.contMDiffOn.of_le (by simp)) hk.eq (b := fun n x => deformationPotential he A x +
      (1 / 2 : ℝ) • (formBracket.flip (w n x) + formBracket (w' n x)))
    (u := fun n x => t n • (w n x - w' n x)) (fun L hL hLO ε hε => ?_) ?_ one_le_two (by simp) h2 hL
      hLO hε).mono fun n hn i x hx => (PiLp.norm_apply_le _ i).trans (hn x hx)
  · filter_upwards [eventually_norm_le_of_isLocalSolution hA hO h h4 hL hLO (div_pos hε
        (by norm_num : (0 : ℝ) < 32)), eventually_norm_le_of_isLocalSolution hA hO h' h4' hL hLO
          (div_pos hε (by norm_num : (0 : ℝ) < 32))] with n h5 h6 x hx
    rw [add_sub_cancel_left]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    have h7 := norm_formBracket_le v (w n x)
    have h8 := norm_formBracket_le (w' n x) v
    have h9 := mul_le_mul_of_nonneg_right (h5 x hx).1 (norm_nonneg v)
    have h10 := mul_le_mul_of_nonneg_right (h6 x hx).1 (norm_nonneg v)
    rw [smul_apply, add_apply, ContinuousLinearMap.flip_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le (formBracket v (w n x)) (formBracket (w' n x) v)]
  · filter_upwards [h, h'] with n h5 h6
    have h0 : ContMDiffOn I 𝓘(ℝ, FormSpace) ∞ (fun x => t n • (w n x - w' n x)) O :=
      (t n • ContinuousLinearMap.id ℝ FormSpace).contMDiff.comp_contMDiffOn
        (h5.isFrameSolution.contMDiffOn.sub h6.isFrameSolution.contMDiffOn)
    refine ⟨h0.of_le (by simp), fun x hx => ?_⟩
    have hd : ∀ {w : M → FormSpace}, IsLocalSolution he A O w →
        MDifferentiableAt I 𝓘(ℝ, FormSpace) w x := fun hw =>
      (hw.isFrameSolution.contMDiffOn.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
    have h7 : ∀ j, frameDeriv e j (fun x => t n • (w n x - w' n x)) x =
        t n • (frameDeriv e j (w n) x - frameDeriv e j (w' n) x) := fun j =>
      (frameDeriv_clm_apply e j (t n • ContinuousLinearMap.id ℝ FormSpace)
        ((hd h5).sub (hd h6))).trans (congrArg (t n • ·)
          (DFunLike.congr_fun (mfderiv_sub (hd h5) (hd h6)) (e j x)))
    simp only [h7, map_smul, map_sub, ← Finset.smul_sum, Finset.sum_sub_distrib,
      h5.isFrameSolution.eq x hx, h6.isFrameSolution.eq x hx]
    simp
    module

end Families

section Conditions

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of the conditions is homogeneous in the form. -/
theorem Insertions.derivForm_smul {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] (C : Insertions e G ι κ Φ) (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (t : ℝ) :
    C.derivForm q A (fun i y => t • a i y) x = t • C.derivForm q A a x := by
  refine funext fun i => Prod.ext ?_ (by simp [derivForm])
  simp only [derivForm, transportSumDeriv, Pi.smul_apply, Prod.smul_fst, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PathSystem.holonomyDeriv, transportDeriv, dressed, PathSystem.along, smul_comm _ t,
    ← Finset.smul_sum, mul_smul_comm, smul_mul_assoc, intervalIntegral.integral_smul, mul_neg,
    smul_neg]

variable [BoundarylessManifold I M]

/-- The values of the elements of the kernel are imaginary. -/
theorem IsKernelValue.re_eq_zero (hO : IsOpen O) {K : TwistedJets (twistForm q) imaginaryForms he}
    {k : M → FormSpace} (hk : IsKernelValue he A O K k) {x : M} (hx : x ∈ O) (i : Fin 4) :
    (k x i).re = 0 := by
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨f, hf, hf'⟩ := K.2
  refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) (f := fun x => (k x i).re)
    (g := fun _ => 0) ((ae_restrict_iff' hO.measurableSet).2 ?_) hO
      (Quaternion.continuous_re.comp_continuousOn ((PiLp.continuous_apply 2 _ i).comp_continuousOn
        hk.contMDiffOn.continuousOn)) continuousOn_const hx
  filter_upwards [hf, hk.ae_eq] with x h1 h2 hx
  have h3 := (mem_jetSubspace.1 (hf'.mem x)).1
  rw [← h1] at h3
  exact (congrArg (fun a => (a.1 i).re) (h2 hx)).symm.trans (h3 i)

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {K₀ : ℝ≥0}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {x : ι → M}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {T : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)}

omit [Fintype ι] in
/-- **The values at solutions and points which approach each other** in the direction of an element
of the kernel. -/
theorem IsInsertionLinearization.tendsto_smul_value_sub (h : IsInsertionLinearization P C A x D l)
    (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {B : Type*} {𝓕 : Filter B} {w w' : B → M → FormSpace} {v v' : B → ι → ℍ[ℝ]} {t : B → ℝ}
    {K : TwistedJets (twistForm q) imaginaryForms he} (hK : D K = 0) {ξ : ι → ℍ[ℝ]}
    (hw : ∀ᶠ n in 𝓕, IsLocalSolution he A (⋃ i, C.region i) (w n))
    (hw' : ∀ᶠ n in 𝓕, IsLocalSolution he A (⋃ i, C.region i) (w' n))
    (h4 : Tendsto (fun n => eLpNorm (w n) 4 ((frameVolume e).restrict (⋃ i, C.region i))) 𝓕 (𝓝 0))
    (h4' : Tendsto (fun n => eLpNorm (w' n) 4 ((frameVolume e).restrict (⋃ i, C.region i))) 𝓕 (𝓝 0))
    (hv : Tendsto v 𝓕 (𝓝 0)) (hv' : Tendsto v' 𝓕 (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun z => t n • (w n z - w' n z) - (K.1.1 z).1) 2
      ((frameVolume e).restrict (⋃ i, C.region i))) 𝓕 (𝓝 0))
    (hξ : Tendsto (fun n => t n • (v n - v' n)) 𝓕 (𝓝 ξ)) :
    Tendsto (fun n => t n •
      (C.value q (A + components (w n)) (fun i => frameShift e (x i) (v n i)) -
        C.value q (A + components (w' n)) fun i => frameShift e (x i) (v' n i))) 𝓕
        (𝓝 (l K + C.derivPoints q A x ξ)) := by
  have hO : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  obtain ⟨k, hk⟩ := exists_isKernelValue_of_isLinearization ht hA hm hK₀ hd h.isLinearization hO
    (disjoint_iUnion_left.2 hC.disjoint_support) hK
  have hk2 : ∀ᵐ z ∂(frameVolume e).restrict (⋃ i, C.region i), (K.1.1 z).1 = k z :=
    (ae_restrict_iff' hO.measurableSet).2 (hk.ae_eq.mono fun z h hz => congrArg Prod.fst (h hz))
  rw [h.eq_derivForm hK fun i => ⟨hk.contMDiffOn.continuousOn.mono (subset_iUnion C.region i),
    ae_restrict_of_ae_restrict_of_subset (subset_iUnion C.region i) hk2⟩]
  refine Insertions.tendsto_smul_value_sub he hC.isTransportWeight
    (fun i => ((hC.contMDiff_place i).contMDiffAt).of_le (by simp))
    (fun i k y hy s => mem_iUnion_of_mem i (hrun i k y hy s)) hO hA (fun i =>
      (PiLp.continuous_apply 2 _ i).comp_continuousOn hk.contMDiffOn.continuousOn)
    (fun i z hz => hk.re_eq_zero hO hz i) (isSmallFamily_of_isLocalSolution hA hO hw h4)
    (isSmallFamily_of_isLocalSolution hA hO hw' h4')
    (isVanishingFamily_of_isLocalSolution hA hO hw hw' h4 h4' hk ?_) hv hv' hξ
  refine h2.congr fun n => eLpNorm_congr_ae (hk2.mono fun z hz => ?_)
  rw [hz]

/-- **The derivatives of the conditions** at elements of the kernels of nearby solutions which
converge to an element of the kernel. -/
theorem IsInsertionLinearization.tendsto_smul_deriv (h : IsInsertionLinearization P C A x D l)
    (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {B : Type*} {𝓕 : Filter B} {w u : B → M → FormSpace} {v ξ' : B → ι → ℍ[ℝ]} {t : B → ℝ}
    {K : TwistedJets (twistForm q) imaginaryForms he} (hK : D K = 0) {ξ : ι → ℍ[ℝ]}
    {K' : B → TwistedJets (twistForm q) imaginaryForms he}
    (hw : ∀ᶠ n in 𝓕, IsLocalSolution he A (⋃ i, C.region i) (w n))
    (hwc : ∀ᶠ n in 𝓕, IsConnection I q (components (w n)))
    (h4 : Tendsto (fun n => eLpNorm (w n) 4 ((frameVolume e).restrict (⋃ i, C.region i))) 𝓕 (𝓝 0))
    (hu : ∀ᶠ n in 𝓕, IsKernelValue he (A + components (w n)) (⋃ i, C.region i) (K' n) (u n))
    (hv : Tendsto v 𝓕 (𝓝 0)) (h2 : Tendsto (fun n => eLpNorm (fun z => t n • u n z - (K.1.1 z).1) 2
      ((frameVolume e).restrict (⋃ i, C.region i))) 𝓕 (𝓝 0))
    (hξ : Tendsto (fun n => t n • ξ' n) 𝓕 (𝓝 ξ)) :
    Tendsto (fun n => t n • (C.derivForm q (A + components (w n)) (components (u n))
        (fun i => frameShift e (x i) (v n i)) +
      C.derivPoints q (A + components (w n)) (fun i => frameShift e (x i) (v n i)) (ξ' n))) 𝓕
        (𝓝 (l K + C.derivPoints q A x ξ)) := by
  have hO : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  obtain ⟨k, hk⟩ := exists_isKernelValue_of_isLinearization ht hA hm hK₀ hd h.isLinearization hO
    (disjoint_iUnion_left.2 hC.disjoint_support) hK
  have hk2 : ∀ᵐ z ∂(frameVolume e).restrict (⋃ i, C.region i), (K.1.1 z).1 = k z :=
    (ae_restrict_iff' hO.measurableSet).2 (hk.ae_eq.mono fun z h hz => congrArg Prod.fst (h hz))
  rw [h.eq_derivForm hK fun i => ⟨hk.contMDiffOn.continuousOn.mono (subset_iUnion C.region i),
    ae_restrict_of_ae_restrict_of_subset (subset_iUnion C.region i) hk2⟩]
  have hrun' : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s,
      (C.path i k).point (s, y) ∈ ⋃ i, C.region i := fun i k y hy s =>
    mem_iUnion_of_mem i (hrun i k y hy s)
  have hx : Tendsto (fun n i => frameShift e (x i) (v n i)) 𝓕 (𝓝 x) := tendsto_pi_nhds.2 fun i => by
    have h1 := (eventually_contMDiffAt_frameShift (e := e) (x := x i)).self_of_nhds.continuousAt
    have h3 := h1.tendsto.comp ((tendsto_pi_nhds.1 hv) i)
    rwa [frameShift_zero] at h3
  have hc : ∀ {u : M → FormSpace}, ContMDiffOn I 𝓘(ℝ, FormSpace) ∞ u (⋃ i, C.region i) → ∀ j,
      ContinuousOn (components u j) (⋃ i, C.region i) := fun hu j =>
    (PiLp.continuous_apply 2 _ j).comp_continuousOn hu.continuousOn
  have h5 := Insertions.tendsto_derivForm (q := q) (C := C) (x := x)
    (a := fun n => components (t n • u n)) (a₀ := components k) hC.isTransportWeight hO
    (fun i k hxk s _ => hrun' i k _ ((hC.isTransportWeight i).tsupport_subset k hxk) s)
    (hwc.mono fun n hn j => ⟨((hA.add hn) j).1.continuous, ((hA.add hn) j).2.1⟩)
    (fun j => ⟨(hA j).1.continuous, (hA j).2.1⟩) ?_ ?_
    (fun j => ⟨hc hk.contMDiffOn j, fun z hz => hk.re_eq_zero hO hz j⟩) ?_ hx
  · have h6 := Insertions.tendsto_derivPoints (q := q) (C := C) (x := x) he hC.isTransportWeight
      (fun i => (hC.contMDiff_place i).of_le (by simp)) hrun' hO hA (hwc.mono fun n hn => hA.add hn)
      (isSmallFamily_of_isLocalSolution hA hO hw h4) hx
    refine (h5.add ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (h6.prodMk_nhds hξ))).congr fun n => ?_
    rw [smul_add, ← map_smul]
    exact congrArg (· + _) (C.derivForm_smul (A + components (w n)) (components (u n)) _ (t n))
  · intro L hL hLO ε hε
    filter_upwards [eventually_norm_le_of_isLocalSolution hA hO hw h4 hL hLO hε] with n hn i z hz
    rw [add_sub_cancel_left]
    exact (PiLp.norm_apply_le _ i).trans (hn z hz).1
  · filter_upwards [hu] with n hn j
    exact ⟨(hc hn.contMDiffOn j).const_smul (t n), fun z hz =>
      (congrArg (t n * ·) (hn.re_eq_zero hO hz j)).trans (mul_zero _)⟩
  · intro L hL hLO ε hε
    refine (isDiracSymbol_deformationSymbol.eventually_norm_sub_le he hO
      (B := deformationPotential he A) (l := k)
      (contMDiff_deformationPotential he fun i => (hA i).1).continuous.continuousOn
      (hk.contMDiffOn.of_le (by simp)) hk.eq
      (b := fun n => deformationPotential he (A + components (w n))) (u := fun n x => t n • u n x)
      (fun L hL hLO ε hε => ?_) ?_ one_le_two (by simp) (h2.congr fun n => eLpNorm_congr_ae
        (hk2.mono fun z hz => by rw [hz]; rfl)) hL hLO hε).mono fun n hn i x hx =>
          (PiLp.norm_apply_le _ i).trans (hn x hx)
    · filter_upwards [eventually_norm_le_of_isLocalSolution hA hO hw h4 hL hLO (div_pos hε
        (by norm_num : (0 : ℝ) < 32))] with n h7 x hx
      have h8 : deformationPotential he (A + components (w n)) x - deformationPotential he A x =
          formBracket (w n x) := by
        rw [deformationPotential_eq, deformationPotential_eq he A, sub_eq_iff_eq_add', add_assoc,
          ← map_add]
        rfl
      rw [h8]
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
      have h9 := mul_le_mul_of_nonneg_right (h7 x hx).1 (norm_nonneg v)
      linarith [norm_formBracket_le (w n x) v, norm_nonneg (formBracket (w n x) v)]
    · filter_upwards [hu] with n hn
      refine ⟨(t n • ContinuousLinearMap.id ℝ FormSpace).contMDiff.comp_contMDiffOn
        (hn.contMDiffOn.of_le (by simp)), fun x hx => ?_⟩
      have h7 : ∀ j, frameDeriv e j (fun x => t n • u n x) x = t n • frameDeriv e j (u n) x :=
        fun j => frameDeriv_clm_apply e j (t n • ContinuousLinearMap.id ℝ FormSpace)
          ((hn.contMDiffOn.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
      simp only [h7, map_smul, ← Finset.smul_sum, ← smul_add, hn.eq x hx, smul_zero]

end Conditions

end FurtherProofs.PropertyP
