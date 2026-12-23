/-
Weak solutions of scalar equations of second order on framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.FrameDiracType.Smooth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CliffordVectors
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Scalar equations of second order

On a framed manifold let `θ` be a square integrable function with square integrable derivatives
`v i` along the frame which solves `-∑ i, (e i + div e i) (v i) + m θ = f` in the weak sense, with
`m` and `f` smooth.  Then `θ` is smooth: the pair of `θ` and its differential, with values in a
module over the Clifford algebra, solves a system of Dirac type.

## Main definition

* `FurtherProofs.MonopoleKnot.codiffTwo he κ`: the codifferential of a two-form.

## Main results

* `FurtherProofs.MonopoleKnot.integral_sum_mul_codiffTwo`: a weak differential is orthogonal
  to the codifferentials of two-forms.
* `FurtherProofs.MonopoleKnot.exists_contMDiff_ae_eq_of_weakScalar`: weak solutions are smooth.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The codifferential of the two-form with the components `κ i j`, by its components. -/
def codiffTwo (he : IsLocalFrameOn I E ∞ e univ) (κ : ι → ι → M → ℝ) (j : ι) (x : M) : ℝ :=
  ∑ i, (frameDeriv e i (κ j i) x + frameDivergence he i x * κ j i x) +
    2⁻¹ * ∑ i, ∑ l, structureFunction he i l j x * κ l i x

variable (he : IsLocalFrameOn I E ∞ e univ) {κ : ι → ι → M → ℝ}

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  [BoundarylessManifold I M] in
/-- It is smooth. -/
theorem contMDiff_codiffTwo (hκ : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (κ i j)) (j : ι) :
    ContMDiff I 𝓘(ℝ) ∞ (codiffTwo he κ j) := by
  have hd := fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hκ j i)
  have hc := fun i l k => contMDiff_structureFunction he i l k
  have hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (frameDivergence he i) := fun i =>
    ContMDiff.sum fun j _ => hc j i j
  exact (ContMDiff.sum fun i _ => (hd i).add ((hv i).mul (hκ j i))).add
    (contMDiff_const.mul (ContMDiff.sum fun i _ => ContMDiff.sum fun l _ =>
      (hc i l j).mul (hκ l i)))

variable [T2Space M] [SigmaCompactSpace M]

/-- A differential of compact support is orthogonal to the codifferentials of two-forms. -/
theorem integral_sum_frameDeriv_mul_codiffTwo (hκ : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (κ i j))
    (hs : ∀ i j x, κ i j x = -κ j i x) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, ∑ j, frameDeriv e j φ x * codiffTwo he κ j x ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e j φ) := fun j =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hφ
  have hdc : ∀ j, HasCompactSupport (frameDeriv e j φ) := fun j =>
    hasCompactSupport_frameDeriv e j hφc
  have h1 := fun j => integral_sum_frameDeriv_mul_eq_neg he (c := fun x i => κ j i x)
    (fun i => (hκ j i).of_le (by simp)) (hd j) (hdc j)
  have h2 : ∀ x, ∑ j, ∑ i, frameDeriv e i (frameDeriv e j φ) x * κ j i x = 2⁻¹ * ∑ j,
      frameDeriv e j φ x * ∑ i, ∑ l, structureFunction he i l j x * κ l i x := fun x => by
    have a1 : ∑ j, ∑ i, frameDeriv e i (frameDeriv e j φ) x * κ j i x =
        -∑ j, ∑ i, frameDeriv e j (frameDeriv e i φ) x * κ j i x := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring
    have a2 : ∑ j, ∑ i, (frameDeriv e i (frameDeriv e j φ) x -
        frameDeriv e j (frameDeriv e i φ) x) * κ j i x =
        ∑ j, frameDeriv e j φ x * ∑ i, ∑ l, structureFunction he i l j x * κ l i x := by
      simp only [frameDeriv_frameDeriv_sub he _ _ hφ, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    simp only [sub_mul, Finset.sum_sub_distrib] at a2
    linarith
  have h3 : ∀ j, Integrable (fun x => frameDeriv e j φ x *
      ∑ i, (frameDeriv e i (κ j i) x + frameDivergence he i x * κ j i x)) (frameVolume e) :=
    fun j => ((hd j).continuous.mul (continuous_finsetSum _ fun i _ =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hκ j i)).continuous.add
        ((continuous_frameDivergence he i).mul
          (hκ j i).continuous))).integrable_of_hasCompactSupport (hdc j).mul_right
  have h4 : ∀ x, ∑ j, frameDeriv e j φ x * codiffTwo he κ j x = ∑ j, (frameDeriv e j φ x *
      ∑ i, (frameDeriv e i (κ j i) x + frameDivergence he i x * κ j i x) +
        ∑ i, frameDeriv e i (frameDeriv e j φ) x * κ j i x) := fun x => by
    rw [Finset.sum_add_distrib, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [codiffTwo]; ring
  simp_rw [h4]
  rw [integral_finsetSum _ fun j _ => (h3 j).fun_add (h1 j).1]
  exact Finset.sum_eq_zero fun j _ => by
    rw [integral_add (h3 j) (h1 j).1, (h1 j).2, add_neg_cancel]

/-- **A weak differential is orthogonal to the codifferentials of two-forms** of compact
support. -/
theorem integral_sum_mul_codiffTwo (hκ : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (κ i j))
    (hs : ∀ i j x, κ i j x = -κ j i x) (hκc : ∀ i j, HasCompactSupport (κ i j)) {θ : M → ℝ}
    {v : ι → M → ℝ} (hθv : ∀ i, IsWeakFrameDeriv he i θ (v i)) :
    Integrable (fun x => ∑ j, v j x * codiffTwo he κ j x) (frameVolume e) ∧
      ∫ x, ∑ j, v j x * codiffTwo he κ j x ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hg := fun j => contMDiff_codiffTwo he hκ j
  have hgc : ∀ j, HasCompactSupport (codiffTwo he κ j) := fun j =>
    HasCompactSupport.intro (K := ⋃ i, ⋃ l, tsupport (κ i l))
      (isCompact_iUnion fun i => isCompact_iUnion fun l => hκc i l) fun x hx => by
        simp only [mem_iUnion, not_exists] at hx
        simp only [codiffTwo, frameDeriv_eq_zero_of_notMem_tsupport e _ (hx _ _),
          image_eq_zero_of_notMem_tsupport (hx _ _), mul_zero, add_zero, Finset.sum_const_zero]
  set G : M → ℝ := fun x =>
    ∑ j, (frameDeriv e j (codiffTwo he κ j) x + frameDivergence he j x * codiffTwo he κ j x)
  have hG : Continuous G := continuous_finsetSum _ fun j _ =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) (hg j)).continuous.add
      ((continuous_frameDivergence he j).mul (hg j).continuous)
  have hG0 : ∀ᵐ x ∂frameVolume e, G x = 0 :=
    ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hG.locallyIntegrable fun φ hφ hφc => by
      have h := integral_sum_frameDeriv_mul_eq_neg he (c := fun x j => codiffTwo he κ j x)
        (fun j => (hg j).of_le (by simp)) hφ hφc
      rw [integral_sum_frameDeriv_mul_codiffTwo he hκ hs hφ hφc] at h
      exact neg_eq_zero.1 h.2.symm
  have h1 := fun j => hθv j _ (hg j) (hgc j)
  have h3 : (fun x => ∑ j, v j x * codiffTwo he κ j x) =
      fun x => ∑ j, codiffTwo he κ j x • v j x := funext fun x =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : ∫ x, ∑ j, codiffTwo he κ j x • v j x ∂frameVolume e =
      -∫ x, G x * θ x ∂frameVolume e := by
    have h4 : (fun x => G x * θ x) = fun x => ∑ j, (frameDeriv e j (codiffTwo he κ j) x +
        frameDivergence he j x * codiffTwo he κ j x) • θ x := funext fun x => Finset.sum_mul _ _ _
    rw [h4, integral_finsetSum _ fun j _ => (h1 j).1, integral_finsetSum _ fun j _ => (h1 j).2.1,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (h1 j).2.2
  rw [h3]
  refine ⟨integrable_finsetSum _ fun j _ => (h1 j).1, ?_⟩
  rw [h2, integral_eq_zero_of_ae, neg_zero]
  filter_upwards [hG0] with x hx
  rw [hx, zero_mul, Pi.zero_apply]

variable [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {σ : ι → F →L[ℝ] F}

/-- **Weak solutions of scalar equations of second order are smooth.** -/
theorem exists_contMDiff_ae_eq_of_weakScalar (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) {b : F}
    (hb : ‖b‖ = 1) {θ : M → ℝ} {v : ι → M → ℝ} (hθ : MemLp θ 2 (frameVolume e))
    (hv : ∀ i, MemLp (v i) 2 (frameVolume e)) (hθv : ∀ i, IsWeakFrameDeriv he i θ (v i))
    {m f : M → ℝ} (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hweak : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ x, (∑ i, v i x * frameDeriv e i φ x + m x * θ x * φ x) ∂frameVolume e =
        ∫ x, f x * φ x ∂frameVolume e) :
    ∃ θ₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ₀ ∧ θ =ᵐ[frameVolume e] θ₀ := by
  have := isLocallyFiniteMeasure_frameVolume he
  set a : ι → F := fun i => -σ i b with ha
  set W : ι → ι → F := fun j i => σ i (a j) - (if i = j then (1 : ℝ) else 0) • b with hW
  have hab : ∀ i, ⟪a i, b⟫ = 0 := fun i => by
    have h := hskew i b b
    rw [real_inner_comm] at h
    simp only [ha, inner_neg_left]
    linarith [real_inner_comm b (σ i b)]
  have haa : ∀ i j, ⟪a i, a j⟫ = if i = j then 1 else 0 := fun i j => by
    rw [← inner_cliffordMap hskew hcl hb i j, ha, inner_neg_neg]
  have hWs : ∀ i j, W i j = -W j i := fun i j => by
    have h := hcl i j b
    simp only [hW, ha, map_neg]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl] at h ⊢
      have h2 : σ i (σ i b) = (-1 : ℝ) • b := by
        have h3 := congrArg (fun q => (2⁻¹ : ℝ) • q) h
        simpa [← two_smul ℝ (σ i (σ i b)), smul_smul] using h3
      rw [h2]
      module
    · rw [if_neg hij, zero_smul] at h
      rw [if_neg hij, if_neg (Ne.symm hij), eq_neg_of_add_eq_zero_left h]
      module
  have hdiv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (frameDivergence he i) := fun i =>
    ContMDiff.sum fun j _ => contMDiff_structureFunction he j i j
  -- the part of order zero
  set U : ι → M → F := fun j x => a j - ∑ i, frameDivergence he i x • W j i -
    (2⁻¹ : ℝ) • ∑ i, ∑ l, structureFunction he i l j x • W l i with hU
  set B : M → F := fun x => ∑ i, frameDivergence he i x • a i - m x • b with hB
  set Z : M → F →L[ℝ] F := fun x => ∑ j, (innerSL ℝ (a j)).smulRight (U j x) +
    (innerSL ℝ b).smulRight (B x) with hZdef
  have hUs : ∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (U j) := fun j =>
    (contMDiff_const.sub (ContMDiff.sum fun i _ => (hdiv i).smul contMDiff_const)).sub
      ((ContinuousLinearMap.lsmul ℝ ℝ (2⁻¹ : ℝ)).contMDiff.comp (ContMDiff.sum fun i _ =>
        ContMDiff.sum fun l _ => (contMDiff_structureFunction he i l j).smul contMDiff_const))
  have hBs : ContMDiff I 𝓘(ℝ, F) ∞ B :=
    (ContMDiff.sum fun i _ => (hdiv i).smul contMDiff_const).sub (hm.smul contMDiff_const)
  have hZ : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ Z :=
    (ContMDiff.sum fun j _ => (ContinuousLinearMap.smulRightL ℝ F F
      (innerSL ℝ (a j))).contMDiff.comp (hUs j)).add
      ((ContinuousLinearMap.smulRightL ℝ F F (innerSL ℝ b)).contMDiff.comp hBs)
  set h : M → F := fun x => ∑ j, v j x • a j + θ x • b with hh
  have hhL : MemLp h 2 (frameVolume e) := by
    have h1 : ∀ (g : M → ℝ) (c : F), MemLp g 2 (frameVolume e) →
        MemLp (fun x => g x • c) 2 (frameVolume e) := fun g c hg =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight c).comp_memLp' hg
    exact (memLp_finsetSum _ fun j _ => h1 _ _ (hv j)).add (h1 _ _ hθ)
  have hw : ∀ Φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ Φ → HasCompactSupport Φ →
      ∫ x, (⟪h x, ∑ i, σ i (frameDeriv e i Φ x)⟫ + ⟪Z x (h x), Φ x⟫) ∂frameVolume e =
        ∫ x, ⟪-f x • b, Φ x⟫ ∂frameVolume e := fun Φ hΦ hΦc => by
    have hc : ∀ c : F, ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪c, Φ x⟫ := fun c =>
      (innerSL ℝ c).contMDiff.comp hΦ
    have hcc : ∀ c : F, HasCompactSupport fun x => ⟪c, Φ x⟫ := fun c =>
      hΦc.comp_left (g := fun q => ⟪c, q⟫) (inner_zero_right c)
    have hcd : ∀ (c : F) i x, frameDeriv e i (fun x => ⟪c, Φ x⟫) x = ⟪c, frameDeriv e i Φ x⟫ :=
      fun c i x => frameDeriv_clm_apply e i (innerSL ℝ c) (hΦ.mdifferentiableAt (by simp))
    set κ : ι → ι → M → ℝ := fun j i x => ⟪W j i, Φ x⟫ with hκ
    have hκs : ∀ i j x, κ i j x = -κ j i x := fun i j x => by
      simp only [hκ]
      rw [hWs i j, inner_neg_left]
    have j1 := integral_sum_mul_codiffTwo he (κ := κ) (fun i j => hc _) hκs (fun i j => hcc _) hθv
    have j2 := hweak _ (hc b) (hcc b)
    have j3 := fun i => hθv i _ (hc (a i)) (hcc (a i))
    have key : ∀ x, ⟪h x, ∑ i, σ i (frameDeriv e i Φ x)⟫ + ⟪Z x (h x), Φ x⟫ =
        -∑ j, v j x * codiffTwo he κ j x -
          (∑ i, v i x * frameDeriv e i (fun x => ⟪b, Φ x⟫) x + m x * θ x * ⟪b, Φ x⟫) +
          ∑ i, (⟪a i, Φ x⟫ • v i x + (frameDeriv e i (fun x => ⟪a i, Φ x⟫) x +
            frameDivergence he i x * ⟪a i, Φ x⟫) • θ x) := fun x => by
      have e1 : ∀ i, ⟪h x, σ i (frameDeriv e i Φ x)⟫ =
          -(∑ j, v j x * ⟪W j i, frameDeriv e i Φ x⟫ + v i x * ⟪b, frameDeriv e i Φ x⟫) +
            θ x * ⟪a i, frameDeriv e i Φ x⟫ := fun i => by
        have e3 : σ i (h x) = ∑ j, v j x • W j i + v i x • b - θ x • a i := by
          have e4 : ∀ j, v j x • σ i (a j) = v j x • W j i + (if i = j then v j x else 0) • b :=
            fun j => by
              simp only [hW, smul_sub, smul_smul, mul_ite, mul_one, mul_zero, sub_add_cancel]
          simp only [hh, map_add, map_sum, map_smul, e4, Finset.sum_add_distrib, ← Finset.sum_smul,
            Finset.sum_ite_eq, Finset.mem_univ, if_true]
          simp only [ha, smul_neg, sub_neg_eq_add]
        rw [← neg_eq_iff_eq_neg.2 (hskew i (h x) _), e3, inner_sub_left, inner_add_left, sum_inner]
        simp only [real_inner_smul_left]
        ring
      have e2 : ⟪Z x (h x), Φ x⟫ = ∑ j, v j x * ⟪U j x, Φ x⟫ + θ x * ⟪B x, Φ x⟫ := by
        have e3 : ∀ j, ⟪a j, h x⟫ = v j x := fun j => by
          simp only [hh, inner_add_right, inner_sum, real_inner_smul_right, haa, hab, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_zero]
        have e4 : ⟪b, h x⟫ = θ x := by
          simp only [hh, inner_add_right, inner_sum, real_inner_smul_right, real_inner_comm (a _) b,
            hab, mul_zero, Finset.sum_const_zero, zero_add, real_inner_self_eq_norm_sq, hb]
          ring
        simp only [hZdef, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, e3, e4, inner_add_left, sum_inner, real_inner_smul_left]
      rw [inner_sum, Finset.sum_congr rfl fun i _ => e1 i, e2]
      simp only [hU, hB, inner_sub_left, sum_inner, real_inner_smul_left, codiffTwo, hcd,
        smul_eq_mul]
      have s1 : ∑ i, ∑ j, v j x * ⟪W j i, frameDeriv e i Φ x⟫ =
          ∑ j, v j x * ∑ i, frameDeriv e i (κ j i) x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hκ, hcd]
      have s2 : θ x * ∑ i, frameDivergence he i x * ⟪a i, Φ x⟫ =
          ∑ i, frameDivergence he i x * ⟪a i, Φ x⟫ * θ x := by
        rw [mul_comm, Finset.sum_mul]
      have s3 : ∑ i, θ x * ⟪a i, frameDeriv e i Φ x⟫ = ∑ i, ⟪a i, frameDeriv e i Φ x⟫ * θ x :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      have s4 : ∑ i, v i x * ⟪a i, Φ x⟫ = ∑ i, ⟪a i, Φ x⟫ * v i x :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_add,
        mul_sub, add_mul, s1, s2, s3, s4, hκ]
      ring
    have i2 : Integrable (fun x => ∑ i, v i x * frameDeriv e i (fun x => ⟪b, Φ x⟫) x +
        m x * θ x * ⟪b, Φ x⟫) (frameVolume e) := by
      refine (integrable_finsetSum _ fun i _ => ?_).fun_add ?_
      · exact (hθv i _ (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hc b))
          (hasCompactSupport_frameDeriv e i (hcc b))).1.congr (ae_of_all _ fun x => mul_comm _ _)
      · exact ((hθ.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
          (g := fun x => m x * ⟪b, Φ x⟫) (hm.continuous.mul (hc b).continuous)
          (hcc b).mul_left).congr (ae_of_all _ fun x => by
            simp only [smul_eq_mul]
            ring)
    have i3 : ∀ i, Integrable (fun x => ⟪a i, Φ x⟫ • v i x +
        (frameDeriv e i (fun x => ⟪a i, Φ x⟫) x + frameDivergence he i x * ⟪a i, Φ x⟫) • θ x)
        (frameVolume e) := fun i => (j3 i).1.fun_add (j3 i).2.1
    have i1 : Integrable (fun x => -∑ j, v j x * codiffTwo he κ j x) (frameVolume e) := j1.1.neg
    have i4 : ∫ x, ∑ i, (⟪a i, Φ x⟫ • v i x + (frameDeriv e i (fun x => ⟪a i, Φ x⟫) x +
        frameDivergence he i x * ⟪a i, Φ x⟫) • θ x) ∂frameVolume e = 0 := by
      rw [integral_finsetSum _ fun i _ => i3 i]
      exact Finset.sum_eq_zero fun i _ => by
        rw [integral_add (j3 i).1 (j3 i).2.1, (j3 i).2.2, neg_add_cancel]
    have i5 : Integrable (fun x => -∑ j, v j x * codiffTwo he κ j x -
        (∑ i, v i x * frameDeriv e i (fun x => ⟪b, Φ x⟫) x + m x * θ x * ⟪b, Φ x⟫))
        (frameVolume e) := i1.sub i2
    simp only [key]
    rw [integral_add i5 (integrable_finsetSum _ fun i _ => i3 i), integral_sub i1 i2,
      integral_neg, j1.2, j2, i4, neg_zero, zero_sub, add_zero, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [real_inner_smul_left, neg_mul])
  obtain ⟨h₀, hh₀, hae⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he hskew hcl hZ
    hhL (hf.neg.smul contMDiff_const) hw
  refine ⟨fun x => ⟪b, h₀ x⟫, (innerSL ℝ b).contMDiff.comp hh₀, ?_⟩
  filter_upwards [hae] with x hx
  rw [← hx, hh]
  simp only [inner_add_right, inner_sum, real_inner_smul_right, real_inner_comm (a _) b, hab,
    mul_zero, Finset.sum_const_zero, zero_add, real_inner_self_eq_norm_sq, hb]
  ring

end FurtherProofs.MonopoleKnot
