/-
The variation of the complex structures of the moduli space in holomorphic charts.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Data
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.GramForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelFrame
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumForm
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.VelocityTensor

/-!
# Hitchin's tensor

In every holomorphic chart of the moduli space the derivatives of the complex structures along the
coordinates of Teichmüller space are given by symmetric matrices of holomorphic functions.

## Main results

* `FurtherTheory.Faithful.IsHolomorphicChart.exists_isVariationTensor`
* `FurtherTheory.Faithful.hasVariationTensors`
-/

open Complex Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Disproofs
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {y : EuclideanSpace ℝ (Fin N)}

/-- The matrix of the metric depends on the germ of the parametrisation. -/
theorem kahlerMatrix_congr {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {σ : M → E → E → ℝ} {τ τ' : (Fin r → ℂ) → M} {z : Fin r → ℂ} (h : τ =ᶠ[𝓝 z] τ') :
    kahlerMatrix I σ τ z = kahlerMatrix I σ τ' z := by
  have h1 : ∀ u v : Fin r → ℂ,
      σ (τ z) (mfderiv 𝓘(ℝ, Fin r → ℂ) I τ z u) (mfderiv 𝓘(ℝ, Fin r → ℂ) I τ z v) =
        σ (τ' z) (mfderiv 𝓘(ℝ, Fin r → ℂ) I τ' z u) (mfderiv 𝓘(ℝ, Fin r → ℂ) I τ' z v) := fun u v =>
    congrArg₂ (fun (x : M) (L : (Fin r → ℂ) →L[ℝ] E) => σ x (L u) (L v)) h.self_of_nhds
      h.mfderiv_eq
  ext a c
  simp only [kahlerMatrix, Matrix.of_apply]
  rw [h1, h1]

/-- Near every point of a holomorphic chart the variation of the complex structures is given by a
symmetric matrix of holomorphic functions. -/
theorem IsHolomorphicChart.exists_local_tensor
    {c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)}
    (hc : letI := Q.charted; IsHolomorphicChart (𝓡 (moduliDim g n))
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m) c) (i : Fin N)
    {s₀ : Fin r → ℂ} (hs₀ : s₀ ∈ c.target) :
    letI := Q.charted
    ∃ G : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ), (∀ a b, G a b = G b a) ∧
      (∀ a b, ContDiffAt ℝ ∞ (G a b) s₀) ∧
      ∀ᶠ s in 𝓝 s₀, (∀ a b e, typePart I (fderiv ℝ (G a b) s) (Pi.single e 1) = 0) ∧
        ∀ v k, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm s)
            (coordVariation Q C y i (c.symm s) v) k =
          ∑ a, conj (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm s) v a) *
            variationMatrix (chartForm (curvatureMap Q) c) G s a k := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨F, U, B, hsU, hB, hFc⟩ := exists_isConnectionFrame Q.smooth_iff hg
    (C.isTeichmullerPoint_lift y) (fun x => (Q.complexStructureData _ _ x).2)
    (hc.isHolomorphicParam hs₀)
  set γ : ℝ → SurfaceGroupExtension g →* SL(2, ℝ) := fun t =>
    C.lift (y + t • EuclideanSpace.single i 1)
  have hγ : IsSmoothMarkingCurve γ := C.isSmoothMarkingCurve_line y _
  have hγ0 : C.lift y = γ 0 := by simp [γ]
  rw [hγ0] at hB
  have hp := isProperCocompact_markingHom hg (hγ.1 0)
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  have hι := markingHom_of hg (hγ.1 0)
  have hμ := contDiffOn_beltramiVelocity hg hγ hχ
  set T := hB.velocityTensor hι χ (beltramiVelocity γ χ)
  set κ : ℂ := ((ampleMultiple n d / Real.pi : ℝ) : ℂ)
  have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.2
    (div_pos (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two) Real.pi_pos).ne'
  have hT := fun a b e {s} (hs : s ∈ U) => hB.dBar_velocityTensor hι hp hχ hμ a b e hs
  refine ⟨fun a b s => 2 / κ * T a b s, fun a b => ?_, fun a b => ?_, ?_⟩
  · exact funext fun s => congrArg (2 / κ * ·) (congrFun (hB.velocityTensor_comm hι a b) s)
  · exact contDiffAt_const.mul (hT a b a hsU).1
  filter_upwards [(hB.isOpen.inter c.open_target).mem_nhds ⟨hsU, hs₀⟩] with s hs
  refine ⟨fun a b e => ?_, fun v k => ?_⟩
  · have h1 := hT a b e hs.1
    have h2 : 2⁻¹ * (fderiv ℝ (T a b) s (Pi.single e 1) +
      I * fderiv ℝ (T a b) s (I • Pi.single e 1)) = 0 := h1.2
    rw [fderiv_const_mul (h1.1.differentiableAt (by simp)), typePart]
    simp only [_root_.smul_apply, smul_eq_mul]
    linear_combination (2 / κ) * h2
  have hFs : (fun q => (F q).toModuli) =ᶠ[𝓝 s] c.symm :=
    eventually_of_mem (hB.isOpen.mem_nhds hs.1) hFc
  set x := c.symm s
  have hcx : c x = s := c.right_inv hs.2
  let D : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] Fin r → ℂ :=
    rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c x
  let D' : (Fin r → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm s
  have hD' : ∀ u, D (D' u) = u := fun u => congrArg (fun A : (Fin r → ℂ) →L[ℝ] Fin r → ℂ => A u)
    (hc.mdifferentiable.comp_symm_deriv hs.2)
  have hD : ∀ v, D' (D v) = v := fun v => by
    have e := hc.mdifferentiable.symm_comp_deriv (c.map_target hs.2)
    rw [hcx] at e
    exact congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n)) => A v) e
  have hFD : ∀ u, IsTangentForm (γ 0) (F s) (D' u) fun z =>
      ∑ b, u b • IsConnectionFrame.form B b (s, z) := fun u => by
    have h := hB.isTangentForm_sum Q.smooth_iff (two_pos.trans_le hg) hs.1 u
    rwa [hFs.mfderiv_eq] at h
  let J : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) := fun t =>
      (Q.complexStructureData (γ t) (hγ.1 t) (F s).toModuli).1
  have key := hB.hasDerivAt_rotation hg hγ hχ hs.1 (J := J)
    (fun t => (Q.complexStructureData (γ t) (hγ.1 t) _).2) hFD (v := D v) (v' := fun t => D (J t v))
    fun t => (congrArg (J t) (hD v)).trans (hD _).symm
  have h0 : ∀ t, Q.complexStructure (γ t) (hγ.1 t) x v = D' (D (J t v)) := fun t =>
    (congrArg (fun m => Q.complexStructure (γ t) (hγ.1 t) m v) hFs.self_of_nhds.symm).trans
      (hD _).symm
  have h1 : coordVariation Q C y i x v = D' _ :=
    ((D'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) key).congr_of_eventuallyEq
      (Eventually.of_forall h0)).deriv
  have h2 : kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm s =
      κ • IsConnectionFrame.formGram B χ s :=
    (kahlerMatrix_congr hFs).symm.trans (hB.kahlerMatrix_eq Q (hγ.1 0) hι hp hχ hs.1)
  have h3 : metricMatrix (chartForm (curvatureMap Q) c) s =
      I • κ • IsConnectionFrame.formGram B χ s :=
    (metricMatrix_chartForm (fun _ _ _ => rfl) s).trans (congrArg (I • ·) h2)
  refine (congrFun (congrArg D h1) k).trans ((congrFun (hD' _) k).trans ?_)
  simp only [variationMatrix, h3, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
  change 2 * I * (conj (D v a) * (IsConnectionFrame.formGram B χ s e a * T e k s)) =
    conj (D v a) * (I * (κ * IsConnectionFrame.formGram B χ s e a) * (2 / κ * T e k s))
  field_simp

/-- **Hitchin's tensor**: in every holomorphic chart the variation of the complex structures is
given by a symmetric matrix of holomorphic functions. -/
theorem IsHolomorphicChart.exists_isVariationTensor
    {c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)}
    (hc : letI := Q.charted; IsHolomorphicChart (𝓡 (moduliDim g n))
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m) c) (i : Fin N) :
    letI := Q.charted
    ∃ G, IsVariationTensor (curvatureMap Q) c G (coordVariation Q C y i) := by
  let := Q.charted
  have := Q.isManifold
  have huniq : ∀ s ∈ c.target, ∀ G G' : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ),
      (∀ v k, ∑ a, conj (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm s) v a) *
          variationMatrix (chartForm (curvatureMap Q) c) G s a k =
        ∑ a, conj (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm s) v a) *
          variationMatrix (chartForm (curvatureMap Q) c) G' s a k) → ∀ a b, G a b s = G' a b s := by
    intro s hs G G' h a b
    have h1 : ∀ a k, variationMatrix (chartForm (curvatureMap Q) c) G s a k =
        variationMatrix (chartForm (curvatureMap Q) c) G' s a k := fun a k => by
      have h2 := h (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm s (Pi.single a 1)) k
      have h3 : rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c (c.symm s)
          (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm s (Pi.single a 1)) = Pi.single a 1 :=
        congrArg (fun A : (Fin r → ℂ) →L[ℝ] Fin r → ℂ => A (Pi.single a 1))
          (hc.mdifferentiable.comp_symm_deriv hs)
      rw [h3] at h2
      simpa [Pi.single_apply, apply_ite conj] using h2
    have h2 : IsUnit (metricMatrix (chartForm (curvatureMap Q) c) s).transpose := by
      rw [Matrix.isUnit_transpose, metricMatrix_chartForm (Ω₀ := Q.form) fun _ _ _ => rfl]
      exact ((isKahlerForm_form Q (C.isTeichmullerPoint_lift y)).posDef
        (hc.isHolomorphicParam hs)).isUnit.smul (Units.mk0 I I_ne_zero)
    exact congrFun (congrFun (h2.mul_left_cancel (b := Matrix.of fun e k => G e k s)
      (c := Matrix.of fun e k => G' e k s) (Matrix.ext h1)) a) b
  choose! G hG using fun s hs => hc.exists_local_tensor i (s₀ := s) hs
  have hloc : ∀ s₀ ∈ c.target, ∀ a b,
      c.target.indicator (fun s => G s a b s) =ᶠ[𝓝 s₀] G s₀ a b := fun s₀ hs₀ a b => by
    filter_upwards [(hG s₀ hs₀).2.2, c.open_target.mem_nhds hs₀] with s h1 hs
    rw [indicator_of_mem hs]
    exact huniq s hs _ _ (fun v k => ((hG s hs).2.2.self_of_nhds.2 v k).symm.trans (h1.2 v k)) a b
  refine ⟨fun a b => c.target.indicator fun s => G s a b s, fun a b s hs => ?_, fun a b => ?_,
    fun s hs a b e => ?_, fun x hx v k => ?_⟩
  · exact (((hG s hs).2.1 a b).congr_of_eventuallyEq (hloc s hs a b)).contDiffWithinAt
  · exact indicator_congr fun s hs => congrFun ((hG s hs).1 a b) s
  · rw [(hloc s hs a b).fderiv_eq]
    exact (hG s hs).2.2.self_of_nhds.1 a b e
  · have hs := c.map_source hx
    have h1 := (hG _ hs).2.2.self_of_nhds.2 v k
    rw [c.left_inv hx] at h1
    refine h1.trans ?_
    simp only [variationMatrix, indicator_of_mem hs]

variable (Q C r) in
/-- **The variations of the complex structures are given by holomorphic tensors.** -/
theorem hasVariationTensors : HasVariationTensors Q C r := by
  let := Q.charted
  exact fun y a c hc => hc.exists_isVariationTensor a

end FurtherTheory.Faithful

end
