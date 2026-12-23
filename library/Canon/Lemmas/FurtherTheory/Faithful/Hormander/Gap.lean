import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Decomposition
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Inequality

/-!
# The spectral gap of the `∂̄`-Laplacian

On a closed manifold the divergence of any smooth field of type `(1, 0)` is the divergence of the
gradient of a section. Under the condition of the inequality of Bochner, Kodaira and Nakano it
follows that every field with closed dual form is a gradient, and that the `∂̄`-Laplacian has a gap.

## Main results

* `FurtherTheory.Faithful.PositiveLine.IsField.exists_laplacian_eq`: the divergence of a field.
* `FurtherTheory.Faithful.PositiveLine.IsClosedField.exists_eq_grad`: closed fields are gradients.
* `FurtherTheory.Faithful.PositiveLine.exists_mul_integral_inner_le`: the spectral gap.
-/

open MeasureTheory Filter Matrix
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology InnerProductSpace

noncomputable section

namespace FurtherTheory.Faithful

/-- A bound from below for a symmetric operator on its range. -/
theorem mul_norm_sq_le_of_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (h0 : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) {c : ℝ}
    (hc : ∀ x, c * (⟪T x, x⟫_ℂ).re ≤ ‖T x‖ ^ 2) (hc0 : 0 ≤ c) {f u : E} (h : T (f - T u) = 0) :
    c * ‖T u‖ ^ 2 ≤ (⟪T f, f⟫_ℂ).re := by
  have hf : T f = T (T u) := sub_eq_zero.1 ((map_sub _ _ _).symm.trans h)
  have h1 : ⟪T f, f⟫_ℂ = ⟪T (T u), T u⟫_ℂ := by rw [hT, hf, ← hT, hf]
  have h2 := h0 ((c : ℂ) • u - T u)
  have h3 := hc u
  have h4 : ⟪T (T u), u⟫_ℂ = ‖T u‖ ^ 2 := by
    rw [hT, inner_self_eq_norm_sq_to_K]
    rfl
  have h5 : ⟪T u, T u⟫_ℂ = ‖T u‖ ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [h1]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    h4, h5, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow,
    Complex.ofReal_re] at h2
  nlinarith [mul_le_mul_of_nonneg_left h3 hc0]

/-- The pairing of a field with its dual form is positive where the field does not vanish. -/
theorem re_dotProduct_star_dualForm_pos {m : ℕ} {φ : (Fin m → ℂ) → ℝ}
    {W : (Fin m → ℂ) → Fin m → ℂ} {z : Fin m → ℂ} (hφ : (levi φ z).PosDef) (h : W z ≠ 0) :
    0 < (W z ⬝ᵥ star (dualForm φ W z)).re := by
  have h1 := hφ.transpose.dotProduct_mulVec_pos h
  rw [← Complex.conj_re, starRingEnd_apply, ← Matrix.dotProduct_star, dotProduct_comm]
  exact (Complex.pos_iff.1 h1).1

namespace PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} {k : ℕ}

/-- A holomorphic section is orthogonal to every field. -/
theorem fieldInner_of_mem_holomorphicSections (W : M → (Fin m → ℂ) → Fin m → ℂ) {g : P → ℂ}
    (hg : g ∈ L.holomorphicSections k) (p : M) : L.fieldInner k W g p = 0 := by
  have hz := (L.chart p).map_source (L.mem_source p)
  have h := (hg.2 p).differentiableAt ((L.chart p).open_target.mem_nhds hz)
  simp [fieldInner, dBar_eq_zero h]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (ν : L.Density) {W : M → (Fin m → ℂ) → Fin m → ℂ}

/-- The divergence of a field is that of the gradient of a section. -/
theorem IsField.exists_laplacian_eq (hW : L.IsField k W) :
    ∃ f : L.smoothSections k, (laplacian ν k f).1 = adjSection ν k W := by
  obtain ⟨f, hf⟩ := PositiveLine.exists_laplacian_eq k ν ⟨_, hW.adjSection_mem ν⟩ fun g hg => by
    rw [hW.integral_inner_adjSection ν hg.1]
    simp only [fieldInner_of_mem_holomorphicSections W hg, integral_zero]
  exact ⟨f, congrArg Subtype.val hf⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The difference of two fields. -/
theorem IsField.sub {V : M → (Fin m → ℂ) → Fin m → ℂ} (hW : L.IsField k W) (hV : L.IsField k V) :
    L.IsField k (W - V) where
  contDiffOn x := (hW.contDiffOn x).sub (hV.contDiffOn x)
  change hGd hG _ hz := by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, hW.change hGd hG hz, hV.change hGd hG hz, ← smul_sub]
    rfl

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The difference of two fields with closed dual forms. -/
theorem IsClosedField.sub {V : M → (Fin m → ℂ) → Fin m → ℂ} (hW : L.IsClosedField k W)
    (hV : L.IsClosedField k V) : L.IsClosedField k (W - V) where
  toIsField := hW.toIsField.sub hV.toIsField
  closed x z hz a c := by
    have hz' := (L.chart x).open_target.mem_nhds hz
    have hd : ∀ {U}, L.IsField k U → ∀ a, DifferentiableAt ℝ
        (fun y => dualForm (L.weight x) (U x) y a) z := fun hU a =>
      (contDiffAt_pi.1 (contDiffAt_dualForm ((L.contDiffOn_weight x).contDiffAt hz')
        ((hU.contDiffOn x).contDiffAt hz')) a).differentiableAt (by simp)
    have h : ∀ a, (fun y => dualForm (L.weight x) ((W - V) x) y a) = fun y =>
        dualForm (L.weight x) (W x) y a - dualForm (L.weight x) (V x) y a := fun a =>
      funext fun y => congrFun (Matrix.mulVec_sub _ _ _) a
    rw [dBar, h, h, dBar, wirtinger_sub (hd hW.toIsField a) (hd hV.toIsField a),
      wirtinger_sub (hd hW.toIsField c) (hd hV.toIsField c)]
    exact congrArg₂ _ (hW.closed x z hz a c) (hV.closed x z hz a c)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [BorelSpace M] in
/-- The adjoint of `∂̄` on a difference. -/
theorem IsField.adjSection_sub {V : M → (Fin m → ℂ) → Fin m → ℂ} (hW : L.IsField k W)
    (hV : L.IsField k V) : adjSection ν k (W - V) = adjSection ν k W - adjSection ν k V := by
  funext p
  have hz := (L.chart (L.proj p)).open_target.mem_nhds
    ((L.chart (L.proj p)).map_source (L.mem_source (L.proj p)))
  have h := weightedDiv_sub (ψ := fun y => k * L.weight (L.proj p) y - ν.log (L.proj p) y)
    (((hW.contDiffOn (L.proj p)).contDiffAt hz).differentiableAt (by simp))
    (((hV.contDiffOn (L.proj p)).contDiffAt hz).differentiableAt (by simp))
  have h2 : adjCoeff ν k (W - V) (L.proj p) (L.chart (L.proj p) (L.proj p)) =
      adjCoeff ν k W (L.proj p) (L.chart (L.proj p) (L.proj p)) -
        adjCoeff ν k V (L.proj p) (L.chart (L.proj p) (L.proj p)) :=
    (congrArg Neg.neg h).trans (by rw [adjCoeff, adjCoeff]; ring)
  rw [Pi.sub_apply, adjSection, adjSection, adjSection, h2, sub_mul]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The square norm of a field is not negative. -/
theorem normSq_nonneg (p : M) : 0 ≤ L.normSq k W p := by
  refine mul_nonneg (Real.exp_nonneg _) ?_
  by_cases h : W p (L.chart p p) = 0
  · simp [h]
  · exact (re_dotProduct_star_dualForm_pos (L.posDef_levi p _ ((L.chart p).map_source
      (L.mem_source p))) h).le

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A field vanishes where its square norm does. -/
theorem IsField.eq_zero_of_normSq (hW : L.IsField k W) {x : M} {z : Fin m → ℂ}
    (hz : z ∈ (L.chart x).target) (h : L.normSq k W ((L.chart x).symm z) = 0) : W x z = 0 := by
  by_contra h0
  rw [hW.normSq_eq ((L.chart x).map_target hz), (L.chart x).right_inv hz] at h
  exact (mul_pos (Real.exp_pos _)
    (re_dotProduct_star_dualForm_pos (L.posDef_levi x z hz) h0)).ne' h

/-- Under the condition of the inequality of Bochner, Kodaira and Nakano every field with closed
dual form is a gradient: the higher cohomology vanishes. -/
theorem IsClosedField.exists_eq_grad (hW : L.IsClosedField k W) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x, ∀ z ∈ (L.chart x).target,
      (((k - c : ℝ) : ℂ) • levi (L.weight x) z - levi (ν.log x) z).PosSemidef) :
    ∃ f ∈ L.smoothSections k, ∀ x, ∀ z ∈ (L.chart x).target, W x z = L.grad k f x z := by
  obtain ⟨f, hf⟩ := hW.toIsField.exists_laplacian_eq ν
  have hV := hW.sub (isClosedField_grad f.2)
  have h1 := hV.mul_integral_normSq_le ν hc
  have h2 : adjSection ν k (W - L.grad k f.1) = 0 := by
    rw [hW.toIsField.adjSection_sub ν (L.isField_grad k f.2), ← hf]
    exact sub_self _
  have h3 : ∫ p, L.normSq k (W - L.grad k f.1) p ∂ν.measure = 0 := by
    rw [h2] at h1
    exact le_antisymm (nonpos_of_mul_nonpos_right (by simpa [inner] using h1) hc0)
      (integral_nonneg normSq_nonneg)
  have hcont := hV.toIsField.continuous_normSq
  have h4 := (hcont.ae_eq_iff_eq ν.measure continuous_const).1 ((integral_eq_zero_iff_of_nonneg
    normSq_nonneg (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).1 h3)
  exact ⟨f.1, f.2, fun x z hz =>
    sub_eq_zero.1 (hV.toIsField.eq_zero_of_normSq hz (congrFun h4 _))⟩

/-- **The spectral gap.** Every smooth section differs from a holomorphic one by a section whose
norm is bounded by that of `∂̄f`. -/
theorem exists_mul_integral_inner_le {f : P → ℂ} (hf : f ∈ L.smoothSections k) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, ∀ z ∈ (L.chart x).target,
      (((k - c : ℝ) : ℂ) • levi (L.weight x) z - levi (ν.log x) z).PosSemidef) :
    ∃ h ∈ L.holomorphicSections k, c * (∫ p, L.inner (f - h) (f - h) p ∂ν.measure).re ≤
      (∫ p, L.dbarInner k f f p ∂ν.measure).re := by
  let _ : NormedAddCommGroup (L.smoothSections k) := (innerCore k ν).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (L.smoothSections k) := .ofCore (innerCore k ν).toCore
  have hi : ∀ f g : L.smoothSections k, ⟪f, g⟫_ℂ = ∫ p, L.inner g.1 f.1 p ∂ν.measure :=
    fun _ _ => rfl
  have hn : ∀ f : L.smoothSections k, ‖f‖ ^ 2 = (∫ p, L.inner f.1 f.1 p ∂ν.measure).re :=
    fun f => by rw [← hi, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  have hN : ∀ f : L.smoothSections k, (⟪laplacian ν k f, f⟫_ℂ).re =
      ∫ p, L.normSq k (L.grad k f.1) p ∂ν.measure := fun f => by
    have hd : Continuous (L.dbarInner k f.1 f.1) :=
      (L.isField_grad k f.2).continuous_fieldInner f.2
    rw [hi, integral_inner_laplacian_right]
    simp only [normSq_grad]
    exact (integral_re (hd.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm
  obtain ⟨u, hu⟩ := exists_sub_laplacian_mem k ν ⟨f, hf⟩
  have h := mul_norm_sq_le_of_isSymmetric (T := laplacian ν k) (fun f g => by
      rw [hi, hi, integral_inner_laplacian, integral_inner_laplacian_right])
    (fun f => (integral_nonneg normSq_nonneg).trans_eq (hN f).symm) (fun f => by
      rw [hN, hn]
      exact (isClosedField_grad f.2).mul_integral_normSq_le ν hc) hc0
    ((laplacian_eq_zero_iff ν _).2 hu)
  refine ⟨_, hu, ?_⟩
  rw [hn, hi, integral_inner_laplacian_right k ν ⟨f, hf⟩] at h
  rwa [show f - (⟨f, hf⟩ - laplacian ν k u : L.smoothSections k).1 = (laplacian ν k u).1 from
    sub_sub_cancel _ _]

end PositiveLine

end FurtherTheory.Faithful
