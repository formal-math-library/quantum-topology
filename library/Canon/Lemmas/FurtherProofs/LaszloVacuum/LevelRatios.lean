/-
Ratios of the values of vacua of two levels.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Tensor
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Continuation

/-!
# Ratios of the values of vacua of two levels

The product of a vacuum with a power of another is a vacuum of a higher level.  So a tangent vector
along which the ratios of the values of all vacua of the higher level do not move has this property
for the lower level.

## Main results

* `LaszloVacuum.exists_mul_pow`: products of vacua.
* `LaszloVacuum.ValueSystem.mfderiv_div_eq_zero`: the derivatives of the ratios.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection LaszloLoops Module QuantumRep.SUn Filter Topology Set
open scoped ContDiff Manifold MatrixGroups

namespace LaszloVacuum

/-- A function of functions whose derivatives vanish along a vector. -/
theorem mfderiv_comp_eq_zero {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [Fintype ι] {r : X → ι → ℂ} {p : X} (hr : MDifferentiableAt I 𝓘(ℝ, ι → ℂ) r p)
    {v : TangentSpace I p} (hv : ∀ i, mfderiv I 𝓘(ℝ, ℂ) (fun q => r q i) p v = (0 : ℂ))
    {G : (ι → ℂ) → ℂ} (hG : DifferentiableAt ℝ G (r p)) :
    mfderiv I 𝓘(ℝ, ℂ) (fun q => G (r q)) p v = (0 : ℂ) := by
  have h1 : mfderiv I 𝓘(ℝ, ι → ℂ) r p v = (0 : ι → ℂ) := funext fun i => by
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasMFDerivAt (x := r p)
    have h3 := (h2.comp p hr.hasMFDerivAt).mfderiv
    exact (congrArg (fun D : E →L[ℝ] ℂ => D v) h3).symm.trans (hv i)
  have h2 := (hG.hasFDerivAt.hasMFDerivAt.comp p hr.hasMFDerivAt).mfderiv
  refine (congrArg (fun D : E →L[ℝ] ℂ => D v) h2).trans ?_
  exact (congrArg (fderiv ℝ G (r p)) h1).trans (map_zero _)

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h}

/-- The product of a vacuum with a power of another. -/
theorem exists_mul_pow {m : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {χ χ₀ : Dual ℂ (vacuumModule hN m)} (hχ : χ ∈ vacuaFibre hN m h) (hχ₀ : χ₀ ∈ vacuaFibre hN m h)
    (n : ℕ) : ∀ K, K = m * (n + 1) → ∃ T ∈ vacuaFibre hN K h, ∀ w, T (loopOrbitVector hN K w) =
      χ (loopOrbitVector hN m w) * χ₀ (loopOrbitVector hN m w) ^ n := by
  induction n with
  | zero =>
    rintro K hK
    obtain rfl : K = m := by simpa using hK
    exact ⟨χ, hχ, fun w => by rw [pow_zero, mul_one]⟩
  | succ n ih =>
    rintro K hK
    obtain ⟨T, hT, hTw⟩ := ih _ rfl
    obtain rfl : K = m * (n + 1) + m := hK
    exact ⟨formProduct hN _ _ T χ₀, formProduct_mem_vacuaFibre hN hT hχ₀, fun w => by
      rw [formProduct_loopOrbitVector, hTw, pow_succ, mul_assoc]⟩

/-- If the derivatives of the ratios of the values of all vacua of one level vanish along a vector,
so do those of a smaller level. -/
theorem ValueSystem.mfderiv_div_eq_zero (W : ValueSystem Q hN h hh) {m M : ℕ+} {n : ℕ}
    (hM : (M : ℕ) = m * (n + 1)) {ι : Type} [Fintype ι] {φ : ι → Dual ℂ (vacuumModule hN M)}
    (hφ : Submodule.span ℂ (range φ) = vacuaFibre hN M (mirrorMarking h)) {a : ι} {p₀ : IrrTotal Q}
    (ha : W.value M (φ a) p₀.1 ≠ 0) {v : EuclideanSpace ℝ (Fin (moduliDim g N + 1))}
    (hv : ∀ i, mfderiv (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ)
      (fun q : IrrTotal Q => W.value M (φ i) q.1 / W.value M (φ a) q.1) p₀ v = (0 : ℂ))
    {χ χ₀ : Dual ℂ (vacuumModule hN m)} (hχ : χ ∈ vacuaFibre hN m (mirrorMarking h))
    (hχ₀ : χ₀ ∈ vacuaFibre hN m (mirrorMarking h)) (h₀ : W.value m χ₀ p₀.1 ≠ 0) :
    mfderiv (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ)
      (fun q : IrrTotal Q => W.value m χ q.1 / W.value m χ₀ q.1) p₀ v = (0 : ℂ) := by
  have hφs : ∀ i, φ i ∈ vacuaFibre hN M (mirrorMarking h) := fun i =>
    hφ ▸ Submodule.subset_span (mem_range_self i)
  have hS : ∀ i, ContMDiffAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : IrrTotal Q => W.value M (φ i) q.1) p₀ := fun i =>
    (W.mem_globalSections M _ (hφs i)).2.1.1 p₀
  have hprod : ∀ χ ∈ vacuaFibre hN m (mirrorMarking h), ∃ c : ι → ℂ, ∀ q,
      ∑ i, c i * W.value M (φ i) q = W.value m χ q * W.value m χ₀ q ^ n := fun χ hχ => by
    obtain ⟨T, hT, hTw⟩ := exists_mul_pow hχ hχ₀ n M hM
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hφ ▸ hT)
    refine ⟨c, fun q => ?_⟩
    have h1 := hTw (W.word q)
    rw [LinearMap.sum_apply] at h1
    simp only [LinearMap.smul_apply, smul_eq_mul] at h1
    simp only [ValueSystem.value, mul_left_comm (c _), ← Finset.mul_sum, h1]
    rw [hM]
    ring
  obtain ⟨c, hc⟩ := hprod χ hχ
  obtain ⟨d, hd⟩ := hprod χ₀ hχ₀
  -- the ratios of level `m` as functions of those of level `M`
  have hr : MDifferentiableAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ι → ℂ)
      (fun (q : IrrTotal Q) i => W.value M (φ i) q.1 / W.value M (φ a) q.1) p₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun (z : ι → ℂ) i => z i / z a) fun i => W.value M (φ i) p₀.1 :=
      contDiffAt_pi.2 fun i => by
        simp only [div_eq_mul_inv]
        exact (contDiff_apply ℝ ℂ i).contDiffAt.mul ((contDiff_apply ℝ ℂ a).contDiffAt.inv ha)
    exact (h1.contMDiffAt.comp p₀ (contMDiffAt_pi_space.2 hS)).mdifferentiableAt (by simp)
  have hsum : ∀ (c : ι → ℂ) q, ∑ i, c i * (W.value M (φ i) q / W.value M (φ a) q) =
      (∑ i, c i * W.value M (φ i) q) / W.value M (φ a) q := fun c q => by
    simp only [Finset.sum_div, mul_div_assoc]
  have hG : DifferentiableAt ℝ (fun x : ι → ℂ => (∑ i, c i * x i) / ∑ i, d i * x i)
      fun i => W.value M (φ i) p₀.1 / W.value M (φ a) p₀.1 := by
    have h1 : ∑ i, d i * (W.value M (φ i) p₀.1 / W.value M (φ a) p₀.1) ≠ 0 := by
      rw [hsum, hd]
      exact div_ne_zero (mul_ne_zero h₀ (pow_ne_zero _ h₀)) ha
    have h2 : ∀ c : ι → ℂ, Differentiable ℂ fun x : ι → ℂ => ∑ i, c i * x i := fun c =>
      Differentiable.fun_sum fun i _ => by fun_prop
    simp only [div_eq_mul_inv] at h1 ⊢
    exact ((h2 c _).mul ((h2 d _).inv h1)).restrictScalars ℝ
  have h1 : ∀ {K : ℕ+} {ψ}, ψ ∈ vacuaFibre hN K (mirrorMarking h) → W.value K ψ p₀.1 ≠ 0 →
      ∀ᶠ q : IrrTotal Q in 𝓝 p₀, W.value K ψ q.1 ≠ 0 := fun hψ h2 =>
    ((W.mem_globalSections _ _ hψ).1.comp continuous_subtype_val).continuousAt.eventually_ne h2
  have h2 : (fun q : IrrTotal Q => W.value m χ q.1 / W.value m χ₀ q.1) =ᶠ[𝓝 p₀] fun q =>
      (∑ i, c i * (W.value M (φ i) q.1 / W.value M (φ a) q.1)) /
        ∑ i, d i * (W.value M (φ i) q.1 / W.value M (φ a) q.1) := by
    filter_upwards [h1 (hφs a) ha, h1 hχ₀ h₀] with q h2 h3
    rw [hsum, hsum, hc, hd, div_div_div_cancel_right₀ h2,
      mul_div_mul_right _ _ (pow_ne_zero _ h3)]
  rw [h2.mfderiv_eq]
  exact mfderiv_comp_eq_zero hr hv hG

end LaszloVacuum

end
