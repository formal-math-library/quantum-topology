import Canon.Lemmas.HandleCalculus.Gamma4.CubicCritical
import Canon.Lemmas.Links2.Morse.NormalForm
import Canon.Lemmas.Links2.Morse.ThirdDerivative

/-!
# Critical points that are at worst cubic

The proofs call a critical point cubic if its Hessian is not zero and the third derivative does not
vanish on a non-zero vector of the kernel of the Hessian.  The critical points of this kind are the
non-degenerate ones and the birth–death singularities.

## Main results

* `Published2.Links.BirthDeath.isCubicCritical_iff`: the equivalence.
-/

open Filter Topology Set HandleCalculus.Gamma4 Published2.BirthDeath
open scoped Manifold ContDiff

namespace Published2.Links.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a trilinear form does not vanish on the non-zero vectors of the kernel of a bilinear form,
the kernel is at most a line: otherwise the values on a half circle in it change their sign. -/
private theorem exists_eq_smul {B : E →L[ℝ] E →L[ℝ] ℝ} {T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ w, w ≠ 0 → B w = 0 → T w w w ≠ 0) {v : E} (hv : v ≠ 0) (hBv : B v = 0) {u : E}
    (hu : B u = 0) : ∃ a : ℝ, a • v = u := by
  by_contra! hne
  have h1 (t : ℝ) : Real.cos t • v + Real.sin t • u ≠ 0 := fun h0 => by
    rcases eq_or_ne (Real.sin t) 0 with hs | hs
    · have h2 := Real.sin_sq_add_cos_sq t
      rw [hs, zero_smul, add_zero] at h0
      rw [hs, (smul_eq_zero.1 h0).resolve_right hv] at h2
      norm_num at h2
    · refine hne (-(Real.sin t)⁻¹ * Real.cos t) ?_
      rw [neg_mul, neg_smul, mul_smul, eq_neg_of_add_eq_zero_left h0, smul_neg, neg_neg,
        inv_smul_smul₀ hs]
  have h2 (t : ℝ) : B (Real.cos t • v + Real.sin t • u) = 0 := by simp [hBv, hu]
  let q (t : ℝ) : ℝ := T (Real.cos t • v + Real.sin t • u) (Real.cos t • v + Real.sin t • u)
    (Real.cos t • v + Real.sin t • u)
  have hq : Continuous q := by fun_prop
  have h3 : q Real.pi = -q 0 := by simp [q]
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hq (c := 0)
    (by rcases le_total (q 0) 0 with h0 | h0
        · exact ⟨0, h0⟩
        · exact ⟨Real.pi, by rw [h3]; linarith⟩)
    (by rcases le_total (q 0) 0 with h0 | h0
        · exact ⟨Real.pi, by rw [h3]; linarith⟩
        · exact ⟨0, h0⟩)
  exact h _ (h1 t) (h2 t) ht

/-- The third derivative along a line in the kernel of the Hessian at a critical point. -/
private theorem iteratedDeriv_three_line {f : E → ℝ} {x v : E} (hf : ContDiffAt ℝ 3 f x)
    (h1 : fderiv ℝ f x = 0) (h2 : fderiv ℝ (fderiv ℝ f) x v = 0) :
    iteratedDeriv 3 (fun r : ℝ => f (x + r • v)) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v := by
  let c (r : ℝ) : E := x + r • v
  have hc : c 0 = x := by simp [c]
  have hd : deriv c 0 = v :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).deriv.trans (one_smul ℝ v)
  have h3 := Published2.Morse.iteratedDeriv_three_comp (g := f) (c := c) (hc ▸ hf)
    (by fun_prop) (hc ▸ h1) (by rw [hc, hd, h2])
  rwa [hc, hd] at h3

/-- **The cubic critical points of the proofs are the non-degenerate critical points and the
birth–death singularities**, except for those at which the Hessian is zero, which exist in dimension
at most one only.  Here `f` is a function on a space of finite dimension that is smooth near `x`. -/
theorem isCubicCritical_iff [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : IsCubicCritical f x ↔
      fderiv ℝ (fderiv ℝ f) x ≠ 0 ∧ (Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, E) f x ∨
        ∃ m, IsSingularity 𝓘(ℝ, E) f x m) := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.self_of_nhds
  have hd : DifferentiableAt ℝ f x := hfx.differentiableAt (by simp)
  have hs (m : ℕ) := isSingularity_iff (I := 𝓘(ℝ, E)) (m := m)
    (hf.mono fun y hy => contMDiffAt_iff_contDiffAt.2 hy) BoundarylessManifold.isInteriorPoint
  simp only [Manifold.isCriticalPoint_iff_fderiv, Manifold.chartHessian_eq_fderiv_fderiv,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq] at hs
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, ?_⟩
    by_cases h4 : ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ f) x u v ≠ 0
    · exact .inl ⟨⟨hd, h1⟩, h4⟩
    · push Not at h4
      obtain ⟨v, hv, hv'⟩ := h4
      have h5 : fderiv ℝ (fderiv ℝ f) x v = 0 := by
        ext u
        exact hv' u
      refine .inr ⟨_, (hs _).2 ⟨⟨hd, h1⟩, rfl, v, hv, le_antisymm (fun u hu => ?_) ?_, ?_⟩⟩
      · exact Submodule.mem_span_singleton.2 (exists_eq_smul h3 hv h5 hu)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact h5
      · rw [iteratedDeriv_three_line (hfx.of_le (by norm_cast)) h1 h5]
        exact h3 v hv h5
  · rintro ⟨h2, ⟨⟨-, h1⟩, h3⟩ | ⟨m, h⟩⟩
    · refine ⟨h1, h2, fun w hw hw' => ?_⟩
      obtain ⟨u, hu⟩ := h3 w hw
      exact absurd (DFunLike.congr_fun hw' u) hu
    · obtain ⟨⟨-, h1⟩, -, v, hv, h3, h4⟩ := (hs m).1 h
      refine ⟨h1, h2, fun w hw hw' => ?_⟩
      have h5 : fderiv ℝ (fderiv ℝ f) x v = 0 := by
        have : v ∈ LinearMap.ker (fderiv ℝ (fderiv ℝ f) x : E →ₗ[ℝ] E →L[ℝ] ℝ) :=
          h3 ▸ Submodule.mem_span_singleton_self v
        exact this
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h3.le hw')
      rw [iteratedDeriv_three_line (hfx.of_le (by norm_cast)) h1 h5] at h4
      have ha : a ≠ 0 := fun ha => hw (by rw [ha, zero_smul])
      simp [ha, h4]

end Published2.Links.BirthDeath
