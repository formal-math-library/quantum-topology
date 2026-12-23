import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap

/-!
# Charts at the rims of meridian discs

Near a point of its rim the equation of a meridian disc and the function that cuts out the surface
are the first two coordinates of a chart.

## Main results

* `FurtherProofs.KuperbergFramed.exists_rimChart`: the chart.
-/

open Set Metric Filter Function Topology Manifold Canon.Chartwise
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- A function that vanishes on a cylinder has a differential along the radius only. -/
theorem eq_zero_of_cylinder {κ : ℂ × ℝ → ℝ} {D : ℂ × ℝ →L[ℝ] ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (hD : HasFDerivAt κ D (z, 0)) (hκ : ∀ᶠ q in 𝓝 (z, (0 : ℝ)), ‖q.1‖ = 1 → κ q = 0)
    (h : D (z, 0) = 0) : D = 0 := by
  have key : ∀ {c : ℝ → ℂ × ℝ} {c' : ℂ × ℝ}, c 0 = (z, 0) → HasDerivAt c c' 0 →
      (∀ t, ‖(c t).1‖ = 1) → D c' = 0 := fun {c c'} h0 hc h1 => by
    rw [← h0] at hD hκ
    have h2 := hD.comp_hasDerivAt (0 : ℝ) hc
    have h3 : κ ∘ c =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hc.continuousAt.eventually hκ] with t ht using ht (h1 t)
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h3)
  have h₁ : D (0, 1) = 0 := key (c := fun t => (z, t)) rfl
    ((hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id (0 : ℝ))) fun _ => hz
  have h₂ : D (z * Complex.I, 0) = 0 := by
    refine key (c := fun t => (z * Complex.exp (t * Complex.I), 0)) (by simp) ?_ fun t => by
      simp [hz, Complex.norm_exp_ofReal_mul_I]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
      simpa using this
    exact h3.const_mul z
  refine ContinuousLinearMap.ext fun q => ?_
  obtain ⟨a, ha⟩ : ∃ a : ℂ, q.1 = z * a := ⟨z⁻¹ * q.1, by
    rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (hz ▸ one_ne_zero))]⟩
  have h3 : q = a.re • (z, (0 : ℝ)) + a.im • (z * Complex.I, (0 : ℝ)) +
      q.2 • ((0 : ℂ), (1 : ℝ)) := by
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, ha, Complex.real_smul]
    nth_rw 1 [← Complex.re_add_im a]
    ring
  rw [h3, map_add, map_add, map_smul, map_smul, map_smul, h, h₁, h₂]
  simp

/-- **Near a rim point** of a meridian disc the equation of the disc and the function of the surface
are the first two coordinates of a chart. -/
theorem exists_rimChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k : M → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {e : OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : IsMeridianChart k e) {p : M} (hp : p ∈ meridianDisc e) (hp0 : k p = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧ φ.source ⊆ e.target ∧
      ∀ x ∈ φ.source, φ x 0 = (e.symm x).2 ∧ φ x 1 = k x := by
  obtain ⟨⟨z, s⟩, ⟨hz', hs⟩, rfl⟩ := hp
  obtain rfl : s = 0 := hs
  have hq : (z, (0 : ℝ)) ∈ e.source := he.disc_subset ⟨hz', rfl⟩
  have hz : ‖z‖ = 1 := (he.eq_zero_iff _ hq).1 hp0
  have hpt : e (z, 0) ∈ e.target := e.map_source hq
  have hed : e.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
    ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have he1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (z, 0) := hed.mdifferentiableAt hq
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (e.symm x).2) e.target :=
    contDiff_snd.contMDiff.comp_contMDiffOn he.contMDiffOn_symm
  have hf1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (e.symm x).2) (e (z, 0)) :=
    (hf.contMDiffAt (e.open_target.mem_nhds hpt)).mdifferentiableAt (by simp)
  have hk1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (e (z, 0)) := hk.mdifferentiableAt (by simp)
  -- the equation of the disc, read in the chart of the disc
  have hdf : ∀ u : ℂ × ℝ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (e.symm x).2) (e (z, 0))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (z, 0) u) = u.2 := fun u => by
    have h1 : (fun x => (e.symm x).2) ∘ e =ᶠ[𝓝 (z, 0)] Prod.snd := by
      filter_upwards [e.open_source.mem_nhds hq] with x hx
      exact congrArg Prod.snd (e.left_inv hx)
    refine (mfderiv_comp_apply (z, (0 : ℝ)) hf1 he1 u).symm.trans ?_
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv]
    exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) (hasFDerivAt_snd (𝕜 := ℝ)).fderiv
  -- the function of the surface, read in the chart of the disc
  have hκ : DifferentiableAt ℝ (k ∘ e) (z, 0) :=
    mdifferentiableAt_iff_differentiableAt.1 (hk1.comp (z, (0 : ℝ)) he1)
  have hdk : ∀ u : ℂ × ℝ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (e (z, 0))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (z, 0) u) = fderiv ℝ (k ∘ e) (z, 0) u := fun u => by
    refine (mfderiv_comp_apply (z, (0 : ℝ)) hk1 he1 u).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  refine exists_mem_maximalAtlas_of_mfderiv e.open_target hpt hf hk.contMDiffOn
    (v := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (z, 0) (0, 1))
    (w := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (z, 0) (z, 0)) ?_ (hdf _) fun h => hreg ?_
  · exact ne_of_eq_of_ne (hdf (0, 1)) (one_ne_zero (α := ℝ))
  · have hD := eq_zero_of_cylinder hz hκ.hasFDerivAt (by
      filter_upwards [e.open_source.mem_nhds hq] with x hx h1 using (he.eq_zero_iff x hx).2 h1)
      ((hdk _).symm.trans h)
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨u, rfl⟩ := hed.mfderiv_surjective hq w
    exact (hdk u).trans (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) hD)

end FurtherProofs.KuperbergFramed
