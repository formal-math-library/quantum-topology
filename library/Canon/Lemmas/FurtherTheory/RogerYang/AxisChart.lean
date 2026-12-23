/-
A chart of a surface in which two transversal curves are the two axes.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.RogerYang.Span.Ends

/-!
# Two transversal curves as axes

Two smooth curves of a surface that pass through a point with independent velocities are the real
and the imaginary axis of a complex chart centred at the point: in any such chart add the readings
of the two curves and invert the sum.

## Main result

* `FurtherTheory.RogerYang.exists_axisChart`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein.RogerYang Skein.RogerYang.Straighten

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {x : Sbar}

/-- The velocity of a curve read in a chart. -/
theorem hasDerivAt_chart_comp (hχ : IsEndChart V χ x) {γ : ℝ → Sbar} {s : ℝ} (hs : γ s = x)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ s) :
    HasDerivAt (fun t => χ (γ (s + t)))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) 0 := by
  subst hs
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) χ (γ s) :=
    (hχ.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds hχ.mem_source)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ s := hγ.mdifferentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (χ ∘ γ) s := (h1.comp s h2).differentiableAt
  have h4 : HasDerivAt (χ ∘ γ) ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (γ s))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ))) s := by
    have h5 := h3.hasFDerivAt.hasDerivAt
    rw [← mfderiv_eq_fderiv, mfderiv_comp s h1 h2] at h5
    exact h5
  exact HasDerivAt.comp_const_add s 0 (by simpa using h4)

/-- The differential of a chart is injective. -/
theorem injective_mfderiv_chart (hχ : IsEndChart V χ x) :
    Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) χ x :=
    (hχ.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds hχ.mem_source)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) χ.symm (χ x) :=
    (hχ.contMDiffOn_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_target.mem_nhds (χ.map_source hχ.mem_source))
  have h3 := mfderiv_comp x h2 h1
  have h4 : χ.symm ∘ χ =ᶠ[𝓝 x] id := by
    filter_upwards [χ.open_source.mem_nhds hχ.mem_source] with w hw using χ.left_inv hw
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  intro v w hvw
  have h5 := congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ.symm (χ x)) hvw
  have e : ∀ v, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ.symm (χ x) (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ x v) = v :=
    fun v => (DFunLike.congr_fun h3 v).symm
  exact (e v).symm.trans (h5.trans (e w))

/-- **Two transversal curves are the axes of a chart.** -/
theorem exists_axisChart (hχ : IsEndChart V χ x) {γ₁ γ₂ : ℝ → Sbar} {s₁ s₂ : ℝ}
    (e₁ : γ₁ s₁ = x) (e₂ : γ₂ s₂ = x) (h₁ : ∀ᶠ t in 𝓝 s₁, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ₁ t)
    (h₂ : ∀ᶠ t in 𝓝 s₂, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ₂ t)
    (hli : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ₁ s₁ (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ₂ s₂ (1 : ℝ) : EuclideanSpace ℝ (Fin 2))]) :
    ∃ κ : OpenPartialHomeomorph Sbar ℂ, IsEndChart V κ x ∧ ∃ ρ > 0, ∀ t : ℝ, |t| < ρ →
      ((t : ℂ) ∈ κ.target ∧ κ.symm t = γ₁ (s₁ + t)) ∧
        (t * Complex.I ∈ κ.target ∧ κ.symm (t * Complex.I) = γ₂ (s₂ + t)) := by
  -- the readings of the curves
  have key : ∀ {γ : ℝ → Sbar} {s : ℝ}, γ s = x → (∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ t) →
      ∀ᶠ t in 𝓝 (0 : ℝ), γ (s + t) ∈ χ.source ∧ ContDiffAt ℝ ∞ (fun t => χ (γ (s + t))) t := by
    intro γ s hs hγ
    have hc : Tendsto (fun t : ℝ => s + t) (𝓝 0) (𝓝 s) := by
      have hcont : Continuous fun t : ℝ => s + t := by fun_prop
      simpa using hcont.tendsto 0
    have hsrc : ∀ᶠ t in 𝓝 s, γ t ∈ χ.source :=
      hγ.self_of_nhds.continuousAt (χ.open_source.mem_nhds (hs ▸ hχ.mem_source))
    filter_upwards [hc.eventually (hγ.and hsrc)] with t ht
    refine ⟨ht.2, ContMDiffAt.contDiffAt ?_⟩
    exact ((hχ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds ht.2)).comp (s + t) ht.1).comp t
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  have k₁ := key e₁ h₁
  have k₂ := key e₂ h₂
  set c₁ : ℝ → ℂ := fun t => χ (γ₁ (s₁ + t)) with hc₁
  set c₂ : ℝ → ℂ := fun t => χ (γ₂ (s₂ + t)) with hc₂
  have z₁ : c₁ 0 = 0 := by simp [hc₁, e₁, hχ.map_self]
  have z₂ : c₂ 0 = 0 := by simp [hc₂, e₂, hχ.map_self]
  set Γ : ℂ → ℂ := fun z => c₁ z.re + c₂ z.im with hΓ
  have hsm : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ z := by
    have r₁ : Tendsto Complex.re (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_re.tendsto 0
    have r₂ : Tendsto Complex.im (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_im.tendsto 0
    filter_upwards [r₁.eventually k₁, r₂.eventually k₂] with z hz₁ hz₂
    exact ((hz₁.2.comp z Complex.reCLM.contDiff.contDiffAt).add
      (hz₂.2.comp z Complex.imCLM.contDiff.contDiffAt)).contMDiffAt
  -- the velocities are independent in the chart
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ x
  let v₁ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ₁ s₁ (1 : ℝ)
  let v₂ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ₂ s₂ (1 : ℝ)
  have hD : Injective D := injective_mfderiv_chart hχ
  have d₁ : HasDerivAt c₁ (D v₁) 0 := hasDerivAt_chart_comp hχ e₁ h₁.self_of_nhds
  have d₂ : HasDerivAt c₂ (D v₂) 0 := hasDerivAt_chart_comp hχ e₂ h₂.self_of_nhds
  have f₁ : HasFDerivAt (c₁ ∘ Complex.reCLM) _ 0 :=
    HasFDerivAt.comp (0 : ℂ) (by simpa using d₁.hasFDerivAt) Complex.reCLM.hasFDerivAt
  have f₂ : HasFDerivAt (c₂ ∘ Complex.imCLM) _ 0 :=
    HasFDerivAt.comp (0 : ℂ) (by simpa using d₂.hasFDerivAt) Complex.imCLM.hasFDerivAt
  let T : ℂ →L[ℝ] ℂ := fderiv ℝ Γ 0
  have hinj : Injective T := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h0 : D (z.re • v₁ + z.im • v₂) = 0 := by
      rw [map_add, map_smul, map_smul, ← hz]
      simp only [T, show Γ = c₁ ∘ Complex.reCLM + c₂ ∘ Complex.imCLM from rfl, (f₁.add f₂).fderiv]
      simp
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ ((map_eq_zero_iff _ hD).1 h0)
    exact Complex.ext h1 h2
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ 0) := by
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := T.toLinearMap)).1 hinj⟩
  obtain ⟨Φ, h0, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hsm hbij
  have hΓ0 : Γ 0 = 0 := by simp [hΓ, z₁, z₂]
  have hval : ∀ z ∈ Φ.source, Φ.toOpenPartialHomeomorph z = Γ z := fun z hz => (hΦ hz).symm
  have h00 : Φ.toOpenPartialHomeomorph 0 = 0 := (hval 0 h0).trans hΓ0
  have hΦs : (0 : ℂ) ∈ Φ.toOpenPartialHomeomorph.target := by
    have := Φ.toOpenPartialHomeomorph.map_source h0
    rwa [h00] at this
  refine ⟨χ ≫ₕ Φ.toOpenPartialHomeomorph.symm, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [hχ.map_self] using ⟨hχ.mem_source, hΦs⟩
  · show Φ.toOpenPartialHomeomorph.symm (χ x) = 0
    rw [hχ.map_self]
    nth_rewrite 1 [← h00]
    exact Φ.toOpenPartialHomeomorph.left_inv h0
  · exact Φ.contMDiffOn_invFun.comp (hχ.contMDiffOn.mono fun y hy => hy.1) fun y hy => hy.2
  · exact hχ.contMDiffOn_symm.comp (Φ.contMDiffOn_toFun.mono fun z hz => hz.1) fun z hz => hz.2
  · exact (inter_subset_inter_left _ fun y hy => hy.1).trans hχ.inter_subset
  have hsrc : ∀ w : ℂ, ∀ᶠ t : ℝ in 𝓝 0, t * w ∈ Φ.source := fun w => by
    have hc : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
    exact (hc.tendsto 0).eventually (Φ.open_source.mem_nhds (by simpa using h0))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (k₁.and (k₂.and ((hsrc 1).and (hsrc Complex.I))))
  refine ⟨ρ, hρ, fun t ht => ?_⟩
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hball (y := t) (by simpa using ht)
  rw [mul_one] at g₃
  have w₁ : Φ.toOpenPartialHomeomorph t = χ (γ₁ (s₁ + t)) := by
    rw [hval _ g₃]; simp [hΓ, z₂, hc₁]
  have w₂ : Φ.toOpenPartialHomeomorph (t * Complex.I) = χ (γ₂ (s₂ + t)) := by
    rw [hval _ g₄]; simp [hΓ, z₁, hc₂]
  refine ⟨⟨⟨g₃, ?_⟩, ?_⟩, ⟨g₄, ?_⟩, ?_⟩
  · show Φ.toOpenPartialHomeomorph t ∈ χ.target
    exact w₁ ▸ χ.map_source g₁.1
  · show χ.symm (Φ.toOpenPartialHomeomorph t) = _
    rw [w₁, χ.left_inv g₁.1]
  · show Φ.toOpenPartialHomeomorph (t * Complex.I) ∈ χ.target
    exact w₂ ▸ χ.map_source g₂.1
  · show χ.symm (Φ.toOpenPartialHomeomorph (t * Complex.I)) = _
    rw [w₂, χ.left_inv g₂.1]

end FurtherTheory.RogerYang
