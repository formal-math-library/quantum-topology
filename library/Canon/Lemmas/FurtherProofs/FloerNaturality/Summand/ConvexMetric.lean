/-
A Hermitian metric that is a convex combination of those of two pieces.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.GluedMetric

/-!
# Convex combinations of two Hermitian metrics

A surface covered by two pieces, each identified holomorphically with an open set of a surface
with a Hermitian metric, has a Hermitian metric that is at every point a convex combination of the
transported ones of the pieces that contain the point.

## Main results

* `FurtherProofs.FloerNaturality.exists_hermitianMetric_convex`: the metric.
-/

open Bundle Set Topology FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S S₂ S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [RiemannSurface S₂]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  {f : OpenPartialHomeomorph S S'} {f₂ : OpenPartialHomeomorph S₂ S'}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g₂ : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S₂ => TangentSpace 𝓘(ℝ, ℂ) p}

variable (f f₂ g g₂) in
/-- The convex combinations of the transported forms of the pieces that contain `y`. -/
def combinedForms (y : S') : Set (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  {B | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ (y ∉ f.target → a = 0) ∧ (y ∉ f₂.target → b = 0) ∧
    ∀ v w, B v w = a * pullbackForm g f.symm y v w + b * pullbackForm g₂ f₂.symm y v w}

omit [RiemannSurface S'] in
/-- They form a convex set. -/
theorem convex_combinedForms (y : S') : Convex ℝ (combinedForms f f₂ g g₂ y) := by
  rintro B ⟨a, b, ha, hb, hab, h1, h2, hB⟩ B' ⟨a', b', ha', hb', hab', h1', h2', hB'⟩ s t hs ht hst
  refine ⟨s * a + t * a', s * b + t * b', by positivity, by positivity, ?_, fun h => ?_,
    fun h => ?_, fun v w => ?_⟩
  · linear_combination s * hab + t * hab' + hst
  · rw [h1 h, h1' h]; simp
  · rw [h2 h, h2' h]; simp
  · show s * B v w + t * B' v w = _
    rw [hB, hB']
    ring

omit [RiemannSurface S'] in
/-- The transported form of a Hermitian metric is positive and invariant under `i`. -/
theorem pullbackForm_symm_pos (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target) (hg : IsInvariantI g) {y : S'}
    (hy : y ∈ f.target) : (∀ v : ℂ, v ≠ 0 → 0 < pullbackForm g f.symm y v v) ∧ ∀ v w : ℂ,
      pullbackForm g f.symm y (Complex.I * v) (Complex.I * w) = pullbackForm g f.symm y v w := by
  obtain ⟨hb, hI⟩ := (biholomorphism_derivative f hf hf').2.1 y hy
  refine ⟨fun v hv => g.pos _ _ fun h => hv (hb.1 ?_), fun v w => ?_⟩
  · exact h.trans (map_zero (planeDeriv f.symm y)).symm
  · rw [pullbackForm_apply, pullbackForm_apply]
    exact (congrArg₂ (fun a b => g.inner (f.symm y) a b) (hI v) (hI w)).trans (hg _ _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **A Hermitian metric that is a convex combination** of those of two pieces. -/
theorem exists_hermitianMetric_convex [SigmaCompactSpace S']
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
    (hf₂ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂ f₂.source)
    (hf₂' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂.symm f₂.target)
    (hcov : ∀ y, y ∈ f.target ∨ y ∈ f₂.target) (hg : IsInvariantI g) (hg₂ : IsInvariantI g₂) :
    ∃ g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p,
      IsInvariantI g' ∧ ∀ y, g'.inner y ∈ combinedForms f f₂ g g₂ y := by
  have hloc : ∀ y₀ : S', ∃ U ∈ 𝓝 y₀, ∃ B : S' → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ∞
        (fun y : S' => TotalSpace.mk' (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
          (E := fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) y
          (B y)) U ∧ ∀ y ∈ U, B y ∈ combinedForms f f₂ g g₂ y := by
    intro y₀
    rcases hcov y₀ with hy₀ | hy₀
    · exact ⟨f.target, f.open_target.mem_nhds hy₀, pullbackForm g f.symm,
        fun y hy => (contMDiffAt_pullbackForm g ((biholomorphism_derivative f hf hf').1.contMDiffAt
          (f.open_target.mem_nhds hy))).contMDiffWithinAt, fun y hy =>
        ⟨1, 0, zero_le_one, le_rfl, by simp, fun h => absurd hy h, fun _ => rfl, by simp⟩⟩
    · exact ⟨f₂.target, f₂.open_target.mem_nhds hy₀, pullbackForm g₂ f₂.symm,
        fun y hy => (contMDiffAt_pullbackForm g₂
          ((biholomorphism_derivative f₂ hf₂ hf₂').1.contMDiffAt
            (f₂.open_target.mem_nhds hy))).contMDiffWithinAt, fun y hy =>
        ⟨0, 1, le_rfl, zero_le_one, by simp, fun _ => rfl, fun h => absurd hy h, by simp⟩⟩
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := ⊤)
    (fun y : S' => TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℝ)
    (fun y => combinedForms f f₂ g g₂ y) (fun y => convex_combinedForms y) hloc
  have hpos : ∀ (y : S') (v : ℂ), v ≠ 0 → 0 < (show ℂ →L[ℝ] ℂ →L[ℝ] ℝ from σ y) v v := by
    intro y v hv
    obtain ⟨a, b, ha, hb, hab, h1, h2, hB⟩ := hσ y
    rw [hB v v]
    have p1 : y ∈ f.target → 0 < pullbackForm g f.symm y v v := fun h =>
      (pullbackForm_symm_pos hf hf' hg h).1 v hv
    have p2 : y ∈ f₂.target → 0 < pullbackForm g₂ f₂.symm y v v := fun h =>
      (pullbackForm_symm_pos hf₂ hf₂' hg₂ h).1 v hv
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using p2 (not_not.1 fun h => one_ne_zero (h2 h))
    · have h := p1 (not_not.1 fun h => ha'.ne' (h1 h))
      rcases hb.eq_or_lt with rfl | hb'
      · simpa using mul_pos ha' h
      · exact add_pos (mul_pos ha' h) (mul_pos hb' (p2 (not_not.1 fun h => hb'.ne' (h2 h))))
  refine ⟨⟨fun y => σ y, fun y v w => ?_, fun y v hv => hpos y v hv,
    fun y => Riemannian.LocalModels.isVonNBounded_setOf_lt_one (E := ℂ) (σ y) (hpos y),
    σ.contMDiff⟩,
    fun y v w => ?_, hσ⟩
  · obtain ⟨a, b, -, -, -, -, -, hB⟩ := hσ y
    refine (hB v w).trans (Eq.trans ?_ (hB w v).symm)
    rw [pullbackForm_apply, pullbackForm_apply, pullbackForm_apply, pullbackForm_apply, g.symm,
      g₂.symm]
  · obtain ⟨a, b, -, -, -, h1, h2, hB⟩ := hσ y
    refine (hB _ _).trans (Eq.trans (congrArg₂ (· + ·) ?_ ?_) (hB v w).symm)
    · by_cases h : y ∈ f.target
      · rw [(pullbackForm_symm_pos hf hf' hg h).2]
      · rw [h1 h, zero_mul, zero_mul]
    · by_cases h : y ∈ f₂.target
      · rw [(pullbackForm_symm_pos hf₂ hf₂' hg₂ h).2]
      · rw [h2 h, zero_mul, zero_mul]

/-- Such a metric is the one of a piece where only this piece is present. -/
theorem inner_of_mem_combinedForms
    {g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∀ y, g'.inner y ∈ combinedForms f f₂ g g₂ y)
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
    (hf₂ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂ f₂.source)
    (hf₂' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂.symm f₂.target) :
    (∀ x ∈ f.source, f x ∉ f₂.target → ∀ v w : ℂ,
      g'.inner (f x) (planeDeriv f x v) (planeDeriv f x w) = g.inner x v w) ∧
    ∀ x ∈ f₂.source, f₂ x ∉ f.target → ∀ v w : ℂ,
      g'.inner (f₂ x) (planeDeriv f₂ x v) (planeDeriv f₂ x w) = g₂.inner x v w := by
  refine ⟨fun x hx hn v w => ?_, fun x hx hn v w => ?_⟩
  · obtain ⟨a, b, -, -, hab, -, h2, hB⟩ := h (f x)
    obtain rfl := h2 hn
    obtain rfl : a = 1 := by linarith
    refine (hB _ _).trans ?_
    rw [one_mul, zero_mul, add_zero]
    exact pullbackForm_symm_apply f hf hf' g hx v w
  · obtain ⟨a, b, -, -, hab, h1, -, hB⟩ := h (f₂ x)
    obtain rfl := h1 hn
    obtain rfl : b = 1 := by linarith
    refine (hB _ _).trans ?_
    rw [one_mul, zero_mul, zero_add]
    exact pullbackForm_symm_apply f₂ hf₂ hf₂' g₂ hx v w

end FurtherProofs.FloerNaturality
