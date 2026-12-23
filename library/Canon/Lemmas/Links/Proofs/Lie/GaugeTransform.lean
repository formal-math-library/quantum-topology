import Canon.Lemmas.Lie.TrigonometricRMatrix.GaugeTransform

/-!
# Gauge transforms and gauge steps

`LieAlgebra.gaugeTransform` applies a scalar, a change of scale, an automorphism and a family of
automorphisms to a function with values in `g ⊗ g`. The gauge steps between solutions of the
classical Yang–Baxter equation, `LieAlgebra.IsGaugeStep`, are these transforms, for nonzero scalars
and scales and the families `exp (u ad a)` with an element `a` that annihilates the regular values
of the first solution.

## Main results

* `Published.Links.GaugeTransform.isGaugeStep_iff`: a gauge step leads from one function to another
  exactly when the second is such a transform of the first.
* `Published.Links.GaugeTransform.not_isGaugeStep_gaugeTransform`: for another family of
  automorphisms the transform need not be a gauge step.
-/

open Filter LieAlgebra TensorProduct Topology

namespace Published.Links.GaugeTransform

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- The transform `LieAlgebra.gaugeTransform` for the family `exp (u ad a)`, in the form that it has
in `LieAlgebra.IsGaugeStep`. -/
theorem gaugeTransform_eq {a : g} {φ : ℂ → g ≃ₗ⁅ℂ⁆ g}
    (hφ : ∀ u, (φ u : g →ₗ[ℂ] g) = expAdjoint a u) (c μ : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g)
    (r : ℂ → g ⊗[ℂ] g) (u : ℂ) :
    gaugeTransform c μ σ φ r u = c • TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g)
      (LinearMap.rTensor g (expAdjoint a u) (r (μ * u))) := by
  rw [gaugeTransform, ← hφ, LinearMap.rTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.comp_id]
  rfl

/-- **Gauge steps are gauge transforms.** A gauge step leads from `r` to `r'`, in the sense of
`LieAlgebra.IsGaugeStep`, exactly when `r'` is, outside a discrete set, the transform
`LieAlgebra.gaugeTransform` of `r` for some nonzero scalar and scale, some automorphism and the
family `exp (u ad a)`, where `a` annihilates the regular values of `r`. -/
theorem isGaugeStep_iff (r r' : ℂ → g ⊗[ℂ] g) :
    IsGaugeStep r r' ↔
      ∃ (c μ : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) (a : g) (φ : ℂ → g ≃ₗ⁅ℂ⁆ g), c ≠ 0 ∧ μ ≠ 0 ∧
        (∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0) ∧ (∀ u, (φ u : g →ₗ[ℂ] g) = expAdjoint a u) ∧
        r' =ᶠ[codiscrete ℂ] gaugeTransform c μ σ φ r := by
  constructor
  · rintro ⟨c, μ, σ, a, ha, h⟩
    obtain ⟨φ, hφ, -⟩ := exists_expAdjoint_path a
    exact ⟨c, μ, σ, a, φ, c.ne_zero, μ.ne_zero, ha, hφ, h.trans (.of_eq (funext fun u =>
      (gaugeTransform_eq hφ c μ σ r u).symm))⟩
  · rintro ⟨c, μ, σ, a, φ, hc, hμ, ha, hφ, h⟩
    exact ⟨.mk0 c hc, .mk0 μ hμ, σ, a, ha, h.trans (.of_eq (funext fun u =>
      gaugeTransform_eq hφ c μ σ r u))⟩

attribute [local instance] LieRing.ofAssociativeRing

/-- The multiplication with `exp u`, an automorphism of the abelian Lie algebra `ℂ`. -/
noncomputable def expMul (u : ℂ) : ℂ ≃ₗ⁅ℂ⁆ ℂ where
  toFun z := Complex.exp u * z
  invFun z := Complex.exp (-u) * z
  map_add' := mul_add _
  map_smul' c z := by simp [mul_left_comm]
  map_lie' := by simp [LieRing.of_associative_ring_bracket, mul_comm]
  left_inv z := by simp [← mul_assoc, ← Complex.exp_add]
  right_inv z := by simp [← mul_assoc, ← Complex.exp_add]

/-- For a family of automorphisms that is not of the form `exp (u ad a)` the transform
`LieAlgebra.gaugeTransform` of a function need not be a gauge step in the sense of
`LieAlgebra.IsGaugeStep`: an example on the abelian Lie algebra `ℂ`. -/
theorem not_isGaugeStep_gaugeTransform :
    ¬IsGaugeStep (fun _ => (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
      (gaugeTransform 1 1 LieEquiv.refl expMul fun _ => 1 ⊗ₜ 1) := by
  rintro ⟨c, μ, σ, a, -, h⟩
  have ha (u : ℂ) : expAdjoint a u = 1 := by
    have h₀ : ad ℂ ℂ a = 0 := by
      ext
      simp [LieRing.of_associative_ring_bracket]
    let := moduleTopology ℂ (Module.End ℂ ℂ)
    have : IsModuleTopology ℂ (Module.End ℂ ℂ) := ⟨rfl⟩
    have := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ ℂ)
    rw [expAdjoint, h₀, smul_zero]
    exact NormedSpace.exp_zero
  have key (x : ℂ) : Complex.exp x = c * (σ 1 * σ 1) := by
    have hx := disjoint_principal_right.1 (mem_codiscrete.1 h x)
    rw [compl_compl] at hx
    refine tendsto_nhds_unique (l := 𝓝[≠] x)
      (Complex.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hx] with u hu
    have hu' := congrArg (LinearMap.mul' ℂ ℂ) hu
    have he (u z : ℂ) : expMul u z = Complex.exp u * z := rfl
    simpa [gaugeTransform, ha, he, Units.smul_def] using hu'.symm
  have h₁ := (key 0).trans (key (Real.pi * Complex.I)).symm
  rw [Complex.exp_zero, Complex.exp_pi_mul_I] at h₁
  norm_num at h₁

end Published.Links.GaugeTransform
