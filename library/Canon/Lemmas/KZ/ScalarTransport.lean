import Canon.KZ.Monodromy
import Canon.Lemmas.KZ.IteratedIntegral

/-!
# Parallel transport on two points in the scalar case

Lemmas for the abelian Lie algebra `ℂ` with the tensor `1 ⊗ 1` acting on the line by
multiplication, as the counter-proofs of `Canon.KZ.BraidMonodromy` use them. They speak of a
section `G` whose images under all linear forms satisfy `f' = ħ c f`, not of any particular
connection, so that they apply to every variant of the connection that is a scalar in this case.

* `KZ.ScalarTransport.leg_scalars`: in this case every operator `t_ab` is the identity.
* `KZ.ScalarTransport.hasDerivAt_half_circle`: the velocity of a point on a circle of diameter
  one, turning with any frequency.
* `KZ.ScalarTransport.exp_eq_of_transport`: if the section `G` solves `G' = ħ c G`, starts at
  `1 ⊗ 1`, and an operator that is `exp (ħ / 2)` times the exchange of the two factors sends
  `G 0` to the exchange of `G e`, then `exp (ħ / 2) = exp (ħ c e)`.
-/

namespace KZ.ScalarTransport

open scoped TensorProduct

open PiTensorProduct

/-- The velocity of the point `a + (1 + σ exp (ω u)) / 2`. -/
theorem hasDerivAt_half_circle (a σ ω : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => a + 2⁻¹ * (1 + σ * Complex.exp (ω * u)))
      (2⁻¹ * (σ * (ω * Complex.exp (ω * s)))) s := by
  have h1 : HasDerivAt (fun u : ℝ => ω * (u : ℂ)) ω s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ω
  have h2 : HasDerivAt (fun u : ℝ => Complex.exp (ω * u)) (Complex.exp (ω * s) * ω) s := h1.cexp
  have h3 := (((h2.const_mul σ).const_add 1).const_mul (2⁻¹ : ℂ)).const_add a
  have h4 : (2⁻¹ : ℂ) * (σ * (ω * Complex.exp (ω * s))) =
      2⁻¹ * (σ * (Complex.exp (ω * s) * ω)) := by ring
  rw [h4]
  exact h3

section Scalars

attribute [local instance] LieRing.ofAssociativeRing LieRingModule.ofAssociativeModule
  LieModule.ofAssociativeModule

/-- For the abelian Lie algebra `ℂ` acting on the line by multiplication, the tensor `1 ⊗ 1` acts
on any two factors as the identity. -/
theorem leg_scalars {n : ℕ} (a b : Fin n) :
    leg (n := n) (Fin 1 → ℂ) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) a b = 1 := by
  have h1 : LieModule.toEnd ℂ ℂ (Fin 1 → ℂ) 1 = 1 := by
    ext v
    simp [lie_eq_smul]
  have h2 : ∀ c : Fin n, legOne (n := n) (Fin 1 → ℂ) c 1 = 1 := by
    intro c
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.one_apply]
    rw [legOne, IteratedIntegral.mapMultilinear_update_tprod, Module.End.one_apply,
      Function.update_eq_self]
  simp [leg, h1, h2]

end Scalars

/-- On two points in the scalar case: a section `G` with `G' = ħ c G` that starts at `1 ⊗ 1`,
and an operator `M` that is `exp (ħ / 2)` times the exchange of the two factors and sends `G 0`
to the exchange of `G e`, force `exp (ħ / 2) = exp (ħ c e)`. -/
theorem exp_eq_of_transport {ħ c : ℂ} {e : ℝ} {M : Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ))}
    {G : ℝ → ⨂[ℂ]^2 (Fin 1 → ℂ)}
    (hG : ∀ (φ : Module.Dual ℂ (⨂[ℂ]^2 (Fin 1 → ℂ))) (s : ℝ),
      HasDerivAt (φ ∘ G) (φ (ħ • (c • (1 : Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ)))) (G s))) s)
    (h0 : G 0 = tprod ℂ ![fun _ => (1 : ℂ), fun _ => (1 : ℂ)])
    (hM : M (G 0) = swapLeg (n := 2) (Fin 1 → ℂ) 0 (G e))
    (hval : M = Complex.exp (ħ / 2) • swapLeg (n := 2) (Fin 1 → ℂ) 0) :
    Complex.exp (ħ / 2) = Complex.exp (ħ * c * e) := by
  set ξ : (⨂[ℂ]^2 (Fin 1 → ℂ)) →ₗ[ℂ] ℂ :=
    IteratedIntegral.coordProd 2 ![0, 0] ∘ₗ swapLeg (n := 2) (Fin 1 → ℂ) 0 with hξ
  have hder : ∀ s : ℝ, HasDerivAt (fun u => ξ (G u)) (ħ * c * ξ (G s)) s := fun s => by
    have h3 : HasDerivAt (fun u => ξ (G u))
        (ξ (ħ • (c • (1 : Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ)))) (G s))) s := hG ξ s
    have h3' : ξ (ħ • (c • (1 : Module.End ℂ (⨂[ℂ]^2 (Fin 1 → ℂ)))) (G s)) =
        ħ * c * ξ (G s) := by
      simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]
      ring
    rwa [h3'] at h3
  have h4 := IteratedIntegral.eq_exp_mul_of_hasDerivAt (fun u => ξ (G u)) (ħ * c) hder e
  have h5 : ξ (G 0) = 1 := by
    rw [h0, hξ]
    simp only [LinearMap.comp_apply, swapLeg, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod]
    rw [IteratedIntegral.coordProd_tprod]
    norm_num [Fin.prod_univ_two]
  have h6 := congrArg (IteratedIntegral.coordProd 2 ![0, 0]) hM
  have h7 : IteratedIntegral.coordProd 2 ![0, 0] (swapLeg (n := 2) (Fin 1 → ℂ) 0 (G e)) =
      ξ (G e) := rfl
  have h8 : IteratedIntegral.coordProd 2 ![0, 0] (swapLeg (n := 2) (Fin 1 → ℂ) 0 (G 0)) = 1 :=
    h5
  rw [hval, LinearMap.smul_apply, map_smul, h8, h7, smul_eq_mul, mul_one] at h6
  simp only [h5, mul_one] at h4
  rw [h6, h4]

end KZ.ScalarTransport
