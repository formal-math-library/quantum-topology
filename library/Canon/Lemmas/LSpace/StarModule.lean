import Canon.Lemmas.FoundationalLemmas.Hopkins.OrbitSpace

/-!
# Shear isometries

For a universe `U`, an isometry `τ : U² ≅ U` gives the isometry `j` with
`j(p, q) = (τ(p, q₀), q₁)` for `q = τ(q₀, q₁)`.
-/

universe u v

open CoordinateFree LSpace FoundationalLemmas.Hopkins WithLp

noncomputable section

namespace AdditionalLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (τ : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U)

/-- For an isometry `τ : U² ≅ U`, the isometry `(p, q) ↦ (b(p, q₀), q₁)` of `U²`, where
`q = τ(q₀, q₁)`. -/
def shearIsometry (b : (PiLp 2 fun _ : Fin 2 => U) →ₗᵢ[ℝ] U) :
    (PiLp 2 fun _ : Fin 2 => U) →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U where
  toFun z := toLp 2 ![b (toLp 2 ![z 0, τ.symm (z 1) 0]), τ.symm (z 1) 1]
  map_add' x y := PiLp.ext fun i => by
    fin_cases i
    · change b _ = b _ + b _
      rw [← map_add]
      exact congrArg b (PiLp.ext fun i => by fin_cases i <;> simp)
    · simp
  map_smul' c x := PiLp.ext fun i => by
    fin_cases i
    · change b _ = c • b _
      rw [← map_smul]
      exact congrArg b (PiLp.ext fun i => by fin_cases i <;> simp)
    · simp
  norm_map' x := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => U) (τ.symm (x 1))
    rw [τ.symm.norm_map, Fin.sum_univ_two] at h
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, b.norm_map,
      h, add_assoc]

/-- For an isometry `τ : U² ≅ U`, the isometry `(z, y) ↦ (z₀, g(z₁, y))` of `U²`, where
`z = τ(z₀, z₁)`. -/
def coshearIsometry (g : (PiLp 2 fun _ : Fin 2 => U) →ₗᵢ[ℝ] U) :
    (PiLp 2 fun _ : Fin 2 => U) →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U :=
  let c := LinearIsometryEquiv.piLpCongrLeft 2 ℝ U (Equiv.swap (0 : Fin 2) 1)
  c.toLinearIsometry.comp
    ((shearIsometry (c.trans τ) (g.comp c.toLinearIsometry)).comp c.toLinearIsometry)

/-- The value `(z₀, g(z₁, y))` of `coshearIsometry`. -/
theorem coshearIsometry_apply (g : (PiLp 2 fun _ : Fin 2 => U) →ₗᵢ[ℝ] U)
    (z : PiLp 2 fun _ : Fin 2 => U) :
    coshearIsometry τ g z = toLp 2 ![τ.symm (z 0) 0, g (toLp 2 ![τ.symm (z 0) 1, z 1])] := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · rfl
  · exact congrArg g (PiLp.ext fun i => by fin_cases i <;> rfl)

variable {𝒯 : SpaceSetting}

end AdditionalLemmas
