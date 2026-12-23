import Canon.Lemmas.LMOV.Cable.TorusInsertion
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.TopologicalVertex.SkewExpansion
import Canon.Published2.Plethysm

/-!
# Coefficients of the plethysm with a power sum

The proofs work with symmetric functions over the rational numbers, written in power sums. For
`m ≥ 1` the coefficient of `s_ν` in the plethysm of `s_λ` with `p_m` is the official one, which is
an integer.

## Main results

* `Published2.Links.SymmetricFunction.dilationCoeff_eq`
-/

open MvPolynomial SymmetricFunction LMOV.Cable

namespace Published2.Links.SymmetricFunction

/-- An endomorphism of the symmetric functions over `ℤ` with `ψ p_k = p_(m k)` multiplies the index
of every power sum by `m`, also when symmetric functions are written in power sums. -/
theorem powerSumEquiv_map_plethysm {m : ℕ} (hm : 0 < m) {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (hψ : IsPowerSumPlethysm m ψ) (f : MvPolynomial ℕ ℤ) :
    powerSumEquiv (map (Int.castRingHom ℚ) (ψ f)) =
      cycleDilation m (powerSumEquiv (map (Int.castRingHom ℚ) f)) := by
  let Ψ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    aeval fun j => map (Int.castRingHom ℚ) (ψ (X j))
  have hΨ (f : MvPolynomial ℕ ℤ) :
      Ψ (map (Int.castRingHom ℚ) f) = map (Int.castRingHom ℚ) (ψ f) := by
    refine RingHom.congr_fun (f := (Ψ : MvPolynomial ℕ ℚ →+* _).comp (map (Int.castRingHom ℚ)))
      (g := (map (Int.castRingHom ℚ)).comp ψ)
      (ringHom_ext' (RingHom.ext_int _ _) fun j => ?_) f
    simp [Ψ]
  have hE {k : ℕ} (hk : 0 < k) : powerSumEquiv (powerSum ℚ k) = X (k - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact specializePowerSum_apply_powerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) k
  rw [← hΨ]
  refine AlgHom.congr_fun (φ₁ := (powerSumEquiv : MvPolynomial ℕ ℚ →ₐ[ℚ] _).comp Ψ)
    (φ₂ := (cycleDilation m).comp (powerSumEquiv : MvPolynomial ℕ ℚ →ₐ[ℚ] _))
    (SkeinStructure.algHom_ext_powerSum fun k hk => ?_) (map (Int.castRingHom ℚ) f)
  rw [AlgHom.comp_apply, AlgHom.comp_apply,
    ← SkeinStructure.map_powerSum_ringHom (Int.castRingHom ℚ), hΨ, hψ k hk, SkeinStructure.map_powerSum_ringHom, SkeinStructure.map_powerSum_ringHom]
  simp [hE hk, hE (Nat.mul_pos hm hk), cycleDilation, Nat.sub_add_cancel hk]

/-- The coefficients of Schur functions do not change when the integers are replaced by the rational
numbers. -/
theorem schurBasis_repr_map (f : MvPolynomial ℕ ℤ) (ν : YoungDiagram) :
    (schurBasis ℚ).repr (map (Int.castRingHom ℚ) f) ν = (schurBasis ℤ).repr f ν := by
  classical
  refine LinearMap.congr_fun ((schurBasis ℤ).ext (f₁ := ((Finsupp.applyAddHom ν).comp
    ((schurBasis ℚ).repr.toAddEquiv.toAddMonoidHom.comp
      (map (Int.castRingHom ℚ)).toAddMonoidHom)).toIntLinearMap)
    (f₂ := ((Int.castAddHom ℚ).comp ((Finsupp.applyAddHom ν).comp
      (schurBasis ℤ).repr.toAddEquiv.toAddMonoidHom)).toIntLinearMap) fun μ => ?_) f
  have h : map (Int.castRingHom ℚ) (schurBasis ℤ μ) = schurBasis ℚ μ := by
    rw [schurBasis_apply, schurBasis_apply, TopologicalVertex.map_intCast_schur]
  change (schurBasis ℚ).repr (map (Int.castRingHom ℚ) (schurBasis ℤ μ)) ν =
    (((schurBasis ℤ).repr (schurBasis ℤ μ) ν : ℤ) : ℚ)
  rw [h, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- **The coefficients of the plethysm agree**: for every `m ≥ 1` and all Young diagrams `λ` and `ν`
the coefficient of `s_ν` in the plethysm of `s_λ` with `p_m` that the proofs use is the official
one. -/
theorem dilationCoeff_eq {m : ℕ} (hm : 0 < m) (lam ν : YoungDiagram) :
    dilationCoeff m lam ν = plethysmCoeff hm lam ν := by
  have h := powerSumEquiv_map_plethysm hm (existsUnique_isPowerSumPlethysm hm).choose_spec.1
    (schur ℤ lam)
  rw [plethysmCoeff, ← schurBasis_repr_map, dilationCoeff, ← powerSumBasis_apply, powerSumBasis,
    Module.Basis.map_repr, Module.Basis.map_apply, schurBasis_apply,
    ← TopologicalVertex.map_intCast_schur]
  exact congrArg (fun x => (schurBasis ℚ).repr x ν) ((AlgEquiv.symm_apply_eq _).2 h.symm)

end Published2.Links.SymmetricFunction
