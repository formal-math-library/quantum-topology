/-
The factor one half in the homomorphism of a saddle cobordism.
-/
import Canon.KhovanovRozansky.Saddle

/-!
# The factor `1 / 2` in the saddle homomorphism

The printed formula for the homomorphism of a saddle cobordism has the sums `e_{ijk}` of all
monomials of degree `n - 1` in three variables, `KhovanovRozansky.saddleMap` has their halves. With
any other factor the matrices do not commute with the differentials.

## Main results

* `KhovanovRozansky.hom_eq_saddleShape_iff`.
-/

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

/-- **The factor `1 / 2` is forced**: for `n > 0`, the matrices of the printed formula, with all
sums `e_{ijk}` of monomials multiplied by one rational number `c`, give a homomorphism
`C(N₀) → C(N₁)⟨1⟩{1 - n}` only for `c = 1 / 2`, and this homomorphism is `saddleMap`. The formula as
printed has `c = 1`. -/
theorem hom_eq_saddleShape_iff {n : ℕ} (hn : 0 < n) (r : MvPolynomial (Fin 4) ℚ)
    (hr : HasDegree r (2 * (n : ℤ) - 4)) (c : ℚ) (f : saddleSource n ⟶ saddleTarget n) :
    f.1 = Matrix.toLin' (Matrix.fromBlocks 0
        (saddleShape (fun x y z => C c * tripleGeomSum n x y z) 1 r (X 0) (X 1) (X 2) (X 3)).2
        (saddleShape (fun x y z => C c * tripleGeomSum n x y z) 1 r (X 0) (X 1) (X 2) (X 3)).1 0) ↔
      c = 1 / 2 ∧ f = saddleMap n r hr := by
  constructor
  · intro hf
    have hc : c = 1 / 2 := by
      set F := saddleShape (fun x y z => C c * tripleGeomSum n x y z) 1 r (X 0) (X 1) (X 2)
        (X 3 : MvPolynomial (Fin 4) ℚ)
      have h := f.2.2
      rw [hf] at h
      have h1 : Matrix.fromBlocks 0 F.2 F.1 0 * Matrix.fromBlocks 0
            (resolutionZeroMatrices n (X 0) (X 2) (X 1) (X 3)).2
            (resolutionZeroMatrices n (X 0) (X 2) (X 1) (X 3)).1 0 =
          -(Matrix.fromBlocks 0 (resolutionZeroMatrices n (X 0) (X 2) (X 3) (X 1)).2
            (resolutionZeroMatrices n (X 0) (X 2) (X 3) (X 1)).1 0 *
              Matrix.fromBlocks 0 F.2 F.1 0) := by
        refine Matrix.toLin'.injective ?_
        rw [map_neg, Matrix.toLin'_mul, Matrix.toLin'_mul]
        exact h.trans (LinearMap.neg_comp _ _)
      have h2 : (1 - 2 * C c) * (arcPoly n (X 2) (X 1) - arcPoly n (X 0) (X 3)) =
          (0 : MvPolynomial (Fin 4) ℚ) := by
        have h3 := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inl 0)
        simp [Matrix.mul_apply, Fintype.sum_sum_type, resolutionZeroMatrices, F, saddleShape] at h3
        have r₀ := sub_mul_tripleGeomSum_right n (X 0 : MvPolynomial (Fin 4) ℚ) (X 2) (X 3)
        have r₁ := sub_mul_tripleGeomSum_right n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2) (X 3)
        have l₂ := sub_mul_tripleGeomSum_left n (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2)
        have l₃ := sub_mul_tripleGeomSum_left n (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 3)
        have hs := arcPoly_comm n (X 2 : MvPolynomial (Fin 4) ℚ) (X 1)
        linear_combination h3 + C c * (r₀ + r₁ - l₂ - l₃ - 2 * hs)
      have h3 := congrArg (eval ![1, 0, 0, 0]) h2
      have h0 : arcPoly n (0 : ℚ) 0 = 0 := Finset.sum_eq_zero fun k hk => by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
          zero_pow hn.ne']
      have h4 : arcPoly n (1 : ℚ) 0 = 1 := by simpa using arcPoly_mul_sub n (1 : ℚ) 0
      have hev : ∀ i j, eval ![1, 0, 0, 0] (arcPoly n (X i) (X j) : MvPolynomial (Fin 4) ℚ) =
          arcPoly n (![1, 0, 0, 0] i) (![1, 0, 0, 0] j) := fun i j => by simp [arcPoly]
      simp [hev, h0, h4] at h3
      linarith
    subst hc
    exact ⟨rfl, Subtype.ext hf⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end KhovanovRozansky
