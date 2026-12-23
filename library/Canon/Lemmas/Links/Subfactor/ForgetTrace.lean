/-
Forgetting the trace of a tracial λ-lattice.
-/
import Canon.LambdaLattice.CommutingSquares
import Canon.Lemmas.LambdaLattice.JonesProjections
import Canon.Lemmas.VonNeumann.FiniteDimSqrt

/-!
# Forgetting the trace of a tracial λ-lattice

The restrictions of the trace-preserving expectations of a tracial λ-lattice are faithful
conditional expectations, so that the algebras, the Jones projections and these restrictions form a
λ-lattice of commuting squares.

* `Published.Subfactor.forgetTrace`: the λ-lattice of commuting squares that is left of a tracial
  λ-lattice.
-/

open scoped ComplexOrder

namespace Published.Subfactor

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The trace-preserving conditional expectation onto the algebra `A k l` of a tracial λ-lattice,
restricted to the algebra `A i j`. -/
def restrictCond (L : LambdaLattice 𝔄) (i j k l : ℕ) : L.alg i j →ₗ[ℂ] L.alg k l where
  toFun x := ⟨L.cond k l x, L.cond_mem k l x⟩
  map_add' x y := Subtype.ext (map_add (L.cond k l) (x : 𝔄) y)
  map_smul' c x := Subtype.ext (map_smul (L.cond k l) c (x : 𝔄))

/-- The trace-preserving expectations of a tracial λ-lattice are positive: they take `x* x` to an
element of the form `y* y`. -/
theorem exists_restrictCond_star_mul_self (L : LambdaLattice 𝔄) (i j k l : ℕ) (x : L.alg i j) :
    ∃ y : L.alg k l, restrictCond L i j k l (star x * x) = star y * y := by
  have : FiniteDimensional ℂ (L.alg k l) := L.alg_finite k l
  have pos (z : 𝔄) : 0 ≤ L.tr (star z * z) := by
    obtain ⟨r, hr, h⟩ := L.exists_tr_star_mul_self z
    exact h ▸ Complex.zero_le_real.2 hr
  let tr : L.alg k l →ₗ[ℂ] ℂ :=
    { toFun := fun y => L.tr y
      map_add' := fun y z => map_add L.tr (y : 𝔄) z
      map_smul' := fun c y => map_smul L.tr c (y : 𝔄) }
  have hstar : star (restrictCond L i j k l (star x * x)) = restrictCond L i j k l (star x * x) := by
    refine Subtype.ext (L.cond_eq_of_tr_mul_eq (star_mem (L.cond_mem k l _)) fun z hz => ?_).symm
    change L.tr (star (L.cond k l (star (x : 𝔄) * x)) * z) = L.tr (star (x : 𝔄) * x * z)
    have h := congrArg (starRingEnd ℂ) (L.tr_cond_mul k l (star (x : 𝔄) * x) _ (star_mem hz))
    rw [← L.tr_star, ← L.tr_star, star_mul, star_mul, star_star, star_mul, star_star] at h
    rw [L.tr_mul_comm, h, L.tr_mul_comm]
  have hpos (z : L.alg k l) :
      0 ≤ (tr (star z * (restrictCond L i j k l (star x * x) * z))).re := by
    have h : tr (star z * (restrictCond L i j k l (star x * x) * z)) =
        L.tr (star (x * z : 𝔄) * (x * z)) := by
      change L.tr (star (z : 𝔄) * (L.cond k l (star (x : 𝔄) * x) * z)) = _
      rw [L.tr_mul_comm, mul_assoc, L.tr_cond_mul _ _ _ _ (mul_mem z.2 (star_mem z.2)),
        ← mul_assoc, L.tr_mul_comm, star_mul]
      simp only [mul_assoc]
    exact h ▸ (Complex.nonneg_iff.1 (pos _)).1
  obtain ⟨c, hc, h⟩ := exists_star_eq_self_mul_self_eq tr (fun a => pos a)
    (fun a ha => Subtype.ext (L.eq_zero_of_tr_star_mul_self ha)) hstar hpos
  exact ⟨c, by rw [hc, h]⟩

/-- The trace-preserving expectations of a tracial λ-lattice are faithful. -/
theorem eq_zero_of_restrictCond_star_mul_self (L : LambdaLattice 𝔄) {i j k l : ℕ}
    {x : L.alg i j} (h : restrictCond L i j k l (star x * x) = 0) : x = 0 := by
  refine Subtype.ext (L.eq_zero_of_tr_star_mul_self ?_)
  have h' : L.cond k l (star (x : 𝔄) * x) = 0 := congrArg Subtype.val h
  rw [← L.tr_cond k l, h', map_zero]

/-- The λ-lattice of commuting squares that is left of a tracial λ-lattice when the trace is
forgotten: its expectations are restricted to the neighbouring algebras. -/
def forgetTrace (L : LambdaLattice 𝔄) : CommutingSquareLattice 𝔄 where
  alg := L.alg
  condR i j := restrictCond L i (j + 1) i j
  condL i j := restrictCond L i j (i + 1) j
  e := L.e
  modulus := L.modulus
  alg_eq_bot := L.alg_eq_bot
  alg_mono := L.alg_mono
  nontrivial := ⟨1, 0, fun h => one_ne_zero (by rw [← L.tr_one, h, map_zero])⟩
  alg_finite := L.alg_finite
  exists_mem_alg := L.exists_mem_alg
  condR_of_mem i j x hx := L.cond_of_mem hx
  condR_mul_mul i j a b x y h := by
    change L.cond i j y = a * L.cond i j x * b
    rw [h, L.cond_mul_of_mem_right _ b.2, L.cond_mul_of_mem_left a.2]
  condR_nonneg i j x := exists_restrictCond_star_mul_self L i (j + 1) i j x
  condR_faithful i j x h := eq_zero_of_restrictCond_star_mul_self L h
  condL_of_mem i j x hx := L.cond_of_mem hx
  condL_mul_mul i j a b x y h := by
    change L.cond (i + 1) j y = a * L.cond (i + 1) j x * b
    rw [h, L.cond_mul_of_mem_right _ b.2, L.cond_mul_of_mem_left a.2]
  condL_nonneg i j x := exists_restrictCond_star_mul_self L i j (i + 1) j x
  condL_faithful i j x h := eq_zero_of_restrictCond_star_mul_self L h
  condL_condR i j _ x := Subtype.ext <| by
    change L.cond (i + 1) j (L.cond i j x) = L.cond (i + 1) j (L.cond (i + 1) (j + 1) x)
    rw [L.cond_cond_of_le (by omega) le_rfl, L.cond_cond_of_le le_rfl (by omega)]
  e_zero := L.e_zero
  e_mem := L.e_mem
  e_isStarProjection := L.e_isStarProjection
  e_mul_comm := L.e_mul_comm
  modulus_pos := L.modulus_pos
  e_mul_e_succ_mul_e := L.e_mul_e_succ_mul_e
  e_succ_mul_e_mul_e_succ := L.e_succ_mul_e_mul_e_succ
  e_mul_mul_e i j hij x := L.e_mul_mul_e i (j + 1) (by omega) x x.2
  e_mul_mul_e' i j hi hij x := L.e_mul_mul_e' i j hi hij x x.2
  finrank_alg_succ := L.finrank_alg_succ
  finrank_alg_mul_e := L.finrank_alg_mul_e
  condR_e i j hij x hx := (congrArg (L.cond i j) hx).trans (L.cond_e i j hij)
  condL_e i j hij x hx :=
    (congrArg (L.cond (i + 1) j) hx).trans (L.cond_e' (i + 1) j (by omega) (by omega))

end Published.Subfactor
