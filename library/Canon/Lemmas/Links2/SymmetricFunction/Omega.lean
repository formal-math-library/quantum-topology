import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Fundamental
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Values
import Canon.Published2.SymmetricFunction.Omega

/-!
# The elementary functions and the involution

The elementary functions have their usual values in finitely many variables, and their series is
inverse, up to signs, to that of the complete functions. So the homomorphism that sends the complete
functions to the elementary ones is an involution, and it sends the Schur function of a diagram to
that of the transposed diagram.
-/

noncomputable section

open Finset MvPolynomial

namespace Published2.SymmetricFunction

variable (R : Type*) [CommRing R]

/-- The Schur function of a diagram with one column is an elementary function. -/
theorem schur_eq_elementary {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 1) :
    SymmetricFunction.schur R μ = elementary R (μ.colLen 0) := by
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  have h1 : μ.rowLen i = 1 := le_antisymm ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans hμ)
    (YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 i.isLt))
  rw [Matrix.of_apply, Matrix.of_apply, h1, Nat.cast_one]

/-- The elementary function `e₀` is `1`. -/
@[simp]
theorem elementary_zero : elementary R 0 = 1 :=
  Matrix.det_fin_zero

/-- The value of an elementary function in `N` variables. -/
theorem proj_ofComplete_elementary (N k : ℕ) : SymmetricFunctionRing.proj N
    (SymmetricFunctionRing.ofComplete R (elementary R k)) = esymm (Fin N) R k := by
  rcases k with _ | k
  · rw [elementary_zero, map_one, map_one, esymm_zero]
  have hs : (List.replicate (k + 1) 1).SortedGE :=
    List.Pairwise.sortedGE (List.pairwise_replicate.2 (Or.inr le_rfl))
  have hr : (YoungDiagram.ofRowLens _ hs).rowLen 0 = 1 :=
    SymmetricFunction.SmallDiagrams.rowLen_eq fun j => by simp [YoungDiagram.mem_ofRowLens]
  have hc : (YoungDiagram.ofRowLens _ hs).colLen 0 = k + 1 :=
    SymmetricFunction.SmallDiagrams.colLen_eq fun i => by simp [YoungDiagram.mem_ofRowLens]
  have h := FurtherTheory.SymmetricLimit.proj_ofComplete_schur_column (R := R) N _ hr
  rwa [schur_eq_elementary R hr.le, hc] at h

/-- Two functions with the same values in any finite number of variables are equal. -/
theorem ext_proj {f g : MvPolynomial ℕ R} (h : ∀ N, SymmetricFunctionRing.proj N
    (SymmetricFunctionRing.ofComplete R f) = SymmetricFunctionRing.proj N
      (SymmetricFunctionRing.ofComplete R g)) : f = g :=
  FurtherTheory.SymmetricLimit.injective_ofComplete (Subtype.ext (funext h))

/-- The signed elementary functions are the coefficients of the inverse of the series of the
complete functions. -/
theorem elementary_eq (k : ℕ) :
    elementary R k = FurtherTheory.SymmetricLimit.elementary R k :=
  ext_proj R fun N => by
    rw [proj_ofComplete_elementary, FurtherTheory.SymmetricLimit.proj_ofComplete_elementary]

/-- The relation between the elementary and the complete functions. -/
theorem sum_elementary_mul_complete (k : ℕ) :
    ∑ x ∈ antidiagonal k, (-1) ^ x.1 * elementary R x.1 * SymmetricFunction.complete R (x.2 : ℕ) =
      if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k)
    (FurtherTheory.SymmetricLimit.mk_elementary_mul_completeSeries (R := R))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  rw [← h]
  refine sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_mk, elementary_eq, FurtherTheory.SymmetricLimit.completeSeries,
    PowerSeries.coeff_mk, SymmetricFunction.complete, if_neg (by lia), Int.toNat_natCast]
  simp only [Nat.cast_eq_zero]

/-- The involution sends a complete function to the elementary one. -/
theorem omega_complete (k : ℕ) :
    omega R (SymmetricFunction.complete R (k : ℕ)) = elementary R k := by
  rcases k with _ | k
  · simp [SymmetricFunction.complete]
  · rw [SymmetricFunction.complete, if_neg (by lia), if_neg (by lia), omega, aeval_X]
    simp

/-- The involution is the one that exchanges the two sequences of generators. -/
theorem omega_eq_exchange : omega R = FurtherTheory.SymmetricLimit.exchange R := by
  refine algHom_ext fun i => ?_
  rw [omega, FurtherTheory.SymmetricLimit.exchange, aeval_X, aeval_X, elementary_eq]

/-- The involution is its own inverse. -/
@[simp]
theorem omega_omega (f : MvPolynomial ℕ R) : omega R (omega R f) = f := by
  rw [omega_eq_exchange]
  exact FurtherTheory.SymmetricLimit.exchange_exchange f

/-- The involution sends an elementary function to the complete one. -/
theorem omega_elementary (k : ℕ) :
    omega R (elementary R k) = SymmetricFunction.complete R (k : ℕ) := by
  rw [← omega_complete, omega_omega]

/-- The involution sends the Schur function of a diagram to that of the transposed diagram. -/
theorem omega_schur (μ : YoungDiagram) :
    omega R (SymmetricFunction.schur R μ) = SymmetricFunction.schur R μ.transpose := by
  set h : ℕ → MvPolynomial ℕ R := fun k => SymmetricFunction.complete R (k : ℕ) with hh
  have h0 : h 0 = 1 := by simp [hh, SymmetricFunction.complete]
  have hX : ∀ m, h (m + 1) = X m := fun m => by
    simp only [hh]
    rw [SymmetricFunction.complete, if_neg (by lia), if_neg (by lia)]
    simp
  have he : ∀ k, ∑ x ∈ antidiagonal k, elementary R x.1 * ((-1) ^ x.2 * h x.2) =
      if k = 0 then 1 else 0 := fun k => by
    have h1 := congrArg ((-1) ^ k * ·) (sum_elementary_mul_complete R k)
    simp only [mul_sum] at h1
    refine Eq.trans (sum_congr rfl fun x hx => ?_) (h1.trans ?_)
    · have h2 : (-1 : MvPolynomial ℕ R) ^ k * (-1) ^ x.1 = (-1) ^ x.2 := by
        rw [← mem_antidiagonal.1 hx, ← pow_add, show x.1 + x.2 + x.1 = x.2 + 2 * x.1 by ring,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [← h2]
      ring
    · split_ifs with hk <;> simp [hk]
  have h1 := JacobiTrudi.map_schur (omega R).toRingHom (elementary_zero R)
    (fun m => aeval_X _ m) μ le_rfl
  have h2 := SymmetricFunction.skewDet_transpose (μ := μ) (η := ⊥) le_rfl
    (TopologicalVertex.colLen_zero_mono bot_le) le_rfl
    (by rw [TopologicalVertex.rowLen_bot]; exact Nat.zero_le _) (elementary_zero R) he
  have h3 := JacobiTrudi.map_schur (RingHom.id (MvPolynomial ℕ R)) h0 (fun m => (hX m).symm)
    μ.transpose (N := μ.rowLen 0) (by rw [YoungDiagram.colLen_transpose])
  refine h1.trans (Eq.trans ?_ (h2.trans (Eq.trans ?_ h3.symm)))
  · simp [JacobiTrudi.jtDet, TopologicalVertex.skewDet, TopologicalVertex.rowLen_bot]
  · have hb : (⊥ : YoungDiagram).transpose = ⊥ := by ext; simp
    rw [hb]
    simp [JacobiTrudi.jtDet, TopologicalVertex.skewDet, TopologicalVertex.rowLen_bot]

end Published2.SymmetricFunction

end
