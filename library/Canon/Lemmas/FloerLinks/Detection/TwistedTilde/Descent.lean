/-
Vanishing twisted tilde homology from an exact twisted complex over Laurent series.
-/
import Canon.Lemmas.Dowlin.BlockMatrix
import Canon.Lemmas.FloerLinks.Detection.Twist.Basic
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.Exact
import Canon.Lemmas.FloerLinks.Detection.TwistedWeights
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LaurentSeries

/-!
# Twisted tilde homology at a transcendental parameter

With all variables zero the twisted weights of the marks are zero on the marks, `t` on the cell of
the twist and one elsewhere.  Exactness of their weighted matrix over Laurent series in `ε` at the
transcendental parameter `t = 1 + s ε ^ 2` descends to the rational functions, where the weights
are a twist.

## Main results

* `FloerLinks.Detection.twistWeight_of_X_eq_zero`: the weights with all variables zero.
* `FloerLinks.Detection.exists_twistedTildeVanishes_of_laurent`: the twist that vanishes.
-/

open Grid Matrix

namespace FloerLinks.Detection

variable {n l : ℕ} {k B : Type*} [CommRing k] [CommRing B] (G : Grid.Diagram n)
  {φ : MvPolynomial (Fin n) k →+* B} {R c : Fin n}

/-- The twisted weights with all variables zero: zero on the marks, `t` on the cell of the twist,
one elsewhere. -/
theorem twistWeight_of_X_eq_zero (hφ : ∀ i, φ (MvPolynomial.X i) = 0) (hO : c ≠ G.O.symm R)
    (hX : c ≠ G.X.symm R) (t : B) (p : Fin n × Fin n) :
    twistWeight G φ t R c p =
      if p.2 = G.O p.1 ∨ p.2 = G.X p.1 then 0 else if p = (c, R) then t else 1 := by
  unfold twistWeight
  rcases eq_or_ne p (c, R) with rfl | hp
  · rw [Function.update_self, if_neg, if_pos rfl]
    rintro (h : R = _ ∨ R = _)
    rcases h with h | h
    · exact hO (by rw [h, Equiv.symm_apply_apply])
    · exact hX (by rw [h, Equiv.symm_apply_apply])
  rw [Function.update_of_ne hp, if_neg hp]
  rcases eq_or_ne p (G.X.symm R, R) with rfl | hp'
  · simp [hφ]
  rw [Function.update_of_ne hp', Function.comp_apply]
  obtain ⟨x, y⟩ := p
  split_ifs with h
  · rcases h with h | h <;> simp only at h <;> subst h
    · rw [G.markWeight_O, hφ]
    · rw [G.markWeight_X, map_add, hφ, hφ, add_zero]
  · rw [G.markWeight_of_ne (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h')), map_one]

/-- The parameter `1 + s ε ^ 2` satisfies no polynomial equation over `ℚ` when `s` is not zero. -/
theorem injective_aeval_one_add_single {K : Type*} [Field K] [CharZero K] {s : K} (hs : s ≠ 0) :
    Function.Injective (Polynomial.eval₂RingHom
      ((HahnSeries.C : K →+* LaurentSeries K).comp (algebraMap ℚ K))
      (1 + HahnSeries.single 2 s)) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨r, rfl⟩ : ∃ r : Polynomial ℚ, r.comp (Polynomial.X - 1) = q :=
    ⟨q.comp (Polynomial.X + 1), by simp [Polynomial.comp_assoc]⟩
  suffices r = 0 by simp [this]
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_one, add_sub_cancel_left,
    Polynomial.eval₂_eq_sum_range] at hq
  ext p
  rcases lt_or_ge p (r.natDegree + 1) with hp | hp
  · have h := congrArg (fun x => x.coeff (2 * (p : ℤ))) hq
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero, RingHom.comp_apply,
      HahnSeries.C_apply, HahnSeries.single_pow, HahnSeries.single_mul_single, zero_add,
      nsmul_eq_mul, HahnSeries.coeff_single, mul_comm (2 : ℤ), mul_left_inj' (two_ne_zero' ℤ),
      Nat.cast_inj, Finset.sum_ite_eq, Finset.mem_range, hp, if_true] at h
    simpa [hs] using h
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show r.natDegree < p by omega)]

/-- **The twist that vanishes**: if the twisted weighted matrix with all variables zero is exact
over Laurent series at `t = 1 + s ε ^ 2`, some twist over the rational functions has exact
weighted boundary. -/
theorem exists_twistedTildeVanishes_of_laurent {K : Type*} [Field K] [CharZero K] {s : K}
    (hs : s ≠ 0) (S : SignAssignment n) (hO : c ≠ G.O.symm R) (hX : c ≠ G.X.symm R)
    {φ : MvPolynomial (Fin n) k →+* LaurentSeries K} (hφ : ∀ i, φ (MvPolynomial.X i) = 0)
    (h : IsExactMatrix (weightedMatrix S (twistWeight G φ (1 + HahnSeries.single 2 s) R c)))
    (e : G.Component ≃ Fin l) :
    ∃ τ : Fin l → RatFunc ℚ, TwistedTildeVanishes G e τ := by
  classical
  let ι : RatFunc ℚ →+* LaurentSeries K :=
    RatFunc.liftRingHom (Polynomial.eval₂RingHom
      ((HahnSeries.C : K →+* LaurentSeries K).comp (algebraMap ℚ K)) (1 + HahnSeries.single 2 s))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (injective_aeval_one_add_single hs))
  let w : Fin n × Fin n → RatFunc ℚ := fun p =>
    if p.2 = G.O p.1 ∨ p.2 = G.X p.1 then 0 else if p = (c, R) then RatFunc.X else 1
  have hw : IsTwist G w := fun p => by
    simp only [w]
    split_ifs with h₁ h₂ <;> simp [h₁, RatFunc.X_ne_zero]
  have hιX : ι RatFunc.X = 1 + HahnSeries.single 2 s := by
    rw [← RatFunc.algebraMap_X]
    exact (RatFunc.liftRingHom_algebraMap _ _ _).trans (Polynomial.eval₂_X _ _)
  have hι : ι ∘ w = twistWeight G φ (1 + HahnSeries.single 2 s) R c := funext fun p => by
    rw [twistWeight_of_X_eq_zero G hφ hO hX, Function.comp_apply]
    simp only [w]
    split_ifs <;> simp [hιX]
  let := ι.toAlgebra
  have hex : IsExactMatrix (weightedMatrix S w) := by
    refine IsExactMatrix.of_map_algebraMap (L := LaurentSeries K) ?_
    rw [RingHom.algebraMap_toAlgebra, weightedMatrix_map, hι]
    exact h
  refine ⟨twistPairing G (fun x => e (G.comp x)) w, S, w, hw, fun _ => rfl, fun v hv => ?_⟩
  obtain ⟨y, hy⟩ := hex v (by
    funext x
    rw [vecMul_weightedMatrix, Finsupp.equivFunOnFinite_symm_coe, LinearMap.mem_ker.1 hv]
    rfl)
  refine ⟨Finsupp.equivFunOnFinite.symm y, Finsupp.ext fun x => ?_⟩
  rw [← vecMul_weightedMatrix, hy]

end FloerLinks.Detection
