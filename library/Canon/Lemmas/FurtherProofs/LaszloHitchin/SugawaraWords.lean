/-
Vector fields on the orbit vectors of words of root loops.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Regular
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Canon.Lemmas.FurtherProofs.LaszloVacuum.VacuumForm

/-!
# The operator of a vector field on the vector of a word

The operator of a vector field with a pole of bounded order, applied to the orbit vector of a word
of root loops, is its value at the vacuum vector, moved by the word, and a finite sum of vectors
with one root loop inserted in the word.  The number of the terms does not depend on the level and
on the coefficients of the word.

## Main results

* `LaszloHitchin.exists_forall_loop_loopOrbitVector_eq_zero`: the loops that vanish to a high order
  kill the vectors of a word.
* `LaszloHitchin.exists_vectorFieldOperator_loopOrbitVector`: the operator of a vector field.
-/

noncomputable section

open CFT CFT.Propagation FarTopology.ConformalBlocks LaszloLoops LaszloRoute LaszloVacuum LieAlgebra
  LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module QuantumRep.SUn
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloHitchin

/-- An endomorphism and the flow of another one that commutes with their commutator. -/
theorem apply_flow {W : Type*} [AddCommGroup W] [Module ℂ W] {D T C : End ℂ W}
    (hD : ∀ v, ∃ n, (D ^ n) v = 0) (h : T * D - D * T = C) (hC : Commute D C) (a : ℂ) (v : W) :
    T (flow hD a v) = flow hD a (T v) + a • C (flow hD a v) := by
  obtain ⟨n, hn⟩ := exists_smul_pow_apply_eq_zero hD a v
  have key := expSum_apply_apply (LieHom.id : End ℂ W →ₗ⁅ℂ⁆ End ℂ W) (f := a • D) (x := T)
    (y := -(a • C)) (z := 0) (by
      rw [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, ← smul_sub,
        ← smul_neg, ← h, neg_sub]) (by
      rw [LieRing.of_associative_ring_bracket, mul_neg, neg_mul, smul_mul_smul_comm,
        smul_mul_smul_comm, hC.eq, sub_self]) (lie_zero _) hn
  have hu : ∀ w, flow hD a w = expSum (a • D) w := fun _ => rfl
  rw [hu, hu]
  simp only [LieHom.coe_id, id_eq, smul_zero, add_zero, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply] at key
  rw [key, neg_add_cancel_right]

variable {N : ℕ} (hN : 2 ≤ N) (K : ℕ)

/-- The operator of a vector field differentiates the root loops along it. -/
theorem vectorFieldOperator_rootLoop (ℓ : LaurentSeries ℂ) {i j : Fin N} (hij : i ≠ j) (n : ℤ) :
    vectorFieldOperator hN K ℓ * (vacuumRep hN K).toLieHom (rootLoop _ _ i j hij n) -
        (vacuumRep hN K).toLieHom (rootLoop _ _ i j hij n) * vectorFieldOperator hN K ℓ =
      (n : ℂ) • (vacuumRep hN K).toLieHom (loop _ _
        ((ℓ * HahnSeries.single (n - 1) 1) ⊗ₜ single i j hij (1 : ℂ))) := by
  have : NeZero N := ⟨by omega⟩
  have h := seriesOperator_commutator_loop (vacuumRep hN K)
    (isSmoothModule_slRep hN _) (exists_vacuumSugawara_apply_eq_zero hN K)
    (fun n f x => sugawara_commutator_loop SpecialLinear.traceForm_nondegenerate
      (slBasis N) (vacuumRep hN K) (isSmoothModule_slRep hN _)
      (SpecialLinear.sum_lie_lie_dualBasis_trace (slBasis N))
      (by exact_mod_cast (show K + N ≠ 0 by omega)) n f x)
    (HahnSeries.single (-1) 1 * ℓ) (HahnSeries.single n 1) (single i j hij (1 : ℂ))
  have h1 : LaurentSeries.eulerDerivation ℂ (HahnSeries.single n (1 : ℂ)) =
      (n : ℂ) • HahnSeries.single n 1 := by
    ext m
    change (m : ℂ) * _ = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
    split_ifs with hm
    · rw [hm]
    · rw [mul_zero, mul_zero]
  have h2 : HahnSeries.single (-1) 1 * ℓ * (n : ℂ) • HahnSeries.single n (1 : ℂ) =
      (n : ℂ) • (ℓ * HahnSeries.single (n - 1) 1) := by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_left_comm, mul_comm _ ℓ,
      mul_assoc, HahnSeries.single_mul_single, one_mul, neg_add_eq_sub]
  rw [h1, h2, ← TensorProduct.smul_tmul', map_smul, map_smul] at h
  simp only [vectorFieldOperator, neg_mul, mul_neg]
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans (neg_neg _))
  simp only [rootLoop]
  abel

variable {E : Type*}

/-- The matrices of a word and their inverses have poles of a bounded order, whatever the
coefficients. -/
theorem exists_forall_vanishesBelow_seriesMatrix
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))) :
    ∃ m : ℕ, ∀ x : E, (∀ i j, VanishesBelow (-m)
        ((seriesMatrix ((wordAt L x).map monomialFactor)).1 i j)) ∧
      ∀ i j, VanishesBelow (-m) (((seriesMatrix ((wordAt L x).map monomialFactor))⁻¹).1 i j) := by
  have h1 : ∀ i j, VanishesBelow 0 ((1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) i j) :=
    mem_regularLoops_iff.1 (one_mem (regularLoops N))
  induction L with
  | nil => exact ⟨0, fun x => ⟨h1, by
      rw [show seriesMatrix ((wordAt [] x).map monomialFactor) = 1 from rfl, inv_one]
      exact h1⟩⟩
  | cons f L ih =>
    obtain ⟨m, hm⟩ := ih
    have h2 : ∀ a : ℂ, ∀ i j, VanishesBelow (-f.2.1.natAbs) ((Matrix.SpecialLinearGroup.transvection
        f.1.2 (HahnSeries.single f.2.1 a : LaurentSeries ℂ)).1 i j) := fun a i j n hn => by
      rw [Matrix.SpecialLinearGroup.transvection_coe]
      change (((1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) + Matrix.single f.1.1.1 f.1.1.2
        (HahnSeries.single f.2.1 a : LaurentSeries ℂ)) i j).coeff n = 0
      rw [Matrix.add_apply, HahnSeries.coeff_add, h1 i j n (by omega), zero_add,
        Matrix.single_apply]
      split_ifs
      · rw [HahnSeries.coeff_single, if_neg (by omega)]
      · rfl
    refine ⟨f.2.1.natAbs + m, fun x => ?_⟩
    have h3 : seriesMatrix ((wordAt (f :: L) x).map monomialFactor) =
        Matrix.SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 x)) *
          seriesMatrix ((wordAt L x).map monomialFactor) := rfl
    have h4 : (Matrix.SpecialLinearGroup.transvection f.1.2
        (HahnSeries.single f.2.1 (f.2.2 x) : LaurentSeries ℂ))⁻¹ =
          Matrix.SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (-f.2.2 x)) := by
      rw [Matrix.SpecialLinearGroup.transvection_inv, HahnSeries.single_neg]
    rw [h3, mul_inv_rev, h4, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Nat.cast_add, neg_add]
    exact ⟨vanishesBelow_mul (h2 _) (hm x).1, add_comm (-(m : ℤ)) _ ▸
      vanishesBelow_mul (hm x).2 (h2 _)⟩

/-- **Loops that vanish to a high order kill the orbit vectors of a word**, at every level and for
all coefficients. -/
theorem exists_forall_loop_loopOrbitVector_eq_zero
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))) :
    ∃ b : ℤ, ∀ (K : ℕ) (x : E) (f : LaurentSeries ℂ), VanishesBelow b f → ∀ y : sl (Fin N) ℂ,
      (vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ y)) (loopOrbitVector hN K (wordAt L x)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨m, hm⟩ := exists_forall_vanishesBelow_seriesMatrix L
  refine ⟨4 * m + 1, fun K x f hf y => ?_⟩
  set B := seriesMatrix ((wordAt L x).map monomialFactor)
  have hB : B.1 * (B⁻¹).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  set Y := y.1.map fun a => a • f
  set X := (B⁻¹).1 * Y * B.1
  have hX : X.trace = 0 := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hB, one_mul]
    change ∑ i, y.1 i i • f = 0
    rw [← Finset.sum_smul, show ∑ i, y.1 i i = 0 from (y.2 : y.1.trace = 0), zero_smul]
  have hXY : B.1 * X * (B⁻¹).1 = Y := by
    rw [show B.1 * X * (B⁻¹).1 = B.1 * (B⁻¹).1 * Y * (B.1 * (B⁻¹).1) by simp only [X, mul_assoc],
      hB, one_mul, mul_one]
  have hY : ∀ i j, VanishesBelow (4 * m + 1) (Y i j) := fun i j n hn => by
    change (y.1 i j • f).coeff n = 0
    rw [HahnSeries.coeff_smul, hf n hn, smul_zero]
  have hX0 : ∀ i j, VanishesBelow (-m + (4 * m + 1) + -m) (X i j) :=
    vanishesBelow_mul (vanishesBelow_mul (hm x).2 hY) (hm x).1
  have hres : conjugationResidue B X = 0 := by
    have h1 : ∀ i j, VanishesBelow (-m) (eulerMatrix B.1 i j) := fun i j n hn => by
      change (n : ℂ) * (B.1 i j).coeff n = 0
      rw [(hm x).1 i j n hn, mul_zero]
    have h2 := vanishesBelow_mul (vanishesBelow_mul (hm x).2 h1) hX0
    rw [conjugationResidue, Matrix.trace, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i _ => h2 i i 0 (by omega)
  have h := (isLoopOperator_seriesOperator hN K ((wordAt L x).map monomialFactor)).apply_eq hX
    (slHighestVector hN (vacuumWeight hN K))
  rw [matrixAction_slHighestVector hN K fun i j n hn => hX0 i j n (by omega), map_zero, hXY, hres,
    mul_zero, zero_smul, add_zero, ← loopOrbitVector_eq] at h
  rw [← matrixLoop_map]
  exact h.symm

/-- **The operator of a vector field on the vector of a word**: its value at the vacuum vector,
moved by the word, and a finite sum of root loops inserted in the word, whose number does not depend
on the level. -/
theorem exists_vectorFieldOperator_loopOrbitVector (M : ℕ)
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))) :
    ∃ R : ℕ, ∀ (K : ℕ) (ℓ : LaurentSeries ℂ), (∀ k < -(M : ℤ), ℓ.coeff k = 0) → ∀ x : E,
      vectorFieldOperator hN K ℓ (loopOrbitVector hN K (wordAt L x)) =
        wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) (wordAt L x)
            (vectorFieldOperator hN K ℓ (slHighestVector hN (vacuumWeight hN K))) +
          ∑ i : Fin L.length, ∑ r ∈ Finset.range R,
            ((L.get i).2.1 * (L.get i).2.2 x * ℓ.coeff (r - M)) •
              wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) ((wordAt L x).take i)
                ((vacuumRep hN K).toLieHom (rootLoop _ _ _ _ (L.get i).1.2
                  ((L.get i).2.1 - 1 - M + r)) (loopOrbitVector hN K ((wordAt L x).drop i))) := by
  have : NeZero N := ⟨by omega⟩
  suffices h : ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ (K : ℕ) (ℓ : LaurentSeries ℂ),
      (∀ k < -(M : ℤ), ℓ.coeff k = 0) → ∀ x : E,
      vectorFieldOperator hN K ℓ (loopOrbitVector hN K (wordAt L x)) =
        wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) (wordAt L x)
            (vectorFieldOperator hN K ℓ (slHighestVector hN (vacuumWeight hN K))) +
          ∑ i : Fin L.length, ∑ r ∈ Finset.range R,
            ((L.get i).2.1 * (L.get i).2.2 x * ℓ.coeff (r - M)) •
              wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) ((wordAt L x).take i)
                ((vacuumRep hN K).toLieHom (rootLoop _ _ _ _ (L.get i).1.2
                  ((L.get i).2.1 - 1 - M + r)) (loopOrbitVector hN K ((wordAt L x).drop i))) from
    h.imp fun R hR => hR R le_rfl
  induction L with
  | nil => exact ⟨0, fun R _ K ℓ _ x => by simp [wordAt, wordFlow, loopOrbitVector]⟩
  | cons f L ih =>
    obtain ⟨R₁, hR₁⟩ := ih
    obtain ⟨b, hb⟩ := exists_forall_loop_loopOrbitVector_eq_zero hN (f :: L)
    refine ⟨max R₁ (b - (f.2.1 - 1 - M)).toNat, fun R hR K ℓ hℓ x => ?_⟩
    have hD := exists_vacuumRep_rootLoop_pow_eq_zero hN K f.1.1.1 f.1.1.2 f.1.2 f.2.1
    set v := loopOrbitVector hN K (wordAt (f :: L) x)
    have hv : v = flow hD (f.2.2 x) (loopOrbitVector hN K (wordAt L x)) := rfl
    have hcomm : Commute ((vacuumRep hN K).toLieHom (rootLoop _ _ f.1.1.1 f.1.1.2 f.1.2 f.2.1))
        ((f.2.1 : ℂ) • (vacuumRep hN K).toLieHom (loop _ _
          ((ℓ * HahnSeries.single (f.2.1 - 1) 1) ⊗ₜ single f.1.1.1 f.1.1.2 f.1.2 (1 : ℂ)))) := by
      rw [rootLoop, ← matrixAction_single f.1.2, ← matrixAction_single f.1.2]
      exact (matrixAction_single_commute f.1.2 _ _).smul_right _
    have h1 := apply_flow hD (vectorFieldOperator_rootLoop hN K ℓ f.1.2 f.2.1) hcomm (f.2.2 x)
      (loopOrbitVector hN K (wordAt L x))
    have h2 : (vacuumRep hN K).toLieHom (loop _ _ ((ℓ * HahnSeries.single (f.2.1 - 1) 1) ⊗ₜ
        single f.1.1.1 f.1.1.2 f.1.2 (1 : ℂ))) v = ∑ r ∈ Finset.range R, ℓ.coeff (r - M) •
          (vacuumRep hN K).toLieHom (rootLoop _ _ _ _ f.1.2 (f.2.1 - 1 - M + r)) v := by
      have h3 : ∀ r : ℤ, (ℓ * HahnSeries.single (f.2.1 - 1) 1).coeff (f.2.1 - 1 - M + r) =
          ℓ.coeff (r - M) := fun r => by
        rw [show f.2.1 - 1 - M + r = r - M + (f.2.1 - 1) by ring, HahnSeries.coeff_mul_single_add,
          mul_one]
      rw [loop_apply_eq_sum (vacuumRep hN K) (N := b) (lo := f.2.1 - 1 - M)
        (hi := f.2.1 - 1 - M + R - 1) (fun d hd => hb K x d hd _) (fun k hk => ?_) (by omega)]
      · refine (Finset.sum_nbij (fun r : ℕ => f.2.1 - 1 - M + r) (fun r hr => ?_)
          (fun r _ r' _ h => by simpa using h) (fun k hk => ?_) fun r _ => ?_).symm
        · simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
          omega
        · simp only [Finset.coe_Icc, Set.mem_Icc] at hk
          exact ⟨(k - (f.2.1 - 1 - M)).toNat, by simp only [Finset.coe_range, Set.mem_Iio]; omega,
            by simp only; omega⟩
        · rw [h3]
          rfl
      · rw [show k = f.2.1 - 1 - M + (k - (f.2.1 - 1 - M)) by ring, h3, hℓ _ (by omega)]
    rw [← hv, hR₁ R (by omega) K ℓ hℓ x, LinearMap.smul_apply, h2] at h1
    refine h1.trans ?_
    rw [map_add, add_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    rw [add_comm]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun r _ => congrArg₂ (· • ·) ?_ rfl
      change _ = f.2.1 * f.2.2 x * ℓ.coeff (r - M)
      ring
    · simp only [map_sum, map_smul]
      rfl

end LaszloHitchin

end
