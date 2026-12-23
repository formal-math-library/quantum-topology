import Canon.Lemmas.FoundationalLemmas.Hochschild.BaseChangeInt
import Canon.Lemmas.FoundationalLemmas.Hochschild.KoszulValues

/-!
# An exterior generator of negative degree

All three gradings are by the integers.  For the exterior algebra over the integers on a class
`ε` of degree `-1` the class of `ε ⊗ ε` has infinite order in `HH_{1,-2}`: the parity that gives
the Koszul sign is that of an integer, negative or not.

## Main results

* `FoundationalLemmas.HochschildKoszul.zsmul_classOf_negative_ne_zero`.
-/

open Algebra Algebra.GradedHochschildHomology TrivSqZeroExt FoundationalLemmas.OddGenerator

open scoped DualNumber

namespace FoundationalLemmas.HochschildKoszul

attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra
attribute [local instance] FoundationalLemmas.OddGenerator.gradedRing

/-- A product of two homogeneous elements commutes up to the Koszul sign, `ε` having degree
`-1`. -/
theorem negGrading_comm ⦃i j : ℤ⦄ ⦃a b : ℤ[ε]⦄ (ha : a ∈ epsGrading ℤ (-1) i)
    (hb : b ∈ epsGrading ℤ (-1) j) : a * b = Int.negOnePow (i * j) • (b * a) := by
  by_cases hi : i = -1
  · by_cases hj : j = -1
    · subst hi hj
      rw [mul_eq_zero_of_odd (by decide) (by decide) ha hb,
        mul_eq_zero_of_odd (by decide) (by decide) hb ha, smul_zero]
    · by_cases hj0 : j = 0
      · subst hj0
        simp [mul_comm]
      · simp [eq_zero_of_mem_epsGrading hj0 hj hb]
  · by_cases hi0 : i = 0
    · subst hi0
      simp [mul_comm]
    · simp [eq_zero_of_mem_epsGrading hi0 hi ha]

/-- The scalar coefficient of the first factor times that of `ε` in the second lives in internal
degree `-1`. -/
theorem scalarPairing_negGrading {n : ℤ} (hn : n ≠ -1) {x : chains ℤ ℤ[ε] ℤ[ε] 1}
    (hx : x ∈ degree ℤ (epsGrading ℤ (-1)) (epsGrading ℤ (-1)) 1 n) : scalarPairing 1 x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | zero => rw [map_zero]
  | add z w _ _ hz hw => rw [map_add, hz, hw, add_zero]
  | neg z _ hz => rw [map_neg, hz, neg_zero]
  | mem z hz =>
    obtain ⟨i, j, rfl, y, hy, a, ha, rfl⟩ := hz
    rw [scalarPairing_tmul]
    rcases eq_or_ne j (-1) with rfl | hj
    · rw [show scalarPairing 0 y = 0 from
        (show (y : ℤ[ε]) ∈ epsGrading ℤ (-1) i from hy).1 fun h => hn (by omega), zero_mul]
    · rw [ha.2 hj, mul_zero]

/-- The pairing of the coefficients of `ε` vanishes on the boundaries of degree one. -/
theorem epsPairing_negBoundary (z : chains ℤ ℤ[ε] ℤ[ε] 2) :
    epsPairing 1 (koszulBoundary (epsGrading ℤ (-1)) (epsGrading ℤ (-1)) 1 z) = 0 := by
  induction z using degree_induction (𝒜 := epsGrading ℤ (-1)) (ℳ := epsGrading ℤ (-1)) with
  | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
  | hom n z hz =>
    induction hz using AddSubgroup.closure_induction with
    | zero => simp
    | add z w _ _ hz hw => rw [map_add, map_add, hz, hw, add_zero]
    | neg z _ hz => rw [map_neg, map_neg, hz, neg_zero]
    | mem z hz =>
      obtain ⟨i, j, -, x, hx, a, ha, rfl⟩ := hz
      rw [koszulBoundary_tmul 1 hx ha, map_add, map_zsmul, epsPairing_innerBoundary,
        epsPairing_leftAction, smul_eq_mul]
      rcases eq_or_ne j (-1) with rfl | hj
      · rw [ha.1 (by decide)]
        rcases eq_or_ne i (-1) with rfl | hi
        · simp [Int.negOnePow_def]
          ring
        · rw [scalarPairing_negGrading hi hx]
          simp
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [ha.2 hj]
          simp
          ring
        · rw [eq_zero_of_mem_epsGrading hj0 hj ha]
          simp

/-- The chain `ε ⊗ ε` is a cycle of homological degree one and internal degree `-2`. -/
theorem eps_tmul_eps_mem_negCycles :
    tmul ℤ ℤ[ε] ℤ[ε] 0 (ε : ℤ[ε]) ε ∈ koszulCycles (epsGrading ℤ (-1)) (epsGrading ℤ (-1))
      (GradedModule.trivialGrading ℤ) 1 (-2) := by
  refine ⟨tmul_mem_degree_of_eq (R := ℤ) (p := 0) (by norm_num) (eps_mem_epsGrading (R := ℤ) (-1))
    (eps_mem_epsGrading (R := ℤ) (-1)), AddSubgroup.mem_bot.2 ?_⟩
  exact koszulBoundary_zero_eq_zero (epsGrading ℤ (-1)) negGrading_comm _

/-- In `HH_{1,-2}` of the exterior algebra on one generator of degree `-1` the class of `ε ⊗ ε`
has infinite order. -/
theorem zsmul_classOf_negative_ne_zero
    [SetLike.GradedSMul (GradedModule.trivialGrading ℤ) (epsGrading ℤ (-1))]
    [SetLike.GradedSMul (opGrading (epsGrading ℤ (-1))) (epsGrading ℤ (-1))]
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : ℤ⦄, r ∈ GradedModule.trivialGrading ℤ i →
      s ∈ GradedModule.trivialGrading ℤ j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃a : ℤ[ε]⦄, r ∈ GradedModule.trivialGrading ℤ i →
      a ∈ epsGrading ℤ (-1) j → a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃m : ℤ[ε]⦄, r ∈ GradedModule.trivialGrading ℤ i →
      m ∈ epsGrading ℤ (-1) j →
      (r • (1 : ℤ[ε])) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : ℤ[ε])) • m))
    (hflat : IsFlatByEquations ℤ ℤ[ε]) {n : ℤ} (hn : n ≠ 0) :
    n • classOf (GradedModule.trivialGrading ℤ) (epsGrading ℤ (-1)) (epsGrading ℤ (-1)) hR hA hM
      hflat 1 (-2) ⟨_, eps_tmul_eps_mem_negCycles⟩ ≠ 0 := by
  intro h
  rw [← map_zsmul] at h
  have hb : n • tmul ℤ ℤ[ε] ℤ[ε] 0 (ε : ℤ[ε]) ε ∈ koszulBoundaries (epsGrading ℤ (-1))
      (epsGrading ℤ (-1)) (GradedModule.trivialGrading ℤ) 1 (-2) :=
    (QuotientAddGroup.eq_zero_iff (n • (⟨_, eps_tmul_eps_mem_negCycles⟩ :
      koszulCycles (epsGrading ℤ (-1)) (epsGrading ℤ (-1)) (GradedModule.trivialGrading ℤ) 1
        (-2)))).1 h
  obtain ⟨y, ⟨w, -, rfl⟩, s, hs, hys⟩ := AddSubgroup.mem_sup.1 hb
  have h1 := congrArg (epsPairing 1) hys
  rw [map_add, map_zsmul] at h1
  have hs' : s = 0 := AddSubgroup.mem_bot.1
    ((HochschildBaseChange.scalarRelations_int (GradedModule.trivialGrading ℤ)
      (epsGrading ℤ (-1)) (epsGrading ℤ (-1)) 1).le hs)
  have h2 : epsPairing 1 (tmul ℤ ℤ[ε] ℤ[ε] 0 (ε : ℤ[ε]) ε) = 1 :=
    (epsPairing_tmul 0 (ε : ℤ[ε]) ε).trans
      ((congrArg₂ (· * ·) (show epsPairing 0 (ε : ℤ[ε]) = 1 from DualNumber.snd_eps)
        DualNumber.snd_eps).trans (one_mul 1))
  have h3 : epsPairing 1
      ((koszulBoundary (epsGrading ℤ (-1)) (epsGrading ℤ (-1)) 1).toAddMonoidHom w) = 0 :=
    epsPairing_negBoundary w
  rw [h3, hs', map_zero, add_zero, h2] at h1
  simp at h1
  exact hn h1.symm

end FoundationalLemmas.HochschildKoszul
