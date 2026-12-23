import Canon.Lemmas.FoundationalLemmas.Hochschild.OddGenerator
import Canon.Lemmas.FoundationalLemmas.HochschildKoszul
import Canon.Lemmas.GradedModule.Concentrated

/-!
# Values of Hochschild homology with Koszul signs

For a graded-commutative algebra the boundary from degree one to degree zero is zero, so
`HH_{0,q}(A)` is `A` in degree `q`.  For the exterior algebra over the integers on one generator
`ε` of degree one the chain `ε ⊗ ⋯ ⊗ ε` gives a class of infinite order in `HH_{p,p+1}` for every
`p`.  Without the sign of the last face `1 ⊗ ε ⊗ ε` has the boundary
`2 (ε ⊗ ε)`, so that `ε ⊗ ε` has order two.
-/

universe u v

open Algebra Algebra.GradedHochschildHomology FoundationalLemmas.HochschildKoszul

open scoped DualNumber _root_.TensorProduct

namespace FoundationalLemmas.HochschildKoszul

section DegreeZero

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A]
  (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜]

/-- For a graded-commutative algebra with coefficients in itself every chain of degree one has
boundary zero: the graded commutators vanish. -/
theorem koszulBoundary_zero_eq_zero
    (hc : ∀ ⦃i j : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 i → b ∈ 𝒜 j →
      a * b = Int.negOnePow (i * j) • (b * a))
    (z : chains ℤ A A 1) : koszulBoundary 𝒜 𝒜 0 z = 0 := by
  induction z using degree_induction (𝒜 := 𝒜) (ℳ := 𝒜) with
  | add z w hz hw => rw [map_add, hz, hw, add_zero]
  | hom n z hz =>
    induction hz using AddSubgroup.closure_induction with
    | zero => rw [map_zero]
    | add z w _ _ hz hw => rw [map_add, hz, hw, add_zero]
    | neg z _ hz => rw [map_neg, hz, neg_zero]
    | mem z hz =>
      obtain ⟨i, j, -, m, hm, a, ha, rfl⟩ := hz
      revert m
      intro (m : A) hm
      rw [koszulBoundary_tmul 0 hm ha, innerBoundary_zero_tmul]
      show m * a + ((-1 : ℤ) ^ 1 * (Int.negOnePow (i * j) : ℤˣ)) • (a * m) = 0
      rw [hc (show m ∈ 𝒜 i from hm) ha, Units.smul_def]
      simp

end DegreeZero

section DegreeZeroClasses

variable {R : Type u} [Ring R] {A : Type v} [Ring A] [Module R A] [IsScalarTower R A A]
  {σR σA : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  {𝓡 : ℤ → σR} [GradedRing 𝓡] {𝒜 : ℤ → σA} [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [SetLike.GradedSMul (opGrading 𝒜) 𝒜]

/-- For a graded-commutative algebra `A` the map from `A` in degree `q` to `HH_{0,q}(A)` is
bijective. -/
theorem classOf_zero_bijective
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : A⦄, r ∈ 𝓡 i → m ∈ 𝒜 j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations R A)
    (hc : ∀ ⦃i j : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 i → b ∈ 𝒜 j →
      a * b = Int.negOnePow (i * j) • (b * a)) (q : ℤ) :
    Function.Bijective (classOf 𝓡 𝒜 𝒜 hR hA hM hflat 0 q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc0 => ?_, QuotientAddGroup.mk'_surjective _⟩
  have h : (c : chains ℤ A A 0) ∈ koszulBoundaries 𝒜 𝒜 𝓡 0 q :=
    (QuotientAddGroup.eq_zero_iff c).1 hc0
  obtain ⟨y, ⟨w, -, rfl⟩, s, hs, hys⟩ := AddSubgroup.mem_sup.1 h
  obtain rfl : s = 0 := AddSubgroup.mem_bot.1 hs
  rw [add_zero] at hys
  refine Subtype.ext (hys.symm.trans ?_)
  exact koszulBoundary_zero_eq_zero 𝒜 hc w

end DegreeZeroClasses

section Pairing

variable {A M : Type v} [Ring A] [AddCommGroup M]

/-- For additive functions `f` of the coefficient and `g` of the algebra, the functional on the
chains of degree `p` that sends a tensor to `f` of the coefficient times `g` of the other
factors. -/
noncomputable def chainPairing (f : M →+ ℤ) (g : A →+ ℤ) : (p : ℕ) → chains ℤ A M p →ₗ[ℤ] ℤ
  | 0 => show M →ₗ[ℤ] ℤ from f.toIntLinearMap
  | p + 1 =>
      _root_.TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ (chainPairing f g p) g.toIntLinearMap)

end Pairing

section IntegerScalars

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A]
  {𝒜 : ℤ → σA}

/-- Over the integers, with coefficients in the algebra, multiples of a unit pass through both
products. -/
theorem intScalar_comm {i j : ℤ} {r : ℤ} (hr : r ∈ GradedModule.trivialGrading ℤ i) (a : A) :
    a * (r • 1) = Int.negOnePow (i * j) • (r • a) := by
  by_cases hi : i = 0
  · subst hi
    rw [zero_mul, Int.negOnePow_zero, one_smul, mul_smul_comm, mul_one]
  · obtain rfl := (GradedModule.mem_trivialGrading_of_ne hi).1 hr
    simp

/-- Over the integers with their trivial grading, the integral multiples of the unit act on the
left as on the right. -/
theorem intScalar_smul {i j : ℤ} {r : ℤ} (hr : r ∈ GradedModule.trivialGrading ℤ i) (m : A) :
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m) := by
  rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, intScalar_comm (j := j) hr m,
    smul_smul, smul_mul_assoc, one_mul, Int.units_mul_self, one_smul]

/-- The integers with their trivial grading are graded-commutative. -/
theorem intGrading_comm {i j r s : ℤ} (hr : r ∈ GradedModule.trivialGrading ℤ i)
    (_hs : s ∈ GradedModule.trivialGrading ℤ j) : r * s = Int.negOnePow (i * j) • (s * r) := by
  by_cases hi : i = 0
  · subst hi
    simp [mul_comm]
  · obtain rfl := (GradedModule.mem_trivialGrading_of_ne hi).1 hr
    simp

/-- Every family of subgroups of an abelian group is a graded module over the integers with
their trivial grading. -/
theorem gradedSMul_intGrading : SetLike.GradedSMul (GradedModule.trivialGrading ℤ) 𝒜 where
  smul_mem := by
    intro i j r a hr ha
    by_cases hi : i = 0
    · subst hi
      rw [vadd_eq_add, zero_add]
      exact zsmul_mem ha r
    · rw [(GradedModule.mem_trivialGrading_of_ne hi).1 hr, zero_smul]
      exact zero_mem _

end IntegerScalars

section OneGenerator

open FoundationalLemmas.OddGenerator TrivSqZeroExt

attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

/-- The pairing of the coefficients of `ε` in all factors. -/
noncomputable def epsPairing (p : ℕ) : chains ℤ ℤ[ε] ℤ[ε] p →+ ℤ :=
  (chainPairing (TrivSqZeroExt.sndHom ℤ ℤ).toAddMonoidHom
    (TrivSqZeroExt.sndHom ℤ ℤ).toAddMonoidHom p).toAddMonoidHom

/-- The pairing of the scalar coefficient of the first factor with the coefficients of `ε` in the
other factors. -/
noncomputable def scalarPairing (p : ℕ) : chains ℤ ℤ[ε] ℤ[ε] p →+ ℤ :=
  (chainPairing (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap.toAddMonoidHom
    (TrivSqZeroExt.sndHom ℤ ℤ).toAddMonoidHom p).toAddMonoidHom

/-- The pairing of a tensor in the coefficients of `ε`. -/
theorem epsPairing_tmul (p : ℕ) (x : chains ℤ ℤ[ε] ℤ[ε] p) (a : ℤ[ε]) :
    epsPairing (p + 1) (tmul ℤ ℤ[ε] ℤ[ε] p x a) = epsPairing p x * snd a :=
  rfl

/-- The pairing of a tensor with the scalar coefficient first. -/
theorem scalarPairing_tmul (p : ℕ) (x : chains ℤ ℤ[ε] ℤ[ε] p) (a : ℤ[ε]) :
    scalarPairing (p + 1) (tmul ℤ ℤ[ε] ℤ[ε] p x a) = scalarPairing p x * snd a :=
  rfl

/-- The faces other than the last telescope in the pairing: only the ends are left. -/
theorem epsPairing_innerBoundary (p : ℕ) (x : chains ℤ ℤ[ε] ℤ[ε] p) (a : ℤ[ε]) :
    epsPairing p (innerBoundary ℤ ℤ[ε] ℤ[ε] p (tmul ℤ ℤ[ε] ℤ[ε] p x a)) =
      scalarPairing p x * snd a + (-1 : ℤ) ^ p * (epsPairing p x * fst a) := by
  induction p generalizing a with
  | zero =>
    revert x
    intro (m : ℤ[ε])
    show snd (m * a) = fst m * snd a + (-1 : ℤ) ^ 0 * (snd m * fst a)
    simp
  | succ p ih =>
    induction x using chains_induction with
    | zero => simp
    | tmul y b =>
      rw [innerBoundary_succ_tmul, rightMul_succ_tmul, chains_zsmul, map_add, map_zsmul,
        epsPairing_tmul, epsPairing_tmul, epsPairing_tmul, scalarPairing_tmul, ih,
        DualNumber.snd_mul, smul_eq_mul, pow_succ]
      ring
    | add x w hx hw =>
      simp only [map_add, LinearMap.add_apply, hx, hw]
      ring

/-- The pairing of a tensor from the left: the product with the first factor. -/
theorem epsPairing_leftAction (p : ℕ) (c : ℤ[ε]) (x : chains ℤ ℤ[ε] ℤ[ε] p) :
    epsPairing p (leftAction ℤ ℤ[ε] ℤ[ε] p c x) =
      fst c * epsPairing p x + snd c * scalarPairing p x := by
  induction p with
  | zero =>
    revert x
    intro (m : ℤ[ε])
    show snd (c * m) = fst c * snd m + snd c * fst m
    simp
  | succ p ih =>
    induction x using chains_induction with
    | zero => simp
    | tmul y b =>
      rw [leftAction_succ_tmul, epsPairing_tmul, epsPairing_tmul, scalarPairing_tmul, ih]
      ring
    | add x w hx hw =>
      simp only [map_add, hx, hw]
      ring

/-- The pairing with the scalar coefficient first sees only the internal degree `p`. -/
theorem scalarPairing_eq_zero_of_mem_degree (p : ℕ) {n : ℤ} (hn : n ≠ p)
    {x : chains ℤ ℤ[ε] ℤ[ε] p}
    (hx : x ∈ degree ℤ (epsGrading ℤ 1) (epsGrading ℤ 1) p n) : scalarPairing p x = 0 := by
  induction p generalizing n with
  | zero => exact (show fst (x : ℤ[ε]) = 0 from hx.1 (by simpa using hn))
  | succ p ih =>
    induction hx using AddSubgroup.closure_induction with
    | zero => rw [map_zero]
    | add z w _ _ hz hw => rw [map_add, hz, hw, add_zero]
    | neg z _ hz => rw [map_neg, hz, neg_zero]
    | mem z hz =>
      obtain ⟨i, j, rfl, y, hy, a, ha, rfl⟩ := hz
      rw [scalarPairing_tmul]
      rcases eq_or_ne j 1 with rfl | hj
      · rw [ih (by rintro rfl; exact hn (by push_cast; ring)) hy, zero_mul]
      · rw [ha.2 hj, mul_zero]

/-- The pairing vanishes on the relations over the integers. -/
theorem epsPairing_scalarRelations (p : ℕ) {z : chains ℤ ℤ[ε] ℤ[ε] p}
    (hz : z ∈ scalarRelations (epsGrading ℤ 1) (epsGrading ℤ 1) (GradedModule.trivialGrading ℤ) p) :
    epsPairing p z = 0 := by
  induction p with
  | zero => rw [AddSubgroup.mem_bot.1 hz, map_zero]
  | succ p ih =>
    induction hz using AddSubgroup.closure_induction with
    | zero => rw [map_zero]
    | add z w _ _ hz hw => rw [map_add, hz, hw, add_zero]
    | neg z _ hz => rw [map_neg, hz, neg_zero]
    | mem z hz =>
      rcases hz with ⟨y, hy, a, rfl⟩ | ⟨i, j, k, x, -, r, -, a, -, rfl⟩
      · rw [epsPairing_tmul, ih hy, zero_mul]
      · have e : rightMul ℤ ℤ[ε] ℤ[ε] p (tmul ℤ ℤ[ε] ℤ[ε] p x (r • (1 : ℤ[ε]))) = r • x := by
          rw [map_zsmul, map_zsmul]
          refine congrArg (r • ·) ?_
          cases p with
          | zero =>
            revert x
            intro (m : ℤ[ε])
            exact mul_one m
          | succ p => exact rightMul_tmul_one p x
        rw [e, map_sub, epsPairing_tmul, epsPairing_tmul, map_zsmul]
        simp [mul_assoc, mul_left_comm]

/-- Exterior algebra on one generator in degree one: the scalars `x` and `ε` commute up to the
Koszul sign. -/
theorem epsGrading_comm ⦃i j : ℤ⦄ ⦃a b : ℤ[ε]⦄ (ha : a ∈ epsGrading ℤ 1 i)
    (hb : b ∈ epsGrading ℤ 1 j) : a * b = Int.negOnePow (i * j) • (b * a) := by
  by_cases hi : i = 0
  · subst hi
    simp [mul_comm]
  by_cases hj : j = 0
  · subst hj
    simp [mul_comm]
  by_cases hi1 : i = 1
  · by_cases hj1 : j = 1
    · subst hi1 hj1
      rw [mul_eq_zero_of_odd odd_one odd_one ha hb, mul_eq_zero_of_odd odd_one odd_one hb ha,
        smul_zero]
    · simp [eq_zero_of_mem_epsGrading hj hj1 hb]
  · simp [eq_zero_of_mem_epsGrading hi hi1 ha]

attribute [local instance] FoundationalLemmas.OddGenerator.gradedRing

/-- The pairing vanishes on the boundaries: the two ends cancel by the Koszul sign. -/
theorem epsPairing_koszulBoundary (p : ℕ) (z : chains ℤ ℤ[ε] ℤ[ε] (p + 1)) :
    epsPairing p (koszulBoundary (epsGrading ℤ 1) (epsGrading ℤ 1) p z) = 0 := by
  induction z using degree_induction (𝒜 := epsGrading ℤ 1) (ℳ := epsGrading ℤ 1) with
  | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
  | hom n z hz =>
    induction hz using AddSubgroup.closure_induction with
    | zero => simp
    | add z w _ _ hz hw => rw [map_add, map_add, hz, hw, add_zero]
    | neg z _ hz => rw [map_neg, map_neg, hz, neg_zero]
    | mem z hz =>
      obtain ⟨i, j, -, x, hx, a, ha, rfl⟩ := hz
      rw [koszulBoundary_tmul p hx ha, map_add, map_zsmul, epsPairing_innerBoundary,
        epsPairing_leftAction, smul_eq_mul]
      rcases eq_or_ne j 1 with rfl | hj
      · rw [ha.1 one_ne_zero, mul_one]
        rcases eq_or_ne i (p : ℤ) with rfl | hi
        · rcases Nat.even_or_odd p with hp | hp <;>
            simp [pow_succ, hp.neg_one_pow, Int.negOnePow_def] <;> ring
        · rw [scalarPairing_eq_zero_of_mem_degree p hi hx]
          simp
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [ha.2 hj]
          simp [pow_succ]
          ring
        · rw [eq_zero_of_mem_epsGrading hj0 hj ha]
          simp

/-- The pairing vanishes on the boundaries, relations included. -/
theorem epsPairing_eq_zero {p : ℕ} {q : ℤ} {z : chains ℤ ℤ[ε] ℤ[ε] p}
    (hz : z ∈ koszulBoundaries (epsGrading ℤ 1) (epsGrading ℤ 1)
      (GradedModule.trivialGrading ℤ) p q) : epsPairing p z = 0 := by
  obtain ⟨y, ⟨w, -, rfl⟩, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hz
  rw [map_add, epsPairing_scalarRelations p hs, add_zero]
  exact epsPairing_koszulBoundary p w

/-- The chain `ε ⊗ ⋯ ⊗ ε` with `p + 1` factors. -/
noncomputable def epsTensor : (p : ℕ) → chains ℤ ℤ[ε] ℤ[ε] p
  | 0 => (ε : ℤ[ε])
  | p + 1 => tmul ℤ ℤ[ε] ℤ[ε] p (epsTensor p) ε

/-- The chain `ε ⊗ ⋯ ⊗ ε` has internal degree `p + 1`. -/
theorem epsTensor_mem_degree (p : ℕ) :
    epsTensor p ∈ degree ℤ (epsGrading ℤ 1) (epsGrading ℤ 1) p (p + 1) := by
  induction p with
  | zero =>
    show (ε : ℤ[ε]) ∈ epsGrading ℤ 1 _
    simpa using eps_mem_epsGrading (R := ℤ) 1
  | succ p ih =>
    exact tmul_mem_degree_of_eq (R := ℤ) (by push_cast; ring) ih (eps_mem_epsGrading (R := ℤ) 1)

/-- All products of adjacent factors of `ε ⊗ ⋯ ⊗ ε` vanish. -/
theorem innerBoundary_epsTensor (p : ℕ) :
    innerBoundary ℤ ℤ[ε] ℤ[ε] p (epsTensor (p + 1)) = 0 := by
  induction p with
  | zero => exact DualNumber.eps_mul_eps
  | succ p ih =>
    show innerBoundary ℤ ℤ[ε] ℤ[ε] (p + 1) (tmul ℤ ℤ[ε] ℤ[ε] (p + 1) (epsTensor (p + 1)) ε) = 0
    rw [innerBoundary_succ_tmul, chains_zsmul, ih,
      show epsTensor (p + 1) = tmul ℤ ℤ[ε] ℤ[ε] p (epsTensor p) ε from rfl, rightMul_succ_tmul,
      DualNumber.eps_mul_eps]
    simp only [map_zero, zsmul_zero, add_zero]
    rfl

/-- The last face of `ε ⊗ ⋯ ⊗ ε` vanishes. -/
theorem leftAction_eps_epsTensor (p : ℕ) :
    leftAction ℤ ℤ[ε] ℤ[ε] p ε (epsTensor p) = 0 := by
  induction p with
  | zero => exact DualNumber.eps_mul_eps
  | succ p ih =>
    show tmul ℤ ℤ[ε] ℤ[ε] p (leftAction ℤ ℤ[ε] ℤ[ε] p ε (epsTensor p)) ε = 0
    rw [ih]
    simp

/-- The chain `ε ⊗ ⋯ ⊗ ε` with `p + 1` factors is a cycle of internal degree `p + 1`. -/
theorem epsTensor_mem_koszulCycles (p : ℕ) :
    epsTensor p ∈
      koszulCycles (epsGrading ℤ 1) (epsGrading ℤ 1) (GradedModule.trivialGrading ℤ) p (p + 1) := by
  cases p with
  | zero => exact epsTensor_mem_degree 0
  | succ p =>
    refine ⟨epsTensor_mem_degree (p + 1), AddSubgroup.mem_comap.2 ?_⟩
    refine Set.mem_of_eq_of_mem ?_ (AddSubgroup.zero_mem _)
    show koszulBoundary (epsGrading ℤ 1) (epsGrading ℤ 1) p
      (tmul ℤ ℤ[ε] ℤ[ε] p (epsTensor p) ε) = 0
    rw [koszulBoundary_tmul p (epsTensor_mem_degree p) (eps_mem_epsGrading (R := ℤ) 1),
      leftAction_eps_epsTensor]
    show innerBoundary ℤ ℤ[ε] ℤ[ε] p (epsTensor (p + 1)) + _ = 0
    rw [innerBoundary_epsTensor]
    simp

/-- In `HH_{p,p+1}` of the exterior algebra on one generator of degree one the class of
`ε ⊗ ⋯ ⊗ ε` has infinite order, for every `p`. -/
theorem zsmul_classOf_epsTensor_ne_zero
    [SetLike.GradedSMul (GradedModule.trivialGrading ℤ) (epsGrading ℤ 1)]
    [SetLike.GradedSMul (opGrading (epsGrading ℤ 1)) (epsGrading ℤ 1)]
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : ℤ⦄, r ∈ GradedModule.trivialGrading ℤ i →
      s ∈ GradedModule.trivialGrading ℤ j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃a : ℤ[ε]⦄, r ∈ GradedModule.trivialGrading ℤ i →
      a ∈ epsGrading ℤ 1 j → a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃m : ℤ[ε]⦄, r ∈ GradedModule.trivialGrading ℤ i →
      m ∈ epsGrading ℤ 1 j →
      (r • (1 : ℤ[ε])) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : ℤ[ε])) • m))
    (hflat : IsFlatByEquations ℤ ℤ[ε]) (p : ℕ) {n : ℤ} (hn : n ≠ 0) :
    n • classOf (GradedModule.trivialGrading ℤ) (epsGrading ℤ 1) (epsGrading ℤ 1) hR hA hM hflat
      p (p + 1) ⟨_, epsTensor_mem_koszulCycles p⟩ ≠ 0 := by
  intro h
  rw [← map_zsmul] at h
  have hb : n • epsTensor p ∈ koszulBoundaries (epsGrading ℤ 1)
      (epsGrading ℤ 1) (GradedModule.trivialGrading ℤ) p (p + 1) :=
    (QuotientAddGroup.eq_zero_iff (n • (⟨_, epsTensor_mem_koszulCycles p⟩ :
      koszulCycles (epsGrading ℤ 1) (epsGrading ℤ 1) (GradedModule.trivialGrading ℤ) p (p + 1)))).1
          h
  have h1 := epsPairing_eq_zero hb
  have h2 : ∀ k, epsPairing k (epsTensor k) = 1 := by
    intro k
    induction k with
    | zero => exact DualNumber.snd_eps
    | succ k ih =>
      show epsPairing (k + 1) (tmul ℤ ℤ[ε] ℤ[ε] k (epsTensor k) ε) = 1
      rw [epsPairing_tmul, ih, DualNumber.snd_eps, mul_one]
  rw [map_zsmul, h2] at h1
  simp at h1
  exact hn h1

/-- The chain `ε ⊗ ε` is a cycle of degree one and internal degree two. -/
theorem eps_tmul_eps_mem_koszulCycles :
    tmul ℤ ℤ[ε] ℤ[ε] 0 (ε : ℤ[ε]) ε ∈
      koszulCycles (epsGrading ℤ 1) (epsGrading ℤ 1) (GradedModule.trivialGrading ℤ) 1 2 := by
  refine ⟨tmul_mem_degree_of_eq (R := ℤ) (p := 0) (by norm_num) (eps_mem_epsGrading (R := ℤ) 1)
    (eps_mem_epsGrading (R := ℤ) 1), AddSubgroup.mem_bot.2 ?_⟩
  exact koszulBoundary_zero_eq_zero (epsGrading ℤ 1) epsGrading_comm _

/-- In `HH_{1,2}` of the exterior algebra on one generator of degree one the class of `ε ⊗ ε` has
infinite order. -/
theorem zsmul_classOf_eps_eps_ne_zero
    [SetLike.GradedSMul (GradedModule.trivialGrading ℤ) (epsGrading ℤ 1)]
    [SetLike.GradedSMul (opGrading (epsGrading ℤ 1)) (epsGrading ℤ 1)]
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : ℤ⦄, r ∈ GradedModule.trivialGrading ℤ i →
      s ∈ GradedModule.trivialGrading ℤ j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃a : ℤ[ε]⦄, r ∈ GradedModule.trivialGrading ℤ i →
      a ∈ epsGrading ℤ 1 j → a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃m : ℤ[ε]⦄, r ∈ GradedModule.trivialGrading ℤ i →
      m ∈ epsGrading ℤ 1 j →
      (r • (1 : ℤ[ε])) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : ℤ[ε])) • m))
    (hflat : IsFlatByEquations ℤ ℤ[ε]) {n : ℤ} (hn : n ≠ 0) :
    n • classOf (GradedModule.trivialGrading ℤ) (epsGrading ℤ 1) (epsGrading ℤ 1) hR hA hM hflat
      1 2 ⟨_, eps_tmul_eps_mem_koszulCycles⟩ ≠ 0 := by
  exact zsmul_classOf_epsTensor_ne_zero hR hA hM hflat 1 hn

end OneGenerator

end FoundationalLemmas.HochschildKoszul
