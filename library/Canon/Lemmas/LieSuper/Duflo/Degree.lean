import Canon.Lemmas.LieSuper.Coproduct

/-!
# Homogeneous components of the enveloping algebra for a zero bracket

For a Lie superalgebra `g` with zero bracket the enveloping algebra `U(g)` is the symmetric
algebra of the super vector space of `g`, graded by the number of factors.
`LieSuper.UniversalEnveloping.degreeComp g hg n` is the projection on the component of
degree `n`.  The projections are orthogonal idempotents which sum to the identity on every
element, and the coproduct is graded (`comul_degreeComp`).
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-! ### The projections on the homogeneous components -/

section Degree

variable (hg : g.bracket = 0)

/-- The homogeneous component of degree `n` of an element of `U(g)`, for a zero bracket. -/
noncomputable def degreeComp (n : ℕ) : UniversalEnveloping g →ₗ[R] UniversalEnveloping g :=
  byDegree g hg fun m => if m = n then LinearMap.id else 0

/-- The homogeneous component of degree `n` is the coefficient of `X ^ n` in the degree
series. -/
theorem degreeComp_eq_coeff (n : ℕ) (u : UniversalEnveloping g) :
    degreeComp g hg n u = (degreeSeries g hg u).coeff n := by
  rw [degreeComp, byDegree, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  generalize degreeSeries g hg u = q
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coeff_add]
  | monomial m b =>
    rw [lsum_monomial, Polynomial.coeff_monomial]
    split_ifs <;> rfl

/-- The unit is homogeneous of degree zero. -/
theorem degreeComp_one (n : ℕ) :
    degreeComp g hg n (1 : UniversalEnveloping g) = if n = 0 then 1 else 0 := by
  rw [degreeComp_eq_coeff, map_one, Polynomial.coeff_one]

/-- A product with a generator has no component of degree zero. -/
theorem degreeComp_zero_ι_mul (x : L) (u : UniversalEnveloping g) :
    degreeComp g hg 0 (ι g x * u) = 0 := by
  rw [degreeComp_eq_coeff, degreeSeries_ι_mul, Polynomial.mul_coeff_zero,
    Polynomial.coeff_monomial, if_neg one_ne_zero, zero_mul]

/-- Multiplication by a generator raises the degree by one. -/
theorem degreeComp_succ_ι_mul (n : ℕ) (x : L) (u : UniversalEnveloping g) :
    degreeComp g hg (n + 1) (ι g x * u) = ι g x * degreeComp g hg n u := by
  rw [degreeComp_eq_coeff, degreeSeries_ι_mul, Polynomial.coeff_monomial_mul,
    degreeComp_eq_coeff]

/-- The component of degree `n` is homogeneous of degree `n`: its degree series is a
monomial. -/
theorem degreeSeries_degreeComp (n : ℕ) (u : UniversalEnveloping g) :
    degreeSeries g hg (degreeComp g hg n u) = Polynomial.monomial n (degreeComp g hg n u) := by
  induction u using induction_left generalizing n with
  | one =>
    rw [degreeComp_one]
    split_ifs with h
    · rw [h, map_one, Polynomial.monomial_zero_one]
    · rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | smul r a ha =>
    rw [map_smul, map_smul, ha, ← Polynomial.smul_monomial]
  | ι_mul x a ha =>
    rcases n with _ | n
    · rw [degreeComp_zero_ι_mul, map_zero, map_zero]
    · rw [degreeComp_succ_ι_mul, degreeSeries_ι_mul, ha, Polynomial.monomial_mul_monomial,
        add_comm]

/-- The projections on the homogeneous components are orthogonal idempotents. -/
theorem degreeComp_degreeComp (m n : ℕ) (u : UniversalEnveloping g) :
    degreeComp g hg m (degreeComp g hg n u) = if m = n then degreeComp g hg n u else 0 := by
  rw [degreeComp_eq_coeff, degreeSeries_degreeComp, Polynomial.coeff_monomial]
  simp only [eq_comm]

/-- Every element has only finitely many nonzero homogeneous components. -/
theorem exists_degreeComp_eq_zero (u : UniversalEnveloping g) :
    ∃ N : ℕ, ∀ n, N < n → degreeComp g hg n u = 0 :=
  ⟨(degreeSeries g hg u).natDegree, fun n hn => by
    rw [degreeComp_eq_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn]⟩

/-- The sum `Polynomial.lsum f` of the degree series of `u` is the sum of the `f n` on the
homogeneous components of degree `n ≤ N`, if the components of higher degree vanish. -/
theorem lsum_degreeSeries_eq_sum {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → UniversalEnveloping g →ₗ[R] M) (u : UniversalEnveloping g) {N : ℕ}
    (hN : ∀ n, N < n → degreeComp g hg n u = 0) :
    Polynomial.lsum f (degreeSeries g hg u) =
      ∑ n ∈ Finset.range (N + 1), f n (degreeComp g hg n u) := by
  have hdeg : (degreeSeries g hg u).natDegree < N + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [← degreeComp_eq_coeff, hN n hn])
  rw [Polynomial.lsum_apply, Polynomial.sum_over_range' _ (fun n => map_zero (f n)) _ hdeg]
  exact Finset.sum_congr rfl fun n _ => by rw [degreeComp_eq_coeff]

/-- Every element is the sum of its homogeneous components. -/
theorem sum_degreeComp (u : UniversalEnveloping g) {N : ℕ}
    (hN : ∀ n, N < n → degreeComp g hg n u = 0) :
    ∑ n ∈ Finset.range (N + 1), degreeComp g hg n u = u :=
  (lsum_degreeSeries_eq_sum g hg (fun _ => LinearMap.id) u hN).symm.trans
    (LinearMap.congr_fun (byDegree_const hg LinearMap.id) u)

/-- The map that is `f n` on the component of degree `n`, as a finite sum over the components. -/
theorem byDegree_eq_sum {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → UniversalEnveloping g →ₗ[R] M) (u : UniversalEnveloping g) {N : ℕ}
    (hN : ∀ n, N < n → degreeComp g hg n u = 0) :
    byDegree g hg f u = ∑ n ∈ Finset.range (N + 1), f n (degreeComp g hg n u) :=
  lsum_degreeSeries_eq_sum g hg f u hN

/-- The map that is `f n` on the component of degree `n`, on an element of degree `n`. -/
theorem byDegree_degreeComp {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → UniversalEnveloping g →ₗ[R] M) (n : ℕ) (u : UniversalEnveloping g) :
    byDegree g hg f (degreeComp g hg n u) = f n (degreeComp g hg n u) :=
  byDegree_of_degreeSeries hg f (degreeSeries_degreeComp g hg n u)

/-- The component of degree zero is the counit. -/
theorem degreeComp_zero (u : UniversalEnveloping g) :
    degreeComp g hg 0 u = algebraMap R (UniversalEnveloping g) (counit g u) := by
  induction u using induction_left with
  | one => rw [degreeComp_one, if_pos rfl, map_one, map_one]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | smul r a ha => rw [map_smul, ha, map_smul, Algebra.smul_def, smul_eq_mul, map_mul]
  | ι_mul x a _ => rw [degreeComp_zero_ι_mul, map_mul, counit_ι, zero_mul, map_zero]

/-- The component of degree one is the linear part. -/
theorem degreeComp_one_eq (u : UniversalEnveloping g) :
    degreeComp g hg 1 u = ι g (linearPart g hg u) := by
  induction u using induction_left with
  | one => rw [degreeComp_one, if_neg one_ne_zero, linearPart_one, map_zero]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | smul r a ha => rw [map_smul, ha, map_smul, map_smul]
  | ι_mul x a _ =>
    rw [degreeComp_succ_ι_mul g hg 0, degreeComp_zero, linearPart_ι_mul_eq_counit_smul,
      map_smul, ← Algebra.commutes, Algebra.smul_def]

/-- The counit is supported on the component of degree zero. -/
theorem counit_degreeComp (n : ℕ) (u : UniversalEnveloping g) :
    counit g (degreeComp g hg n u) = if n = 0 then counit g u else 0 := by
  have h0 : ∀ w : UniversalEnveloping g, counit g (degreeComp g hg 0 w) = counit g w := by
    intro w
    rw [degreeComp_zero, AlgHom.commutes]
    rfl
  split_ifs with h
  · rw [h, h0]
  · rw [← h0, degreeComp_degreeComp, if_neg (Ne.symm h), map_zero]

/-- The linear part is supported on the component of degree one. -/
theorem linearPart_degreeComp (n : ℕ) (u : UniversalEnveloping g) :
    linearPart g hg (degreeComp g hg n u) = if n = 1 then linearPart g hg u else 0 := by
  have h1 : ∀ w : UniversalEnveloping g,
      linearPart g hg (degreeComp g hg 1 w) = linearPart g hg w := by
    intro w
    rw [degreeComp_one_eq, linearPart_ι]
  split_ifs with h
  · rw [h, h1]
  · rw [← h1, degreeComp_degreeComp, if_neg (Ne.symm h), map_zero]

/-- The projections on the homogeneous components preserve the even and the odd part. -/
theorem degreeComp_mem_part {i : ZMod 2} {u : UniversalEnveloping g} (hu : u ∈ part g i)
    (n : ℕ) : degreeComp g hg n u ∈ part g i := by
  refine part_induction_left (P := fun i u => ∀ n, degreeComp g hg n u ∈ part g i)
    ?_ ?_ ?_ ?_ ?_ hu n
  · intro n
    rw [degreeComp_one]
    split_ifs
    · exact Submodule.subset_span one_mem_partGen
    · exact Submodule.zero_mem _
  · intro i n
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro i a b ha hb n
    rw [map_add]
    exact Submodule.add_mem _ (ha n) (hb n)
  · intro i r a ha n
    rw [map_smul]
    exact Submodule.smul_mem _ r (ha n)
  · intro i j x u hx _ h n
    rcases n with _ | n
    · rw [degreeComp_zero_ι_mul]
      exact Submodule.zero_mem _
    · rw [degreeComp_succ_ι_mul]
      exact part_mul_le _ _ (Submodule.mul_mem_mul (ι_mem_part hx) (h n))

/-- The projections on the homogeneous components commute with the parity automorphism. -/
theorem degreeComp_parityHom (n : ℕ) (u : UniversalEnveloping g) :
    degreeComp g hg n (parityHom g u) = parityHom g (degreeComp g hg n u) := by
  induction u using induction_left_of_mem_part generalizing n with
  | one =>
    rw [map_one, degreeComp_one]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | smul r a ha => rw [map_smul, map_smul, ha, map_smul, map_smul]
  | ι_mul j x hx a ha =>
    rw [map_mul, parityHom_ι hx, smul_mul_assoc, map_smul]
    rcases n with _ | n
    · rw [degreeComp_zero_ι_mul, degreeComp_zero_ι_mul, smul_zero, map_zero]
    · rw [degreeComp_succ_ι_mul, degreeComp_succ_ι_mul, ha, map_mul, parityHom_ι hx,
        smul_mul_assoc]

/-! ### The coproduct is graded -/

/-- The homogeneous components commute with the powers of the parity automorphism. -/
theorem degreeComp_parityHom_pow (n m : ℕ) (u : UniversalEnveloping g) :
    degreeComp g hg n (((parityHom g).toLinearMap ^ m) u) =
      ((parityHom g).toLinearMap ^ m) (degreeComp g hg n u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, degreeComp_parityHom, ih]

/-- Components of a tensor of total degree `n + 1` after left multiplication of the first factor
by an element of `g`: those of total degree `n` before it. -/
theorem sum_map_degreeComp_mulLeft_left (n : ℕ) (y : L)
    (t : UniversalEnveloping g ⊗[R] UniversalEnveloping g) :
    ∑ p ∈ Finset.antidiagonal (n + 1),
        TensorProduct.map (degreeComp g hg p.1) (degreeComp g hg p.2)
          (TensorProduct.map (LinearMap.mulLeft R (ι g y)) LinearMap.id t) =
      ∑ p ∈ Finset.antidiagonal n,
        TensorProduct.map (LinearMap.mulLeft R (ι g y)) LinearMap.id
          (TensorProduct.map (degreeComp g hg p.1) (degreeComp g hg p.2) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Finset.Nat.antidiagonal_succ, degreeComp_zero_ι_mul, degreeComp_succ_ι_mul]
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]

/-- Components of a tensor of total degree `n + 1` after left multiplication of the second
factor by an element of `g` and a power of the parity automorphism on the first factor: those of
total degree `n` before it. -/
theorem sum_map_degreeComp_mulLeft_right (n m : ℕ) (y : L)
    (t : UniversalEnveloping g ⊗[R] UniversalEnveloping g) :
    ∑ p ∈ Finset.antidiagonal (n + 1),
        TensorProduct.map (degreeComp g hg p.1) (degreeComp g hg p.2)
          (TensorProduct.map ((parityHom g).toLinearMap ^ m) (LinearMap.mulLeft R (ι g y)) t) =
      ∑ p ∈ Finset.antidiagonal n,
        TensorProduct.map ((parityHom g).toLinearMap ^ m) (LinearMap.mulLeft R (ι g y))
          (TensorProduct.map (degreeComp g hg p.1) (degreeComp g hg p.2) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Finset.Nat.antidiagonal_succ', degreeComp_zero_ι_mul, degreeComp_succ_ι_mul,
      degreeComp_parityHom_pow]
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]

/-- The coproduct is graded. -/
theorem comul_degreeComp (n : ℕ) (u : UniversalEnveloping g) :
    comul g (degreeComp g hg n u) =
      ∑ p ∈ Finset.antidiagonal n,
        TensorProduct.map (degreeComp g hg p.1) (degreeComp g hg p.2) (comul g u) := by
  induction u using induction_left_of_mem_part generalizing n with
  | one =>
    rw [comul_one]
    simp only [TensorProduct.map_tmul, degreeComp_one]
    cases n with
    | zero => simp [comul_one]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n), map_zero]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.mem_antidiagonal] at hp
      by_cases h : p.1 = 0
      · rw [if_neg (by omega : ¬ p.2 = 0), TensorProduct.tmul_zero]
      · rw [if_neg h, TensorProduct.zero_tmul]
  | add u v hu hv => simp only [map_add, hu, hv, Finset.sum_add_distrib]
  | smul r u hu => simp only [map_smul, hu, Finset.smul_sum]
  | ι_mul j y hy u ih =>
    cases n with
    | zero =>
      have h1 : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
          TensorProduct.map (degreeComp g hg 0) (degreeComp g hg 0)
            (TensorProduct.map (LinearMap.mulLeft R (ι g y)) LinearMap.id t) = 0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [degreeComp_zero_ι_mul]
        | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      have h2 : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
          TensorProduct.map (degreeComp g hg 0) (degreeComp g hg 0)
            (TensorProduct.map ((parityHom g).toLinearMap ^ j.val) (LinearMap.mulLeft R (ι g y))
              t) = 0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [degreeComp_zero_ι_mul]
        | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      rw [degreeComp_zero_ι_mul, map_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        comul_ι_mul hy, map_add, h1, h2, add_zero]
    | succ n =>
      rw [degreeComp_succ_ι_mul, comul_ι_mul hy, comul_ι_mul hy, ih n, map_sum, map_sum]
      simp only [map_add, Finset.sum_add_distrib]
      rw [sum_map_degreeComp_mulLeft_left, sum_map_degreeComp_mulLeft_right]

end Degree

end UniversalEnveloping

end LieSuper
