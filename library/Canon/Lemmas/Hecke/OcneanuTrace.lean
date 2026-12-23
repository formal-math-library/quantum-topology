import Canon.Lemmas.Hecke.ConditionalExpectation

/-!
# The Ocneanu trace on the tower of Hecke algebras

For every commutative ring `R`, parameters `a b : R` of the quadratic relation and `z : R`, there
is exactly one family of linear maps `tr n : HeckeAlgebraB R a b n → R` that is compatible with the
tower maps, normalised by `tr n 1 = 1`, and satisfies `tr (x * y) = tr (y * x)` and the Markov
property `tr (x * T_last * y) = z * tr (x * y)` for `x`, `y` from the previous algebra.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- The top generator commutes with the image of the algebra two steps below. -/
theorem gen_top_comm_up_up (m : ℕ) (x : HeckeAlgebraB R a b (m + 1)) :
    gen (m + 1 + 1) (m + 1) * up (m + 1) (up m x) =
      up (m + 1) (up m x) * gen (m + 1 + 1) (m + 1) := by
  induction x using induction_gen with
  | h1 => simp
  | hadd x y hx hy => simp [mul_add, add_mul, hx, hy]
  | hsmul r x hx => simp [hx]
  | hmul i hi x hx =>
    rw [map_mul, map_mul, up_gen hi, up_gen (by omega), ← mul_assoc,
      ← gen_comm (by omega) (by omega), mul_assoc, hx, mul_assoc]

/-- The conditional expectation of an element of the smaller algebra sandwiched between two top
generators, above the bottom level. -/
theorem eps_sandwich (z : R) (m : ℕ) (y : HeckeAlgebraB R a b (m + 1 + 1)) :
    eps z (m + 1) (gen (m + 1 + 1) (m + 1) * up (m + 1) y * gen (m + 1 + 1) (m + 1)) =
      (a * z) • y + b • up m (eps z m y) := by
  induction y using induction_up with
  | hup x =>
    rw [gen_top_comm_up_up, mul_assoc, gen_sq (by omega), eps_up_mul, map_add, map_smul, map_smul,
      eps_gen, eps_one, eps_up, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
      smul_smul]
  | hmid x x' =>
    have h1 : gen (m + 1 + 1) (m + 1) * up (m + 1) (up m x * gen (m + 1) m * up m x') *
        gen (m + 1 + 1) (m + 1) =
        up (m + 1) (up m x * gen (m + 1) m) * gen (m + 1 + 1) (m + 1) *
          up (m + 1) (gen (m + 1) m * up m x') := by
      simp only [map_mul, up_gen (Nat.lt_succ_self m)]
      have hb := gen_braid (R := R) (a := a) (b := b) (m := m + 1 + 1) (i := m) (by omega)
      calc gen (m + 1 + 1) (m + 1) * (up (m + 1) (up m x) * gen (m + 1 + 1) m *
            up (m + 1) (up m x')) * gen (m + 1 + 1) (m + 1)
          = (gen (m + 1 + 1) (m + 1) * up (m + 1) (up m x)) * gen (m + 1 + 1) m *
            (up (m + 1) (up m x') * gen (m + 1 + 1) (m + 1)) := by simp only [mul_assoc]
        _ = up (m + 1) (up m x) * (gen (m + 1 + 1) (m + 1) * gen (m + 1 + 1) m *
            gen (m + 1 + 1) (m + 1)) * up (m + 1) (up m x') := by
          rw [gen_top_comm_up_up, ← gen_top_comm_up_up m x']
          simp only [mul_assoc]
        _ = up (m + 1) (up m x) * gen (m + 1 + 1) m * gen (m + 1 + 1) (m + 1) *
            (gen (m + 1 + 1) m * up (m + 1) (up m x')) := by
          rw [← hb]
          simp only [mul_assoc]
    rw [h1, eps_mid, eps_mid, map_smul, map_mul]
    have h2 : up m x * gen (m + 1) m * (gen (m + 1) m * up m x') =
        a • (up m x * gen (m + 1) m * up m x') + b • (up m x * up m x') := by
      rw [mul_assoc, ← mul_assoc (gen (m + 1) m), gen_sq (Nat.lt_succ_self m), add_mul, mul_add,
        smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, ← mul_assoc]
    rw [h2, smul_add, smul_smul, smul_smul, smul_smul, mul_comm z a, mul_comm z b]
  | hadd x y hx hy =>
    rw [map_add, mul_add, add_mul, map_add, hx, hy, map_add, map_add, smul_add, smul_add]
    abel

/-- The conditional expectation of a scalar sandwiched between two generators, at the bottom
level. -/
theorem eps_sandwich_zero (z : R) (y : HeckeAlgebraB R a b (0 + 1)) :
    eps z 0 (gen (0 + 1) 0 * up 0 y * gen (0 + 1) 0) = (a * z + b) • y := by
  obtain ⟨r, rfl⟩ := eq_algebraMap_of_one_strand y
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, smul_mul_assoc, gen_sq (Nat.lt_succ_self 0), map_smul, map_add,
    map_smul, map_smul, eps_gen, eps_one, smul_smul, ← add_smul, smul_smul, mul_comm, mul_smul]

/-- The augmentation of the Hecke algebra on at most one strand, which has no generators. -/
def aug (n : ℕ) (hn : n ≤ 1) : HeckeAlgebraB R a b n →ₐ[R] R :=
  lift a b (fun i => absurd i.2 (by omega)) (fun i => absurd i.2 (by omega))
    (fun i => absurd i.2 (by omega)) (fun i => absurd i.2 (by omega))

/-- The trace on the Hecke algebra with `m` generators, with parameter `z`: the augmentation for
`m = 0`, and the composite with the conditional expectation above. -/
def trGen (z : R) : (m : ℕ) → HeckeAlgebraB R a b (m + 1) →ₗ[R] R
  | 0 => (aug 1 (le_refl 1)).toLinearMap
  | m + 1 => (trGen z m).comp (eps z m)

/-- The trace one level up is the trace of the conditional expectation. -/
theorem trGen_succ (z : R) (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1)) :
    trGen z (m + 1) u = trGen z m (eps z m u) := rfl

/-- The trace is compatible with the tower maps. -/
theorem trGen_up (z : R) (m : ℕ) (x : HeckeAlgebraB R a b (m + 1)) :
    trGen z (m + 1) (up m x) = trGen z m x := by
  rw [trGen_succ, eps_up]

/-- The trace of `1` is `1`. -/
theorem trGen_one (z : R) (m : ℕ) : trGen z m (1 : HeckeAlgebraB R a b (m + 1)) = 1 := by
  induction m with
  | zero => exact map_one (aug 1 (le_refl 1))
  | succ m ih => rw [trGen_succ, eps_one, ih]

/-- The Markov property: the trace of a product through the top generator. -/
theorem trGen_mid (z : R) (m : ℕ) (x y : HeckeAlgebraB R a b (m + 1)) :
    trGen z (m + 1) (up m x * gen (m + 1) m * up m y) = z * trGen z m (x * y) := by
  rw [trGen_succ, eps_mid, map_smul, smul_eq_mul]

/-- The trace property `tr (x * y) = tr (y * x)`. -/
theorem trGen_comm (z : R) (m : ℕ) (x y : HeckeAlgebraB R a b (m + 1)) :
    trGen z m (x * y) = trGen z m (y * x) := by
  induction m with
  | zero =>
    show aug 1 (le_refl 1) (x * y) = aug 1 (le_refl 1) (y * x)
    rw [map_mul, map_mul, mul_comm]
  | succ m ih =>
    -- the top generator
    have hB : ∀ u : HeckeAlgebraB R a b (m + 1 + 1),
        trGen z (m + 1) (gen (m + 1) m * u) = trGen z (m + 1) (u * gen (m + 1) m) := by
      intro u
      induction u using induction_up with
      | hup y =>
        have h1 := trGen_mid z m 1 y
        have h2 := trGen_mid z m y 1
        rw [map_one, one_mul, one_mul] at h1
        rw [map_one, mul_one, mul_one] at h2
        rw [h1, h2]
      | hmid y y' =>
        have h1 : trGen z (m + 1) (gen (m + 1) m * (up m y * gen (m + 1) m * up m y')) =
            trGen z m (eps z m (gen (m + 1) m * up m y * gen (m + 1) m) * y') := by
          rw [trGen_succ, ← eps_mul_up]
          simp only [mul_assoc]
        have h2 : trGen z (m + 1) (up m y * gen (m + 1) m * up m y' * gen (m + 1) m) =
            trGen z m (y * eps z m (gen (m + 1) m * up m y' * gen (m + 1) m)) := by
          rw [trGen_succ, ← eps_up_mul]
          simp only [mul_assoc]
        rw [h1, h2]
        cases m with
        | zero =>
          rw [eps_sandwich_zero, eps_sandwich_zero, smul_mul_assoc, mul_smul_comm]
        | succ k =>
          have e1 : trGen z (k + 1) (up k (eps z k y) * y') =
              trGen z k (eps z k y * eps z k y') := by
            rw [trGen_succ, eps_up_mul]
          have e2 : trGen z (k + 1) (y * up k (eps z k y')) =
              trGen z k (eps z k y * eps z k y') := by
            rw [trGen_succ, eps_mul_up]
          rw [eps_sandwich, eps_sandwich, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
            mul_smul_comm, mul_smul_comm, map_add, map_add]
          simp only [map_smul]
          rw [e1, e2]
      | hadd u v hu hv => rw [mul_add, add_mul, map_add, map_add, hu, hv]
    -- elements of the smaller algebra
    have hA : ∀ (w : HeckeAlgebraB R a b (m + 1)) (u : HeckeAlgebraB R a b (m + 1 + 1)),
        trGen z (m + 1) (up m w * u) = trGen z (m + 1) (u * up m w) := by
      intro w u
      rw [trGen_succ, trGen_succ, eps_up_mul, eps_mul_up, ih]
    -- all elements
    suffices h : ∀ u : HeckeAlgebraB R a b (m + 1 + 1),
        trGen z (m + 1) (x * u) = trGen z (m + 1) (u * x) from h y
    induction x using induction_gen with
    | h1 => intro u; rw [one_mul, mul_one]
    | hadd x x' hx hx' => intro u; rw [add_mul, mul_add, map_add, map_add, hx, hx']
    | hsmul r x hx => intro u; rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hx]
    | hmul i hi x hx =>
      intro u
      have hg : ∀ v : HeckeAlgebraB R a b (m + 1 + 1),
          trGen z (m + 1) (gen (m + 1) i * v) = trGen z (m + 1) (v * gen (m + 1) i) := by
        intro v
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
        · exact hB v
        · rw [← up_gen hi']
          exact hA _ v
      rw [mul_assoc, hg, mul_assoc, hx, mul_assoc]

/-- The family of traces on all levels of the tower: the augmentation on zero strands and
`trGen z m` on `m + 1` strands. -/
def family (z : R) : (n : ℕ) → HeckeAlgebraB R a b n →ₗ[R] R
  | 0 => (aug 0 (Nat.zero_le 1)).toLinearMap
  | m + 1 => trGen z m

/-- The Hecke algebra on at most one strand consists of scalars. -/
theorem eq_algebraMap_of_le_one {n : ℕ} (hn : n ≤ 1) (x : HeckeAlgebraB R a b n) :
    ∃ r : R, x = algebraMap R _ r := by
  induction x using induction_left with
  | h1 => exact ⟨1, (map_one _).symm⟩
  | hadd x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, (map_add _ r s).symm⟩
  | hsmul r x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨r * s, by rw [map_mul, Algebra.smul_def]⟩
  | hmul i x hx => exact absurd i.2 (by omega)

/-- The family is normalised. -/
theorem family_one (z : R) (n : ℕ) : family z n (1 : HeckeAlgebraB R a b n) = 1 := by
  cases n with
  | zero => exact map_one (aug 0 (Nat.zero_le 1))
  | succ m => exact trGen_one z m

/-- The family is compatible with the tower maps. -/
theorem family_incl (z : R) (n : ℕ) (x : HeckeAlgebraB R a b n) :
    family z (n + 1) (incl a b (Nat.le_succ n) x) = family z n x := by
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_le_one (Nat.zero_le 1) x
    rw [AlgHom.commutes]
    show aug 1 (le_refl 1) (algebraMap R _ r) = aug 0 (Nat.zero_le 1) (algebraMap R _ r)
    rw [AlgHom.commutes, AlgHom.commutes]
  | succ m => exact trGen_up z m x

/-- Each map of the family is a trace. -/
theorem family_comm (z : R) (n : ℕ) (x y : HeckeAlgebraB R a b n) :
    family z n (x * y) = family z n (y * x) := by
  cases n with
  | zero =>
    show aug 0 (Nat.zero_le 1) (x * y) = aug 0 (Nat.zero_le 1) (y * x)
    rw [map_mul, map_mul, mul_comm]
  | succ m => exact trGen_comm z m x y

/-- The Markov property of the family, in two-sided form. -/
theorem family_mid (z : R) (n : ℕ) (x y : HeckeAlgebraB R a b (n + 1)) :
    family z (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n) *
      incl a b (Nat.le_succ (n + 1)) y) = z * family z (n + 1) (x * y) := by
  have := trGen_mid z n x y
  rw [gen_of_lt (Nat.lt_succ_self n)] at this
  exact this

end Induced

/-- **Existence of the Ocneanu trace.**  For parameters `a`, `b` of the quadratic relation and
any `z` in a commutative ring `R` there is a family of linear maps `tr n` on the Hecke algebras
`HeckeAlgebraB R a b n` that is normalised, compatible with the tower maps, a trace on every
level, and satisfies the Markov property `tr (x * T_last * y) = z * tr (x * y)` for `x`, `y`
coming from the previous level. -/
theorem exists_ocneanu_family {R : Type*} [CommRing R] (a b z : R) :
    ∃ tr : ∀ n, HeckeAlgebraB R a b n →ₗ[R] R,
      (∀ n, tr n 1 = 1) ∧
      (∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x) ∧
      (∀ n (x y : HeckeAlgebraB R a b n), tr n (x * y) = tr n (y * x)) ∧
      (∀ n (x y : HeckeAlgebraB R a b (n + 1)),
        tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n) *
          incl a b (Nat.le_succ (n + 1)) y) = z * tr (n + 1) (x * y)) :=
  ⟨Induced.family z, Induced.family_one z, Induced.family_incl z, Induced.family_comm z,
    Induced.family_mid z⟩

/-- **Uniqueness of the Ocneanu trace.**  A family of linear maps on the tower of Hecke algebras
that is normalised, compatible with the tower maps and satisfies the two-sided Markov property
with parameter `z` is determined by these properties. -/
theorem ocneanu_family_unique {R : Type*} [CommRing R] (a b z : R)
    (tr tr' : ∀ n, HeckeAlgebraB R a b n →ₗ[R] R)
    (h1 : ∀ n, tr n 1 = 1) (h1' : ∀ n, tr' n 1 = 1)
    (hi : ∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x)
    (hi' : ∀ n (x : HeckeAlgebraB R a b n), tr' (n + 1) (incl a b (Nat.le_succ n) x) = tr' n x)
    (hm : ∀ n (x y : HeckeAlgebraB R a b (n + 1)),
      tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n) *
        incl a b (Nat.le_succ (n + 1)) y) = z * tr (n + 1) (x * y))
    (hm' : ∀ n (x y : HeckeAlgebraB R a b (n + 1)),
      tr' (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n) *
        incl a b (Nat.le_succ (n + 1)) y) = z * tr' (n + 1) (x * y)) : tr = tr' := by
  funext n
  have hs : ∀ n, n ≤ 1 → tr n = tr' n := by
    intro n hn
    ext x
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one hn x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, h1']
  induction n with
  | zero => exact hs 0 (Nat.zero_le 1)
  | succ n ih =>
    cases n with
    | zero => exact hs 1 (le_refl 1)
    | succ m =>
      ext u
      induction u using Induced.induction_up with
      | hup x => exact (hi (m + 1) x).trans ((congrArg (fun f => f x) ih).trans (hi' (m + 1) x).symm)
      | hmid x y =>
        have e := hm m x y
        have e' := hm' m x y
        rw [Induced.gen_of_lt (Nat.lt_succ_self m)]
        exact e.trans ((congrArg (fun f => z * f (x * y)) ih).trans e'.symm)
      | hadd x y hx hy => rw [map_add, map_add, hx, hy]

end HeckeAlgebraB
