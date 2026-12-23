import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.Seminormal.JucysMurphyMul

/-!
# The trace of parallel strands that encircle a braid

In the Hecke algebra let `L` be the element `T_m ⋯ T_0 T_0 ⋯ T_m`, in which one further strand goes
once around the first `m + 1`.  The conditional expectation of `L` is the *meridian element*
`HeckeAlgebraB.Induced.meridian z m`: the effect of one unknotted circle around the first `m + 1`
strands.  When `b` is a unit, the trace of an element of the first `m + 1` strands times the braid
in which `k` parallel further strands go around them (`linkingProd m k`) is the trace of the
element times the `k`-th power of the meridian element.

The only computation is `eps_conj`: the conditional expectation of an element conjugated by the
last generator is the conditional expectation one step below.

## Main results

* `HeckeAlgebraB.Induced.meridian_zero`, `HeckeAlgebraB.Induced.meridian_succ`: the recursion for
  the meridian element.
* `HeckeAlgebraB.Induced.trGen_mul_linkingProd`: the trace of the parallel strands.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a : R} {b : Rˣ}

/-- The inverse `b⁻¹ (g - a)` of a generator, with a natural-number index. -/
def genInv (m i : ℕ) : HeckeAlgebraB R a (b : R) (m + 1) :=
  ((b⁻¹ : Rˣ) : R) • (gen m i - a • 1)

/-- An element that commutes with a generator commutes with its inverse. -/
theorem commute_genInv {m i : ℕ} {x : HeckeAlgebraB R a (b : R) (m + 1)}
    (h : Commute x (gen m i)) : Commute x (genInv m i) :=
  (h.sub_right ((Commute.one_right x).smul_right a)).smul_right _

/-- The conditional expectation of the top generator times an element of the smaller algebra,
times the inverse of the top generator, is the conditional expectation one step below. -/
theorem eps_conj (z : R) (m : ℕ) (y : HeckeAlgebraB R a (b : R) (m + 1 + 1)) :
    eps z (m + 1) (gen (m + 1 + 1) (m + 1) * up (m + 1) y * genInv (m + 1 + 1) (m + 1)) =
      up m (eps z m y) := by
  rw [genInv, mul_smul_comm, map_smul, mul_sub, map_sub, eps_sandwich, mul_smul_comm, mul_one,
    map_smul, eps_mul_up, eps_gen, smul_mul_assoc, one_mul, smul_smul, add_sub_cancel_left,
    smul_smul, Units.inv_mul, one_smul]

/-- The element `T_m ⋯ T_0 T_0 ⋯ T_m`, written in the generators with natural-number index. -/
theorem jmMul_succ_eq (m : ℕ) :
    (jmMul a (b : R) (m + 1) : HeckeAlgebraB R a (b : R) (m + 1 + 1)) =
      gen (m + 1) m * up m (jmMul a (b : R) m) * gen (m + 1) m := by
  rw [jmMul_succ, gen_of_lt (Nat.lt_succ_self m)]
  rfl

/-- The element `T_m ⋯ T_0 T_0 ⋯ T_m` commutes with the generators below the top. -/
theorem commute_gen_jmMul : ∀ (m i : ℕ), i < m →
    Commute (gen (m + 1) i : HeckeAlgebraB R a (b : R) (m + 1 + 1)) (jmMul a (b : R) (m + 1))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    rcases Nat.lt_or_ge i m with hi | hi
    · have h1 : Commute (gen (m + 1 + 1) i : HeckeAlgebraB R a (b : R) _)
          (gen (m + 1 + 1) (m + 1)) := gen_comm (by omega) (by omega)
      have h2 : Commute (gen (m + 1 + 1) i : HeckeAlgebraB R a (b : R) _)
          (up (m + 1) (jmMul a (b : R) (m + 1))) := by
        rw [← up_gen (show i < m + 1 by omega)]
        exact (commute_gen_jmMul m i hi).map (up (m + 1))
      rw [jmMul_succ_eq (m + 1)]
      exact (h1.mul_right h2).mul_right h1
    · obtain rfl : i = m := by omega
      have hb := gen_braid (R := R) (a := a) (b := (b : R)) (m := i + 1 + 1) (i := i) (by omega)
      have hc := gen_top_comm_up_up (R := R) (a := a) (b := (b : R)) i (jmMul a (b : R) i)
      rw [jmMul_succ_eq (i + 1), jmMul_succ_eq i, map_mul (up (i + 1)), map_mul (up (i + 1)),
        up_gen (show i < i + 1 by omega)]
      generalize up (i + 1) (up i (jmMul a (b : R) i)) = J at hc ⊢
      generalize (gen (i + 1 + 1) i : HeckeAlgebraB R a (b : R) _) = p at hb ⊢
      generalize (gen (i + 1 + 1) (i + 1) : HeckeAlgebraB R a (b : R) _) = g at hb hc ⊢
      calc p * (g * (p * J * p) * g) = (p * g * p) * J * p * g := by simp only [mul_assoc]
        _ = g * p * (g * J) * p * g := by rw [hb]; simp only [mul_assoc]
        _ = g * p * J * (g * p * g) := by rw [hc]; simp only [mul_assoc]
        _ = g * p * J * (p * g * p) := by rw [hb]
        _ = g * (p * J * p) * g * p := by simp only [mul_assoc]

/-- An element that commutes with all the generators of the algebra commutes with all its
elements. -/
theorem commute_of_forall_gen {m : ℕ} {A : Type*} [Ring A] [Algebra R A]
    (f : HeckeAlgebraB R a (b : R) (m + 1) →ₐ[R] A) {y : A}
    (h : ∀ i, i < m → Commute (f (gen m i)) y) (x : HeckeAlgebraB R a (b : R) (m + 1)) :
    Commute (f x) y := by
  induction x using induction_gen with
  | h1 => rw [map_one]; exact Commute.one_left y
  | hadd u v hu hv => rw [map_add]; exact hu.add_left hv
  | hsmul r u hu => rw [map_smul]; exact hu.smul_left r
  | hmul i hi u hu => rw [map_mul]; exact (h i hi).mul_left hu

/-- The smaller algebra commutes with `T_m ⋯ T_0 T_0 ⋯ T_m`. -/
theorem commute_up_jmMul (m : ℕ) (x : HeckeAlgebraB R a (b : R) (m + 1)) :
    Commute (up m x) (jmMul a (b : R) (m + 1)) :=
  commute_of_forall_gen (up m) (fun i hi => by
    rw [up_gen hi]
    exact commute_gen_jmMul m i hi) x

/-- The meridian element: the conditional expectation of `T_m ⋯ T_0 T_0 ⋯ T_m`, the effect of a
circle around the first `m + 1` strands. -/
noncomputable def meridian (z : R) (m : ℕ) : HeckeAlgebraB R a (b : R) (m + 1) :=
  eps z m (jmMul a (b : R) (m + 1))

/-- The meridian element on one strand is the scalar `a z + b`. -/
theorem meridian_zero (z : R) :
    (meridian z 0 : HeckeAlgebraB R a (b : R) (0 + 1)) = (a * z + b) • 1 := by
  rw [meridian, jmMul_succ_eq 0, eps_sandwich_zero, jmMul_zero]

/-- The recursion for the meridian element: `a z` times the multiplicative Jucys–Murphy element of
the last strand plus `b` times the meridian element one step below. -/
theorem meridian_succ (z : R) (m : ℕ) :
    (meridian z (m + 1) : HeckeAlgebraB R a (b : R) (m + 1 + 1)) =
      (a * z) • jmMul a (b : R) (m + 1) + (b : R) • up m (meridian z m) := by
  rw [meridian, meridian, jmMul_succ_eq (m + 1), eps_sandwich]

/-- The tower map from the first `m + 1` strands to `m + k + 1` strands. -/
def upIter (m : ℕ) : (k : ℕ) →
    HeckeAlgebraB R a (b : R) (m + 1) →ₐ[R] HeckeAlgebraB R a (b : R) (m + k + 1)
  | 0 => AlgHom.id R _
  | k + 1 => (up (m + k)).comp (upIter m k)

/-- The iterated tower map sends a generator to the generator with the same index. -/
theorem upIter_gen {m i : ℕ} (hi : i < m) : ∀ k,
    upIter m k (gen m i : HeckeAlgebraB R a (b : R) (m + 1)) = gen (m + k) i
  | 0 => rfl
  | k + 1 => by
    show up (m + k) (upIter m k (gen m i)) = _
    rw [upIter_gen hi k, up_gen (show i < m + k by omega)]
    rfl

/-- The iterated tower map is the tower map `incl`. -/
theorem upIter_eq_incl (m : ℕ) : ∀ (k : ℕ) (x : HeckeAlgebraB R a (b : R) (m + 1)),
    upIter m k x = incl a (b : R) (by omega) x
  | 0, x => (incl_refl_apply a (b : R) (m + 1) x).symm
  | k + 1, x => by
    show up (m + k) (upIter m k x) = _
    rw [upIter_eq_incl m k x, up, incl_incl]

/-- The braid in which strand number `m + k + 1` (counted from `0`) goes once around the strands
`0, …, m`, passing the strands between on one side: the conjugate of `T_m ⋯ T_0 T_0 ⋯ T_m` by
`T_(m+k) ⋯ T_(m+1)`. -/
noncomputable def encircling (m : ℕ) : (k : ℕ) → HeckeAlgebraB R a (b : R) (m + k + 1 + 1)
  | 0 => jmMul a (b : R) (m + 1)
  | k + 1 => gen (m + k + 1 + 1) (m + k + 1) * up (m + k + 1) (encircling m k) *
      genInv (m + k + 1 + 1) (m + k + 1)

/-- The braid in which `k` parallel strands go once around the first `m + 1` strands. -/
noncomputable def linkingProd (m : ℕ) : (k : ℕ) → HeckeAlgebraB R a (b : R) (m + k + 1)
  | 0 => 1
  | k + 1 => up (m + k) (linkingProd m k) * encircling m k

/-- The conditional expectation of each encircling braid is the meridian element. -/
theorem eps_encircling (z : R) (m : ℕ) : ∀ k,
    eps z (m + k) (encircling m k : HeckeAlgebraB R a (b : R) (m + k + 1 + 1)) =
      upIter m k (meridian z m)
  | 0 => rfl
  | k + 1 => by
    show eps z (m + k + 1) _ = _
    rw [encircling, eps_conj, eps_encircling z m k]
    rfl

/-- The first `m + 1` strands commute with the encircling braids. -/
theorem commute_upIter_encircling (m : ℕ) : ∀ (k : ℕ) (x : HeckeAlgebraB R a (b : R) (m + 1)),
    Commute (upIter m (k + 1) x) (encircling m k)
  | 0, x => commute_up_jmMul m x
  | k + 1, x => by
    have hg : Commute (upIter m (k + 1 + 1) x)
        (gen (m + k + 1 + 1) (m + k + 1) : HeckeAlgebraB R a (b : R) _) :=
      commute_of_forall_gen (upIter m (k + 1 + 1)) (fun i hi => by
        rw [upIter_gen hi]
        exact gen_comm (by omega) (by omega)) x
    exact (hg.mul_right ((commute_upIter_encircling m k x).map (up (m + k + 1)))).mul_right
      (commute_genInv hg)

/-- The first `m + 1` strands commute with the linking braid. -/
theorem commute_upIter_linkingProd (m : ℕ) : ∀ (k : ℕ) (x : HeckeAlgebraB R a (b : R) (m + 1)),
    Commute (upIter m k x) (linkingProd m k)
  | 0, _ => Commute.one_right _
  | k + 1, x => ((commute_upIter_linkingProd m k x).map (up (m + k))).mul_right
      (commute_upIter_encircling m k x)

/-- **Parallel strands around a braid.** The trace of an element on the first `m + 1` strands times
the braid in which `k` parallel strands go once around them is the trace of the element times the
`k`-th power of the meridian element. -/
theorem trGen_mul_linkingProd (z : R) (m : ℕ) : ∀ (k : ℕ) (x : HeckeAlgebraB R a (b : R) (m + 1)),
    trGen z (m + k) (upIter m k x * linkingProd m k) = trGen z m (x * meridian z m ^ k)
  | 0, x => by
    rw [pow_zero, linkingProd, mul_one, mul_one]
    rfl
  | k + 1, x => by
    have e : upIter m (k + 1) x * linkingProd m (k + 1) =
        up (m + k) (upIter m k x * linkingProd m k) *
          (encircling m k : HeckeAlgebraB R a (b : R) (m + k + 1 + 1)) := by
      show up (m + k) (upIter m k x) * (up (m + k) (linkingProd m k) * encircling m k) = _
      rw [map_mul (up (m + k)), mul_assoc]
    show trGen z (m + k + 1) _ = _
    rw [e, trGen_succ, eps_up_mul, eps_encircling, mul_assoc,
      ← (commute_upIter_linkingProd m k (meridian z m)).eq, ← mul_assoc, ← map_mul,
      trGen_mul_linkingProd z m k (x * meridian z m), mul_assoc, ← pow_succ']

end Induced

end HeckeAlgebraB
