/-
The scalar of Kuperberg's rule for the Taft algebras.
-/
import Canon.Lemmas.Checks.Hopf.TaftIntegral
import Canon.Lemmas.Kuperberg.ObjectBridge
import Canon.Lemmas.Kuperberg.ReversalMove
import Canon.Lemmas.FurtherProofs.KuperbergExponent.CrossingScalar
import Canon.Published.Hopf.TaftAlgebra

/-!
# The scalar of a Taft algebra

Kuperberg's scalar `q = α(a)` of a Hopf algebra is the value of its dual phase element at its phase
element. For the Taft algebra of a primitive root of unity `ζ` it is `ζ`: the square of the antipode
multiplies the right integral `xⁿ⁻¹ (1 + g + ⋯ + gⁿ⁻¹)` by `q`.

## Main results

* `FurtherProofs.KuperbergExponent.finite_taftHopfAlgebra`: the Taft algebra is
  finite-dimensional.
* `FurtherProofs.KuperbergExponent.dualPhase_phaseElement_taft`,
  `FurtherProofs.KuperbergExponent.qPow_taft`: the scalar of a Taft algebra.
-/

open AdditionalLemmas.Hennings CategoryTheory Finset HopfAlgebra Kuperberg MonoidalCategory
open Published.Taft

universe u

noncomputable section

namespace FurtherProofs.KuperbergExponent

variable {k : Type u} [Field k] {ζ : k} {n : ℕ}

/-- The shift of `kⁿ` to the next coordinate. -/
def shift (k : Type u) [Field k] (n : ℕ) : Module.End k (Fin n → k) where
  toFun v i := if h : 0 < (i : ℕ) then v ⟨i - 1, by omega⟩ else 0
  map_add' v w := funext fun i => by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := funext fun i => by
    simp only [Pi.smul_apply]
    split_ifs <;> simp

/-- The powers of the shift. -/
theorem shift_pow_apply (m : ℕ) (v : Fin n → k) (i : Fin n) :
    (shift k n ^ m) v i = if h : m ≤ (i : ℕ) then v ⟨i - m, by omega⟩ else 0 := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    show (if h : 0 < (i : ℕ) then (shift k n ^ m) v ⟨i - 1, by omega⟩ else 0) = _
    by_cases h : m + 1 ≤ (i : ℕ)
    · rw [dif_pos (by omega), ih, dif_pos (by simp; omega), dif_pos h]
      congr 2
      simp
      omega
    · rw [dif_neg h]
      by_cases h' : 0 < (i : ℕ)
      · rw [dif_pos h', ih, dif_neg (by simp; omega)]
      · rw [dif_neg h']

variable [NeZero n] (hζ : IsPrimitiveRoot ζ n)

include hζ in
/-- The right integral of the Taft algebra is not zero. -/
theorem rightIntegral_ne_zero : rightIntegral ζ n ≠ 0 := by
  -- the representation on `kⁿ` in which `x` is the shift
  let G : Module.End k (Fin n → k) := LinearMap.pi fun i => ζ ^ (i : ℕ) • LinearMap.proj i
  have hG : ∀ m v i, (G ^ m) v i = (ζ ^ (i : ℕ)) ^ m * v i := fun m v i => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      show ζ ^ (i : ℕ) * (G ^ m) v i = _
      rw [ih]
      ring
  let ρ : TaftAlgebra k ζ n →ₐ[k] Module.End k (Fin n → k) := lift G (shift k n)
    (LinearMap.ext fun v => funext fun i => by
      rw [hG, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul]
      rfl)
    (LinearMap.ext fun v => funext fun i => by
      rw [shift_pow_apply, dif_neg (by omega)]
      rfl)
    (LinearMap.ext fun v => funext fun i => by
      show ζ ^ (i : ℕ) * (if h : 0 < (i : ℕ) then v ⟨i - 1, _⟩ else 0) =
        ζ * if h : 0 < (i : ℕ) then ζ ^ ((i : ℕ) - 1) * v ⟨i - 1, _⟩ else 0
      split_ifs with h
      · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
      · simp)
  intro h
  have h1 := congrArg (fun a => ρ a (Pi.single 0 1) ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩) h
  simp only [rightIntegral, map_mul, map_pow, map_sum, map_zero, ρ, lift_g, lift_x,
    Module.End.mul_apply, shift_pow_apply, le_refl, dite_true, tsub_self, LinearMap.sum_apply,
    Finset.sum_apply, hG, LinearMap.zero_apply, Pi.zero_apply] at h1
  have := hζ.neZero'
  refine NeZero.ne (n : k) (Eq.trans ?_ h1)
  simp

/-- The Taft Hopf algebra is finite-dimensional. -/
theorem finite_taftHopfAlgebra : Module.Finite k (taftHopfAlgebra hζ) := by
  let S : Submodule k (TaftAlgebra k ζ n) := Submodule.span k
    (Set.range fun p : Fin n × Fin n => x ζ n ^ (p.1 : ℕ) * g ζ n ^ (p.2 : ℕ))
  have h1 (i j : ℕ) : x ζ n ^ i * g ζ n ^ j ∈ S := by
    rw [pow_eq_pow_mod j (g_pow ζ n)]
    rcases Nat.lt_or_ge i n with hi | hi
    · exact Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j % n, Nat.mod_lt _ (NeZero.pos n)⟩), rfl⟩
    · rw [pow_eq_zero_of_le hi (x_pow ζ n), zero_mul]
      exact zero_mem _
  have h2 (a : TaftAlgebra k ζ n) (ha : ∀ i j : ℕ, a * (x ζ n ^ i * g ζ n ^ j) ∈ S) :
      ∀ b ∈ S, a * b ∈ S := fun b hb => by
    have h : S ≤ S.comap (LinearMap.mulLeft k a) := Submodule.span_le.2 (by
      rintro _ ⟨p, rfl⟩
      exact ha _ _)
    exact h hb
  have h3 (a : TaftAlgebra k ζ n) : ∀ b ∈ S, a * b ∈ S := by
    induction a using induction_on with
    | algebraMap c => exact fun b hb => by simpa [Algebra.smul_def] using S.smul_mem c hb
    | g =>
      refine h2 _ fun i j => ?_
      rw [← mul_assoc, QOscillator.mul_pow_of_mul_eq_smul (g_mul_x ζ n), smul_mul_assoc, mul_assoc,
        ← pow_succ']
      exact S.smul_mem _ (h1 _ _)
    | x =>
      refine h2 _ fun i j => ?_
      rw [← mul_assoc, ← pow_succ']
      exact h1 _ _
    | add a b ha hb => exact fun c hc => by rw [add_mul]; exact S.add_mem (ha c hc) (hb c hc)
    | mul a b ha hb => exact fun c hc => by rw [mul_assoc]; exact ha _ (hb c hc)
  have h4 : S = ⊤ := eq_top_iff.2 fun a _ => by simpa using h3 a 1 (by simpa using h1 0 0)
  exact ⟨h4 ▸ Submodule.fg_span (Set.finite_range _)⟩

/-- The scalar `q` of the Taft algebra of the root of unity `ζ` is `ζ`. -/
theorem dualPhase_phaseElement_taft [Module.Finite k (taftHopfAlgebra hζ)]
    (P : IntegralPair k (taftHopfAlgebra hζ)) : dualPhase P (phaseElement P) = ζ := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
  -- the square of the antipode
  let φ : TaftAlgebra k ζ n →ₐ[k] TaftAlgebra k ζ n :=
    lift (g ζ n) (ζ⁻¹ • x ζ n) (g_pow ζ n) (by rw [smul_pow, x_pow, smul_zero])
      (by rw [mul_smul_comm, g_mul_x, smul_mul_assoc, smul_comm])
  have hg : (g ζ n ^ (n - 1)) ^ (n - 1) = g ζ n := by
    calc (g ζ n ^ (n - 1)) ^ (n - 1)
        = (g ζ n ^ (n - 1)) ^ (n - 1) * (g ζ n ^ (n - 1) * g ζ n) := by rw [g_pow_mul_g, mul_one]
      _ = g ζ n := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_one_add_one (NeZero.ne n), ← pow_mul, mul_comm,
            pow_mul, g_pow, one_pow, one_mul]
  have hφ (a : TaftAlgebra k ζ n) : (antipode (antipode a).unop).unop = φ a := by
    induction a using induction_on with
    | algebraMap c => simp
    | g => simp [φ, hg]
    | x =>
      have h1 : x ζ n * g ζ n = ζ⁻¹ • (g ζ n * x ζ n) := by
        rw [g_mul_x, smul_smul, inv_mul_cancel₀ h0, one_smul]
      have h2 : -(-(g ζ n ^ (n - 1) * x ζ n) * g ζ n) = ζ⁻¹ • x ζ n := by
        rw [neg_mul (g ζ n ^ (n - 1) * x ζ n), neg_neg, mul_assoc, h1, mul_smul_comm, ← mul_assoc,
          g_pow_mul_g, one_mul]
      simpa [φ, hg] using h2
    | add a b ha hb => simp [ha, hb]
    | mul a b ha hb => simp [ha, hb]
  have htop : Algebra.adjoin k {g ζ n, x ζ n} = ⊤ := eq_top_iff.2 fun a _ => by
    induction a using induction_on with
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | g => exact Algebra.subset_adjoin (by simp)
    | x => exact Algebra.subset_adjoin (by simp)
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | mul a b ha hb => exact mul_mem (ha trivial) (hb trivial)
  have hΛ : Hopf.IsRightIntegral k (A := taftHopfAlgebra hζ) (rightIntegral ζ n) :=
    Checks.TaftIntegral.isRightIntegral (ζ := Units.mk0 ζ h0) (A := taftHopfAlgebra hζ) htop
      (NeZero.pos n) (g_pow ζ n) (x_pow ζ n) (g_mul_x ζ n) counit_g counit_x
  obtain ⟨c, hc⟩ := P.isRightIntegral.exists_eq_smul P.cointegral_ne_zero hΛ
  have h1 : HopfAlgebra.antipode k (A := taftHopfAlgebra hζ)
      (HopfAlgebra.antipode k (A := taftHopfAlgebra hζ) (rightIntegral ζ n)) =
        ζ • rightIntegral ζ n := by
    refine (hφ _).trans ?_
    simp only [rightIntegral, map_mul, map_pow, map_sum, φ, lift_g, lift_x, smul_pow,
      smul_mul_assoc]
    congr 1
    rw [← mul_left_inj' (pow_ne_zero (n - 1) h0), ← mul_pow, inv_mul_cancel₀ h0, one_pow,
      ← pow_succ', Nat.sub_one_add_one (NeZero.ne n), hζ.pow_eq_one]
  have h2 := antipode_antipode_twistedCointegral P 0
  rw [twistedCointegral_zero] at h2
  refine smul_left_injective k (rightIntegral_ne_zero hζ) (Eq.trans ?_ h1)
  show dualPhase P (phaseElement P) • (rightIntegral ζ n : taftHopfAlgebra hζ) = _
  rw [hc, map_smul, map_smul, h2, smul_comm]
  rfl

/-- **The scalar `q` of a Taft algebra**, as a Hopf object with any system of integrals: its powers
are those of the root of unity `ζ`. -/
theorem qPow_taft [Module.Finite k (taftHopfAlgebra hζ)]
    (Q : Integrals (Hopf.fgObject k (taftHopfAlgebra hζ)).X) (j : ℤ) :
    qPow Q.typed j = ζ ^ j • 𝟙 (𝟙_ (FGModuleCat k)) := by
  obtain ⟨P, hμ, he⟩ := Q.exists_integralPair
  have h := right_crossing_right Q (2 * j) 0
  have h0 : endZPow Q.tilt 0 = 1 := pow_zero _
  have h2 := antipode_antipode_twistedCointegral P 0
  rw [twistedCointegral_zero] at h2
  rw [Integrals.crossing, h0, mul_one, endZPow_fgObject_antipode,
    Integrals.twistedCointegral_zero_eq, Integrals.twistedIntegral_zero_eq, hμ, he,
    ← Category.assoc, Hopf.fgVector_comp_fgEnd, Hopf.fgVector_comp_fgForm, LinearEquiv.coe_coe,
    antipodeEquiv_zpow_two_mul_apply (dualPhase_phaseElement_ne_zero P) h2, map_smul,
    P.integral_cointegral, smul_eq_mul, mul_one, dualPhase_phaseElement_taft] at h
  rw [h]
  congr 1
  omega

end FurtherProofs.KuperbergExponent
