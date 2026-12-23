import Canon.Lemmas.FurtherProofs.QDifference.Newton
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The theorem of Skolem, Mahler and Lech

A sequence of algebraic numbers that satisfies a linear recursion with constant coefficients has
finitely many zeros on each of finitely many arithmetic progressions, or vanishes there.  The
sequence is read in a finite-dimensional rational vector space, on which a power of the recursion is
congruent to the identity modulo a prime `p`; so the values are `p`-adic Newton series.

If no quotient of two roots of the recursion is a root of unity other than one, then the sequence
vanishes or has finitely many zeros.

## Main definitions

* `FurtherProofs.QDifference.shift`: the shift of sequences; a recursion is a polynomial in it.
* `FurtherProofs.QDifference.rootsPoly`: the monic polynomial with given roots.

## Main results

* `FurtherProofs.QDifference.exists_forall_eq_zero_of_infinite`
* `FurtherProofs.QDifference.eventually_ne_zero`
-/

open Polynomial Filter Topology Finset
open scoped Matrix

namespace FurtherProofs.QDifference

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an odd prime `p` the quotients `p ^ i / i!` tend to zero `p`-adically, also after
multiplication with a bounded sequence. -/
theorem tendsto_norm_pow_mul_div_factorial (hp3 : 3 ≤ p) {z : ℕ → ℚ_[p]} {c : ℝ}
    (hz : ∀ i, ‖z i‖ ≤ c) :
    Tendsto (fun i : ℕ => ‖(p : ℚ_[p]) ^ i * z i / (i.factorial : ℚ_[p])‖) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hc : 0 ≤ c := (norm_nonneg _).trans (hz 0)
  have hlim : Tendsto (fun i : ℕ => c * ((p : ℝ)⁻¹) ^ (i - i / 2)) atTop (𝓝 0) := by
    rw [← mul_zero c]
    refine Tendsto.const_mul c ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hp1)).comp ?_)
    exact tendsto_atTop_mono (fun i => by omega : ∀ i : ℕ, i / 2 ≤ i - i / 2)
      (Nat.tendsto_div_const_atTop two_ne_zero)
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hlim
  have hfac : ((i.factorial : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have hv : padicValNat p i.factorial ≤ i / 2 := by
    have h := sub_one_mul_padicValNat_factorial (p := p) i
    have h2 : 2 * padicValNat p i.factorial ≤ (p - 1) * padicValNat p i.factorial :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [norm_div, norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hfac,
    Padic.valuation_natCast, zpow_neg, div_inv_eq_mul, zpow_natCast]
  calc (p : ℝ)⁻¹ ^ i * ‖z i‖ * (p : ℝ) ^ padicValNat p i.factorial
      ≤ (p : ℝ)⁻¹ ^ i * c * (p : ℝ) ^ (i / 2) := by
        gcongr
        · exact hz i
        · exact hp1.le
    _ = c * ((p : ℝ)⁻¹) ^ (i - i / 2) := by
        have e : i = (i - i / 2) + i / 2 := by omega
        conv_lhs => rw [e, pow_add]
        have : ((p : ℝ)⁻¹) ^ (i / 2) * (p : ℝ) ^ (i / 2) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]
        have e2 : (i - i / 2 + i / 2) / 2 = i / 2 := by congr 1; omega
        rw [e2]
        linear_combination (c * (p : ℝ)⁻¹ ^ (i - i / 2)) * this

end Padic

/-- There are primes that divide none of finitely many given positive numbers. -/
theorem exists_prime_not_dvd (S : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ ∀ n ∈ S, ¬ p ∣ n := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max 3 (S.sup id + 1))
  refine ⟨p, hpp, (le_max_left _ _).trans hp, fun n hn h => ?_⟩
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (hS n hn)) h
  have h2 : n ≤ S.sup id := le_sup (f := id) hn
  have h3 := (le_max_right _ _).trans hp
  omega

/-- An integral `p`-adic matrix with invertible determinant has a power that is congruent to the
identity matrix modulo `p`. -/
theorem exists_pow_eq_one_add_smul {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ_[p]) (hM : IsUnit M.det) :
    ∃ N, 0 < N ∧ ∃ B : Matrix (Fin n) (Fin n) ℤ_[p], M ^ N = 1 + (p : ℤ_[p]) • B := by
  set f : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hu : IsUnit (f.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map f
  obtain ⟨u, hu⟩ := hu
  have : Finite (Matrix (Fin n) (Fin n) (ZMod p))ˣ := inferInstance
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  have h1 : f.mapMatrix (M ^ orderOf u) = 1 := by
    rw [map_pow, ← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have h2 : ∀ i j, ∃ b, (M ^ orderOf u) i j = (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j + p * b := by
    intro i j
    have h3 : f ((M ^ orderOf u) i j - (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j) = 0 := by
      have h4 := congrFun (congrFun h1 i) j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h4
      rw [map_sub, h4, sub_eq_zero, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at h3
    obtain ⟨b, hb⟩ := h3
    exact ⟨b, by rw [← hb]; ring⟩
  choose B hB using h2
  exact ⟨Matrix.of B, Matrix.ext fun i j => by simp [hB]⟩

/-- An invertible rational matrix `M` has a power `M ^ N` such that no matrix coefficient
`w * M ^ (N * m) * v` vanishes for infinitely many `m`, unless it vanishes for all `m`. -/
theorem exists_forall_dotProduct_pow_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : M.det ≠ 0) :
    ∃ N, 0 < N ∧ ∀ w v : Fin n → ℚ, {m | w ⬝ᵥ (M ^ (N * m)) *ᵥ v = 0}.Infinite →
      ∀ m, w ⬝ᵥ (M ^ (N * m)) *ᵥ v = 0 := by
  classical
  obtain ⟨p, hp, hp3, hpS⟩ := exists_prime_not_dvd
    (insert M.det.num.natAbs (insert M.det.den
      (univ.image fun x : Fin n × Fin n => (M x.1 x.2).den)))
    (by
      intro k hk
      simp only [mem_insert, mem_image, mem_univ, true_and] at hk
      rcases hk with rfl | rfl | ⟨x, rfl⟩
      · simpa using hM
      · exact M.det.den_nz
      · exact (M x.1 x.2).den_nz)
  have : Fact p.Prime := ⟨hp⟩
  have hent : ∀ i j, ‖((M i j : ℚ) : ℚ_[p])‖ ≤ 1 := fun i j =>
    Padic.norm_rat_le_one (hpS _ (by simp))
  set A : Matrix (Fin n) (Fin n) ℤ_[p] := Matrix.of fun i j => ⟨(M i j : ℚ_[p]), hent i j⟩ with hA
  set c : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom with hc
  set q : ℚ →+* ℚ_[p] := Rat.castHom ℚ_[p] with hq
  have hAM : c.mapMatrix A = q.mapMatrix M := by
    ext i j
    rfl
  have hdet : IsUnit A.det := by
    have h1 : ((A.det : ℤ_[p]) : ℚ_[p]) = ((M.det : ℚ) : ℚ_[p]) := by
      have := congrArg Matrix.det hAM
      rwa [← RingHom.map_det, ← RingHom.map_det] at this
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, h1]
    refine le_antisymm (Padic.norm_rat_le_one (hpS _ (by simp))) ?_
    have h2 : ‖((M.det⁻¹ : ℚ) : ℚ_[p])‖ ≤ 1 := by
      refine Padic.norm_rat_le_one ?_
      rw [Rat.den_inv_of_ne_zero hM]
      exact hpS _ (by simp)
    rw [Rat.cast_inv, norm_inv] at h2
    have h3 : 0 < ‖((M.det : ℚ) : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hM)
    exact (inv_le_one₀ h3).1 h2
  obtain ⟨N, hN, B, hB⟩ := exists_pow_eq_one_add_smul A hdet
  refine ⟨N, hN, fun w v hinf m => ?_⟩
  set s : ℕ → ℚ_[p] := fun m => q (w ⬝ᵥ (M ^ (N * m)) *ᵥ v) with hs
  set z : ℕ → ℚ_[p] := fun i => (q ∘ w) ⬝ᵥ (c.mapMatrix (B ^ i)) *ᵥ (q ∘ v) with hz
  have hzb : ∀ i, ‖z i‖ ≤ ∑ a, ∑ b, ‖q (w a)‖ * ‖q (v b)‖ := by
    intro i
    simp only [hz, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (sum_le_sum fun b _ => ?_))
    simp only [Function.comp_apply, norm_mul]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  have hsum : ∀ m, s m = ∑ i ∈ range (m + 1), (m.choose i : ℚ_[p]) * ((p : ℚ_[p]) ^ i * z i) := by
    intro m
    have h1 : q.mapMatrix (M ^ (N * m)) = ∑ i ∈ range (m + 1),
        ((m.choose i : ℚ_[p]) * (p : ℚ_[p]) ^ i) • c.mapMatrix (B ^ i) := by
      rw [map_pow, ← hAM, ← map_pow, pow_mul, hB, add_comm, (Commute.one_right _).add_pow, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, _root_.smul_pow, ← nsmul_eq_mul', map_nsmul]
      ext a b
      simp [hc, mul_assoc]
    have h2 : s m = (q ∘ w) ⬝ᵥ (q.mapMatrix (M ^ (N * m))) *ᵥ (q ∘ v) := by
      simp only [hs]
      rw [RingHom.map_dotProduct]
      congr 1
      ext i
      exact RingHom.map_mulVec q _ _ _
    rw [h2, h1, Matrix.sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  have h0 : s m = 0 := by
    refine eq_zero_of_newtonSeries (tendsto_norm_pow_mul_div_factorial hp3 hzb) hsum ?_ m
    refine hinf.mono fun k hk => ?_
    simp only [Set.mem_ofPred_eq] at hk ⊢
    rw [hs]
    simp only [hk, map_zero]
  exact (map_eq_zero q).1 h0

/-- An injective endomorphism `A` of a finite-dimensional rational vector space has a power `A ^ N`
such that no linear function vanishes at infinitely many of the vectors `A ^ (N * m) v`, unless it
vanishes at all of them. -/
theorem exists_forall_apply_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : Module.End ℚ V) (hA : Function.Injective A) :
    ∃ N, 0 < N ∧ ∀ (φ : Module.Dual ℚ V) (v : V), {m | φ ((A ^ (N * m)) v) = 0}.Infinite →
      ∀ m, φ ((A ^ (N * m)) v) = 0 := by
  set b := Module.finBasis ℚ V
  have hdet : (LinearMap.toMatrix b b A).det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact (LinearMap.isUnit_det A ((LinearMap.isUnit_iff_ker_eq_bot A).2
      (LinearMap.ker_eq_bot.2 hA))).ne_zero
  obtain ⟨N, hN, h⟩ := exists_forall_dotProduct_pow_eq_zero _ hdet
  refine ⟨N, hN, fun φ v => ?_⟩
  have key : ∀ m, φ ((A ^ (N * m)) v) =
      (φ ∘ b) ⬝ᵥ (LinearMap.toMatrix b b A ^ (N * m)) *ᵥ b.repr v := by
    intro m
    rw [LinearMap.toMatrix_pow, LinearMap.toMatrix_mulVec_repr]
    conv_lhs => rw [← b.sum_repr ((A ^ (N * m)) v)]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm, Function.comp_apply]
  simpa only [key] using h (φ ∘ b) (b.repr v)

/-- The shift of sequences. -/
def shift (F : Type*) [CommRing F] : Module.End F (ℕ → F) :=
  LinearMap.funLeft F F Nat.succ

section Shift

variable {F : Type*} [CommRing F]

/-- The powers of the shift. -/
theorem shift_pow_apply (k : ℕ) (s : ℕ → F) (n : ℕ) : (shift F ^ k) s n = s (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (ih (n + 1)).trans (congrArg s (by omega))

/-- The values of a polynomial in the shift. -/
theorem aeval_shift_apply (P : F[X]) (s : ℕ → F) (n : ℕ) :
    aeval (shift F) P s n = ∑ i ∈ range (P.natDegree + 1), P.coeff i * s (n + i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, Pi.smul_apply, shift_pow_apply, smul_eq_mul]

end Shift

/-- **Theorem of Skolem, Mahler and Lech** for algebraic numbers.  A linearly recurrent sequence
splits into finitely many arithmetic progressions such that on each of them it has finitely many
zeros or vanishes identically. -/
theorem exists_forall_eq_zero_of_infinite {κ : Type*} [Field κ] [Algebra ℚ κ]
    [Algebra.IsAlgebraic ℚ κ] {P : κ[X]} (hP : P.Monic) (hP0 : P.coeff 0 ≠ 0) {s : ℕ → κ}
    (hs : aeval (shift κ) P s = 0) :
    ∃ N, 0 < N ∧ ∀ r, {m | s (r + N * m) = 0}.Infinite → ∀ m, s (r + N * m) = 0 := by
  have hrec : ∀ n, s (n + P.natDegree) = - ∑ i ∈ range P.natDegree, P.coeff i * s (n + i) := by
    intro n
    have h := congrFun hs n
    rw [aeval_shift_apply, sum_range_succ, hP.coeff_natDegree, one_mul, Pi.zero_apply] at h
    linear_combination h
  set d := P.natDegree with hd
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · refine ⟨1, one_pos, fun r _ m => ?_⟩
    have := hrec (r + 1 * m)
    rw [hd0] at this
    simpa using this
  set S : Set κ := (P.coeff '' Set.Iio d) ∪ (s '' Set.Iio d) with hS
  have hfin : Finite S := ((Set.finite_Iio d).image _).union ((Set.finite_Iio d).image _)
  set F := IntermediateField.adjoin ℚ S with hF
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have hcoeff : ∀ i < d, P.coeff i ∈ F := fun i hi =>
    IntermediateField.subset_adjoin ℚ S (Or.inl ⟨i, hi, rfl⟩)
  have hmem : ∀ n, s n ∈ F := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n d with h | h
      · exact IntermediateField.subset_adjoin ℚ S (Or.inr ⟨n, h, rfl⟩)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [hrec]
        exact neg_mem (sum_mem fun i hi => mul_mem (hcoeff i (mem_range.1 hi))
          (ih _ (by have := mem_range.1 hi; omega)))
  set E : LinearRecurrence F := ⟨d, fun i => - ⟨P.coeff i, hcoeff i i.2⟩⟩ with hE
  set A : Module.End ℚ (Fin d → F) := E.tupleSucc.toAddMonoidHom.toRatLinearMap with hA
  set x : ℕ → Fin d → F := fun n i => ⟨s (n + i), hmem _⟩ with hx
  have hE0 : ∀ j : Fin d, ((E.coeffs j : F) : κ) = - P.coeff j := fun _ => rfl
  have hAapp : ∀ (y : Fin d → F) (i : Fin d), A y i =
      if h : (i : ℕ) + 1 < d then y ⟨i + 1, h⟩ else ∑ j, E.coeffs j * y j := fun _ _ => rfl
  have hAx : ∀ n, A (x n) = x (n + 1) := by
    intro n
    ext i
    rw [hAapp]
    split_ifs with h
    · exact congrArg s (by simp only; omega)
    · have hi : (i : ℕ) = d - 1 := by omega
      have e : n + 1 + (i : ℕ) = n + d := by omega
      simp only [hx, e, hrec]
      simp [hE0, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i * s (n + i))]
      rfl
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : ∀ i : Fin d, 0 < (i : ℕ) → y i = 0 := by
      intro i hi
      have := congrFun hy ⟨i - 1, by omega⟩
      rw [hAapp, dif_pos (by simp; omega)] at this
      simpa [Nat.sub_add_cancel hi] using this
    have h2 : y ⟨0, hdpos⟩ = 0 := by
      have := congrFun hy ⟨d - 1, by omega⟩
      rw [hAapp, dif_neg (by simp; omega), sum_eq_single ⟨0, hdpos⟩] at this
      · refine (mul_eq_zero.1 this).resolve_left fun h => hP0 ?_
        simpa [hE0] using congrArg Subtype.val h
      · intro j _ hj
        rw [h1 j (Nat.pos_of_ne_zero fun h => hj (Fin.ext h)), mul_zero]
      · simp
    ext i
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [show i = ⟨0, hdpos⟩ from Fin.ext h, h2]
      rfl
    · rw [h1 i h]
      rfl
  have hpow : ∀ n k, (A ^ k) (x n) = x (n + k) := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hAx, add_assoc]
  obtain ⟨N, hN, h⟩ := exists_forall_apply_pow_eq_zero A hAinj
  refine ⟨N, hN, fun r hr m => ?_⟩
  have h0 : x (r + N * m) ⟨0, hdpos⟩ = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℚ]
    intro φ
    have := h (φ ∘ₗ LinearMap.proj ⟨0, hdpos⟩) (x r) (hr.mono fun k hk => ?_) m
    · simpa [hpow] using this
    · simp only [Set.mem_ofPred_eq] at hk ⊢
      have e : x (r + N * k) ⟨0, hdpos⟩ = 0 := Subtype.ext (by simpa [hx] using hk)
      simp [hpow, e]
  simpa [hx] using congrArg Subtype.val h0

/-- The polynomial with the given roots. -/
noncomputable abbrev rootsPoly {F : Type*} [CommRing F] (l : Multiset F) : F[X] :=
  (l.map fun μ => X - C μ).prod

/-- A polynomial that vanishes at none of the given roots is coprime to their polynomial. -/
theorem isCoprime_rootsPoly {F : Type*} [Field F] {l : Multiset F} {Q : F[X]}
    (h : ∀ μ ∈ l, Q.eval μ ≠ 0) : IsCoprime Q (rootsPoly l) := by
  induction l using Multiset.induction_on with
  | empty => simp [rootsPoly, isCoprime_one_right]
  | cons μ l ih =>
    rw [rootsPoly, Multiset.map_cons, Multiset.prod_cons]
    refine IsCoprime.mul_right ?_ (ih fun ν hν => h ν (Multiset.mem_cons_of_mem hν))
    refine (((irreducible_X_sub_C μ).coprime_iff_not_dvd).2 fun hd => ?_).symm
    exact h μ (Multiset.mem_cons_self μ l) (dvd_iff_isRoot.1 hd)

/-- A vector that is annihilated by two coprime polynomials in an endomorphism is zero. -/
theorem eq_zero_of_isCoprime {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} {P Q : R[X]} (h : IsCoprime P Q) {s : M} (hP : aeval f P s = 0)
    (hQ : aeval f Q s = 0) : s = 0 := by
  obtain ⟨a, b, hab⟩ := h
  have := congrArg (fun R => aeval f R s) hab
  simpa [hP, hQ] using this.symm

/-- The polynomial `X ^ k - c` in the shift. -/
theorem aeval_shift_X_pow_sub_C {F : Type*} [CommRing F] (k : ℕ) (c : F) (s : ℕ → F) (n : ℕ) :
    aeval (shift F) (X ^ k - C c) s n = s (n + k) - c * s n := by
  rw [map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, shift_pow_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]

/-- A linearly recurrent sequence that vanishes on a residue class modulo `N` is zero, if different
roots of the recursion have different `N`-th powers. -/
theorem eq_zero_of_forall_eq_zero {F : Type*} [Field F] [CharZero F] {N : ℕ} (hN : 0 < N) {r : ℕ}
    {l : Multiset F} (h0 : ∀ μ ∈ l, μ ≠ 0) (hl : ∀ μ ∈ l, ∀ ν ∈ l, μ ^ N = ν ^ N → μ = ν)
    {s : ℕ → F} (hs : aeval (shift F) (rootsPoly l) s = 0) (hr : ∀ m, s (r + N * m) = 0) :
    s = 0 := by
  induction l using Multiset.induction_on generalizing s with
  | empty => simpa [rootsPoly] using hs
  | cons μ l ih =>
    set Q : F[X] := ∑ i ∈ range N, X ^ i * C μ ^ (N - 1 - i) with hQ
    have hQX : Q * (X - C μ) = X ^ N - C (μ ^ N) := by
      rw [C_pow]
      exact (Commute.all _ _).geom_sum₂_mul N
    have hl' : rootsPoly (μ ::ₘ l) = (X - C μ) * rootsPoly l := by simp [rootsPoly]
    have hu : aeval (shift F) (X ^ N - C (μ ^ N)) s = 0 := by
      refine ih (fun ν hν => h0 ν (Multiset.mem_cons_of_mem hν)) (fun ν hν ν' hν' =>
        hl ν (Multiset.mem_cons_of_mem hν) ν' (Multiset.mem_cons_of_mem hν')) ?_ fun m => ?_
      · rw [← Module.End.mul_apply, ← map_mul, ← hQX, mul_comm, mul_assoc, map_mul,
          Module.End.mul_apply, ← hl', hs, map_zero]
      · rw [aeval_shift_X_pow_sub_C, hr, mul_zero, sub_zero, add_assoc]
        exact hr (m + 1)
    have hμ : μ ≠ 0 := h0 μ (Multiset.mem_cons_self μ l)
    have hQ0 : ∀ ν ∈ μ ::ₘ l, Q.eval ν ≠ 0 := by
      intro ν hν h
      have h1 := congrArg (eval ν) hQX
      rw [eval_mul, h, zero_mul, eval_sub, eval_pow, eval_X, eval_C] at h1
      obtain rfl := hl μ (Multiset.mem_cons_self μ l) ν hν (sub_eq_zero.1 h1.symm).symm
      have h2 : Q.eval μ = N * μ ^ (N - 1) := by
        rw [hQ, eval_finsetSum, ← nsmul_eq_mul, ← card_range N, ← sum_const, card_range]
        refine sum_congr rfl fun i hi => ?_
        rw [eval_mul, eval_pow, eval_X, eval_pow, eval_C, ← pow_add]
        congr 1
        have := mem_range.1 hi
        omega
      rw [h2] at h
      exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (pow_ne_zero _ hμ) h
    have h1 : aeval (shift F) (X ^ 1 - C μ) s = 0 := by
      rw [pow_one]
      refine eq_zero_of_isCoprime (isCoprime_rootsPoly hQ0) (f := shift F) ?_ ?_
      · rw [← Module.End.mul_apply, ← map_mul, hQX, hu]
      · rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hs,
          map_zero]
    have h2 : ∀ n, s (n + 1) = μ * s n := fun n => by
      rw [← sub_eq_zero, ← aeval_shift_X_pow_sub_C, h1, Pi.zero_apply]
    have h3 : ∀ n, s n = μ ^ n * s 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [h2, ih, pow_succ']; ring
    have h4 : s 0 = 0 := by
      have := hr 0
      rw [h3] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hμ)
    ext n
    rw [h3, h4, mul_zero, Pi.zero_apply]

/-- **Theorem of Skolem, Mahler and Lech** for recursions without degeneracy.  A nonzero linearly
recurrent sequence of algebraic numbers has finitely many zeros, if different roots of the recursion
have different powers. -/
theorem eventually_ne_zero {κ : Type*} [Field κ] [Algebra ℚ κ] [Algebra.IsAlgebraic ℚ κ]
    {l : Multiset κ} (h0 : ∀ μ ∈ l, μ ≠ 0)
    (hl : ∀ μ ∈ l, ∀ ν ∈ l, ∀ k, 0 < k → μ ^ k = ν ^ k → μ = ν) {s : ℕ → κ}
    (hs : aeval (shift κ) (rootsPoly l) s = 0) (hs0 : s ≠ 0) : ∀ᶠ n in atTop, s n ≠ 0 := by
  have hP0 : (rootsPoly l).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨μ, hμ, h⟩ := Multiset.mem_map.1 h
    exact h0 μ hμ (by simpa using h)
  obtain ⟨N, hN, h⟩ := exists_forall_eq_zero_of_infinite
    (monic_multiset_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ) hP0 hs
  by_contra hinf
  have hinf' : {n | s n = 0}.Infinite := by
    rw [← Nat.frequently_atTop_iff_infinite]
    simpa [Filter.Frequently] using hinf
  obtain ⟨r, hr, hinf''⟩ : ∃ r ∈ range N, {m | s (r + N * m) = 0}.Infinite := by
    by_contra hcon
    push Not at hcon
    refine hinf' (((range N).finite_toSet.biUnion fun r hr =>
      (hcon r hr).image fun m => r + N * m).subset fun n hn => ?_)
    simp only [Set.mem_iUnion]
    refine ⟨n % N, by simpa using Nat.mod_lt n hN, n / N, ?_, Nat.mod_add_div n N⟩
    simpa [Nat.mod_add_div] using hn
  have : CharZero κ := algebraRat.charZero κ
  exact hs0 (eq_zero_of_forall_eq_zero hN h0 (fun μ hμ ν hν => hl μ hμ ν hν N hN) hs
    (h r hinf''))

end FurtherProofs.QDifference
