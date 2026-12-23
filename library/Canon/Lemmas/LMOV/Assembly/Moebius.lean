/-
Möbius inversion of the congruences at the roots of unity.
-/
import Canon.Lemmas.LMOV.Assembly.LocalRing
import Canon.Lemmas.QuiverSeries.Fields
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius inversion and poles at roots of unity

Let `q` have order `N ∤ 2` and `q²` order `n` at a root of unity.  If the functions `H m` are
regular wherever the order of `q²` does not divide `m`, and congruent to
`n ^ e` times the `n`-th operation of `H (m / n)` where it does, then
`∑ μ(d) d ^ e ψ_d (H (g / d))` over the divisors of `g` is regular at the root: modulo regular
terms the summand depends on `d` only through `lcm d n`, and the signs cancel.  At `q = ±1` a pole
of order two stays one, the quotients `z / ψ_d z` being regular there.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.adams_mem_rootRing`: the operation `q ↦ q ^ d` on the local rings.
* `LMOV.Assembly.sum_moebius_smul_lcm`: the cancellation of the signs.
* `LMOV.Assembly.sum_moebius_adams_mem_rootRing`: the regularity.
* `LMOV.Assembly.sum_moebius_sq_mul_adams_mem_rootRing`: poles of order two at `q = ±1`.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly MvPolynomial Finset
open Polynomial (cyclotomic)
open scoped ArithmeticFunction.Moebius

/-- The operations `a ↦ a ^ s`, `q ↦ q ^ s` on polynomials. -/
theorem adams_algebraMap {s : ℕ} (hs : 0 < s) (p : MvPolynomial (Fin 2) ℚ) :
    AQField.adams s (algebraMap _ AQField p) = algebraMap _ AQField (expand s p) := by
  rw [AQField.adams, dif_pos hs]
  simp [AQField.powVars, IsFractionRing.map, IsLocalization.map_eq]

/-- The operations compose multiplicatively. -/
theorem adams_adams {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (x : AQField) :
    AQField.adams s (AQField.adams t x) = AQField.adams (s * t) x := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
    (j := (AQField.adams s).comp (AQField.adams t)) (RingHom.ext fun p => ?_)) x
  simp [adams_algebraMap hs, adams_algebraMap ht, adams_algebraMap (Nat.mul_pos hs ht), expand_mul]

/-- The value at `q = ζ` as a polynomial in `a`. -/
def evalRoot (ζ : ℂ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℂ :=
  aeval ![Polynomial.X, Polynomial.C ζ]

/-- A primitive root of order `N` detects divisibility by `Φ_N(q)`. -/
theorem rootPoly_dvd_iff_evalRoot {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {P : MvPolynomial (Fin 2) ℚ} : rootPoly N ∣ P ↔ evalRoot ζ P = 0 := by
  let G := Polynomial.eval₂RingHom (qPoly : Polynomial ℚ →+* MvPolynomial (Fin 2) ℚ) (X 0)
  have hq : ∀ f, evalRoot ζ (qPoly f) = Polynomial.C (Polynomial.aeval ζ f) := fun f => by
    rw [qPoly, ← Polynomial.aeval_algHom_apply, evalRoot, aeval_X]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℂ (Polynomial ℂ)) ζ f
  have hsurj : ∀ P, ∃ Q, G Q = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C r => exact ⟨Polynomial.C (Polynomial.C r), by simp [G, qPoly]⟩
    | add p p' hp hp' =>
      obtain ⟨Q, rfl⟩ := hp
      obtain ⟨Q', rfl⟩ := hp'
      exact ⟨Q + Q', map_add _ _ _⟩
    | mul_X p i hp =>
      obtain ⟨Q, rfl⟩ := hp
      fin_cases i
      · exact ⟨Q * Polynomial.X, by simp [G]⟩
      · exact ⟨Q * Polynomial.C Polynomial.X, by simp [G, qPoly]⟩
  have hG : ∀ Q, evalRoot ζ (G Q) = Q.map (Polynomial.aeval ζ).toRingHom := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add, hp, hp', Polynomial.map_add]
    | monomial i f =>
      simp only [G, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.coe_coe,
        map_mul, map_pow, hq, Polynomial.map_monomial, AlgHom.toRingHom_eq_coe]
      simp [evalRoot, Polynomial.C_mul_X_pow_eq_monomial]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩
  · rw [hc, map_mul, rootPoly, hq,
      (rootPoly_dvd_qPoly_iff hN hζ).1 dvd_rfl, map_zero, zero_mul]
  obtain ⟨Q, rfl⟩ := hsurj P
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine dvd_sum fun i _ => dvd_mul_of_dvd_left ((rootPoly_dvd_qPoly_iff hN hζ).2 ?_) _
  have := congrArg (fun p => Polynomial.coeff p i) ((hG Q).symm.trans h)
  simpa [Polynomial.coeff_map] using this

/-- The operation `q ↦ q ^ d` carries `Φ` at `ζ ^ d` to a multiple of `Φ` at `ζ`. -/
theorem expand_rootPoly_dvd_iff {N N' d : ℕ} [NeZero N] [NeZero N'] (hd : 0 < d)
    (hN' : N' = N / N.gcd d) (P : MvPolynomial (Fin 2) ℚ) :
    rootPoly N ∣ expand d P ↔ rootPoly N' ∣ P := by
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ' : IsPrimitiveRoot (ζ ^ d) N' := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_pow' ζ hd.ne', ← hζ.eq_orderOf, hN']
  rw [rootPoly_dvd_iff_evalRoot (NeZero.pos N) hζ, rootPoly_dvd_iff_evalRoot (NeZero.pos N') hζ']
  have he : evalRoot ζ (expand d P) = Polynomial.expand ℂ d (evalRoot (ζ ^ d) P) := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [evalRoot]
    | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, map_mul, expand_X]
      fin_cases i <;> simp [evalRoot]
  rw [he]
  exact Polynomial.expand_eq_zero hd

/-- The operation `q ↦ q ^ d` carries the ring at `ζ ^ d` into that at `ζ`. -/
theorem adams_mem_rootRing {N N' d : ℕ} [NeZero N] [NeZero N'] (hd : 0 < d)
    (hN' : N' = N / N.gcd d) {x : AQField} (hx : x ∈ rootRing N') :
    AQField.adams d x ∈ rootRing N := by
  obtain ⟨p, b, hb, h⟩ := (mem_rootRing_iff N').1 hx
  refine (mem_rootRing_iff N).2 ⟨expand d p, expand d b,
    fun hdvd => hb ((expand_rootPoly_dvd_iff hd hN' b).1 hdvd), ?_⟩
  rw [← adams_algebraMap hd, ← adams_algebraMap hd, ← map_mul, h]

/-- Orders of successive multiples. -/
theorem div_gcd_div_gcd {N : ℕ} (hN : 0 < N) (a b : ℕ) :
    N / N.gcd a / (N / N.gcd a).gcd b = N / N.gcd (a * b) := by
  obtain ⟨N₁, a₁, hco, h₁, h₂⟩ := Nat.exists_coprime N a
  have hG : 0 < N.gcd a := Nat.gcd_pos_of_pos_left a hN
  generalize N.gcd a = G at h₁ h₂ hG ⊢
  subst h₁ h₂
  rw [Nat.mul_div_cancel _ hG, mul_right_comm a₁, Nat.gcd_mul_right,
    Nat.Coprime.gcd_mul_left_cancel_right b hco.symm, Nat.mul_div_mul_right _ _ hG]

/-- The order of `q²` at the roots of order `N`. -/
theorem dvd_two_mul_iff {N : ℕ} (hN : 0 < N) {k : ℕ} : N ∣ 2 * k ↔ N / N.gcd 2 ∣ k := by
  obtain ⟨N₁, c, hco, h₁, h₂⟩ := Nat.exists_coprime N 2
  have hG : 0 < N.gcd 2 := Nat.gcd_pos_of_pos_left 2 hN
  generalize N.gcd 2 = G at h₁ h₂ hG ⊢
  subst h₁
  rw [Nat.mul_div_cancel _ hG, h₂, mul_right_comm, Nat.mul_dvd_mul_iff_right hG]
  exact ⟨hco.dvd_of_dvd_mul_left, fun h => h.mul_left c⟩

/-- The signs of the divisors of `g` with the same `lcm` with a divisor `n > 1` cancel. -/
theorem sum_moebius_smul_lcm {A : Type*} [AddCommGroup A] {n g : ℕ} (hn : 1 < n) (hng : n ∣ g)
    (f : ℕ → A) : ∑ d ∈ g.divisors, μ d • f (d.lcm n) = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
  rw [← sum_filter_of_ne (p := Squarefree) fun d _ h =>
    ArithmeticFunction.moebius_ne_zero_iff_squarefree.1 fun h0 => h (by rw [h0, zero_smul])]
  have hlcm : ∀ {m : ℕ}, Squarefree (m * p) → (m * p).lcm n = m.lcm n := fun {m} h => by
    have hc := Nat.coprime_of_squarefree_mul h
    rw [← hc.lcm_eq_mul, Nat.lcm_assoc, Nat.lcm_eq_right hpn]
  have hmu : ∀ {m : ℕ}, Squarefree (m * p) → μ (m * p) = -μ m := fun {m} h => by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul h), ArithmeticFunction.moebius_apply_prime hp, mul_neg_one]
  let t : ℕ → ℕ := fun d => if p ∣ d then d / p else d * p
  have ht : ∀ d, Squarefree d → d ∣ g → (Squarefree (t d) ∧ t d ∣ g) ∧ t (t d) = d ∧
      μ d • f (d.lcm n) + μ (t d) • f ((t d).lcm n) = 0 := fun d hd hdg => by
    by_cases h : p ∣ d
    · obtain ⟨m, rfl⟩ := h
      rw [mul_comm] at hd hdg ⊢
      have hpm : ¬p ∣ m := fun h =>
        hp.ne_one (Nat.isUnit_iff.1 (hd p (mul_dvd_mul_right h p)))
      have e : t (m * p) = m := by simp [t, hp.pos]
      exact ⟨e.symm ▸ ⟨hd.of_mul_left, (dvd_mul_right m p).trans hdg⟩,
        by rw [e]; simp [t, hpm], by rw [e, hlcm hd, hmu hd, neg_smul, neg_add_cancel]⟩
    · have hsq : Squarefree (d * p) :=
        (Nat.squarefree_mul (hp.coprime_iff_not_dvd.2 h).symm).2 ⟨hd, hp.prime.squarefree⟩
      have e : t d = d * p := by simp [t, h]
      exact ⟨e.symm ▸ ⟨hsq, (hp.coprime_iff_not_dvd.2 h).symm.mul_dvd_of_dvd_of_dvd hdg
          (hpn.trans hng)⟩,
        by rw [e]; simp [t, hp.pos],
        by rw [e, hlcm hsq, hmu hsq, neg_smul, add_neg_cancel]⟩
  refine sum_involution (fun d _ => t d) (fun d hd => ?_) (fun d hd hne heq => ?_)
    (fun d hd => ?_) fun d hd => ?_
  all_goals obtain ⟨hdg, hsq⟩ := mem_filter.1 hd
  all_goals obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := ht d hsq (Nat.dvd_of_mem_divisors hdg)
  · exact h₄
  · have h0 : d ≠ 0 := hsq.ne_zero
    by_cases h : p ∣ d
    · simp only [t, if_pos h] at heq
      exact absurd heq (Nat.div_lt_self (Nat.pos_of_ne_zero h0) hp.one_lt).ne
    · simp only [t, if_neg h] at heq
      exact absurd heq (by simp [h0, hp.ne_one])
  · exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨h₂, hg⟩, h₁⟩
  · exact h₃

/-- **Regularity after Möbius inversion.** -/
theorem sum_moebius_adams_mem_rootRing {N : ℕ} [NeZero N] (hN : ¬N ∣ 2) {g : ℕ} (hg : 0 < g)
    (e : ℕ) (H : ℕ → AQField)
    (hreg : ∀ m, m ∣ g → ∀ (N' : ℕ) [NeZero N'], ¬N' ∣ 2 → ¬N' / N'.gcd 2 ∣ m → H m ∈ rootRing N')
    (hcong : ∀ m, m ∣ g → ∀ (N' : ℕ) [NeZero N'], ¬N' ∣ 2 → N' / N'.gcd 2 ∣ m →
      H m - ((N' / N'.gcd 2 : ℕ) : AQField) ^ e *
        AQField.adams (N' / N'.gcd 2) (H (m / (N' / N'.gcd 2))) ∈ rootRing N') :
    ∑ d ∈ g.divisors, (μ d : AQField) * (d : AQField) ^ e * AQField.adams d (H (g / d)) ∈
      rootRing N := by
  have hN0 := NeZero.pos N
  set n := N / N.gcd 2 with hn
  have hn1 : 1 < n := by
    refine Nat.lt_of_le_of_ne (Nat.div_pos (Nat.gcd_le_left _ hN0) (Nat.gcd_pos_of_pos_left _ hN0))
      fun h => hN ?_
    simpa using (dvd_two_mul_iff hN0 (k := 1)).2 (h ▸ dvd_rfl)
  let U : ℕ → AQField := fun L => if L ∣ g then (L : AQField) ^ e * AQField.adams L (H (g / L))
    else 0
  have key : ∀ d ∈ g.divisors,
      (d : AQField) ^ e * AQField.adams d (H (g / d)) - U (d.lcm n) ∈ rootRing N := fun d hd => by
    obtain ⟨hdg, -⟩ := Nat.mem_divisors.1 hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdg hg
    set N' := N / N.gcd d with hN'
    have hN'0 : 0 < N' := Nat.div_pos (Nat.gcd_le_left _ hN0) (Nat.gcd_pos_of_pos_left _ hN0)
    have : NeZero N' := ⟨hN'0.ne'⟩
    set n' := N' / N'.gcd 2 with hn'
    have horder : n' = n / n.gcd d := by
      rw [hn', hN', hn, div_gcd_div_gcd hN0, div_gcd_div_gcd hN0, mul_comm]
    have hL : d.lcm n = d * n' := by
      rw [horder, Nat.lcm, Nat.gcd_comm, Nat.mul_div_assoc _ (Nat.gcd_dvd_left n d)]
    have hn'0 : 0 < n' := by
      refine Nat.div_pos (Nat.gcd_le_left _ hN'0) (Nat.gcd_pos_of_pos_left _ hN'0)
    by_cases h2 : N' ∣ 2
    · have : n' = 1 := by rw [hn', Nat.gcd_eq_left h2, Nat.div_self hN'0]
      simp only [U, hL, this, mul_one, if_pos hdg, sub_self, zero_mem]
    by_cases h : n' ∣ g / d
    · have hLg : d * n' ∣ g := (Nat.dvd_div_iff_mul_dvd hdg).1 h
      have hx := adams_mem_rootRing (N := N) hd0 hN' (hcong _ (Nat.div_dvd_of_dvd hdg) N' h2 h)
      rw [map_sub, map_mul, map_pow, map_natCast, adams_adams hd0 hn'0,
        Nat.div_div_eq_div_mul g d] at hx
      have hy := mul_mem (pow_mem ((rootRing N).natCast_mem d) e) hx
      rw [mul_sub, ← mul_assoc, ← mul_pow, ← Nat.cast_mul] at hy
      simpa only [U, hL, if_pos hLg] using hy
    · have hLg : ¬d * n' ∣ g := fun h' => h ((Nat.dvd_div_iff_mul_dvd hdg).2 h')
      simp only [U, hL, if_neg hLg, sub_zero]
      exact mul_mem (pow_mem ((rootRing N).natCast_mem d) e)
        (adams_mem_rootRing hd0 hN' (hreg _ (Nat.div_dvd_of_dvd hdg) N' h2 h))
  have hU : ∑ d ∈ g.divisors, (μ d : AQField) * U (d.lcm n) = 0 := by
    by_cases hng : n ∣ g
    · simpa [zsmul_eq_mul] using sum_moebius_smul_lcm hn1 hng U
    · exact sum_eq_zero fun d _ => by
        simp only [U, if_neg fun h => hng ((Nat.dvd_lcm_right d n).trans h), mul_zero]
  rw [← sub_zero (∑ d ∈ g.divisors, _), ← hU, ← sum_sub_distrib]
  exact sum_mem fun d hd => by
    rw [mul_assoc, ← mul_sub]
    exact mul_mem (intCast_mem _ _) (key d hd)

/-- The variable `z` lies in every local ring. -/
theorem genusVariable_mem_rootRing (N : ℕ) [NeZero N] : genusVariable ∈ rootRing N := by
  have h := ((rootQ N : rootRing N) - ((rootQ N)⁻¹ : (rootRing N)ˣ)).2
  rw [Subalgebra.coe_sub] at h
  convert h using 1
  rw [genusVariable, ← map_rootQ N, ← map_inv]
  rfl

/-- At `q = ±1` the variable `z` is a regular multiple of its images under the operations. -/
theorem exists_mem_mul_adams_genusVariable {N : ℕ} [NeZero N] (hN : N ∣ 2) {d : ℕ} (hd : 0 < d) :
    ∃ w ∈ rootRing N, w * AQField.adams d genusVariable = genusVariable := by
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨u, hu⟩ := (isUnit_aeval_rootQ_iff hζ
    (f := ∑ i ∈ range d, (Polynomial.X ^ 2) ^ i)).2 (by
      rw [map_sum]
      simp [(hζ.pow_eq_one_iff_dvd 2).2 hN, hd.ne'])
  refine ⟨(((u⁻¹ : (rootRing N)ˣ) : rootRing N) * (rootQ N : rootRing N) ^ (d - 1) :),
    SetLike.coe_mem _, ?_⟩
  have hS : ((u : rootRing N) : AQField) = ∑ i ∈ range d, ((AQField.q : AQField) ^ 2) ^ i := by
    rw [hu, map_sum]
    push_cast [map_pow, Polynomial.aeval_X]
    rfl
  have hSu : ((u : rootRing N) : AQField) * ((u⁻¹ : (rootRing N)ˣ) : rootRing N) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
  set v : AQField := (((u⁻¹ : (rootRing N)ˣ) : rootRing N) : AQField)
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow,
    show ((rootQ N : rootRing N) : AQField) = (AQField.q : AQField) from rfl,
    genusVariable, map_sub, Units.val_inv_eq_inv_val, map_inv₀,
    show AQField.adams d (AQField.q : AQField) = (AQField.q : AQField) ^ d from
      QuiverSeries.adams_var hd.ne' 1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  have hg := geom_sum_mul ((AQField.q : AQField) ^ 2) (m + 1)
  rw [← hS] at hg
  have hq := Units.ne_zero AQField.q
  field_simp
  linear_combination (-(v * (AQField.q : AQField) ^ (m + 1))) * hg +
    (AQField.q : AQField) ^ (m + 1) * ((AQField.q : AQField) ^ 2 - 1) * hSu

/-- **Poles of order two at `q = ±1`** are kept. -/
theorem sum_moebius_sq_mul_adams_mem_rootRing {N : ℕ} [NeZero N] (hN : N ∣ 2) {g : ℕ}
    (e : ℕ) (H : ℕ → AQField)
    (h : ∀ m, m ∣ g → ∀ (N' : ℕ) [NeZero N'], N' ∣ 2 → genusVariable ^ 2 * H m ∈ rootRing N') :
    ∑ d ∈ g.divisors, (μ d : AQField) * (d : AQField) ^ e *
      (genusVariable ^ 2 * AQField.adams d (H (g / d))) ∈ rootRing N := by
  refine sum_mem fun d hd => mul_mem (mul_mem (intCast_mem _ _)
    (pow_mem ((rootRing N).natCast_mem d) e)) ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨w, hw, hz⟩ := exists_mem_mul_adams_genusVariable hN hd0
  have : NeZero (N / N.gcd d) := ⟨(Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))).ne'⟩
  have hm := adams_mem_rootRing (N := N) hd0 rfl (h _ (Nat.div_dvd_of_dvd
    (Nat.dvd_of_mem_divisors hd)) (N / N.gcd d)
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hN))
  rw [← hz, mul_pow, mul_assoc, ← map_pow, ← map_mul]
  exact mul_mem (pow_mem hw 2) hm

end LMOV.Assembly
