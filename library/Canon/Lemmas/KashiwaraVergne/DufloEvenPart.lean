import Canon.Lemmas.KashiwaraVergne.DufloUnique
import Canon.Lemmas.KashiwaraVergne.EvenSolution
import Canon.Lemmas.KashiwaraVergne.LieShuffle
import Mathlib.Algebra.Polynomial.Roots

/-!
# The even part of the Duflo functions

All solutions of the generalized Kashiwara–Vergne problem have Duflo functions with the same even
part (Alekseev–Torossian, Proposition 6.1). Two solutions differ by a tangential automorphism
`exp g` that fixes `x + y` and whose cocycle is the class of `b(x) + b(y) - b(x + y)`, for the
difference `b` of the Duflo functions. Then this class is the divergence of `g`, and in an even
degree `n` both sides are read on the words with one `y`: the equation `[x, a] + [y, b] = 0` on
the words `x ^ i y y x ^ k` leaves no such term.

## Main results

* `KV.div_eq_of_tanExp_fix`: `j(exp g) = div g` in this situation.
* `KV.coeff_eq_of_isDufloFunction_of_even`: the even coefficients of Duflo functions agree.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- The word `x ^ i y x ^ k`. -/
private abbrev oneY (i k : ℕ) : List (Fin 2) :=
  List.replicate i 0 ++ 1 :: List.replicate k 0

/-- The shuffles of `x` with a word, one insertion at a time. -/
private theorem sum_shuffles_cons (a b : Fin 2) (v : List (Fin 2)) (f : List (Fin 2) → K) :
    ((shuffles [a] (b :: v)).map f).sum =
      f (a :: b :: v) + ((shuffles [a] v).map (f ∘ (b :: ·))).sum := by
  show (((shuffles [] (b :: v)).map (a :: ·) ++
    (shufflesAux a [] (shuffles []) v).map (b :: ·)).map f).sum = _
  simp [shuffles, List.map_map]

/-- The shuffles of `x` with a power of `x`. -/
private theorem sum_shuffles_replicate (k : ℕ) (f : List (Fin 2) → K) :
    ((shuffles [(0 : Fin 2)] (List.replicate k 0)).map f).sum =
      ((k : K) + 1) * f (List.replicate (k + 1) 0) := by
  induction k generalizing f with
  | zero => simp [shuffles, shufflesAux]
  | succ k ih =>
    rw [List.replicate_succ, sum_shuffles_cons, ih]
    simp only [Function.comp_apply, List.replicate_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- The shuffles of `x` with a word with one `y`. -/
private theorem sum_shuffles_oneY (i k : ℕ) (f : List (Fin 2) → K) :
    ((shuffles [(0 : Fin 2)] (oneY i k)).map f).sum =
      ((i : K) + 1) * f (oneY (i + 1) k) + ((k : K) + 1) * f (oneY i (k + 1)) := by
  induction i generalizing f with
  | zero =>
    simp only [oneY, List.replicate_zero, List.nil_append, sum_shuffles_cons,
      sum_shuffles_replicate, Function.comp_apply, Nat.cast_zero, zero_add, one_mul,
      List.replicate_one, List.singleton_append]
  | succ i ih =>
    rw [oneY, List.replicate_succ, List.cons_append, sum_shuffles_cons, ← oneY, ih]
    simp only [Function.comp_apply, oneY, List.replicate_succ, List.cons_append, Nat.cast_add,
      Nat.cast_one]
    ring

/-- The coefficient of a commutator with a letter at a word of length at least two. -/
private theorem coeff_commutator (x y z : Fin 2) (u : List (Fin 2)) (f : Ass K (Fin 2)) :
    coeff (x :: (u ++ [y])) (gen z * f - f * gen z) =
      (if x = z then coeff (u ++ [y]) f else 0) - (if y = z then coeff (x :: u) f else 0) := by
  have e : x :: (u ++ [y]) = (x :: u) ++ [y] := rfl
  rw [map_sub, coeff_gen_mul, coeff_mul_gen, List.head?_cons, List.tail_cons]
  rw [e, List.getLast?_concat, List.dropLast_concat]
  simp

variable [CharZero K]

/-- A Lie series has no term at a power of one letter of length at least two. -/
private theorem coeff_zero_replicate_of_mem_lie {f : Ass K (Fin 2)} (hf : f ∈ lie K (Fin 2))
    {n : ℕ} (hn : 2 ≤ n) : coeff (List.replicate n 0) f = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := mem_lie_iff_sum_coeff_shuffles.1 hf [0] (List.replicate (n + 1) 0)
  rw [sum_shuffles_replicate] at h
  simp only [List.replicate_succ, List.cons_ne_nil, ↓reduceIte, add_zero] at h
  rw [show 2 + n = n + 1 + 1 by omega]
  simp only [List.replicate_succ]
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero _)

/-- The terms of a Lie series at the words with one `y` are fixed by one of them. -/
private theorem coeff_oneY_of_mem_lie {f : Ass K (Fin 2)} (hf : f ∈ lie K (Fin 2)) (m : ℕ) :
    ∀ k ≤ m, coeff (oneY (m - k) k) f = (-1) ^ k * (m.choose k : K) * coeff (oneY m 0) f := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mem_lie_iff_sum_coeff_shuffles.1 hf [0] (oneY (m - (k + 1)) k)
    rw [sum_shuffles_oneY] at h
    simp only [oneY, List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceIte,
      add_zero] at h
    rw [← oneY, ← oneY, show m - (k + 1) + 1 = m - k by omega, ih (by omega)] at h
    have hc : (m.choose (k + 1) : K) * ((k : K) + 1) = (m.choose k : K) * ((m - k : ℕ) : K) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    have hs : ((m - (k + 1) : ℕ) : K) + 1 = ((m - k : ℕ) : K) := by
      rw [show m - k = m - (k + 1) + 1 by omega]
      push_cast
      rfl
    rw [hs] at h
    refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := K) k) ?_
    linear_combination h + (-1) ^ k * coeff (oneY m 0) f * hc

/-- **A tangential derivation that fixes `x + y` has no term of even degree in the divergence of
the form `b(x) + b(y) - b(x + y)`.** -/
theorem coeff_eq_zero_of_div_eq {g : Fin 2 → Ass K (Fin 2)} (hg : g ∈ tder K 2)
    (hsp : tupleDer g (gen 0 + gen 1) = 0) {b : PowerSeries K}
    (hb : div g = tr.mk (evalSeries b (gen 0) + evalSeries b (gen 1) -
      evalSeries b (gen 0 + gen 1))) {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    PowerSeries.coeff n b = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : Odd m := by
    rcases Nat.even_or_odd m with h | h
    · exact absurd he (Nat.not_even_iff_odd.2 h.add_one)
    · exact h
  have hsp' : ∀ x u y, (if x = 0 then coeff (u ++ [y]) (g 0) else 0) -
      (if y = 0 then coeff (x :: u) (g 0) else 0) +
      ((if x = 1 then coeff (u ++ [y]) (g 1) else 0) -
        (if y = 1 then coeff (x :: u) (g 1) else 0)) = 0 := fun x u y => by
    rw [← coeff_commutator, ← coeff_commutator, ← map_add, ← tupleDer_gen, ← tupleDer_gen,
      ← map_add (tupleDer g), hsp, map_zero]
  have hl := fun k => (mem_tder_iff.1 hg k).1
  have hm0 : m ≠ 0 := fun e => by simp [e] at hm
  -- no term with one `y` in the first series
  have h0 : ∀ k ≤ m, coeff (oneY (m - k) k) (g 0) = 0 := by
    intro k hk
    induction k with
    | zero =>
      have h := hsp' 0 (List.replicate m 0) 1
      simp only [↓reduceIte, one_ne_zero, sub_zero, zero_ne_one, zero_sub] at h
      rw [← List.replicate_succ, coeff_zero_replicate_of_mem_lie (hl 1) hn, neg_zero,
        add_zero] at h
      simpa [oneY] using h
    | succ k ih =>
      have h := hsp' 0 (oneY (m - (k + 1)) k) 0
      have e : (0 : Fin 2) :: oneY (m - (k + 1)) k = oneY (m - k) k := by
        rw [show m - k = m - (k + 1) + 1 by omega]
        simp [oneY, List.replicate_succ]
      have e' : oneY (m - (k + 1)) k ++ [0] = oneY (m - (k + 1)) (k + 1) := by
        simp [oneY, List.replicate_succ']
      simpa [e, e', ih (by omega)] using h
  -- the second series, on the words `x ^ i y y x ^ k`
  have h1 : coeff (oneY m 0) (g 1) = 0 := by
    let B : ℕ → K := fun i =>
      coeff (List.replicate i 0 ++ 1 :: 1 :: List.replicate (m - 1 - i) 0) (g 0)
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (if i = 0 then 0 else B (i - 1)) - (if i = m then 0 else B i) +
          ((if i = 0 then coeff (oneY 0 m) (g 1) else 0) -
            (if i = m then coeff (oneY m 0) (g 1) else 0)) = 0 := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · have h := hsp' 1 (1 :: List.replicate (m - 1) 0) 0
        have e : (1 : Fin 2) :: List.replicate (m - 1) 0 ++ [0] = oneY 0 m := by
          rw [List.cons_append, ← List.replicate_succ', show m - 1 + 1 = m by omega]
          rfl
        rw [e] at h
        simpa [B, Ne.symm hm0] using h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rcases eq_or_lt_of_le hi' with he' | hlt
        · have h := hsp' 0 (List.replicate i 0 ++ [1]) 1
          have e : (0 : Fin 2) :: (List.replicate i 0 ++ [1]) = oneY m 0 := by
            rw [← he']
            simp [oneY, List.replicate_succ]
          rw [e] at h
          simpa [B, ← he'] using h
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
          have h := hsp' 0 (List.replicate i 0 ++ 1 :: 1 :: List.replicate k 0) 0
          have e : (List.replicate i (0 : Fin 2) ++ 1 :: 1 :: List.replicate k 0) ++ [0] =
              List.replicate i 0 ++ 1 :: 1 :: List.replicate (m - 1 - i) 0 := by
            rw [show m - 1 - i = k + 1 by omega]
            simp [List.replicate_succ']
          have e' : (0 : Fin 2) :: (List.replicate i 0 ++ 1 :: 1 :: List.replicate k 0) =
              List.replicate (i + 1) 0 ++ 1 :: 1 :: List.replicate (m - 1 - (i + 1)) 0 := by
            rw [show m - 1 - (i + 1) = k by omega]
            simp [List.replicate_succ]
          rw [e, e'] at h
          have ne : i + 1 ≠ m := by omega
          simpa [B, ne] using h
    have hs := Finset.sum_eq_zero hterm
    have hA : ∑ i ∈ Finset.range (m + 1), (if i = 0 then 0 else B (i - 1)) =
        ∑ i ∈ Finset.range m, B i := by
      rw [Finset.sum_range_succ' (fun i => if i = 0 then 0 else B (i - 1))]
      simp
    have hC : ∑ i ∈ Finset.range (m + 1), (if i = m then 0 else B i) =
        ∑ i ∈ Finset.range m, B i := by
      rw [Finset.sum_range_succ, if_pos rfl, add_zero]
      exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_range.1 hi).ne
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hA, hC, sub_self,
      zero_add, Finset.sum_ite_eq' (Finset.range (m + 1)) 0,
      Finset.sum_ite_eq' (Finset.range (m + 1)) m, if_pos (by simp), if_pos (by simp)] at hs
    have h := coeff_oneY_of_mem_lie (hl 1) m m le_rfl
    rw [Nat.sub_self, hm.neg_one_pow, Nat.choose_self, Nat.cast_one, mul_one] at h
    linear_combination (-1 / 2 : K) * hs + (1 / 2 : K) * h
  -- the rotations of `x ^ m y`
  have key := tr.mk_eq_zero_iff_sum_coeff_rotate.1 (by
    rw [map_sub, ← div_apply, hb, sub_self] :
    tr.mk ((∑ k, gen k * partialDeriv k (g k)) - (evalSeries b (gen 0) + evalSeries b (gen 1) -
      evalSeries b (gen 0 + gen 1))) = 0) (oneY m 0) (by simp [oneY])
  have hlen : (oneY m 0).length = m + 1 := by simp [oneY]
  have hrot : ∀ i ≤ m, (oneY m 0).rotate i = oneY (m - i) i := fun i hi => by
    rw [List.rotate_eq_drop_append_take (by rw [hlen]; omega), oneY,
      List.drop_append_of_le_length (by simpa using hi),
      List.take_append_of_le_length (by simpa using hi)]
    simp [List.drop_replicate, List.take_replicate, min_eq_left hi]
  have hval : ∀ i ∈ Finset.range (m + 1), coeff ((oneY m 0).rotate i)
      ((∑ k, gen k * partialDeriv k (g k)) - (evalSeries b (gen 0) + evalSeries b (gen 1) -
        evalSeries b (gen 0 + gen 1))) = PowerSeries.coeff (m + 1) b := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hrot i hi']
    have hpow : ∀ (j : ℕ) (v : List (Fin 2)),
        coeff v ((gen 0 + gen 1 : Ass K (Fin 2)) ^ j) = if v.length = j then 1 else 0 := by
      intro j
      induction j with
      | zero => simp [coeff_one]
      | succ j ih =>
        intro v
        rw [pow_succ', add_mul, map_add, coeff_gen_mul, coeff_gen_mul, ih]
        cases v with
        | nil => simp
        | cons x v => fin_cases x <;> simp <;> congr
    have hmix : ∀ (z : Fin 2) j, coeff (oneY (m - i) i) ((gen z : Ass K (Fin 2)) ^ j) = 0 := by
      intro z j
      rw [coeff_gen_pow, if_neg]
      intro e
      have h0' : (0 : Fin 2) ∈ oneY (m - i) i := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · have : m ≠ 0 := fun e => by simp [e] at hm
          exact List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_replicate.2 ⟨by omega, rfl⟩))
      have h1' : (1 : Fin 2) ∈ oneY (m - i) i := by simp [oneY]
      rw [e, List.mem_replicate] at h0' h1'
      exact absurd (h0'.2.trans h1'.2.symm) (by decide)
    have hlen' : (oneY (m - i) i).length = m + 1 := by simp [oneY]; omega
    have hd : coeff (oneY (m - i) i) (∑ k, gen k * partialDeriv k (g k)) = 0 := by
      rw [map_sum, Fin.sum_univ_two, coeff_gen_mul, coeff_gen_mul, coeff_partialDeriv,
        coeff_partialDeriv]
      rcases eq_or_lt_of_le hi' with rfl | hlt
      · simp [oneY]
        simpa [oneY] using h1
      · have e : m - i = m - (i + 1) + 1 := by omega
        have e' : oneY (m - (i + 1)) i ++ [0] = oneY (m - (i + 1)) (i + 1) := by
          simp [oneY, List.replicate_succ']
        simp [oneY, e, List.replicate_succ] at e' ⊢
        have := h0 (i + 1) (by omega)
        simp [oneY, List.replicate_succ] at this
        simpa [List.replicate_succ', e'] using this
    simp only [map_sub, map_add, hd, Ass.coeff_evalSeries, hmix, mul_zero, Finset.sum_const_zero,
      hpow, hlen', mul_ite, mul_one, add_zero, zero_add, zero_sub, sub_neg_eq_add,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_add_one, ↓reduceIte]
  rw [hlen, Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
  exact (mul_eq_zero.1 key).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))

/-- **The cocycle of `exp g` is the divergence of `g`** when `exp g` fixes `x + y` and the
cocycle is the class of `b(x) + b(y) - b(x + y)`. -/
theorem div_eq_of_tanExp_fix {g : Fin 2 → Ass K (Fin 2)} (hg : g ∈ tder K 2)
    (hfix : tanExp g (gen 0 + gen 1) = gen 0 + gen 1) {b : PowerSeries K}
    (hb : jac g = tr.mk (evalSeries b (gen 0) + evalSeries b (gen 1) -
      evalSeries b (gen 0 + gen 1))) :
    div g = tr.mk (evalSeries b (gen 0) + evalSeries b (gen 1) -
      evalSeries b (gen 0 + gen 1)) := by
  set β : Ass K (Fin 2) := evalSeries b (gen 0) + evalSeries b (gen 1) -
    evalSeries b (gen 0 + gen 1) with hβ
  set R : Ass K (Fin 2) := ∑ k, gen k * partialDeriv k (g k) with hR
  -- the cocycle is linear along `s g` for the powers of one half
  have hs : ∀ k : ℕ, jac (((2 : K)⁻¹) ^ k • g) = ((2 : K)⁻¹) ^ k • tr.mk β := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_smul, one_smul, hb]
    | succ k ih =>
      have e : evalSeries (((2 : K)⁻¹) ^ k • b) (gen 0) +
          evalSeries (((2 : K)⁻¹) ^ k • b) (gen 1) -
          evalSeries (((2 : K)⁻¹) ^ k • b) (gen 0 + gen 1) = ((2 : K)⁻¹) ^ k • β := by
        simp only [hβ, Ass.evalSeries_smul, smul_add, smul_sub]
      have h := jac_half_of_tanExp_fix (Submodule.smul_mem _ (((2 : K)⁻¹) ^ k) hg)
        (tanExp_apply_of_tupleDer_eq_zero _ (by
          rw [tupleDer_smul, LinearMap.smul_apply,
            tupleDer_apply_eq_zero_of_tanExp_apply_eq g hfix, smul_zero]))
        (b := ((2 : K)⁻¹) ^ k • b) (by rw [e, map_smul, ih])
      rw [smul_smul, ← pow_succ'] at h
      rw [h, e, map_smul, smul_smul, ← pow_succ']
  rw [← sub_eq_zero, div_apply, ← map_sub, ← hR, tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w hw
  let ρ : Ass K (Fin 2) →ₗ[K] K := ∑ i ∈ Finset.range w.length, coeff (w.rotate i)
  have hρ : ∀ f, ρ f = ∑ i ∈ Finset.range w.length, coeff (w.rotate i) f := fun f => by
    simp [ρ]
  rw [← hρ, map_sub, sub_eq_zero]
  -- the polynomial in `s`
  let a : ℕ → K := fun j => ((j + 1).factorial : K)⁻¹ * ρ ((tupleDer g ^ j) R)
  let p : Polynomial K := ∑ j ∈ Finset.range (w.length + 1),
    Polynomial.C (a j) * Polynomial.X ^ (j + 1) - Polynomial.C (ρ β) * Polynomial.X
  have hroot : ∀ k : ℕ, p.eval (((2 : K)⁻¹) ^ k) = 0 := by
    intro k
    set s : K := ((2 : K)⁻¹) ^ k
    have h := hs k
    rw [jac, ← map_smul, ← sub_eq_zero, ← map_sub, tr.mk_eq_zero_iff_sum_coeff_rotate] at h
    have h' := h w hw
    rw [← hρ, map_sub, map_smul, sub_eq_zero] at h'
    have hsum : ρ (Ass.sum fun j => ((j + 1).factorial : K)⁻¹ •
        (tupleDer (s • g) ^ j) (∑ l, gen l * partialDeriv l ((s • g) l))) =
        ∑ j ∈ Finset.range (w.length + 1), a j * s ^ (j + 1) := by
      have hR' : ∑ l, gen l * partialDeriv l ((s • g) l) = s • R := by
        simp [hR, Pi.smul_apply]
      rw [hρ, hR']
      simp only [coeff_sum, List.length_rotate, a, hρ, map_smul, tupleDer_smul, smul_pow,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [p, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hsum, h', smul_eq_mul]
    ring
  have hinj : Function.Injective fun k : ℕ => ((2 : K)⁻¹) ^ k := by
    intro i j h
    simp only [inv_pow, inv_inj] at h
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hroot k))
  have h1 := congrArg (fun q : Polynomial K => q.coeff 1) hp
  simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single 0 (fun j _ hj => if_neg (by omega)) (fun h => absurd (by simp) h)] at h1
  simpa [a, sub_eq_zero] using h1

/-- **The Duflo functions of two solutions have the same even part.** -/
theorem coeff_eq_of_isDufloFunction_of_even {u v : tder K 2} (hu : IsSolution u)
    (hv : IsSolution v) {a a' : PowerSeries K} (ha : IsDufloFunction u a)
    (ha' : IsDufloFunction v a') {n : ℕ} (he : Even n) :
    PowerSeries.coeff n a = PowerSeries.coeff n a' := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [PowerSeries.X_pow_dvd_iff.mp ha.1 n hn, PowerSeries.X_pow_dvd_iff.mp ha'.1 n hn]
  obtain ⟨u, hud⟩ := u
  obtain ⟨v, hvd⟩ := v
  have h1 : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1) := hu.1
  have hnu : -u ∈ tder K 2 := (tder K 2).neg_mem hud
  have hgd : bch (-u) v ∈ tder K 2 := bch_mem_tder hnu hvd
  have hE : tanExp (bch (-u) v) = tanExp (-u) * tanExp v :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hnu) (tder_le_tupleDegGE_one 2 hvd)
  have hback : tanExp (-u) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
    rw [← h1]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
  have hfix : tanExp (bch (-u) v) (gen 0 + gen 1) = gen 0 + gen 1 := by
    rw [hE, Module.End.mul_apply,
      show tanExp v (gen 0 + gen 1) = ch (gen 0) (gen 1) from hv.1, hback]
  have hj : jac (bch (-u) v) = tr.mk (evalSeries (a' + (-a)) (gen 0) +
      evalSeries (a' + (-a)) (gen 1) - evalSeries (a' + (-a)) (gen 0 + gen 1)) := by
    rw [jac_of_tanExp_eq_mul hnu hvd hgd hE, jac_neg_of_mem_tder hud,
      show jac u = _ from ha.2, show jac v = _ from ha'.2,
      tr_map_tanExp_mk_duflo hnu a (coeff_nil_ch _ _) hback,
      tr_map_tanExp_mk_duflo hnu a' (coeff_nil_ch _ _) hback]
    simp only [Ass.evalSeries_add, evalSeries_neg, map_sub, map_add, map_neg]
    abel
  have h := coeff_eq_zero_of_div_eq hgd (tupleDer_apply_eq_zero_of_tanExp_apply_eq _ hfix)
    (div_eq_of_tanExp_fix hgd hfix hj) hn he
  rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

end KV
