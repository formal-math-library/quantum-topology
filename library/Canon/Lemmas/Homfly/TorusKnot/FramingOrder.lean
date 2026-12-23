/-
The order in the framing of the connected parts of framed products.
-/
import Canon.Lemmas.Homfly.TorusKnot.Insertion
import Canon.Lemmas.Homfly.TorusKnot.Numerator

/-!
# The order in the framing

Over `K((τ))` take the framing to be `τ`.  A shift by a multiple of `τ` changes a function by
terms of higher order in `τ` and a vertex series at a positive index has order at least one.  So
the connected part of a framed product with `n + 1` positive exponents is divisible by `τ ^ n`:
at framing `0` only the products with one exponent are connected.

## Main definitions

* `Homfly.TorusKnot.OrderGE d x`: no power of `τ` below `d` occurs in `x`.

## Main results

* `Homfly.TorusKnot.coeffOrderGE_cumulant`: the cumulant of `n + 1` exponents has order `n`.
* `Homfly.TorusKnot.orderGE_eval_cumulant`: the same after an evaluation free of `τ`.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The framing `τ` in `K((τ))`. -/
def framingVar : LaurentSeries K := HahnSeries.single 1 1

/-- No power of `τ` below `d` occurs. -/
def OrderGE (d : ℤ) (x : LaurentSeries (LaurentSeries K)) : Prop :=
  ∀ e n, n < d → (x.coeff e).coeff n = 0

/-- No power of `τ` below `d` occurs in any coefficient. -/
def CoeffOrderGE (d : ℤ) (G : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))) : Prop :=
  ∀ ν, OrderGE d (MvPolynomial.coeff ν G)

/-- Rational multiples of series are taken coefficient by coefficient. -/
theorem coeff_algebraMap_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    [Algebra ℚ (LaurentSeries R)] (q : ℚ) (x : LaurentSeries R) (e : ℤ) :
    (algebraMap ℚ (LaurentSeries R) q * x).coeff e = algebraMap ℚ R q * x.coeff e := by
  rw [RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (LaurentSeries R))
      ((HahnSeries.C (Γ := ℤ)).comp (algebraMap ℚ R))) q, RingHom.comp_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul]

variable {d d' : ℤ}

omit [Algebra ℚ K] in
theorem OrderGE.zero : OrderGE d (0 : LaurentSeries (LaurentSeries K)) := fun e n _ => by simp

omit [Algebra ℚ K] in
theorem OrderGE.mono {x : LaurentSeries (LaurentSeries K)} (h : OrderGE d x) (hd : d' ≤ d) :
    OrderGE d' x := fun e n hn => h e n (hn.trans_le hd)

omit [Algebra ℚ K] in
theorem OrderGE.add {x y : LaurentSeries (LaurentSeries K)} (hx : OrderGE d x) (hy : OrderGE d y) :
    OrderGE d (x + y) := fun e n hn => by simp [hx e n hn, hy e n hn]

omit [Algebra ℚ K] in
theorem OrderGE.sum {ι : Type*} {s : Finset ι} {f : ι → LaurentSeries (LaurentSeries K)}
    (h : ∀ i ∈ s, OrderGE d (f i)) : OrderGE d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OrderGE d) (fun _ _ => .add) .zero h

omit [Algebra ℚ K] in
theorem OrderGE.mul {x y : LaurentSeries (LaurentSeries K)} (hx : OrderGE d x)
    (hy : OrderGE d' y) : OrderGE (d + d') (x * y) := fun e n hn => by
  rw [HahnSeries.coeff_mul, ← HahnSeries.coeff.addMonoidHom_apply, map_sum]
  refine Finset.sum_eq_zero fun ij _ => ?_
  rw [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl => ?_
  have hsum := (Finset.mem_antidiagonal.1 hkl).2.2
  rcases lt_or_ge kl.1 d with h | h
  · rw [hx _ _ h, zero_mul]
  · rw [hy _ _ (show kl.2 < d' by omega), mul_zero]

omit [Algebra ℚ K] in
theorem OrderGE.one : OrderGE 0 (1 : LaurentSeries (LaurentSeries K)) := fun e n hn => by
  rw [HahnSeries.coeff_one]
  split_ifs
  · rw [HahnSeries.coeff_one, if_neg hn.ne]
  · simp

omit [Algebra ℚ K] in
theorem CoeffOrderGE.zero : CoeffOrderGE d (0 : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))) :=
  fun ν => by simpa using OrderGE.zero

omit [Algebra ℚ K] in
theorem CoeffOrderGE.mono {G : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))}
    (h : CoeffOrderGE d G) (hd : d' ≤ d) : CoeffOrderGE d' G := fun ν => (h ν).mono hd

omit [Algebra ℚ K] in
theorem CoeffOrderGE.add {G H : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))}
    (hG : CoeffOrderGE d G) (hH : CoeffOrderGE d H) : CoeffOrderGE d (G + H) := fun ν => by
  rw [MvPolynomial.coeff_add]
  exact (hG ν).add (hH ν)

omit [Algebra ℚ K] in
theorem CoeffOrderGE.sum {ι : Type*} {s : Finset ι}
    {G : ι → MvPolynomial ℕ (LaurentSeries (LaurentSeries K))}
    (h : ∀ i ∈ s, CoeffOrderGE d (G i)) : CoeffOrderGE d (∑ i ∈ s, G i) :=
  Finset.sum_induction G (CoeffOrderGE d) (fun _ _ => .add) .zero h

omit [Algebra ℚ K] in
theorem CoeffOrderGE.mul {G H : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))}
    (hG : CoeffOrderGE d G) (hH : CoeffOrderGE d' H) : CoeffOrderGE (d + d') (G * H) := fun ν => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact OrderGE.sum fun x _ => (hG x.1).mul (hH x.2)

omit [Algebra ℚ K] in
theorem CoeffOrderGE.C {c : LaurentSeries (LaurentSeries K)} (hc : OrderGE d c) :
    CoeffOrderGE d (MvPolynomial.C c) := fun ν => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  exacts [hc, .zero]

omit [Algebra ℚ K] in
theorem CoeffOrderGE.X (j : ℕ) :
    CoeffOrderGE 0 (MvPolynomial.X j : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))) :=
  fun ν => by
    classical
    rw [MvPolynomial.coeff_X]
    split_ifs
    exacts [.one, .zero]

omit [Algebra ℚ K] in
/-- An evaluation free of negative powers of `τ` keeps the order. -/
theorem CoeffOrderGE.eval {G : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))}
    (hG : CoeffOrderGE d G) {v : ℕ → LaurentSeries (LaurentSeries K)} (hv : ∀ j, OrderGE 0 (v j)) :
    OrderGE d (MvPolynomial.eval v G) := by
  classical
  rw [MvPolynomial.eval_eq]
  refine OrderGE.sum fun ν _ => ?_
  have hp : OrderGE 0 (∏ i ∈ ν.support, v i ^ ν i) :=
    Finset.prod_induction _ (OrderGE 0) (fun _ _ ha hb => by simpa using ha.mul hb) .one
      fun i _ => by
        induction ν i with
        | zero => simpa using OrderGE.one
        | succ r ih => simpa [pow_succ] using ih.mul (hv i)
  simpa using (hG ν).mul hp

/-- `ς` of an argument of positive order has positive order. -/
theorem orderGE_varsigma {a : LaurentSeries K} (ha : ∀ n < 1, a.coeff n = 0) :
    OrderGE 1 (varsigma a) := by
  have hpow : ∀ (r : ℕ), ∀ n : ℤ, n < r → (a ^ r).coeff n = 0 := fun r => by
    induction r with
    | zero => intro n hn; rw [pow_zero, HahnSeries.coeff_one, if_neg (by omega)]
    | succ r ih =>
      intro n hn
      rw [pow_succ, HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hsum := (Finset.mem_antidiagonal.1 hij).2.2
      rcases lt_or_ge ij.1 (r : ℤ) with h | h
      · rw [ih _ h, zero_mul]
      · rw [ha _ (by omega), mul_zero]
  intro e n hn
  rw [varsigma_eq]
  rcases lt_or_ge e 0 with he | he
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    · simp
    · rintro ⟨j, hj⟩
      simp at hj
      omega
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le he
  rw [HahnSeries.ofPowerSeries_apply_coeff]
  rcases j with _ | j
  · simp
  rw [PowerSeries.coeff_succ_X_mul, sinhSeries, PowerSeries.coeff_mk, Algebra.smul_def,
    coeff_algebraMap_mul, hpow _ _ (by omega), mul_zero]

/-- The inverse of `ς(c τ)` has order at least `-1`. -/
theorem orderGE_inv_varsigma {c : K} (hc : c ≠ 0) :
    OrderGE (-1) (varsigma (HahnSeries.single (1 : ℤ) c))⁻¹ := by
  rw [inv_varsigma_eq (by simpa using hc)]
  have h1 : OrderGE (-1) (HahnSeries.single (-1 : ℤ) (HahnSeries.single (1 : ℤ) c)⁻¹) :=
    fun e n hn => by
    rw [HahnSeries.coeff_single]
    split_ifs
    · rw [HahnSeries.inv_single, HahnSeries.coeff_single_of_ne hn.ne]
    · simp
  have h2 : OrderGE 0 (HahnSeries.ofPowerSeries ℤ (LaurentSeries K)
      (invSinh (HahnSeries.single (1 : ℤ) c))) := fun e n hn => by
    rcases lt_or_ge e 0 with he | he
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      · simp
      · rintro ⟨j, hj⟩
        simp at hj
        omega
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le he
    rw [HahnSeries.ofPowerSeries_apply_coeff, invSinh, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, mul_comm, coeff_algebraMap_mul,
      HahnSeries.single_pow, HahnSeries.coeff_single_of_ne (by simp; omega), mul_zero]
  simpa using h1.mul h2

/-- A vertex series at a positive index has order at least one. -/
theorem coeffOrderGE_vertexCoeff {a : LaurentSeries K} (ha : ∀ n < 1, a.coeff n = 0) :
    ∀ n : ℕ, CoeffOrderGE (if n = 0 then 0 else 1) (vertexCoeff a n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [vertexCoeff, completeOfPowerSum] using CoeffOrderGE.C (K := K) OrderGE.one
    | succ n =>
      rw [if_neg n.succ_ne_zero, vertexCoeff, completeOfPowerSum, Algebra.smul_def]
      have hq : CoeffOrderGE 0 (algebraMap ℚ
          (MvPolynomial ℕ (LaurentSeries (LaurentSeries K))) ((n : ℚ) + 1)⁻¹) := by
        rw [IsScalarTower.algebraMap_apply ℚ (LaurentSeries (LaurentSeries K))
          (MvPolynomial ℕ (LaurentSeries (LaurentSeries K)))]
        refine CoeffOrderGE.C fun e m hm => ?_
        rw [← mul_one (algebraMap ℚ (LaurentSeries (LaurentSeries K)) _), coeff_algebraMap_mul,
          coeff_algebraMap_mul, OrderGE.one e m hm, mul_zero]
      simpa using hq.mul (CoeffOrderGE.sum (d := 1) fun i _ => by
        have hk : ∀ m < 1, (((((i : ℕ) + 1 : ℕ) : LaurentSeries K)) * a).coeff m = 0 :=
          fun m hm => by rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, ha m hm, smul_zero]
        have h1 := (CoeffOrderGE.C (orderGE_varsigma hk)).mul (CoeffOrderGE.X (K := K) ((i : ℕ) + 1 - 1))
        have h2 : CoeffOrderGE 0 (completeOfPowerSum (fun k => MvPolynomial.C
            (varsigma ((k : LaurentSeries K) * a)) * MvPolynomial.X (k - 1)) (n - i)) :=
          (ih (n - i) (by omega)).mono (by split_ifs <;> norm_num)
        simpa using h1.mul h2)

/-- Multiplication by a shifted power sum keeps the order. -/
theorem coeffOrderGE_coeff_shift_X_mul {a : LaurentSeries K} (ha : ∀ n < 1, a.coeff n = 0) (i : ℕ)
    {P : Polynomial (MvPolynomial ℕ (LaurentSeries (LaurentSeries K)))}
    (hP : ∀ j, CoeffOrderGE (if j = 0 then (0 : ℤ) else 1) (P.coeff j)) (j : ℕ) :
    CoeffOrderGE (if j = 0 then (0 : ℤ) else 1) ((shift a (MvPolynomial.X i) * P).coeff j) := by
  have hs : shift a (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) +
      Polynomial.C (MvPolynomial.C (varsigma (((i + 1 : ℕ) : LaurentSeries K) * a))) *
        Polynomial.X ^ (i + 1) := by
    rw [shift, MvPolynomial.eval₂Hom_X']
  have hk : ∀ m < 1, (((i + 1 : ℕ) : LaurentSeries K) * a).coeff m = 0 :=
    fun m hm => by rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, ha m hm, smul_zero]
  rw [hs, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  refine CoeffOrderGE.add (((CoeffOrderGE.X i).mul (hP j)).mono (zero_add _).ge) ?_
  by_cases h1 : i + 1 ≤ j
  · have hd : (if j = 0 then (0 : ℤ) else 1) = 1 := if_neg (by omega)
    rw [if_pos h1, hd]
    refine ((CoeffOrderGE.C (orderGE_varsigma hk)).mul (hP (j - (i + 1)))).mono ?_
    have : (0 : ℤ) ≤ if j - (i + 1) = 0 then (0 : ℤ) else 1 := by split_ifs <;> norm_num
    omega
  · rw [if_neg h1, mul_zero]
    exact .zero

/-- The shift by an argument of positive order keeps the order. -/
theorem coeffOrderGE_coeff_shift {a : LaurentSeries K} (ha : ∀ n < 1, a.coeff n = 0)
    {G : MvPolynomial ℕ (LaurentSeries (LaurentSeries K))} (hG : CoeffOrderGE d G) (j : ℕ) :
    CoeffOrderGE (if j = 0 then d else d + 1) ((shift a G).coeff j) := by
  classical
  have hmon : ∀ ν : ℕ →₀ ℕ, ∀ j, CoeffOrderGE (if j = 0 then (0 : ℤ) else 1)
      ((shift a (MvPolynomial.monomial ν (1 : LaurentSeries (LaurentSeries K)))).coeff j) := by
    intro ν
    induction ν using Finsupp.induction with
    | zero =>
      intro j
      rw [show MvPolynomial.monomial (0 : ℕ →₀ ℕ) (1 : LaurentSeries (LaurentSeries K)) = 1 from rfl,
        map_one, Polynomial.coeff_one]
      split_ifs
      exacts [by simpa using CoeffOrderGE.C (K := K) OrderGE.one, .zero]
    | single_add i r ν _ hr ih =>
      clear hr
      induction r with
      | zero => simpa using ih
      | succ r ihr =>
        intro j
        rw [show Finsupp.single i (r + 1) + ν = Finsupp.single i 1 + (Finsupp.single i r + ν) by
            rw [← add_assoc, ← Finsupp.single_add, Nat.add_comm],
          MvPolynomial.monomial_single_add, pow_one, map_mul]
        exact coeffOrderGE_coeff_shift_X_mul ha i ihr j
  rw [← MvPolynomial.support_sum_monomial_coeff G, map_sum, Polynomial.finsetSum_coeff]
  refine CoeffOrderGE.sum fun ν _ => ?_
  rw [show MvPolynomial.monomial ν (MvPolynomial.coeff ν G) =
      MvPolynomial.C (MvPolynomial.coeff ν G) * MvPolynomial.monomial ν 1 by
    rw [MvPolynomial.C_mul_monomial, mul_one], map_mul,
    show shift a (MvPolynomial.C (MvPolynomial.coeff ν G)) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.coeff ν G)) by simp [shift],
    Polynomial.coeff_C_mul]
  exact ((CoeffOrderGE.C (hG ν)).mul (hmon ν j)).mono (by split_ifs <;> omega)

/-- Connected parts of shifts: each exponent raises the order by one. -/
theorem coeffOrderGE_cumulant_aux (n : ℕ) :
    (∀ (L : List ℕ+) {a : LaurentSeries K}, L.length = n → (∀ m < 1, a.coeff m = 0) →
      ∀ j, CoeffOrderGE (n : ℤ)
        ((shiftPart a (framedProduct (framingVar : LaurentSeries K)) (toInts L)).coeff j)) ∧
    (∀ (L : List ℕ+) (m : ℕ+), L.length = n →
      CoeffOrderGE (n : ℤ)
        (cumulant (framedProduct (framingVar : LaurentSeries K)) (m : ℤ) (toInts L))) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hshift : ∀ (L : List ℕ+) {a : LaurentSeries K}, L.length = n → (∀ m < 1, a.coeff m = 0) →
        ∀ j, CoeffOrderGE (n : ℤ)
          ((shiftPart a (framedProduct (framingVar : LaurentSeries K)) (toInts L)).coeff j) := by
      intro L a hL ha j
      match L, hL with
      | [], hL =>
        rw [toInts, List.map_nil, shiftPart_nil _ (framedProduct_nil _), Polynomial.coeff_one,
          ← hL, List.length_nil, Nat.cast_zero]
        split_ifs
        exacts [by simpa using CoeffOrderGE.C (K := K) OrderGE.one, .zero]
      | x :: L, hL =>
        rw [toInts, List.map_cons, shiftPart_cons _ (framedProduct_nil _), splitSum_map]
        rw [List.length_cons] at hL
        rw [splitSum, ← Polynomial.lcoeff_apply, map_list_sum, List.map_map]
        refine List.sum_induction (CoeffOrderGE (n : ℤ)) (fun _ _ => .add) .zero ?_
        intro b hb
        obtain ⟨⟨U, W⟩, hS, rfl⟩ := List.mem_map.1 hb
        have hlen := length_of_mem_splits hS
        dsimp only [Function.comp_apply] at hlen ⊢
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul]
        refine CoeffOrderGE.sum fun kl _ => ?_
        have hC := (ih U.length (by omega)).2 U x rfl
        have hW := (ih W.length (by omega)).1 W rfl ha kl.2
        rw [toInts] at hC hW
        refine (CoeffOrderGE.mul (d := (U.length : ℤ) + 1) ?_ hW).mono (by omega)
        rw [Polynomial.coeff_sub, Polynomial.coeff_C]
        split_ifs with hk
        · rw [hk, Polynomial.coeff_zero_eq_eval_zero]
          have h0 : (shift a (cumulant (framedProduct (framingVar : LaurentSeries K)) (x : ℤ)
              (U.map fun k : ℕ+ => (k : ℤ)))).eval 0 =
              cumulant (framedProduct (framingVar : LaurentSeries K)) (x : ℤ)
                (U.map fun k : ℕ+ => (k : ℤ)) := by
            rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply]
            conv_rhs => rw [← RingHom.id_apply (cumulant _ _ _)]
            congr 1
            refine MvPolynomial.ringHom_ext (fun r => by simp [shift]) fun i => ?_
            simp [shift]
          rw [h0, sub_self]
          exact .zero
        · rw [sub_zero]
          simpa [hk] using coeffOrderGE_coeff_shift ha hC kl.1
    refine ⟨hshift, fun L m hL => ?_⟩
    rw [cumulant_framedProduct, show (framingVar : LaurentSeries K) * (((m : ℕ) : ℤ) :
        LaurentSeries K) = HahnSeries.single (1 : ℤ) ((m : ℕ) : K) by
      rw [Int.cast_natCast, mul_comm, ← nsmul_eq_mul, framingVar]
      ext i
      rw [HahnSeries.coeff_nsmul, Pi.smul_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp]
    have ha : ∀ i < 1, (HahnSeries.single (1 : ℤ) ((m : ℕ) : K)).coeff i = 0 := fun i hi =>
      HahnSeries.coeff_single_of_ne hi.ne
    refine ((CoeffOrderGE.C (orderGE_inv_varsigma (c := ((m : ℕ) : K))
      (by exact_mod_cast m.pos.ne'))).mul (d' := 1 + (n : ℤ)) ?_).mono (by omega)
    show CoeffOrderGE _ (Polynomial.sum _ _)
    refine CoeffOrderGE.sum fun j _ => ?_
    refine CoeffOrderGE.mul ?_ (hshift L hL ha j)
    rw [show ((m : ℕ) : ℤ) + (j : ℤ) = (((m : ℕ) + j : ℕ) : ℤ) by push_cast; ring,
      vertexCoeffInt_natCast]
    simpa [show (m : ℕ) + j ≠ 0 by have := m.pos; omega] using
      coeffOrderGE_vertexCoeff ha ((m : ℕ) + j)

/-- **The cumulant of `n + 1` positive exponents has order `n` in the framing.** -/
theorem coeffOrderGE_cumulant (m : ℕ+) (L : List ℕ+) :
    CoeffOrderGE (L.length : ℤ)
      (cumulant (framedProduct (framingVar : LaurentSeries K)) (m : ℤ) (toInts L)) :=
  (coeffOrderGE_cumulant_aux L.length).2 L m rfl

/-- The same after an evaluation free of negative powers of `τ`. -/
theorem orderGE_eval_cumulant (m : ℕ+) (L : List ℕ+) {v : ℕ → LaurentSeries (LaurentSeries K)}
    (hv : ∀ j, OrderGE 0 (v j)) :
    OrderGE (L.length : ℤ) (MvPolynomial.eval v
      (cumulant (framedProduct (framingVar : LaurentSeries K)) (m : ℤ) (toInts L))) :=
  (coeffOrderGE_cumulant m L).eval hv

end Homfly.TorusKnot
