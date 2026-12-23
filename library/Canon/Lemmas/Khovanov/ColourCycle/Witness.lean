/-
Values of expanded generators at one state and one colouring, in exact arithmetic.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Glue
import Mathlib.NumberTheory.Real.Irrational

/-!
# Values at one colouring

The values of coefficients, and of expanded generators, at a colouring lie in `ℤ[√2, i]`.  Here
they are computed as four integers, so that a value can be shown to be nonzero.

* `KhovanovB.ColourCycle.SurdInt`: four integers standing for an element of `ℤ[√2, i]`.
* `KhovanovB.ColourCycle.toComplex_glueAt`: the value of an expanded generator.
* `KhovanovB.ColourCycle.SurdInt.toComplex_ne_zero`: four integers of which some are nonzero give
  a nonzero number.
-/

namespace KhovanovB

namespace ColourCycle

open LeeCube

/-- Four integers standing for `a + b i + (c + d i) √2`. -/
structure SurdInt where
  /-- The coefficient of `1`. -/
  one : ℤ
  /-- The coefficient of `i`. -/
  imag : ℤ
  /-- The coefficient of `√2`. -/
  sqrt : ℤ
  /-- The coefficient of `√2 i`. -/
  sqrtImag : ℤ

/-- The complex number of four integers. -/
noncomputable def SurdInt.toComplex (q : SurdInt) : ℂ :=
  ((q.one : ℂ) + q.imag * Complex.I) +
    ((q.sqrt : ℂ) + q.sqrtImag * Complex.I) * (Real.sqrt 2 : ℂ)

/-- Zero. -/
def SurdInt.zero : SurdInt := ⟨Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0⟩

/-- The number of zero. -/
theorem SurdInt.toComplex_zero : SurdInt.zero.toComplex = 0 := by
  simp [SurdInt.zero, SurdInt.toComplex]

/-- Whether the four integers vanish. -/
def SurdInt.isZero : SurdInt → Bool
  | ⟨a, b, c, d⟩ => Nat.beq (a.natAbs + b.natAbs + c.natAbs + d.natAbs) 0

/-- Vanishing integers give zero. -/
theorem SurdInt.toComplex_of_isZero {q : SurdInt} (h : q.isZero = true) : q.toComplex = 0 := by
  obtain ⟨a, b, c, d⟩ := q
  have := Nat.eq_of_beq_eq_true h
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
    ⟨by omega, by omega, by omega, by omega⟩
  simp [SurdInt.toComplex]

/-- The sum. -/
def SurdInt.add : SurdInt → SurdInt → SurdInt
  | ⟨a, b, c, d⟩, ⟨a', b', c', d'⟩ => ⟨a + a', b + b', c + c', d + d'⟩

/-- The number of a sum. -/
theorem SurdInt.toComplex_add (p q : SurdInt) :
    (p.add q).toComplex = p.toComplex + q.toComplex := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  simp only [SurdInt.add, SurdInt.toComplex]
  push_cast
  ring

/-- The product. -/
def SurdInt.mul : SurdInt → SurdInt → SurdInt
  | ⟨a, b, c, d⟩, ⟨a', b', c', d'⟩ =>
    ⟨a * a' - b * b' + 2 * (c * c' - d * d'), a * b' + b * a' + 2 * (c * d' + d * c'),
      a * c' - b * d' + (c * a' - d * b'), a * d' + b * c' + (c * b' + d * a')⟩

/-- The number of a product. -/
theorem SurdInt.toComplex_mul (p q : SurdInt) :
    (p.mul q).toComplex = p.toComplex * q.toComplex := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [SurdInt.mul, SurdInt.toComplex]
  push_cast
  linear_combination (-((c : ℂ) + d * Complex.I) * ((c' : ℂ) + d' * Complex.I)) * h2 +
    (-((b : ℂ) * b') - 2 * d * d' -
      ((b : ℂ) * d' + d * b') * (Real.sqrt 2 : ℂ)) * Complex.I_mul_I

/-- Some nonzero integers give a nonzero number: the square root of two is irrational. -/
theorem SurdInt.toComplex_ne_zero {q : SurdInt} (h : q.isZero = false) : q.toComplex ≠ 0 := by
  obtain ⟨a, b, c, d⟩ := q
  intro h0
  have hre : ((a : ℝ) + c * Real.sqrt 2) = 0 := by
    have := congrArg Complex.re h0
    simpa [SurdInt.toComplex] using this
  have him : ((b : ℝ) + d * Real.sqrt 2) = 0 := by
    have := congrArg Complex.im h0
    simpa [SurdInt.toComplex] using this
  have key : ∀ x y : ℤ, ((x : ℝ) + y * Real.sqrt 2) = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    by_cases hy : y = 0
    · subst hy
      simp at hxy
      exact ⟨hxy, rfl⟩
    · exfalso
      refine irrational_sqrt_two ⟨-x / y, ?_⟩
      have hy' : (y : ℝ) ≠ 0 := Int.cast_ne_zero.2 hy
      push_cast
      field_simp
      linarith
  obtain ⟨ha, hc⟩ := key a c hre
  obtain ⟨hb, hd⟩ := key b d him
  subst ha hb hc hd
  simp [SurdInt.isZero] at h

/-- The number `c √2^L i^m`. -/
def SurdInt.monomial (c : ℤ) (L m : ℕ) : SurdInt :=
  let v : ℤ := (if m / 2 % 2 = 1 then -c else c) * ((2 ^ (L / 2) : ℕ) : ℤ)
  if L % 2 = 0 then (if m % 2 = 0 then ⟨v, 0, 0, 0⟩ else ⟨0, v, 0, 0⟩)
  else (if m % 2 = 0 then ⟨0, 0, v, 0⟩ else ⟨0, 0, 0, v⟩)

/-- The number of a monomial. -/
theorem SurdInt.toComplex_monomial (c : ℤ) (L m : ℕ) :
    (SurdInt.monomial c L m).toComplex = (c : ℂ) * (Real.sqrt 2 : ℂ) ^ L * Complex.I ^ m := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hL : (Real.sqrt 2 : ℂ) ^ L = 2 ^ (L / 2) * (Real.sqrt 2 : ℂ) ^ (L % 2) := by
    rw [← h2, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hm : Complex.I ^ m = (-1) ^ (m / 2) * Complex.I ^ (m % 2) := by
    rw [← Complex.I_sq, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hs : ((if m / 2 % 2 = 1 then -c else c : ℤ) : ℂ) = (c : ℂ) * (-1) ^ (m / 2) := by
    rw [← Nat.mod_add_div (m / 2) 2, pow_add, pow_mul]
    rcases Nat.mod_two_eq_zero_or_one (m / 2) with h | h <;> simp [h]
  rcases Nat.mod_two_eq_zero_or_one L with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;>
      simp only [SurdInt.monomial, h, h', if_true, Nat.one_ne_zero, if_false] <;>
      simp only [SurdInt.toComplex, hL, hm, h, h', Int.cast_mul, hs,
        Int.cast_zero, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, pow_zero,
        pow_one, mul_one] <;>
      ring

/-- The value of a coefficient at a colouring. -/
def Coefficient.valueAt (k : ℕ → Bool) (E : Coefficient) : SurdInt :=
  if allEqual k E.flips then
    SurdInt.monomial
      (E.terms.map fun t => if t.2.countP (fun x => k x) % 2 = 1 then -t.1 else t.1).sum
      E.flips.length (trueCount k E.flips)
  else SurdInt.zero

/-- The computed value of a coefficient is its value. -/
theorem Coefficient.toComplex_valueAt (k : ℕ → Bool) (E : Coefficient) :
    (E.valueAt k).toComplex = E.value k := by
  have hmon : ∀ S : List ℕ, monValue k S = if S.countP (fun x => k x) % 2 = 1 then -1 else 1 := by
    intro S
    induction S with
    | nil => simp [monValue]
    | cons x S ih =>
      simp only [monValue, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      rcases Bool.eq_false_or_eq_true (k x) with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one (S.countP fun x => k x) with h' | h' <;>
          simp [h, h', sg, Nat.add_mod]
  have hsum : ∀ T : List (ℤ × List ℕ),
      (((T.map fun t => if t.2.countP (fun x => k x) % 2 = 1 then -t.1 else t.1).sum : ℤ) : ℂ) =
        (T.map fun t => (t.1 : ℂ) * monValue k t.2).sum := by
    intro T
    induction T with
    | nil => simp
    | cons t T ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih, hmon]
      split_ifs <;> simp
  rw [Coefficient.value, prod_pairValue, Coefficient.valueAt]
  split_ifs
  · rw [SurdInt.toComplex_monomial, hsum]
    ring
  · rw [SurdInt.toComplex_zero, zero_mul]

/-- The value of an expanded generator from the values of the two halves; a half is evaluated
only where its height fits the state. -/
def glueAt (T A B : Layer) (oa ob : ℕ) (k : ℕ → Bool) (wa wb : ℕ → SurdInt) (g : ℕ) : SurdInt :=
  List.rec (motive := fun _ => SurdInt) SurdInt.zero
    (fun t _ ih => Bool.rec ih
      (match wa t.1 with
        | a => Bool.rec ((((t.2.2.valueAt k).mul a).mul (wb t.2.1)).add ih) ih a.isZero)
      (Nat.beq (A.gen t.1).ones oa && Nat.beq (B.gen t.2.1).ones ob && allEqual k t.2.2.flips))
    (T.gen g).inc

variable {N : ℕ} [NeZero N] {π : (ℕ → Bool) → Equiv.Perm (Fin N)} {La Lb : List ℕ}
  {A B : Layer} {va vb : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ}

/-- The value of a single crossing. -/
def leafAt (c : ℕ) (s : ℕ → Bool) (g : ℕ) : SurdInt :=
  Bool.rec SurdInt.zero ⟨Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0⟩
    (decide (g < 2) && decide (s c = (g == 1)))

omit [NeZero N] in
/-- The computed value of a single crossing. -/
theorem toComplex_leafAt (c : ℕ) (s : ℕ → Bool) (κ : Fin N → Bool) (g : ℕ) :
    (leafAt c s g).toComplex = leafValue c g s κ := by
  unfold leafAt leafValue
  by_cases h1 : g < 2 <;> by_cases h2 : s c = (g == 1) <;>
    simp [h1, h2, SurdInt.toComplex, SurdInt.zero]

/-- **The computed value of an expanded generator.** -/
theorem toComplex_glueAt (ha : IsPiece π La A va) (hb : IsPiece π Lb B vb) (T : Layer)
    {s : ℕ → Bool} {κ : Fin N → Bool} {oa ob : ℕ} (hoa : La.countP s = oa)
    (hob : Lb.countP s = ob) {wa wb : ℕ → SurdInt}
    (hwa : ∀ g < A.checked, (wa g).toComplex = va g s κ)
    (hwb : ∀ g < B.checked, (wb g).toComplex = vb g s κ) {g : ℕ}
    (hcheck : ∀ t ∈ (T.gen g).inc, t.1 < A.checked ∧ t.2.1 < B.checked) :
    (glueAt T A B oa ob (onNumbers κ) wa wb g).toComplex = glue T va vb g s κ := by
  unfold glueAt glue
  revert hcheck
  induction (T.gen g).inc with
  | nil => exact fun _ => by simp [SurdInt.toComplex_zero]
  | cons t l ih =>
    intro hcheck
    obtain ⟨ca, cb⟩ := hcheck t List.mem_cons_self
    have ih' := ih fun u hu => hcheck u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, List.sum_cons, ← ih']
    cases hc : Nat.beq (A.gen t.1).ones oa && Nat.beq (B.gen t.2.1).ones ob &&
        allEqual (onNumbers κ) t.2.2.flips
    · have h0 : t.2.2.value (onNumbers κ) * va t.1 s κ * vb t.2.1 s κ = 0 := by
        simp only [Bool.and_eq_false_iff] at hc
        rcases hc with (hc | hc) | hc
        · by_cases hv : va t.1 s = 0
          · simp [hv]
          · rw [← ha.ones _ ca s hv, hoa, Nat.beq_refl] at hc
            cases hc
        · by_cases hv : vb t.2.1 s = 0
          · simp [hv]
          · rw [← hb.ones _ cb s hv, hob, Nat.beq_refl] at hc
            cases hc
        · rw [Coefficient.value, prod_pairValue, hc]
          simp
      rw [h0, zero_add]
      simp only [hc]
    · simp only [hc]
      cases hz : (wa t.1).isZero
      · simp only [SurdInt.toComplex_add, SurdInt.toComplex_mul,
          Coefficient.toComplex_valueAt, hwa _ ca, hwb _ cb]
      · simp only [← hwa _ ca, SurdInt.toComplex_of_isZero hz]
        ring

end ColourCycle

end KhovanovB
