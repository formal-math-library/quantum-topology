/-
Families of vectors satisfying the three genus two Pieri rules.
-/
import Canon.Lemmas.GenusTwoDAHA.Coefficient
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Int.Init

/-!
# Pieri families

A Pieri family for three elements of an algebra is a family indexed by the excesses of admissible
triples that satisfies the three genus two Pieri rules. The notion is invariant under permuting
the three excesses together with the three elements. In the polynomial ring in three variables
such a family exists: it is defined by one rule at a time and satisfies the other two because the
rules commute.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {s u : K} {M : Type*} [AddCommGroup M] [Module K M]

/-- The raising coefficient is symmetric in its first two excesses. -/
theorem raiseCoeff_comm (a b c : ℤ) : raiseCoeff s u a b c = raiseCoeff s u b a c := by
  simp only [raiseCoeff, pieriDen, add_comm a b]; ring

/-- The lowering coefficient is symmetric in its first two excesses. -/
theorem lowerCoeff_comm (a b c : ℤ) : lowerCoeff s u a b c = lowerCoeff s u b a c := by
  simp only [lowerCoeff, pieriDen, add_comm a b]; ring

/-- One rule is symmetric in the two excesses that it does not distinguish. -/
theorem pieriSum_comm (G : ℤ → ℤ → ℤ → M) (a b c : ℤ) :
    pieriSum s u (fun a b c => G b a c) b a c = pieriSum s u G a b c := by
  simp only [pieriSum, raiseCoeff_comm b a, lowerCoeff_comm b a]
  abel

/-- The raising coefficient does not vanish at non-negative excesses. -/
theorem IsGeneric.raiseCoeff_ne_zero (h : IsGeneric s u) {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : raiseCoeff s u a b c ≠ 0 :=
  div_ne_zero (mul_ne_zero (h.bracket_ne_zero _ 2 (by omega) (by omega) (by omega))
    (h.bracket_one_ne_zero hc)) (h.pieriDen_ne_zero (by omega) (by omega))

/-- One rule depends only on the values at the admissible neighbours. -/
theorem pieriSum_congr {G G' : ℤ → ℤ → ℤ → M} {a b c : ℤ} (h₁ : G a b (c + 1) = G' a b (c + 1))
    (h₂ : b ≠ 0 → G (a + 1) (b - 1) c = G' (a + 1) (b - 1) c)
    (h₃ : a ≠ 0 → G (a - 1) (b + 1) c = G' (a - 1) (b + 1) c)
    (h₄ : c ≠ 0 → G a b (c - 1) = G' a b (c - 1)) :
    pieriSum s u G a b c = pieriSum s u G' a b c := by
  simp only [pieriSum, h₁]
  rcases eq_or_ne b 0 with rfl | hb <;> rcases eq_or_ne a 0 with rfl | ha <;>
    rcases eq_or_ne c 0 with rfl | hc <;> simp_all

/-- The rules distinguishing the third and the first excess commute on every family. -/
theorem pieriThree_pieriOne_comm (h : IsGeneric s u) (G : ℤ → ℤ → ℤ → M) {x y z : ℤ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    pieriThree s u (pieriOne s u G) x y z = pieriOne s u (pieriThree s u G) x y z := by
  have key := pieriThree_pieriTwo_comm h (fun a b c => G b a c) (x := y) hx hz
  simp only [pieriThree, pieriTwo, pieriOne] at key ⊢
  rw [← pieriSum_comm]
  refine key.trans (congrArg (fun H => pieriSum s u H y z x) ?_)
  funext a b c
  exact pieriSum_comm G c a b

/-- The rules distinguishing the second and the first excess commute on every family. -/
theorem pieriTwo_pieriOne_comm (h : IsGeneric s u) (G : ℤ → ℤ → ℤ → M) {x y z : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pieriTwo s u (pieriOne s u G) x y z = pieriOne s u (pieriTwo s u G) x y z := by
  have key := pieriThree_pieriTwo_comm h (fun a b c => G b c a) (x := z) hx hy
  simp only [pieriThree, pieriTwo, pieriOne] at key ⊢
  rw [← pieriSum_comm]
  refine (Eq.trans ?_ key).trans ?_
  · refine congrArg (fun H => pieriSum s u H z x y) ?_
    funext a b c
    exact (pieriSum_comm (fun i j k => G k i j) c a b).symm
  · rw [← pieriSum_comm]
    refine congrArg (fun H => pieriSum s u H y z x) ?_
    funext a b c
    exact (pieriSum_comm (s := s) (u := u) (fun i j k => G j k i) b c a).symm

variable {F : Type*} [CommRing F] [Algebra K F]

variable (s u) in
/-- A family satisfying the three Pieri rules for the elements `p₁`, `p₂`, `p₃`. -/
structure IsPieriFamily (p₁ p₂ p₃ : F) (G : ℤ → ℤ → ℤ → F) : Prop where
  /-- The rule distinguishing the first excess. -/
  one : ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → p₁ * G x y z = pieriOne s u G x y z
  /-- The rule distinguishing the second excess. -/
  two : ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → p₂ * G x y z = pieriTwo s u G x y z
  /-- The rule distinguishing the third excess. -/
  three : ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → p₃ * G x y z = pieriThree s u G x y z

/-- Exchanging the last two excesses keeps a Pieri family. -/
theorem IsPieriFamily.swap {p₁ p₂ p₃ : F} {G : ℤ → ℤ → ℤ → F}
    (hG : IsPieriFamily s u p₁ p₂ p₃ G) :
    IsPieriFamily s u p₁ p₃ p₂ (fun x y z => G x z y) where
  one x y z hx hy hz := (hG.one x z y hx hz hy).trans (pieriSum_comm _ z y x).symm
  two x y z hx hy hz := hG.three x z y hx hz hy
  three x y z hx hy hz := hG.two x z y hx hz hy

/-- Rotating the three excesses keeps a Pieri family. -/
theorem IsPieriFamily.rotate {p₁ p₂ p₃ : F} {G : ℤ → ℤ → ℤ → F}
    (hG : IsPieriFamily s u p₁ p₂ p₃ G) :
    IsPieriFamily s u p₂ p₃ p₁ (fun x y z => G z x y) where
  one x y z hx hy hz := (hG.two z x y hz hx hy).trans (pieriSum_comm _ z y x).symm
  two x y z hx hy hz := (hG.three z x y hz hx hy).trans (pieriSum_comm _ z x y).symm
  three x y z hx hy hz := hG.one z x y hz hx hy

/-- Multiplication passes through one rule. -/
theorem mul_pieriSum (p : F) (G : ℤ → ℤ → ℤ → F) (a b c : ℤ) :
    p * pieriSum s u G a b c = pieriSum s u (fun i j k => p * G i j k) a b c := by
  simp only [pieriSum, mul_add, mul_smul_comm]

/-- An algebra homomorphism carries a Pieri family to a Pieri family. -/
theorem IsPieriFamily.map {p₁ p₂ p₃ : F} {G : ℤ → ℤ → ℤ → F}
    (hG : IsPieriFamily s u p₁ p₂ p₃ G) {E : Type*} [CommRing E] [Algebra K E]
    (f : F →ₐ[K] E) :
    IsPieriFamily s u (f p₁) (f p₂) (f p₃) (fun x y z => f (G x y z)) where
  one x y z hx hy hz := by
    rw [← map_mul, hG.one x y z hx hy hz]; simp [pieriOne, pieriSum]
  two x y z hx hy hz := by
    rw [← map_mul, hG.two x y z hx hy hz]; simp [pieriTwo, pieriSum]
  three x y z hx hy hz := by
    rw [← map_mul, hG.three x y z hx hy hz]; simp [pieriThree, pieriSum]

variable (s u)

/-- The rescaled genus two Macdonald polynomials in the elements `xᵢⱼ + xᵢⱼ⁻¹`, by excesses. -/
noncomputable def eigenPolyNat : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) K
  | x, y, z + 1 =>
    (raiseCoeff s u x y z)⁻¹ • (MvPolynomial.X 2 * eigenPolyNat x y z -
      shiftCoeff s u x y z • (if _h : y = 0 then 0 else eigenPolyNat (x + 1) (y - 1) z) -
      shiftCoeff s u y x z • (if _h : x = 0 then 0 else eigenPolyNat (x - 1) (y + 1) z) -
      lowerCoeff s u x y z • (if _h : z = 0 then 0 else eigenPolyNat x y (z - 1)))
  | x, y + 1, 0 =>
    (raiseCoeff s u x 0 y)⁻¹ • (MvPolynomial.X 1 * eigenPolyNat x y 0 -
      shiftCoeff s u 0 x y • (if _h : x = 0 then 0 else eigenPolyNat (x - 1) y 1) -
      lowerCoeff s u x 0 y • (if _h : y = 0 then 0 else eigenPolyNat x (y - 1) 0))
  | x + 1, 0, 0 =>
    (raiseCoeff s u 0 0 x)⁻¹ • (MvPolynomial.X 0 * eigenPolyNat x 0 0 -
      lowerCoeff s u 0 0 x • (if _h : x = 0 then 0 else eigenPolyNat (x - 1) 0 0))
  | 0, 0, 0 => 1
termination_by x y z => x + y + z
decreasing_by all_goals omega

/-- The polynomials `eigenPolyNat`, extended by zero to all integer excesses. -/
noncomputable def eigenPoly (x y z : ℤ) : MvPolynomial (Fin 3) K :=
  if 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z then eigenPolyNat s u x.toNat y.toNat z.toNat else 0

variable {s u}

/-- The polynomial of the zero triple is one. -/
@[simp] theorem eigenPoly_zero : eigenPoly s u 0 0 0 = 1 := by simp [eigenPoly, eigenPolyNat]

/-- At natural excesses `eigenPoly` is `eigenPolyNat`. -/
theorem eigenPoly_natCast (x y z : ℕ) : eigenPoly s u x y z = eigenPolyNat s u x y z := by
  simp [eigenPoly]

/-- The rule distinguishing the third excess holds by definition. -/
theorem eigenPoly_three (h : IsGeneric s u) (x y z : ℕ) :
    MvPolynomial.X 2 * eigenPoly s u x y z = pieriThree s u (eigenPoly s u) x y z := by
  have hc := h.raiseCoeff_ne_zero (Int.natCast_nonneg x) (Int.natCast_nonneg y)
    (Int.natCast_nonneg z)
  have hup : eigenPoly s u x y ((z : ℤ) + 1) = eigenPolyNat s u x y (z + 1) := by
    rw [← eigenPoly_natCast, Nat.cast_add, Nat.cast_one]
  have e₂ : shiftCoeff s u x y z • eigenPoly s u ((x : ℤ) + 1) ((y : ℤ) - 1) z =
      shiftCoeff s u x y z • (if _h : y = 0 then 0 else eigenPolyNat s u (x + 1) (y - 1) z) := by
    rcases y with _ | y
    · simp
    · rw [dif_neg (Nat.succ_ne_zero y), ← eigenPoly_natCast]; push_cast; simp
  have e₃ : shiftCoeff s u y x z • eigenPoly s u ((x : ℤ) - 1) ((y : ℤ) + 1) z =
      shiftCoeff s u y x z • (if _h : x = 0 then 0 else eigenPolyNat s u (x - 1) (y + 1) z) := by
    rcases x with _ | x
    · simp
    · rw [dif_neg (Nat.succ_ne_zero x), ← eigenPoly_natCast]; push_cast; simp
  have e₄ : lowerCoeff s u x y z • eigenPoly s u x y ((z : ℤ) - 1) =
      lowerCoeff s u x y z • (if _h : z = 0 then 0 else eigenPolyNat s u x y (z - 1)) := by
    rcases z with _ | z
    · simp
    · rw [dif_neg (Nat.succ_ne_zero z), ← eigenPoly_natCast]; push_cast; simp
  simp only [pieriThree, pieriSum, eigenPoly_natCast, hup, e₂, e₃, e₄]
  rw [eigenPolyNat, smul_inv_smul₀ hc]
  abel

/-- The rule distinguishing the second excess holds by definition at third excess zero. -/
theorem eigenPoly_two_zero (h : IsGeneric s u) (x y : ℕ) :
    MvPolynomial.X 1 * eigenPoly s u x y 0 = pieriTwo s u (eigenPoly s u) x y 0 := by
  have hc := h.raiseCoeff_ne_zero (Int.natCast_nonneg x) le_rfl (Int.natCast_nonneg y)
  have hup : eigenPoly s u x ((y : ℤ) + 1) 0 = eigenPolyNat s u x (y + 1) 0 := by
    rw [← eigenPoly_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  have h0 : eigenPoly s u x y 0 = eigenPolyNat s u x y 0 := by
    rw [← eigenPoly_natCast, Nat.cast_zero]
  simp only [pieriTwo, pieriSum, h0, hup]
  rw [eigenPolyNat, smul_inv_smul₀ hc]
  rcases y with _ | y <;> rcases x with _ | x <;> simp [eigenPoly, add_nonneg] <;> abel

/-- The rule distinguishing the first excess holds by definition at the other excesses zero. -/
theorem eigenPoly_one_zero (h : IsGeneric s u) (x : ℕ) :
    MvPolynomial.X 0 * eigenPoly s u x 0 0 = pieriOne s u (eigenPoly s u) x 0 0 := by
  have hc := h.raiseCoeff_ne_zero le_rfl le_rfl (Int.natCast_nonneg x)
  have hup : eigenPoly s u ((x : ℤ) + 1) 0 0 = eigenPolyNat s u (x + 1) 0 0 := by
    rw [← eigenPoly_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  have h0 : eigenPoly s u x 0 0 = eigenPolyNat s u x 0 0 := by
    rw [← eigenPoly_natCast, Nat.cast_zero]
  simp only [pieriOne, pieriSum, h0, hup]
  rw [eigenPolyNat, smul_inv_smul₀ hc]
  rcases x with _ | x <;> simp [eigenPoly, add_nonneg]

/-- A rule for `p` at a successor follows from that rule below it and from a rule for `q` whose
sum commutes with it. -/
theorem rule_of_square {p q : F} {G P : ℤ → ℤ → ℤ → F} {a b c : ℤ}
    (hc : raiseCoeff s u a b c ≠ 0) (hbase : q * G a b c = pieriSum s u G a b c)
    (hsq : q * P a b c = pieriSum s u P a b c) (hp : p * G a b c = P a b c)
    (h₂ : b ≠ 0 → p * G (a + 1) (b - 1) c = P (a + 1) (b - 1) c)
    (h₃ : a ≠ 0 → p * G (a - 1) (b + 1) c = P (a - 1) (b + 1) c)
    (h₄ : c ≠ 0 → p * G a b (c - 1) = P a b (c - 1)) :
    p * G a b (c + 1) = P a b (c + 1) := by
  have hQ : pieriSum s u (fun i j k => p * G i j k) a b c = pieriSum s u P a b c := by
    rw [← mul_pieriSum, ← hbase, mul_left_comm, hp, hsq]
  let Q : ℤ → ℤ → ℤ → F := fun i j k =>
    if i = a ∧ j = b ∧ k = c + 1 then p * G i j k else P i j k
  have hPQ : pieriSum s u (fun i j k => p * G i j k) a b c = pieriSum s u Q a b c := by
    refine pieriSum_congr ?_ ?_ ?_ ?_
    · simp [Q]
    · intro hb; simp only [Q]; rw [if_neg (by omega)]; exact h₂ hb
    · intro ha; simp only [Q]; rw [if_neg (by omega)]; exact h₃ ha
    · intro hk; simp only [Q]; rw [if_neg (by omega)]; exact h₄ hk
  rw [hQ] at hPQ
  simp only [pieriSum, Q] at hPQ
  rw [if_pos ⟨trivial, trivial, trivial⟩, if_neg (by omega), if_neg (by omega),
    if_neg (by omega)] at hPQ
  have := sub_eq_zero.mpr hPQ
  simp only [add_sub_add_right_eq_sub, ← smul_sub, smul_eq_zero, hc, false_or] at this
  exact (sub_eq_zero.mp this).symm

/-- The first two rules hold at every point of a given total excess. -/
theorem eigenPoly_rules (h : IsGeneric s u) : ∀ n : ℕ, ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
    x + y + z = n →
    MvPolynomial.X 0 * eigenPoly s u x y z = pieriOne s u (eigenPoly s u) x y z ∧
      MvPolynomial.X 1 * eigenPoly s u x y z = pieriTwo s u (eigenPoly s u) x y z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hx hy hz hn
  set E := eigenPoly s u with hE
  have three : ∀ a b c : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      MvPolynomial.X 2 * E a b c = pieriThree s u E a b c := by
    intro a b c ha hb hc
    lift a to ℕ using ha; lift b to ℕ using hb; lift c to ℕ using hc
    exact eigenPoly_three h a b c
  have two₀ : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → MvPolynomial.X 1 * E a b 0 = pieriTwo s u E a b 0 := by
    intro a b ha hb
    lift a to ℕ using ha; lift b to ℕ using hb
    exact eigenPoly_two_zero h a b
  have one₀ : ∀ a : ℤ, 0 ≤ a → MvPolynomial.X 0 * E a 0 0 = pieriOne s u E a 0 0 := by
    intro a ha
    lift a to ℕ using ha
    exact eigenPoly_one_zero h a
  have low : ∀ a b c : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < n →
      MvPolynomial.X 0 * E a b c = pieriOne s u E a b c ∧
        MvPolynomial.X 1 * E a b c = pieriTwo s u E a b c := fun a b c ha hb hc hlt =>
    ih (a + b + c).toNat (by omega) a b c ha hb hc (by omega)
  rcases hz.lt_or_eq with hz | rfl
  · obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by ring⟩
    have hc : 0 ≤ c := by omega
    have hr : raiseCoeff s u x y c ≠ 0 := h.raiseCoeff_ne_zero hx hy hc
    constructor
    · refine rule_of_square hr (three x y c hx hy hc) ?_ (low x y c hx hy hc (by omega)).1 ?_ ?_ ?_
      · refine Eq.trans ?_ (pieriThree_pieriOne_comm h E hx hc).symm
        simp only [pieriOne, mul_pieriSum]
        refine pieriSum_congr ?_ ?_ ?_ ?_ <;> intros <;>
          exact three _ _ _ (by omega) (by omega) (by omega)
      all_goals exact fun _ => (low _ _ _ (by omega) (by omega) (by omega) (by omega)).1
    · refine rule_of_square hr (three x y c hx hy hc) ?_ (low x y c hx hy hc (by omega)).2 ?_ ?_ ?_
      · refine Eq.trans ?_ (pieriThree_pieriTwo_comm h E hy hc).symm
        simp only [pieriTwo, mul_pieriSum]
        refine pieriSum_congr ?_ ?_ ?_ ?_ <;> intros <;>
          exact three _ _ _ (by omega) (by omega) (by omega)
      all_goals exact fun _ => (low _ _ _ (by omega) (by omega) (by omega) (by omega)).2
  · refine ⟨?_, two₀ x y hx hy⟩
    rcases hy.lt_or_eq with hy | rfl
    · obtain ⟨c, rfl⟩ : ∃ c, y = c + 1 := ⟨y - 1, by ring⟩
      have hc : 0 ≤ c := by omega
      have hr : raiseCoeff s u x 0 c ≠ 0 := h.raiseCoeff_ne_zero hx le_rfl hc
      refine rule_of_square (G := fun i j k => E i k j)
        (P := fun i j k => pieriOne s u E i k j) hr (two₀ x c hx hc) ?_
        (low x c 0 hx hc le_rfl (by omega)).1 ?_ ?_ ?_
      · refine Eq.trans ?_ (pieriTwo_pieriOne_comm h E hx hc).symm
        simp only [pieriOne, mul_pieriSum]
        refine pieriSum_congr ?_ ?_ ?_ ?_ <;> intros
        · exact two₀ _ _ (by omega) (by omega)
        · omega
        · exact (low _ _ _ (by omega) (by omega) (by omega) (by omega)).2
        · exact two₀ _ _ (by omega) (by omega)
      · simp
      all_goals exact fun _ => (low _ _ _ (by omega) (by omega) (by omega) (by omega)).1
    · exact one₀ x hx

/-- The polynomials form a Pieri family. -/
theorem isPieriFamily_eigenPoly (h : IsGeneric s u) :
    IsPieriFamily s u (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      (eigenPoly s u) where
  one x y z hx hy hz := (eigenPoly_rules h (x + y + z).toNat x y z hx hy hz (by omega)).1
  two x y z hx hy hz := (eigenPoly_rules h (x + y + z).toNat x y z hx hy hz (by omega)).2
  three x y z hx hy hz := by
    lift x to ℕ using hx; lift y to ℕ using hy; lift z to ℕ using hz
    exact eigenPoly_three h x y z

end GenusTwoDAHA
