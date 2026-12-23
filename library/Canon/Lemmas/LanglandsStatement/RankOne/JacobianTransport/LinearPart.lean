import Canon.Lemmas.RingTheory.Nilpotent.PolynomialSequence
import Mathlib.RingTheory.Ideal.Operations

/-!
# Linear parts of functions on infinitesimal elements of a commutative monoid

Let `G` be a commutative monoid whose elements have coordinates in a `ℚ`-algebra `T` for which
multiplication is addition up to products of a coordinate of each factor, with values in a
nilpotent ideal. Then `n ↦ a (x ^ n)` is a polynomial, whose linear coefficient is additive in `x`,
and a symmetric two-cocycle that is a combination of such products is a coboundary: of the linear
coefficient of its sums along the powers.

## Main definitions

* `InfinitesimalCoordinates`: the coordinates.
* `InfinitesimalCoordinates.linearPart`: the linear part of a coordinate.
* `InfinitesimalCoordinates.splitting`: the function of a two-cocycle.

## Main results

* `InfinitesimalCoordinates.linearPart_mul`: linear parts are additive.
* `InfinitesimalCoordinates.splitting_mul`: the cocycle is the coboundary of its function.
-/

noncomputable section

universe u v w

/-- Coordinates of the elements of a monoid with values in a nilpotent ideal `I`, additive up to
products of a coordinate of each factor. -/
structure InfinitesimalCoordinates (G : Type u) [CommMonoid G] {A : Type v} [CommRing A]
    (m : Ideal A) {T : Type w} [CommRing T] (I : Ideal T) where
  /-- The coordinates of an element. -/
  coord : G → A →+* T
  /-- They are infinitesimal. -/
  coord_mem : ∀ x, ∀ a ∈ m, coord x a ∈ I
  /-- The coordinates of `1` vanish. -/
  coord_one : ∀ a ∈ m, coord 1 a = 0
  /-- They are additive up to products. -/
  coord_mul : ∀ a ∈ m, ∃ (s : Finset ℕ) (b c : ℕ → A), (∀ i, b i ∈ m ∧ c i ∈ m) ∧
    ∀ x y, coord (x * y) a = coord x a + coord y a + ∑ i ∈ s, coord x (b i) * coord y (c i)

namespace InfinitesimalCoordinates

variable {G : Type u} [CommMonoid G] {A : Type v} [CommRing A] {m : Ideal A} {T : Type w}
  [CommRing T] [Algebra ℚ T] {I : Ideal T} (κ : InfinitesimalCoordinates G m I)

/-- Sums of products of a coordinate of each of two elements. -/
def IsBilinearCombination (lam : G → G → T) : Prop :=
  ∃ (s : Finset ℕ) (r : ℕ → T) (b c : ℕ → A), (∀ i, b i ∈ m ∧ c i ∈ m) ∧
    ∀ x y, lam x y = ∑ i ∈ s, r i * κ.coord x (b i) * κ.coord y (c i)

/-- **A coordinate of the powers of an element is polynomial in the exponent.** -/
theorem isPolynomialSequence_coord_pow (hI : IsNilpotent I) {a : A} (ha : a ∈ m) (x : G) :
    IsPolynomialSequence fun n => κ.coord (x ^ n) a := by
  obtain ⟨N, hN⟩ := hI
  suffices h : ∀ r : ℕ, ∀ a ∈ m, ∃ F : ℕ → T, IsPolynomialSequence F ∧
      ∀ n, κ.coord (x ^ n) a - F n ∈ I ^ r by
    obtain ⟨F, ⟨P, hP⟩, hF⟩ := h N a ha
    refine ⟨P, fun n => ?_⟩
    have := hF n
    rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at this
    rw [hP]
    exact this.symm
  intro r
  induction r with
  | zero => exact fun a _ => ⟨fun _ => 0, .const 0, fun n => by simp⟩
  | succ r ih =>
    intro a ha
    obtain ⟨s, b, c, hbc, hmul⟩ := κ.coord_mul a ha
    choose F hF hmem using fun i => ih (b i) (hbc i).1
    let D : ℕ → T := fun j => κ.coord x a + ∑ i ∈ s, F i j * κ.coord x (c i)
    refine ⟨fun n => ∑ j ∈ Finset.range n, D j, (IsPolynomialSequence.add (.const _)
      (.sum s fun i _ => (hF i).mul (.const _))).sum_range, fun n => ?_⟩
    induction n with
    | zero => simp [κ.coord_one a ha]
    | succ n ihn =>
      have e : κ.coord (x ^ (n + 1)) a - ∑ j ∈ Finset.range (n + 1), D j =
          (κ.coord (x ^ n) a - ∑ j ∈ Finset.range n, D j) +
            ∑ i ∈ s, (κ.coord (x ^ n) (b i) - F i n) * κ.coord x (c i) := by
        rw [pow_succ, hmul, Finset.sum_range_succ]
        simp only [D, sub_mul, Finset.sum_sub_distrib]
        abel
      rw [e]
      refine Ideal.add_mem _ ihn (Ideal.sum_mem _ fun i _ => ?_)
      rw [pow_succ]
      exact Ideal.mul_mem_mul (hmem i n) (κ.coord_mem x _ (hbc i).2)

/-- Combinations along a power and an element, and along two powers, are polynomial. -/
theorem IsBilinearCombination.isPolynomialSequence (hI : IsNilpotent I) {lam : G → G → T}
    (h : κ.IsBilinearCombination lam) (x y : G) :
    IsPolynomialSequence (fun n => lam (x ^ n) y) ∧
      IsPolynomialSequence (fun n => lam (x ^ n) (y ^ n)) := by
  obtain ⟨s, r, b, c, hbc, hlam⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := IsPolynomialSequence.sum s fun i _ =>
      ((κ.isPolynomialSequence_coord_pow hI (hbc i).1 x).const_mul (r i)).mul
        (.const (κ.coord y (c i)))
    exact ⟨P, fun n => (hP n).trans (hlam _ _).symm⟩
  · obtain ⟨P, hP⟩ := IsPolynomialSequence.sum s fun i _ =>
      ((κ.isPolynomialSequence_coord_pow hI (hbc i).1 x).const_mul (r i)).mul
        (κ.isPolynomialSequence_coord_pow hI (hbc i).2 y)
    exact ⟨P, fun n => (hP n).trans (hlam _ _).symm⟩

/-- Combinations along two powers have no linear coefficient. -/
theorem IsBilinearCombination.linearCoefficient_pow_pow (hI : IsNilpotent I) {lam : G → G → T}
    (h : κ.IsBilinearCombination lam) (x y : G) :
    linearCoefficient (fun n => lam (x ^ n) (y ^ n)) = 0 := by
  obtain ⟨s, r, b, c, hbc, hlam⟩ := h
  have hx := fun i => κ.isPolynomialSequence_coord_pow hI (hbc i).1 x
  have hy := fun i => κ.isPolynomialSequence_coord_pow hI (hbc i).2 y
  simp only [hlam]
  rw [linearCoefficient_sum s fun i _ => ((hx i).const_mul (r i)).mul (hy i)]
  exact Finset.sum_eq_zero fun i _ => linearCoefficient_mul_eq_zero ((hx i).const_mul (r i)) (hy i)
    (by simp [κ.coord_one _ (hbc i).1]) (by simp [κ.coord_one _ (hbc i).2])

/-- **The linear part of a coordinate**: the linear coefficient along the powers. -/
def linearPart (a : A) (x : G) : T :=
  linearCoefficient fun n => κ.coord (x ^ n) a

/-- **Linear parts are additive.** -/
theorem linearPart_mul (hI : IsNilpotent I) {a : A} (ha : a ∈ m) (x y : G) :
    κ.linearPart a (x * y) = κ.linearPart a x + κ.linearPart a y := by
  obtain ⟨s, b, c, hbc, hmul⟩ := κ.coord_mul a ha
  let lam : G → G → T := fun x y => ∑ i ∈ s, κ.coord x (b i) * κ.coord y (c i)
  have hlam : κ.IsBilinearCombination lam :=
    ⟨s, fun _ => 1, b, c, hbc, fun x y => by simp only [lam, one_mul]⟩
  have hx := κ.isPolynomialSequence_coord_pow hI ha x
  have hy := κ.isPolynomialSequence_coord_pow hI ha y
  have e : (fun n => κ.coord ((x * y) ^ n) a) =
      fun n => κ.coord (x ^ n) a + κ.coord (y ^ n) a + lam (x ^ n) (y ^ n) := funext fun n => by
    rw [mul_pow, hmul]
  rw [linearPart, linearPart, linearPart, e,
    linearCoefficient_add (hx.add hy) (hlam.isPolynomialSequence κ hI x y).2,
    linearCoefficient_add hx hy, hlam.linearCoefficient_pow_pow κ hI x y, add_zero]

/-- The linear part at `1` vanishes. -/
theorem linearPart_one {a : A} (ha : a ∈ m) : κ.linearPart a 1 = 0 := by
  rw [linearPart, show (fun n : ℕ => κ.coord ((1 : G) ^ n) a) = fun _ => 0 from
    funext fun n => by rw [one_pow, κ.coord_one a ha], linearCoefficient_const]

/-- **On square zero values the linear part is the coordinate.** -/
theorem linearPart_eq_coord {a : A} (ha : a ∈ m) (x : G) (hI : I * I = ⊥) :
    κ.linearPart a x = κ.coord x a := by
  obtain ⟨s, b, c, hbc, hmul⟩ := κ.coord_mul a ha
  have e : (fun n => κ.coord (x ^ n) a) = fun n : ℕ => (n : T) * κ.coord x a := funext fun n => by
    induction n with
    | zero => simp [κ.coord_one a ha]
    | succ n ih =>
      have hz : ∑ i ∈ s, κ.coord (x ^ n) (b i) * κ.coord x (c i) = 0 :=
        Finset.sum_eq_zero fun i _ => Ideal.mem_bot.1 (hI ▸ Ideal.mul_mem_mul
          (κ.coord_mem _ _ (hbc i).1) (κ.coord_mem _ _ (hbc i).2))
      rw [pow_succ, hmul, ih, hz, add_zero, Nat.cast_succ, add_mul, one_mul]
  rw [linearPart, e, linearCoefficient_natCast_mul]

/-- The function of a two-cocycle: the linear coefficient of its sums along the powers. -/
def splitting (lam : G → G → T) (x : G) : T :=
  linearCoefficient fun n => ∑ j ∈ Finset.range n, lam (x ^ j) x

/-- **A symmetric two-cocycle that is a combination of products is the coboundary of its
function.** -/
theorem splitting_mul (hI : IsNilpotent I) {lam : G → G → T} (h : κ.IsBilinearCombination lam)
    (hsymm : ∀ x y, lam x y = lam y x)
    (hcocycle : ∀ x y z, lam x y + lam (x * y) z = lam y z + lam x (y * z)) (x y : G) :
    lam x y = splitting lam x + splitting lam y - splitting lam (x * y) := by
  let F : G → ℕ → T := fun z n => ∑ j ∈ Finset.range n, lam (z ^ j) z
  have hF : ∀ z, IsPolynomialSequence (F z) := fun z =>
    (h.isPolynomialSequence κ hI z z).1.sum_range
  have hfour : ∀ a b c d : G, lam a b + lam (a * b) (c * d) + lam c d =
      lam a c + lam b d + lam (a * c) (b * d) := fun a b c d => by
    have h₁ := hcocycle a b (c * d)
    have h₂ := hcocycle b c d
    have h₃ := hcocycle c b d
    have h₄ := hcocycle a c (b * d)
    rw [mul_left_comm c b d] at h₄
    rw [mul_comm c b] at h₃
    linear_combination h₁ - h₄ - h₂ + h₃ + hsymm b c
  have hone : lam 1 1 = 0 := by
    obtain ⟨s, r, b, c, hbc, hlam⟩ := h
    rw [hlam]
    exact Finset.sum_eq_zero fun i _ => by simp [κ.coord_one _ (hbc i).1]
  have key : ∀ n : ℕ, (n : T) * lam x y + F (x * y) n = F x n + F y n + lam (x ^ n) (y ^ n) := by
    intro n
    induction n with
    | zero => simp [F, hone]
    | succ n ih =>
      have e := hfour (x ^ n) (y ^ n) x y
      simp only [F, Finset.sum_range_succ, pow_succ, mul_pow, Nat.cast_succ] at ih ⊢
      linear_combination ih + e
  have hp := h.isPolynomialSequence κ hI x y
  have e := congrArg linearCoefficient (funext key)
  rw [linearCoefficient_add (.natCast_mul _) (hF _), linearCoefficient_natCast_mul,
    linearCoefficient_add ((hF x).add (hF y)) hp.2, linearCoefficient_add (hF x) (hF y),
    h.linearCoefficient_pow_pow κ hI x y, add_zero] at e
  exact eq_sub_of_add_eq e

end InfinitesimalCoordinates

end
