import Canon.Lemmas.LieSuper.Ladder.RungCubic
import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Lemmas.Jacobi.VogelPolynomial

/-!
# The ladder values of a Lie superalgebra with Vogel parameters

A simple Lie superalgebra has an even element with a nonzero bracket, so the ladder operators
of a simple metrized Lie superalgebra with Vogel parameters `a`, `b`, `c` have the ladder values
`ladderConst`. With `t = a + b + c`, `ω = (t + a) (t + b) (t + c)` and
`σ = a b + b c + c a + 2 t²` the values for three and five rungs are `4 t³ - 3 ω / 2` and
`12 t⁵ - 17 t² ω / 2 + 3 σ ω / 2`.

The character of a simple metrized Lie superalgebra over an algebraically closed field is a
homomorphism of rings, so its value at Vogel's polynomial `Jacobi.vogelPoly` in three elements
`T`, `X₃`, `X₅` of `Λ` is the polynomial in their characters. When these are the characters of
the triangle and of the ladders with three and five rungs of a Lie superalgebra with Vogel
parameters `a`, `b`, `c`, the value is zero if `a + b = 0`, if `b + 2 a = 0` or if
`c = 2 (a + b)`.

## Main results

* `LieSuperalgebraB.IsSimple.exists_mem_part_zero_bracket_ne_zero`: an even element with a
  nonzero bracket.
* `LieSuperalgebraB.HasVogelParameters.hasLadderValue`: the ladder values from the parameters.
* `LieSuperalgebraB.ladderConst_three`, `LieSuperalgebraB.ladderConst_five`: their closed forms.
* `LieSuperalgebraB.vogelCharacter_vogelPoly`: the character of Vogel's polynomial.
* `LieSuperalgebraB.vogelCharacter_vogelPoly_eq_zero_of_parameters`: it vanishes on the
  parameters of the families `sl`, `osp` and of the exceptional Lie algebras.
* `LieSuperalgebraB.vogelCharacter_vogelPoly_eq_zero_of_eq_four_mul`,
  `LieSuperalgebraB.vogelCharacter_vogelPoly_eq_zero_of_three_mul_eq`,
  `LieSuperalgebraB.vogelCharacter_vogelPoly_ne_zero`: the cases of `G(3)`, `F(4)` and
  `D(2,1;2)`.
-/

namespace LieSuperalgebraB

section Simple

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- A simple Lie superalgebra has an even element `z` and an element `y` with `[z, y] ≠ 0`:
otherwise the even part would be an ideal on which the bracket vanishes. -/
theorem IsSimple.exists_mem_part_zero_bracket_ne_zero (hs : g.IsSimple) :
    ∃ z y : L, z ∈ g.part 0 ∧ g.bracket z y ≠ 0 := by
  by_contra hcon
  have h0 : ∀ z ∈ g.part 0, ∀ y : L, g.bracket z y = 0 := by
    intro z hz y
    by_contra hzy
    exact hcon ⟨z, y, hz, hzy⟩
  have hdec : ∀ x : L, ∃ x₀ ∈ g.part 0, ∃ x₁ ∈ g.part 1, x₀ + x₁ = x := by
    intro x
    have hx : x ∈ g.part 0 ⊔ g.part 1 := by
      rw [g.isCompl.sup_eq_top]
      exact Submodule.mem_top
    exact Submodule.mem_sup.mp hx
  -- the bracket with an even element on the right vanishes as well
  have h0' : ∀ x : L, ∀ y ∈ g.part 0, g.bracket x y = 0 := by
    intro x y hy
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hdec x
    rw [map_add, LinearMap.add_apply, h0 x₀ hx₀ y, zero_add, g.bracket_skew 1 0 x₁ y hx₁ hy,
      h0 y hy x₁, smul_zero, neg_zero]
  have hideal : g.IsIdeal (g.part 0) := by
    refine ⟨?_, fun x y hy => ?_⟩
    · rw [inf_idem]
      exact le_sup_left
    · rw [h0' x y hy]
      exact Submodule.zero_mem _
  obtain ⟨x, y, hxy⟩ := hs.1
  rcases hs.2 _ hideal with hbot | htop
  · -- everything is odd, and the bracket of two odd elements is even
    have hodd : ∀ v : L, v ∈ g.part 1 := by
      intro v
      obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := hdec v
      rw [hbot, Submodule.mem_bot] at hv₀
      rw [hv₀, zero_add]
      exact hv₁
    have hmem := g.bracket_mem 1 1 x y (hodd x) (hodd y)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, hbot, Submodule.mem_bot] at hmem
    exact hxy hmem
  · exact hxy (h0 x (htop ▸ Submodule.mem_top) y)

end Simple

section Field

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **The ladder values of a simple Lie superalgebra with Vogel parameters.** If `g` is simple,
metrized by `B`, and has the Vogel parameters `a`, `b`, `c`, then for every `k` its ladder
operator with `k` rungs has the ladder value `ladderConst` of the parameters. -/
theorem HasVogelParameters.hasLadderValue [CharZero K] {a b c : K} (h : g.IsMetrized B)
    (hs : g.IsSimple) (hv : g.HasVogelParameters B a b c) (k : ℕ) :
    g.HasLadderValue B k
      (ladderConst (a + b + c) (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c))
        (a * b * c) k) := by
  obtain ⟨ht, n, w, hcub⟩ := hv
  obtain ⟨z, y, hz, hzy⟩ := hs.exists_mem_part_zero_bracket_ne_zero
  exact ⟨n, w, z, y, hz, hzy, ladderOp_eq_of_hasRungCubic h w ht hcub k hz y⟩

variable (a b c : K)

/-- The ladder value for three rungs of the Vogel parameters `a`, `b`, `c` is
`4 t³ - 3 ω / 2`, where `t = a + b + c` and `ω = (t + a) (t + b) (t + c)`. -/
theorem ladderConst_three (h2 : (2 : K) ≠ 0) :
    ladderConst (a + b + c) (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c))
        (a * b * c) 3 =
      4 * (a + b + c) ^ 3 -
        3 / 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) := by
  unfold ladderConst
  simp only [ladderSym]
  field_simp
  ring

/-- The ladder value for five rungs of the Vogel parameters `a`, `b`, `c` is
`12 t⁵ - 17 t² ω / 2 + 3 σ ω / 2`, where `t = a + b + c`, `ω = (t + a) (t + b) (t + c)` and
`σ = a b + b c + c a + 2 t²`. -/
theorem ladderConst_five (h2 : (2 : K) ≠ 0) :
    ladderConst (a + b + c) (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c))
        (a * b * c) 5 =
      12 * (a + b + c) ^ 5 -
        17 / 2 * (a + b + c) ^ 2 * ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) +
        3 / 2 * (a * b + b * c + c * a + 2 * (a + b + c) ^ 2) *
          ((a + b + c + a) * (a + b + c + b) * (a + b + c + c)) := by
  unfold ladderConst
  simp only [ladderSym]
  field_simp
  ring

end Field

section Character

open Jacobi

variable {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **The character of Vogel's polynomial.** For a simple metrized Lie superalgebra of finite
dimension over an algebraically closed field, the character of Vogel's polynomial in three
elements of `Λ` is the polynomial in their characters. -/
theorem vogelCharacter_vogelPoly (h : g.IsMetrized B) (hs : g.IsSimple) (T X₃ X₅ : Lambda) :
    g.vogelCharacter B (vogelPoly T X₃ X₅) =
      vogelPoly (g.vogelCharacter B T) (g.vogelCharacter B X₃) (g.vogelCharacter B X₅) := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple h hs
  rw [← hχ, ← hχ, ← hχ, ← hχ, map_vogelPoly]

/-- The character of Vogel's polynomial vanishes on the families: if the characters of `T`,
`X₃`, `X₅` are `a + b + c` and the ladder values for three and five rungs of the Vogel
parameters `a`, `b`, `c`, and if `a + b = 0` (the family `sl`), `b + 2 a = 0` (the family
`osp`) or `c = 2 (a + b)` (the exceptional Lie algebras), then the character of Vogel's
polynomial in `T`, `X₃`, `X₅` is zero. -/
theorem vogelCharacter_vogelPoly_eq_zero_of_parameters (h : g.IsMetrized B) (hs : g.IsSimple)
    {a b c : K} {T X₃ X₅ : Lambda} (hT : g.vogelCharacter B T = a + b + c)
    (h3 : g.vogelCharacter B X₃ =
      ladderConst (a + b + c) (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c))
        (a * b * c) 3)
    (h5 : g.vogelCharacter B X₅ =
      ladderConst (a + b + c) (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c))
        (a * b * c) 5)
    (habc : a + b = 0 ∨ b + 2 * a = 0 ∨ c = 2 * (a + b)) :
    g.vogelCharacter B (vogelPoly T X₃ X₅) = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [vogelCharacter_vogelPoly h hs, hT, h3, h5, ladderConst_three a b c h2,
    ladderConst_five a b c h2]
  rcases habc with hab | hab | hc
  · exact vogelPoly_eq_zero_of_add_eq_zero a b c h2 hab
  · exact vogelPoly_eq_zero_of_two_mul_add_eq_zero a b c h2 hab
  · exact vogelPoly_eq_zero_of_eq_two_mul_add a b c h2 hc

/-- The character of Vogel's polynomial vanishes where the character of `X₃` is four times the
cube of the character of `T`: the case of `G(3)`. -/
theorem vogelCharacter_vogelPoly_eq_zero_of_eq_four_mul (h : g.IsMetrized B) (hs : g.IsSimple)
    {t : K} {T X₃ : Lambda} (hT : g.vogelCharacter B T = t)
    (h3 : g.vogelCharacter B X₃ = 4 * t ^ 3) (X₅ : Lambda) :
    g.vogelCharacter B (vogelPoly T X₃ X₅) = 0 := by
  rw [vogelCharacter_vogelPoly h hs, hT]
  exact vogelPoly_eq_zero_of_eq_four_mul h3 _

/-- The character of Vogel's polynomial vanishes where the character of `X₃` is `7 / 3` times
the cube of the character of `T`: the case of `F(4)`. -/
theorem vogelCharacter_vogelPoly_eq_zero_of_three_mul_eq (h : g.IsMetrized B) (hs : g.IsSimple)
    {t : K} {T X₃ : Lambda} (hT : g.vogelCharacter B T = t)
    (h3 : g.vogelCharacter B X₃ = 7 / 3 * t ^ 3) (X₅ : Lambda) :
    g.vogelCharacter B (vogelPoly T X₃ X₅) = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h3' : (3 : K) ≠ 0 := three_ne_zero
  rw [vogelCharacter_vogelPoly h hs, hT]
  refine vogelPoly_eq_zero_of_three_mul_eq ?_ _
  rw [h3]
  field_simp

/-- The character of Vogel's polynomial does not vanish where the characters of `T`, `X₃`, `X₅`
are `0`, `-9 s³` and `-63 s⁵` with `s ≠ 0`: the case of `D(2,1;2)`. -/
theorem vogelCharacter_vogelPoly_ne_zero (h : g.IsMetrized B) (hs : g.IsSimple) {s : K}
    (hs0 : s ≠ 0) {T X₃ X₅ : Lambda} (hT : g.vogelCharacter B T = 0)
    (h3 : g.vogelCharacter B X₃ = -9 * s ^ 3) (h5 : g.vogelCharacter B X₅ = -63 * s ^ 5) :
    g.vogelCharacter B (vogelPoly T X₃ X₅) ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  rw [vogelCharacter_vogelPoly h hs, hT, h3, h5]
  exact vogelPoly_zero_ne_zero hs0

end Character

end LieSuperalgebraB
