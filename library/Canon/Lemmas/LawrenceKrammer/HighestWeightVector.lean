import Canon.Lemmas.LawrenceKrammer.KrammerVector
import Mathlib.Tactic.Module

/-!
# A Krammer vector among the highest weight vectors of weight two

Let `V` be the Verma module of `U_q(sl₂)` of generic highest weight `s`, with basis `v_0, v_1, …`,
and let `Ř` be its braiding, normalised so that it fixes `v_0 ⊗ v_0`. On the vectors of total
index at most two of a tensor power of `V`, the braiding of two neighbouring factors is given by
six formulas. A highest weight vector of total index two that lives on the first two factors is
the combination

`-(s - s⁻¹) s⁻¹ v_2 ⊗ v_0 + (q + q⁻¹) (s q⁻¹ - s⁻¹ q) v_1 ⊗ v_1 - (s - s⁻¹) s q⁻² v_0 ⊗ v_2`,

completed by copies of `v_0`. This file shows that it is a Krammer vector
(`LawrenceKrammer.KrammerVector`) for the braidings, with parameters `s⁻²` and `-q²`: these are
the images of the variables of the Lawrence–Krammer representation under the identification with
highest weight vectors of Jackson and Kerler. Only the six vectors of total index two supported
on the first three factors enter the relations, so the statement is made for any six vectors of
any module on which a family of units acts by these formulas.

## Main definitions

* `LawrenceKrammer.WeightTwoFrame q s S K`: six vectors on which the units `S i` act as the
  braidings act on the vectors of index two supported on the first three factors.
* `LawrenceKrammer.WeightTwoFrame.highest`: the highest weight combination on two factors.

## Main results

* `LawrenceKrammer.WeightTwoFrame.krammerVector_highest`: it is a Krammer vector with parameters
  `s⁻²` and `-q²`.
-/

namespace LawrenceKrammer

open ArtinFamily

variable {R : Type*} [CommRing R] (q s : Rˣ) {A : Type*} [Ring A] [Algebra R A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The coefficient `(q + q⁻¹) (s q⁻¹ - s⁻¹ q)` of `v_1` in `(q - q⁻¹) E v_2`, for the Verma
module of highest weight `s`. -/
def raiseTwoCoeff : R :=
  ((q : R) + (q⁻¹ : Rˣ)) * ((s : R) * (q⁻¹ : Rˣ) - (s⁻¹ : Rˣ) * (q : R))

/-- The coefficient `(s - s⁻¹ q²) (s - s⁻¹)` of `v_2 ⊗ v_0` in `s² Ř (v_2 ⊗ v_0)`. -/
def doubleRaiseCoeff : R :=
  ((s : R) - (s⁻¹ : Rˣ) * (q : R) ^ 2) * ((s : R) - (s⁻¹ : Rˣ))

/-- Six vectors `vabc` of a module on which a family of units `S` acts as the normalised
braidings of the Verma module of highest weight `s` act on the vectors `v_a ⊗ v_b ⊗ v_c ⊗ v_0 ⊗ ⋯`
with `a + b + c = 2`: `S 0` and `S 1` by the six formulas for the braiding, and the `S i` with
`i ≥ 2` fixing the three vectors with `c = 0`. -/
structure WeightTwoFrame (S : ℕ → Aˣ) (K : ℕ) (v200 v020 v002 v110 v101 v011 : M) : Prop where
  /-- The braid relations between the `S i`. -/
  rel : Rel S (K - 1)
  /-- The braiding of the first two factors on `v_2 ⊗ v_0 ⊗ v_0`. -/
  fst_200 : 1 < K → S 0 • v200 = ((s⁻¹ : Rˣ) : R) ^ 2 •
    (v020 + ((q : R) ^ 2 * raiseTwoCoeff q s) • v110 + doubleRaiseCoeff q s • v200)
  /-- The braiding of the first two factors on `v_1 ⊗ v_1 ⊗ v_0`. -/
  fst_110 : 1 < K → S 0 • v110 = ((s⁻¹ : Rˣ) : R) ^ 2 •
    ((q : R) ^ 2 • v110 + ((s : R) - (s⁻¹ : Rˣ)) • v200)
  /-- The braiding of the first two factors on `v_0 ⊗ v_2 ⊗ v_0`. -/
  fst_020 : 1 < K → S 0 • v020 = ((s⁻¹ : Rˣ) : R) ^ 2 • v200
  /-- The braiding of the first two factors on `v_1 ⊗ v_0 ⊗ v_1`. -/
  fst_101 : 2 < K → S 0 • v101 =
    ((s⁻¹ : Rˣ) : R) • v011 + (1 - ((s⁻¹ : Rˣ) : R) ^ 2) • v101
  /-- The braiding of the first two factors on `v_0 ⊗ v_1 ⊗ v_1`. -/
  fst_011 : 2 < K → S 0 • v011 = ((s⁻¹ : Rˣ) : R) • v101
  /-- The braiding of the first two factors on `v_0 ⊗ v_0 ⊗ v_2`. -/
  fst_002 : 2 < K → S 0 • v002 = v002
  /-- The braiding of the second and third factor on `v_0 ⊗ v_2 ⊗ v_0`. -/
  snd_020 : 2 < K → S 1 • v020 = ((s⁻¹ : Rˣ) : R) ^ 2 •
    (v002 + ((q : R) ^ 2 * raiseTwoCoeff q s) • v011 + doubleRaiseCoeff q s • v020)
  /-- The braiding of the second and third factor on `v_0 ⊗ v_1 ⊗ v_1`. -/
  snd_011 : 2 < K → S 1 • v011 = ((s⁻¹ : Rˣ) : R) ^ 2 •
    ((q : R) ^ 2 • v011 + ((s : R) - (s⁻¹ : Rˣ)) • v020)
  /-- The braiding of the second and third factor on `v_0 ⊗ v_0 ⊗ v_2`. -/
  snd_002 : 2 < K → S 1 • v002 = ((s⁻¹ : Rˣ) : R) ^ 2 • v020
  /-- The braiding of the second and third factor on `v_1 ⊗ v_1 ⊗ v_0`. -/
  snd_110 : 2 < K → S 1 • v110 =
    ((s⁻¹ : Rˣ) : R) • v101 + (1 - ((s⁻¹ : Rˣ) : R) ^ 2) • v110
  /-- The braiding of the second and third factor on `v_1 ⊗ v_0 ⊗ v_1`. -/
  snd_101 : 2 < K → S 1 • v101 = ((s⁻¹ : Rˣ) : R) • v110
  /-- The braiding of the second and third factor on `v_2 ⊗ v_0 ⊗ v_0`. -/
  snd_200 : 2 < K → S 1 • v200 = v200
  /-- The braidings of later factors fix `v_2 ⊗ v_0 ⊗ v_0`. -/
  fix_200 : ∀ i, 2 ≤ i → i + 1 < K → S i • v200 = v200
  /-- The braidings of later factors fix `v_1 ⊗ v_1 ⊗ v_0`. -/
  fix_110 : ∀ i, 2 ≤ i → i + 1 < K → S i • v110 = v110
  /-- The braidings of later factors fix `v_0 ⊗ v_2 ⊗ v_0`. -/
  fix_020 : ∀ i, 2 ≤ i → i + 1 < K → S i • v020 = v020

namespace WeightTwoFrame

/-- The highest weight vector of index two on the first two factors. -/
def highest (v200 v110 v020 : M) : M :=
  (-(((s : R) - (s⁻¹ : Rˣ)) * (s⁻¹ : Rˣ))) • v200 + raiseTwoCoeff q s • v110 +
    (-(((s : R) - (s⁻¹ : Rˣ)) * (s : R) * (q⁻¹ : Rˣ) ^ 2)) • v020

variable {q s} {S : ℕ → Aˣ} {K : ℕ} {v200 v020 v002 v110 v101 v011 : M}

/-- **The Krammer vector of weight two.** The highest weight combination of the vectors of index
two on the first two factors is a Krammer vector for the braidings, with parameters `s⁻²` and
`-q²`. -/
theorem krammerVector_highest (h : WeightTwoFrame q s S K v200 v020 v002 v110 v101 v011) :
    KrammerVector (((s⁻¹ : Rˣ) : R) ^ 2) (-(q : R) ^ 2) S (highest q s v200 v110 v020) K where
  rel := h.rel
  eigen hK := by
    simp only [highest, smul_add, smul_comm (S 0), h.fst_200 hK, h.fst_110 hK, h.fst_020 hK,
      raiseTwoCoeff, doubleRaiseCoeff]
    match_scalars <;>
      · have hq : (q : R) * (q⁻¹ : Rˣ) = 1 := q.mul_inv
        have hs : (s : R) * (s⁻¹ : Rˣ) = 1 := s.mul_inv
        grobner
  fix i hi hiK := by
    simp only [highest, smul_add, smul_comm (S i), h.fix_200 i hi hiK, h.fix_110 i hi hiK,
      h.fix_020 i hi hiK]
  two hK := by
    have hK' : 1 < K := by omega
    simp only [highest, smul_add, smul_comm (S 1), smul_comm (S 0), h.snd_200 hK, h.snd_110 hK,
      h.snd_020 hK, h.fst_200 hK', h.fst_110 hK', h.fst_020 hK', h.fst_101 hK, h.fst_011 hK,
      h.fst_002 hK, raiseTwoCoeff, doubleRaiseCoeff]
    match_scalars <;>
      · have hq : (q : R) * (q⁻¹ : Rˣ) = 1 := q.mul_inv
        have hs : (s : R) * (s⁻¹ : Rˣ) = 1 := s.mul_inv
        grobner
  four hK := by
    have hK' : 1 < K := by omega
    simp only [highest, smul_add, smul_comm (S 1), smul_comm (S 0), h.snd_200 hK, h.snd_110 hK,
      h.snd_020 hK, h.snd_101 hK, h.snd_011 hK, h.snd_002 hK, h.fst_200 hK', h.fst_110 hK',
      h.fst_020 hK', h.fst_101 hK, h.fst_011 hK, h.fst_002 hK, raiseTwoCoeff, doubleRaiseCoeff]
    match_scalars <;>
      · have hq : (q : R) * (q⁻¹ : Rˣ) = 1 := q.mul_inv
        have hs : (s : R) * (s⁻¹ : Rˣ) = 1 := s.mul_inv
        grobner

end WeightTwoFrame

end LawrenceKrammer
