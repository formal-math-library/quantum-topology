/-
Khovanov's evaluation of pre-foams.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pre-foams and their evaluation

A pre-foam in the sense of Khovanov is glued from compact connected oriented surfaces, its facets,
along singular circles, at each of which three boundary circles meet in a cyclic order; the facets
carry dots.  A facet is known by its genus, its dots and the singular circles at its boundary.

## Main definitions

* `KhovanovFoam.PreFoam`: a pre-foam.
* `KhovanovFoam.PreFoam.value`: its evaluation by his rules.

## Main results

* `KhovanovFoam.PreFoam.exists_constantCoeff_eq_value`: the evaluation is the constant term of a
  sum over the colourings of the facets by three variables.
-/

namespace KhovanovFoam

/-- A pre-foam: finitely many facets, each with a genus and a number of dots, and finitely many
singular circles, at each of which three boundary circles of facets are glued together, listed in
their cyclic order. -/
structure PreFoam where
  /-- The facets. -/
  Facet : Type
  /-- The singular circles. -/
  Circle : Type
  [finite_facet : Finite Facet]
  [finite_circle : Finite Circle]
  /-- The genus of a facet. -/
  genus : Facet → ℕ
  /-- The number of dots on a facet. -/
  dots : Facet → ℕ
  /-- The facets that meet at a singular circle, in their cyclic order. -/
  annulus : Circle → Fin 3 → Facet

/-- The value of a closed connected surface of genus `g` with `d` dots: `-1` for a sphere with two
dots, `3` for a torus without dots, and `0` otherwise. -/
def surfaceValue (g d : ℕ) : ℤ :=
  if g = 0 ∧ d = 2 then -1 else if g = 1 ∧ d = 0 then 3 else 0

/-- The value of a theta foam whose discs carry `n 0`, `n 1` and `n 2` dots, in the cyclic order:
`1` for `0`, `1`, `2` and `-1` for `0`, `2`, `1`, up to cyclic permutation, and `0` otherwise. -/
def thetaValue (n : Fin 3 → ℕ) : ℤ :=
  if n = ![0, 1, 2] ∨ n = ![1, 2, 0] ∨ n = ![2, 0, 1] then 1
  else if n = ![0, 2, 1] ∨ n = ![2, 1, 0] ∨ n = ![1, 0, 2] then -1 else 0

namespace PreFoam

variable (P : PreFoam)

instance : Finite P.Facet := P.finite_facet

instance : Finite P.Circle := P.finite_circle

noncomputable instance : Fintype P.Facet := Fintype.ofFinite _

noncomputable instance : Fintype P.Circle := Fintype.ofFinite _

open Classical in
/-- The number of dots that the facet `f` receives when every boundary circle is cut off, the
`i`-th one at the singular circle `C` leaving `2 - n C i` dots on its side. -/
noncomputable def cutDots (n : P.Circle → Fin 3 → Fin 3) (f : P.Facet) : ℕ :=
  ∑ C, ∑ i, if P.annulus C i = f then 2 - (n C i : ℕ) else 0

open Classical in
/-- The evaluation of a pre-foam: near every singular circle the three annuli are cut by the
surgery `-F(U) = F(U₀) + F(U₁) + F(U₂)`, where `n` dots go to the piece at the singular circle and
`2 - n` to the facet, and the theta foams and closed surfaces that arise are evaluated. -/
noncomputable def value : ℤ :=
  ∑ n : P.Circle → Fin 3 → Fin 3, (∏ C, -thetaValue fun i => n C i) *
    ∏ f, surfaceValue (P.genus f) (P.dots f + P.cutDots n f)

section ColourSum

open MvPolynomial

/-- The three variables as rational functions. -/
noncomputable def root (i : Fin 3) : FractionRing (MvPolynomial (Fin 3) ℤ) :=
  algebraMap (MvPolynomial (Fin 3) ℤ) _ (X i)

/-- The value of a sphere without dots coloured by the variable `i`. -/
noncomputable def rootWeight (i : Fin 3) : FractionRing (MvPolynomial (Fin 3) ℤ) :=
  -((root i - root (i + 1)) * (root i - root (i + 2)))⁻¹

theorem root_sub_root_ne_zero {i j : Fin 3} (h : i ≠ j) : root i - root j ≠ 0 := by
  rw [sub_ne_zero]
  exact fun e => h (X_injective (IsFractionRing.injective _ _ e))

theorem inv_rootWeight (i : Fin 3) :
    (rootWeight i)⁻¹ = -((root i - root (i + 1)) * (root i - root (i + 2))) := by
  rw [rootWeight, inv_neg, inv_inv]

theorem rootWeight_ne_zero (i : Fin 3) : rootWeight i ≠ 0 := by
  rw [rootWeight]
  refine neg_ne_zero.2 (inv_ne_zero (mul_ne_zero (root_sub_root_ne_zero ?_)
    (root_sub_root_ne_zero ?_))) <;> fin_cases i <;> decide

/-- The equivariant value of a sphere is a polynomial whose constant term is its value. -/
theorem exists_sphere (d : ℕ) : ∃ p : MvPolynomial (Fin 3) ℤ,
    algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℤ)) p =
      ∑ i, rootWeight i * root i ^ d ∧ constantCoeff p = if d = 2 then -1 else 0 := by
  have h01 := root_sub_root_ne_zero (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := root_sub_root_ne_zero (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := root_sub_root_ne_zero (show (1 : Fin 3) ≠ 2 by decide)
  have w0 : rootWeight 0 = -((root 0 - root 1) * (root 0 - root 2))⁻¹ := rfl
  have w1 : rootWeight 1 = ((root 0 - root 1) * (root 1 - root 2))⁻¹ := by
    rw [rootWeight, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      ← inv_neg]
    congr 1
    ring
  have w2 : rootWeight 2 = -((root 0 - root 2) * (root 1 - root 2))⁻¹ := by
    rw [rootWeight, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    congr 2
    ring
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d, ih with
    | 0, _ =>
      refine ⟨0, ?_, by simp⟩
      rw [Fin.sum_univ_three, w0, w1, w2, map_zero]
      field_simp
      ring
    | 1, _ =>
      refine ⟨0, ?_, by simp⟩
      rw [Fin.sum_univ_three, w0, w1, w2, map_zero]
      field_simp
      ring
    | 2, _ =>
      refine ⟨-1, ?_, by simp⟩
      rw [Fin.sum_univ_three, w0, w1, w2, map_neg, map_one]
      field_simp
      ring
    | d + 3, ih =>
      obtain ⟨p₀, h₀, -⟩ := ih d (by omega)
      obtain ⟨p₁, h₁, -⟩ := ih (d + 1) (by omega)
      obtain ⟨p₂, h₂, -⟩ := ih (d + 2) (by omega)
      refine ⟨(X 0 + X 1 + X 2) * p₂ - (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) * p₁ +
        X 0 * X 1 * X 2 * p₀, ?_, by simp⟩
      simp only [map_add, map_sub, map_mul, h₀, h₁, h₂, Fin.sum_univ_three]
      simp only [root]
      ring

/-- The equivariant value of a closed surface is a polynomial whose constant term is its value. -/
theorem exists_surface (g d : ℕ) : ∃ p : MvPolynomial (Fin 3) ℤ,
    algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℤ)) p =
      ∑ i, rootWeight i ^ (1 - (g : ℤ)) * root i ^ d ∧ constantCoeff p = surfaceValue g d := by
  rcases g with _ | g
  · obtain ⟨p, hp, h0⟩ := exists_sphere d
    refine ⟨p, by simpa using hp, by simpa [surfaceValue] using h0⟩
  · refine ⟨∑ i, (-((X i - X (i + 1)) * (X i - X (i + 2)))) ^ g * X i ^ d, ?_, ?_⟩
    · simp only [map_sum, map_mul, map_pow, map_neg, map_sub]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [show (1 : ℤ) - ((g + 1 : ℕ) : ℤ) = -(g : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, inv_rootWeight]
      rfl
    · simp only [map_sum, map_mul, map_pow, map_neg, map_sub, constantCoeff_X]
      rcases g with _ | g <;> rcases d with _ | d <;> simp [surfaceValue]

/-- The product of the differences of three elements. -/
noncomputable def differences (z : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) :
    FractionRing (MvPolynomial (Fin 3) ℤ) :=
  (z 1 - z 0) * (z 2 - z 0) * (z 2 - z 1)

theorem differences_eq_zero {z : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)} {i j : Fin 3}
    (hij : i ≠ j) (h : z i = z j) : differences z = 0 := by
  rw [differences]
  fin_cases i <;> fin_cases j <;> simp_all

/-- The product of the differences in terms of the values of theta foams. -/
theorem sum_thetaValue (z : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) :
    ∑ n : Fin 3 → Fin 3, (-thetaValue fun i => n i : FractionRing (MvPolynomial (Fin 3) ℤ)) *
      ∏ i, z i ^ (2 - (n i : ℕ)) = differences z := by
  have hS : ∀ n : Fin 3 → Fin 3, n ∉ ({![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![0, 2, 1], ![2, 1, 0],
      ![1, 0, 2]} : Finset (Fin 3 → Fin 3)) → thetaValue (fun i => n i) = 0 := by decide
  rw [← Finset.sum_subset (Finset.subset_univ _) fun n _ hn => by rw [hS n hn]; simp]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have h1 : thetaValue (fun i => (![0, 1, 2] : Fin 3 → Fin 3) i) = 1 := by decide
  have h2 : thetaValue (fun i => (![1, 2, 0] : Fin 3 → Fin 3) i) = 1 := by decide
  have h3 : thetaValue (fun i => (![2, 0, 1] : Fin 3 → Fin 3) i) = 1 := by decide
  have h4 : thetaValue (fun i => (![0, 2, 1] : Fin 3 → Fin 3) i) = -1 := by decide
  have h5 : thetaValue (fun i => (![2, 1, 0] : Fin 3 → Fin 3) i) = -1 := by decide
  have h6 : thetaValue (fun i => (![1, 0, 2] : Fin 3 → Fin 3) i) = -1 := by decide
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Fin.prod_univ_three, differences]
  simp
  ring

open Classical in
/-- The sum over all colourings of the facets by the three variables. -/
noncomputable def colourSum (P : PreFoam) : FractionRing (MvPolynomial (Fin 3) ℤ) :=
  ∑ c : P.Facet → Fin 3, (∏ f, rootWeight (c f) ^ (1 - (P.genus f : ℤ)) * root (c f) ^ P.dots f) *
    ∏ C, differences fun i => root (c (P.annulus C i))

/-- The evaluation of a pre-foam is the constant term of the sum over its colourings. -/
theorem exists_constantCoeff_eq_value (P : PreFoam) : ∃ p : MvPolynomial (Fin 3) ℤ,
    algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℤ)) p = P.colourSum ∧
      constantCoeff p = P.value := by
  classical
  choose s hs h0 using exists_surface
  refine ⟨∑ n : P.Circle → Fin 3 → Fin 3, (∏ C, -(thetaValue fun i => n C i : ℤ)) •
    ∏ f, s (P.genus f) (P.dots f + P.cutDots n f), ?_, ?_⟩
  · have hcut : ∀ (c : P.Facet → Fin 3) (n : P.Circle → Fin 3 → Fin 3),
        ∏ f, root (c f) ^ P.cutDots n f =
          ∏ C, ∏ i, root (c (P.annulus C i)) ^ (2 - (n C i : ℕ)) := by
      intro c n
      simp only [cutDots, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun C _ => ?_
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_eq_single (P.annulus C i)] <;> simp +contextual [eq_comm]
    simp only [map_sum, map_zsmul, map_prod, hs, colourSum, ← sum_thetaValue,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp only [Finset.smul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [pow_add, Finset.prod_mul_distrib, hcut, zsmul_eq_mul, Int.cast_prod, Int.cast_neg]
    ring
  · simp only [map_sum, map_zsmul, map_prod, h0, value, smul_eq_mul]

end ColourSum

end PreFoam

end KhovanovFoam
