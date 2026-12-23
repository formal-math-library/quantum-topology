import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverAutomorphisms
import Canon.Lemmas.FurtherNotions.StableMap.TwoLines

/-!
# The stretching of a line

The lines `w = t` and `w = -t` meet over zero, and perhaps over infinity. The second one can be
stretched without moving these points. So a map that is constant on it has infinitely many
automorphisms.

## Main definitions

* `FurtherNotions.StableMap.secondLine`: the part of the line `w = -t` over the affine line.
* `FurtherNotions.StableMap.lineStretchIso`: the stretching of this line as an automorphism of the
  curve.

## Main results

* `FurtherNotions.StableMap.infinite_automorphisms_lines`: a map that is constant on the line has
  infinitely many automorphisms if the lines meet in one or two points.
-/

open Polynomial CategoryTheory AlgebraicGeometry LaurentPolynomial Limits
open scoped QuadraticAlgebra

noncomputable section

namespace FurtherNotions.StableMap

/-- The coordinate of the line without zero and infinity, followed by a stretching. -/
def stretchedUnit (c : ℂˣ) : ℂ[T;T⁻¹]ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; rfl, by rw [← T_add]; rfl⟩ *
    Units.map (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]) c

/-- The stretching of the coordinate by a scalar. -/
def stretch (c : ℂˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] :=
  { LaurentPolynomial.eval₂ LaurentPolynomial.C (stretchedUnit c) with
    commutes' := fun r => LaurentPolynomial.eval₂_C _ _ r }

/-- The stretched coordinate. -/
theorem stretch_T_one (c : ℂˣ) : stretch c (T 1) = T 1 * LaurentPolynomial.C (c : ℂ) := by
  refine (LaurentPolynomial.eval₂_T _ _ 1).trans ?_
  rw [zpow_one]
  rfl

/-- The inverse of the stretched coordinate. -/
theorem stretch_T_neg_one (c : ℂˣ) :
    stretch c (T (-1)) = T (-1) * LaurentPolynomial.C ((c⁻¹ : ℂˣ) : ℂ) := by
  refine (LaurentPolynomial.eval₂_T _ _ (-1)).trans ?_
  rw [zpow_neg_one, stretchedUnit, mul_inv]
  rfl

/-- The stretching fixes the constants. -/
theorem stretch_C (c : ℂˣ) (r : ℂ) : stretch c (LaurentPolynomial.C r) = LaurentPolynomial.C r :=
  LaurentPolynomial.eval₂_C _ _ r

/-- The stretchings by inverse scalars are inverse to each other. -/
theorem stretch_stretch_inv (c : ℂˣ) (p : ℂ[T;T⁻¹]) : stretch c (stretch c⁻¹ p) = p := by
  have h : ((stretch c).comp (stretch c⁻¹)).toRingHom = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (X : ℂ[X])) ?_
    have : ((stretch c).comp (stretch c⁻¹)).comp toLaurentAlg = toLaurentAlg :=
      Polynomial.algHom_ext (by
        change stretch c (stretch c⁻¹ (toLaurent X)) = toLaurent X
        rw [toLaurent_X, stretch_T_one, map_mul, stretch_T_one, stretch_C, mul_assoc, ← map_mul,
          Units.mul_inv, map_one, mul_one])
    exact congrArg AlgHom.toRingHom this
  exact congr($h p)

/-- The stretching of a polynomial. -/
theorem stretch_toLaurent (c : ℂˣ) (p : ℂ[X]) :
    stretch c (toLaurent p) = toLaurent (aeval (X * Polynomial.C (c : ℂ)) p) := by
  have : (stretch c).comp toLaurentAlg = toLaurentAlg.comp (aeval (X * Polynomial.C (c : ℂ))) :=
    Polynomial.algHom_ext (by
      change stretch c (toLaurent X) = toLaurent (aeval _ X)
      rw [toLaurent_X, stretch_T_one, aeval_X, map_mul, toLaurent_X, toLaurent_C])
  exact congr($this p)

/-- A map out of the algebra with a square root has its values in a subalgebra if those at the
coordinate and at the root lie in it. -/
theorem apply_mem_of_generators {b : ℂ[X]} {B : Type} [CommRing B] [Algebra ℂ B]
    (f : SqrtAlgebra ℂ[X] b →ₐ[ℂ] B) (S : Subalgebra ℂ B) (hX : f (algebraMap ℂ[X] _ X) ∈ S)
    (hω : f ω ∈ S) (z : SqrtAlgebra ℂ[X] b) : f z ∈ S := by
  have h (p : ℂ[X]) : f (algebraMap ℂ[X] _ p) ∈ S := by
    have : ⊤ ≤ S.comap (f.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (SqrtAlgebra ℂ[X] b))) := by
      rw [← Polynomial.adjoin_X]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hX)
    exact this (Algebra.mem_top (x := p))
  rw [SqrtAlgebra.eq_add_mul_omega z, map_add, map_mul]
  exact add_mem (h _) (mul_mem (h _) hω)

section Glued

variable {m : ℕ} (hb : ((X : ℂ[X]) ^ 2).natDegree ≤ 2 * m)

/-- The two lines are given by the coordinate. -/
theorem T_one_sq : (T 1 : ℂ[T;T⁻¹]) ^ 2 = toLaurent (X ^ 2) := by
  rw [map_pow, toLaurent_X]

/-- The stretching of the line `w = -t` without zero and infinity. -/
def stretchLine (c : ℂˣ) : SqrtAlgebra ℂ[T;T⁻¹] (toLaurent (X ^ 2)) →ₐ[ℂ]
    SqrtAlgebra ℂ[T;T⁻¹] (toLaurent (X ^ 2)) :=
  let e := AlgEquiv.ofBijective (linesHom T_one_sq) (bijective_linesHom T_one_sq (isUnit_T 1))
  e.symm.toAlgHom.comp (((AlgHom.id ℂ _).prodMap (stretch c)).comp e.toAlgHom)

/-- The stretching does not change functions on the first line. -/
theorem linesHom_stretchLine (c : ℂˣ) (z : SqrtAlgebra ℂ[T;T⁻¹] (toLaurent (X ^ 2))) :
    linesHom T_one_sq (stretchLine c z) =
      ((linesHom T_one_sq z).1, stretch c (linesHom T_one_sq z).2) :=
  (AlgEquiv.ofBijective (linesHom T_one_sq) (bijective_linesHom T_one_sq
    (isUnit_T 1))).apply_symm_apply _

/-- A stretched function is determined by its restrictions to the lines. -/
theorem eq_stretchLine {c : ℂˣ} {z w : SqrtAlgebra ℂ[T;T⁻¹] (toLaurent (X ^ 2))}
    (h₁ : w.re + w.im * T 1 = z.re + z.im * T 1)
    (h₂ : w.re + w.im * -T 1 = stretch c (z.re + z.im * -T 1)) : w = stretchLine c z :=
  (bijective_linesHom T_one_sq (isUnit_T 1)).1
    ((Prod.ext h₁ h₂).trans (linesHom_stretchLine c z).symm)

/-- The stretchings of a line by inverse scalars are inverse to each other. -/
theorem stretchLine_stretchLine_inv (c : ℂˣ) (z : SqrtAlgebra ℂ[T;T⁻¹] (toLaurent (X ^ 2))) :
    stretchLine c (stretchLine c⁻¹ z) = z := by
  refine (bijective_linesHom T_one_sq (isUnit_T 1)).1 ?_
  rw [linesHom_stretchLine, linesHom_stretchLine, stretch_stretch_inv]

/-- Different scalars stretch the line differently. -/
theorem stretchLine_injective : Function.Injective stretchLine := fun c c' h => by
  let z : SqrtAlgebra ℂ[T;T⁻¹] (toLaurent (X ^ 2)) := algebraMap ℂ[T;T⁻¹] _ (T 1)
  have hz : (linesHom T_one_sq z).2 = T 1 := restrictLine_algebraMap _ (T 1)
  have h₁ := congrArg (fun f => (linesHom T_one_sq (f z)).2) h
  simp only [linesHom_stretchLine, hz, stretch_T_one] at h₁
  exact Units.ext ((LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]).injective
    ((isUnit_T (R := ℂ) 1).mul_left_cancel h₁))

/-- The values on the first line of the functions that give the stretched coordinate. -/
theorem C_add_C (c : ℂ) : (LaurentPolynomial.C (2⁻¹ * (1 + c)) : ℂ[T;T⁻¹]) +
    LaurentPolynomial.C (2⁻¹ * (1 - c)) = 1 := by
  rw [← map_add, ← map_one LaurentPolynomial.C]
  congr 1
  ring

/-- The values of such functions on the other line. -/
theorem C_sub_C (c : ℂ) : (LaurentPolynomial.C (2⁻¹ * (1 + c)) : ℂ[T;T⁻¹]) -
    LaurentPolynomial.C (2⁻¹ * (1 - c)) = LaurentPolynomial.C c := by
  rw [← map_sub]
  congr 1
  ring

/-- The stretching of a line preserves the functions on the charts if the lines meet in one or two
points. -/
theorem stretchLine_res_mem (hm : m = 1 ∨ m = 2) (c : ℂˣ) :
    ∀ (i : Fin 2) (z : (doubleCover ℂ hb).A i),
      stretchLine c ((doubleCover ℂ hb).res i z) ∈ ((doubleCover ℂ hb).res i).range
  | 0, z => by
    refine apply_mem_of_generators ((stretchLine c).comp ((doubleCover ℂ hb).res 0)) _ ?_ ?_ z
    · refine ⟨⟨Polynomial.C (2⁻¹ * (1 + c.1)) * X, Polynomial.C (2⁻¹ * (1 - c.1))⟩,
        eq_stretchLine ?_ ?_⟩
      · change toLaurent (Polynomial.C (2⁻¹ * (1 + c.1)) * X) +
          toLaurent (Polynomial.C (2⁻¹ * (1 - c.1))) * 1 * T 1 =
            toLaurent X + toLaurent 0 * 1 * T 1
        rw [map_mul, toLaurent_C, toLaurent_C, toLaurent_X, map_zero]
        linear_combination T 1 * C_add_C c
      · change toLaurent (Polynomial.C (2⁻¹ * (1 + c.1)) * X) +
          toLaurent (Polynomial.C (2⁻¹ * (1 - c.1))) * 1 * -T 1 =
            stretch c (toLaurent X + toLaurent 0 * 1 * -T 1)
        rw [map_mul, toLaurent_C, toLaurent_C, toLaurent_X, map_zero, zero_mul, zero_mul, add_zero,
          stretch_T_one]
        linear_combination T 1 * C_sub_C c
    · refine ⟨⟨Polynomial.C (2⁻¹ * (1 - c.1)) * X, Polynomial.C (2⁻¹ * (1 + c.1))⟩,
        eq_stretchLine ?_ ?_⟩
      · change toLaurent (Polynomial.C (2⁻¹ * (1 - c.1)) * X) +
          toLaurent (Polynomial.C (2⁻¹ * (1 + c.1))) * 1 * T 1 =
            toLaurent 0 + toLaurent 1 * 1 * T 1
        rw [map_mul, toLaurent_C, toLaurent_C, toLaurent_X, map_zero, map_one]
        linear_combination T 1 * C_add_C c
      · change toLaurent (Polynomial.C (2⁻¹ * (1 - c.1)) * X) +
          toLaurent (Polynomial.C (2⁻¹ * (1 + c.1))) * 1 * -T 1 =
            stretch c (toLaurent 0 + toLaurent 1 * 1 * -T 1)
        rw [map_mul, toLaurent_C, toLaurent_C, toLaurent_X, map_zero, map_one, one_mul, one_mul,
          zero_add, map_neg, stretch_T_one]
        linear_combination -T 1 * C_sub_C c
  | 1, z => by
    have h1 (a : ℂ) : invert (toLaurent (Polynomial.C a * X)) =
        LaurentPolynomial.C a * T (-1) := by
      rw [map_mul, toLaurent_C, toLaurent_X, map_mul, invert_C, invert_T]
    have h0 (a : ℂ) : invert (toLaurent (Polynomial.C a)) = LaurentPolynomial.C a := by
      rw [toLaurent_C, invert_C]
    have hT : (T (-1) : ℂ[T;T⁻¹]) * T 1 = 1 := by
      rw [← T_add]
      rfl
    have hT2 : (T (-(2 : ℕ)) : ℂ[T;T⁻¹]) * T 1 = T (-1) := by
      rw [← T_add]
      rfl
    refine apply_mem_of_generators ((stretchLine c).comp ((doubleCover ℂ hb).res 1)) _ ?_ ?_ z
    · obtain rfl | rfl := hm
      · refine ⟨⟨Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)) * X, Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)) * X⟩,
          eq_stretchLine ?_ ?_⟩
        · change invert (toLaurent (Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)) * X)) +
            invert (toLaurent (Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)) * X)) * T (-1) * T 1 =
              invert (toLaurent X) + invert (toLaurent 0) * T (-1) * T 1
          rw [h1, h1, toLaurent_X, invert_T, map_zero, map_zero]
          linear_combination T (-1) * C_add_C (c⁻¹).1 + LaurentPolynomial.C (2⁻¹ * (1 - (c⁻¹).1)) *
            T (-1) * hT
        · change invert (toLaurent (Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)) * X)) +
            invert (toLaurent (Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)) * X)) * T (-1) * -T 1 =
              stretch c (invert (toLaurent X) + invert (toLaurent 0) * T (-1) * -T 1)
          rw [h1, h1, toLaurent_X, invert_T, map_zero, map_zero, zero_mul, zero_mul, add_zero,
            stretch_T_neg_one]
          linear_combination T (-1) * C_sub_C (c⁻¹).1 - LaurentPolynomial.C (2⁻¹ * (1 - (c⁻¹).1)) *
            T (-1) * hT
      · refine ⟨⟨Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)) * X, Polynomial.C (2⁻¹ * (1 - (c⁻¹).1))⟩,
          eq_stretchLine ?_ ?_⟩
        · change invert (toLaurent (Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)) * X)) +
            invert (toLaurent (Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)))) * T (-(2 : ℕ)) * T 1 =
              invert (toLaurent X) + invert (toLaurent 0) * T (-(2 : ℕ)) * T 1
          rw [h1, h0, toLaurent_X, invert_T, map_zero, map_zero]
          linear_combination T (-1) * C_add_C (c⁻¹).1 + LaurentPolynomial.C (2⁻¹ * (1 - (c⁻¹).1)) *
            hT2
        · change invert (toLaurent (Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)) * X)) +
            invert (toLaurent (Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)))) * T (-(2 : ℕ)) * -T 1 =
              stretch c (invert (toLaurent X) + invert (toLaurent 0) * T (-(2 : ℕ)) * -T 1)
          rw [h1, h0, toLaurent_X, invert_T, map_zero, map_zero, zero_mul, zero_mul, add_zero,
            stretch_T_neg_one]
          linear_combination T (-1) * C_sub_C (c⁻¹).1 - LaurentPolynomial.C (2⁻¹ * (1 - (c⁻¹).1)) *
            hT2
    · obtain rfl | rfl := hm
      · refine ⟨ω, eq_stretchLine rfl ?_⟩
        change invert (toLaurent 0) + invert (toLaurent 1) * T (-1) * -T 1 =
          stretch c (invert (toLaurent 0) + invert (toLaurent 1) * T (-1) * -T 1)
        rw [map_zero, map_zero, map_one, map_one, one_mul, zero_add, mul_neg, hT, map_neg, map_one]
      · refine ⟨⟨Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)) * X, Polynomial.C (2⁻¹ * (1 + (c⁻¹).1))⟩,
          eq_stretchLine ?_ ?_⟩
        · change invert (toLaurent (Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)) * X)) +
            invert (toLaurent (Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)))) * T (-(2 : ℕ)) * T 1 =
              invert (toLaurent 0) + invert (toLaurent 1) * T (-(2 : ℕ)) * T 1
          rw [h1, h0, map_zero, map_zero, map_one, map_one]
          linear_combination T (-1) * C_add_C (c⁻¹).1 +
            (LaurentPolynomial.C (2⁻¹ * (1 + (c⁻¹).1)) - 1) * hT2
        · change invert (toLaurent (Polynomial.C (2⁻¹ * (1 - (c⁻¹).1)) * X)) +
            invert (toLaurent (Polynomial.C (2⁻¹ * (1 + (c⁻¹).1)))) * T (-(2 : ℕ)) * -T 1 =
              stretch c (invert (toLaurent 0) + invert (toLaurent 1) * T (-(2 : ℕ)) * -T 1)
          have hT3 : (T (-(2 : ℕ)) : ℂ[T;T⁻¹]) * -T 1 = -T (-1) := by rw [mul_neg, hT2]
          rw [h1, h0, map_zero, map_zero, map_one, map_one, one_mul, zero_add, hT3, map_neg,
            stretch_T_neg_one]
          linear_combination -T (-1) * C_sub_C (c⁻¹).1 -
            LaurentPolynomial.C (2⁻¹ * (1 + (c⁻¹).1)) * hT2

section Stretch

variable (hm : m = 1 ∨ m = 2) (c : ℂˣ)

/-- The stretching of the line `w = -t` on the functions in a chart. -/
def chartStretch (i : Fin 2) : (doubleCover ℂ hb).A i →ₐ[ℂ] (doubleCover ℂ hb).A i :=
  (AlgEquiv.ofInjective _ (injective_res ℂ hb i)).symm.toAlgHom.comp
    (((stretchLine c).comp ((doubleCover ℂ hb).res i)).codRestrict _
      (stretchLine_res_mem hb hm c i))

/-- The stretching in a chart agrees with the one on the common part. -/
theorem res_chartStretch (i : Fin 2) (z : (doubleCover ℂ hb).A i) :
    (doubleCover ℂ hb).res i (chartStretch hb hm c i z) =
      stretchLine c ((doubleCover ℂ hb).res i z) :=
  congrArg Subtype.val ((AlgEquiv.ofInjective _ (injective_res ℂ hb i)).apply_symm_apply _)

/-- The stretchings in a chart by inverse scalars are inverse to each other. -/
theorem chartStretch_chartStretch_inv (i : Fin 2) (z : (doubleCover ℂ hb).A i) :
    chartStretch hb hm c i (chartStretch hb hm c⁻¹ i z) = z := by
  refine injective_res ℂ hb i ?_
  rw [res_chartStretch, res_chartStretch]
  exact stretchLine_stretchLine_inv c _

/-- The stretching of the line `w = -t`. -/
def lineStretch : (doubleCover ℂ hb).glued ⟶ (doubleCover ℂ hb).glued :=
  LineGluing.chartMap (chartStretch hb hm c) (stretchLine c) fun i =>
    AlgHom.ext (res_chartStretch hb hm c i)

/-- The stretching of the line in a chart. -/
theorem chart_lineStretch (i : Fin 2) : (doubleCover ℂ hb).chart i ≫ lineStretch hb hm c =
    Spec.map (CommRingCat.ofHom (chartStretch hb hm c i).toRingHom) ≫ (doubleCover ℂ hb).chart i :=
  LineGluing.chart_chartMap _ _ _ i

/-- The stretchings of the curve by inverse scalars are inverse to each other. -/
theorem lineStretch_inv_comp : lineStretch hb hm c⁻¹ ≫ lineStretch hb hm c = 𝟙 _ :=
  (doubleCover ℂ hb).hom_ext fun i => by
    have h : CommRingCat.ofHom (chartStretch hb hm c i).toRingHom ≫
        CommRingCat.ofHom (chartStretch hb hm c⁻¹ i).toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun z => by
        have := chartStretch_chartStretch_inv hb hm c⁻¹ i z
        rwa [inv_inv] at this)
    rw [← Category.assoc, chart_lineStretch, Category.assoc, chart_lineStretch, ← Category.assoc,
      ← Spec.map_comp, h, Spec.map_id, Category.id_comp, Category.comp_id]

/-- The stretching of the line `w = -t` is an automorphism. -/
def lineStretchIso : (doubleCover ℂ hb).glued ≅ (doubleCover ℂ hb).glued :=
  ⟨lineStretch hb hm c, lineStretch hb hm c⁻¹, by
    simpa using lineStretch_inv_comp hb hm c⁻¹, lineStretch_inv_comp hb hm c⟩

/-- The affine part of the curve. -/
def affinePart : Spec (.of (SqrtAlgebra ℂ[X] (X ^ 2))) ⟶ (doubleCover ℂ hb).glued :=
  (doubleCover ℂ hb).chart 0

/-- The line `w = -t` over the affine line. -/
def secondLine : Spec (.of ℂ[X]) ⟶ (doubleCover ℂ hb).glued :=
  Spec.map (CommRingCat.ofHom (restrictLine (neg_sq (X : ℂ[X]))).toRingHom) ≫ affinePart hb

/-- The curve without the points over zero and infinity. -/
def linesCore : Spec (.of (SqrtAlgebra ℂ[T;T⁻¹] (toLaurent (X ^ 2)))) ⟶ (doubleCover ℂ hb).glued :=
  Spec.map (CommRingCat.ofHom (SqrtAlgebra.map (toLaurentAlg.restrictScalars ℂ)
    (toLaurentAlg_eq ℂ)).toRingHom) ≫ affinePart hb

/-- The curve without the points over zero and infinity is dense. -/
theorem isDominant_linesCore : IsDominant (linesCore hb) := by
  have h : DenseRange ((doubleCover ℂ hb).incl 0) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (injective_res ℂ hb 0)).le.trans bot_le)
  exact ⟨((doubleCover ℂ hb).denseRange_chart (injective_res ℂ hb) 0).comp h
    ((doubleCover ℂ hb).chart 0).continuous⟩

/-- The stretching away from zero and infinity. -/
@[reassoc]
theorem linesCore_lineStretch : linesCore hb ≫ lineStretch hb hm c =
    Spec.map (CommRingCat.ofHom (stretchLine c).toRingHom) ≫ linesCore hb :=
  (Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) (chart_lineStretch hb hm c 0)).trans
    (LineGluing.incl_map_chart (chartStretch hb hm c) (stretchLine c)
      (fun i => AlgHom.ext (res_chartStretch hb hm c i)) 0))

/-- The line `w = -t` in the curve. -/
@[reassoc]
theorem inr_linesMap_linesCore : coprod.inr ≫ linesMap T_one_sq ≫ linesCore hb =
    Spec.map (CommRingCat.ofHom toLaurent) ≫ secondLine hb := by
  rw [inr_linesMap_assoc, linesCore, secondLine, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  change toLaurent z.re + toLaurent z.im * 1 * -T 1 = toLaurent (z.re + z.im * -X)
  rw [map_add, map_mul, map_neg, toLaurent_X, mul_one]

/-- A map that is constant on the line `w = -t` is not changed by a stretching of it. -/
theorem lineStretch_comp {Y : Scheme.{0}} [Y.IsSeparated] {φ : (doubleCover ℂ hb).glued ⟶ Y}
    {y : Spec (.of ℂ) ⟶ Y}
    (hφ : secondLine hb ≫ φ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) ≫ y) :
    lineStretch hb hm c ≫ φ = φ := by
  have := isReduced_doubleCover hb (pow_ne_zero 2 X_ne_zero)
  have := isDominant_linesCore hb
  have : IsIso (linesMap T_one_sq) := isIso_linesMap _ (isUnit_T 1)
  refine ext_of_isDominant (linesCore hb) ?_
  rw [← cancel_epi (linesMap T_one_sq), linesCore_lineStretch_assoc]
  refine coprod.hom_ext ?_ ?_
  · rw [inl_linesMap_assoc, inl_linesMap_assoc, ← Spec.map_comp_assoc]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg Prod.fst (linesHom_stretchLine c z)
  · have h : coprod.inr ≫ linesMap T_one_sq ≫ linesCore hb ≫ φ =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹])) ≫ y := by
      rw [inr_linesMap_linesCore_assoc, hφ, ← Spec.map_comp_assoc]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun r => toLaurent_C r)
    have hs : CommRingCat.ofHom (stretchLine c).toRingHom ≫
        CommRingCat.ofHom (restrictLine ((neg_sq _).trans T_one_sq)).toRingHom =
      CommRingCat.ofHom (restrictLine ((neg_sq _).trans T_one_sq)).toRingHom ≫
        CommRingCat.ofHom (stretch c).toRingHom :=
      CommRingCat.hom_ext (RingHom.ext fun z => congrArg Prod.snd (linesHom_stretchLine c z))
    rw [h, inr_linesMap_assoc, ← Spec.map_comp_assoc, hs, Spec.map_comp_assoc,
      ← inr_linesMap_assoc T_one_sq, h, ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r => (stretch c).commutes r)

/-- The curve without the points over zero and infinity is open. -/
theorem isOpenImmersion_linesCore : IsOpenImmersion (linesCore hb) :=
  inferInstanceAs (IsOpenImmersion ((doubleCover ℂ hb).incl 0 ≫ (doubleCover ℂ hb).chart 0))

/-- Different scalars give different automorphisms. -/
theorem lineStretch_injective : Function.Injective (lineStretch hb hm) := fun c c' h => by
  have := isOpenImmersion_linesCore hb
  have h₁ := linesCore_lineStretch hb hm c
  rw [h, linesCore_lineStretch] at h₁
  have h₂ := Spec.map_injective ((cancel_mono (linesCore hb)).1 h₁)
  exact (stretchLine_injective
    (AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom h₂))).symm

include hm in
/-- **A map that is constant on a line with one or two special points has infinitely many
automorphisms.** -/
theorem infinite_automorphisms_lines {Y : Scheme.{0}} [Y.IsSeparated]
    {φ : (doubleCover ℂ hb).glued ⟶ Y} {y : Spec (.of ℂ) ⟶ Y}
    (hφ : secondLine hb ≫ φ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) ≫ y) :
    Infinite {e : (doubleCover ℂ hb).glued ≅ (doubleCover ℂ hb).glued // e.hom ≫ φ = φ} := by
  have : Infinite ℂˣ := Infinite.of_injective
    (fun n : ℕ => Units.mk0 (n + 1 : ℂ) (Nat.cast_add_one_ne_zero n)) fun n n' h => by
      simpa using congrArg Units.val h
  exact Infinite.of_injective (fun c : ℂˣ => ⟨lineStretchIso hb hm c, lineStretch_comp hb hm c hφ⟩)
    fun c c' h => lineStretch_injective hb hm (congrArg (fun e => e.1.hom) h)

end Stretch

end Glued

end FurtherNotions.StableMap
