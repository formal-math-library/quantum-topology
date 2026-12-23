import Canon.Lemmas.FurtherNotions.StableMap.GluedCohomology
import Canon.Lemmas.FurtherNotions.StableMap.LineStretching

/-!
# The contraction of a line

The lines `w = t` and `w = -t` that meet in one point have a map to the projective line that is an
isomorphism on the first line and constant on the second one.

## Main results

* `FurtherNotions.StableMap.exists_contraction`
-/

open Polynomial CategoryTheory AlgebraicGeometry LaurentPolynomial Limits
open scoped QuadraticAlgebra

noncomputable section

namespace FurtherNotions.StableMap

variable (hb : ((X : ℂ[X]) ^ 2).natDegree ≤ 2 * 1)

/-- Near infinity the two lines are disjoint. -/
theorem one_sq_eq_reflect : (1 : ℂ[X]) ^ 2 = (X ^ 2).reflect (2 * 1) := by
  simp

/-- The line `w = t` over the affine line. -/
def firstLine {m : ℕ} (hb : ((X : ℂ[X]) ^ 2).natDegree ≤ 2 * m) :
    Spec (.of ℂ[X]) ⟶ (doubleCover ℂ hb).glued :=
  Spec.map (CommRingCat.ofHom (restrictLine (rfl : (X : ℂ[X]) ^ 2 = X ^ 2)).toRingHom) ≫
    affinePart hb

/-- The point zero of the projective line. -/
def zeroPoint : Spec (.of ℂ) ⟶ (projectiveLine ℂ).left :=
  linePoint ℂ (0 : ℂ) ≫ projectiveLine.chart ℂ 0

/-- A constant map in terms of the coordinate. -/
theorem linePoint_zero {L : Type} [CommRing L] [Algebra ℂ L] :
    linePoint ℂ (0 : L) ≫ projectiveLine.chart ℂ 0 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ L)) ≫ zeroPoint := by
  have h := linePoint_comp ℂ (Algebra.ofId ℂ L) (0 : ℂ)
  rw [map_zero] at h
  rw [zeroPoint, ← h, Category.assoc]
  rfl

/-- The coordinate of the contraction on the affine part. -/
def contractionCoord : SqrtAlgebra ℂ[X] (X ^ 2) := ⟨Polynomial.C 2⁻¹ * X, Polynomial.C 2⁻¹⟩

/-- The contraction on the affine part. -/
def affineContraction : Spec (.of (SqrtAlgebra ℂ[X] (X ^ 2))) ⟶ (projectiveLine ℂ).left :=
  linePoint ℂ contractionCoord ≫ projectiveLine.chart ℂ 0

/-- The contraction near infinity. -/
def infinityContraction :
    Spec (.of (SqrtAlgebra ℂ[X] ((X ^ 2).reflect (2 * 1)))) ⟶ (projectiveLine ℂ).left :=
  have := isIso_linesMap one_sq_eq_reflect isUnit_one
  inv (linesMap one_sq_eq_reflect) ≫ coprod.desc (linePoint ℂ (X : ℂ[X]) ≫ projectiveLine.chart ℂ 1)
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) ≫ zeroPoint)

/-- The inverse coordinate of the line without zero and infinity. -/
def inverseCoordinate : ℂ[X] →ₐ[ℂ] ℂ[T;T⁻¹] :=
  (invert.toAlgHom.comp toLaurentAlg).restrictScalars ℂ

/-- The inverse coordinate as a Laurent polynomial. -/
theorem inverseCoordinate_X : inverseCoordinate X = T (-1) := by
  change invert (toLaurent X) = T (-1)
  rw [toLaurent_X, invert_T]

/-- The first line near infinity. -/
@[reassoc]
theorem inl_linesMap_incl : coprod.inl ≫ linesMap T_one_sq ≫ (doubleCover ℂ hb).incl 1 =
    Spec.map (CommRingCat.ofHom inverseCoordinate.toRingHom) ≫
      coprod.inl ≫ linesMap one_sq_eq_reflect := by
  have h (p q : ℂ[X]) : invert (toLaurent p) + invert (toLaurent q) * T (-1) * T 1 =
      invert (toLaurent (p + q * 1)) := by
    rw [mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one, mul_one, map_add, map_add]
  exact (inl_linesMap_assoc T_one_sq ((doubleCover ℂ hb).incl 1)).trans
    (((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun _ => h _ _)))).trans ((Spec.map_comp _ _).trans
        (congrArg (Spec.map _ ≫ ·) (inl_linesMap one_sq_eq_reflect).symm)))

/-- The second line near infinity. -/
@[reassoc]
theorem inr_linesMap_incl : coprod.inr ≫ linesMap T_one_sq ≫ (doubleCover ℂ hb).incl 1 =
    Spec.map (CommRingCat.ofHom inverseCoordinate.toRingHom) ≫
      coprod.inr ≫ linesMap one_sq_eq_reflect := by
  have h (p q : ℂ[X]) : invert (toLaurent p) + invert (toLaurent q) * T (-1) * -T 1 =
      invert (toLaurent (p + q * -1)) := by
    rw [mul_assoc, mul_neg, ← T_add, neg_add_cancel, T_zero, map_add, map_add, map_mul, map_mul,
      map_neg, map_neg, map_one, map_one]
  exact (inr_linesMap_assoc T_one_sq ((doubleCover ℂ hb).incl 1)).trans
    (((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun _ => h _ _)))).trans ((Spec.map_comp _ _).trans
        (congrArg (Spec.map _ ≫ ·) (inr_linesMap one_sq_eq_reflect).symm)))

/-- The contraction near infinity is the identity on the first line. -/
@[reassoc]
theorem inl_infinityContraction : coprod.inl ≫ linesMap one_sq_eq_reflect ≫ infinityContraction =
    linePoint ℂ (X : ℂ[X]) ≫ projectiveLine.chart ℂ 1 := by
  have := isIso_linesMap one_sq_eq_reflect isUnit_one
  rw [infinityContraction, IsIso.hom_inv_id_assoc, coprod.inl_desc]

/-- The contraction near infinity is constant on the second line. -/
@[reassoc]
theorem inr_infinityContraction : coprod.inr ≫ linesMap one_sq_eq_reflect ≫ infinityContraction =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) ≫ zeroPoint := by
  have := isIso_linesMap one_sq_eq_reflect isUnit_one
  rw [infinityContraction, IsIso.hom_inv_id_assoc, coprod.inr_desc]

/-- The contraction is the identity on the first line. -/
theorem restrictLine_contractionCoord :
    restrictLine (rfl : (X : ℂ[X]) ^ 2 = X ^ 2) contractionCoord = X := by
  change (Polynomial.C (2⁻¹ : ℂ) * X + Polynomial.C (2⁻¹ : ℂ) * X : ℂ[X]) = X
  rw [← add_mul, ← map_add]
  norm_num

/-- The contraction is zero on the second line. -/
theorem restrictLine_neg_contractionCoord :
    restrictLine (neg_sq (X : ℂ[X])) contractionCoord = 0 := by
  change (Polynomial.C (2⁻¹ : ℂ) * X + Polynomial.C (2⁻¹ : ℂ) * -X : ℂ[X]) = 0
  ring

/-- The contraction on the common part. -/
theorem incl_affineContraction : (doubleCover ℂ hb).incl 0 ≫ affineContraction =
    linePoint ℂ ((doubleCover ℂ hb).res 0 contractionCoord) ≫ projectiveLine.chart ℂ 0 :=
  linePoint_comp_assoc ℂ ((doubleCover ℂ hb).res 0) contractionCoord _

/-- The two descriptions agree on the common part. -/
theorem contraction_condition : (doubleCover ℂ hb).incl 0 ≫ affineContraction =
    (doubleCover ℂ hb).incl 1 ≫ infinityContraction := by
  have := isIso_linesMap T_one_sq (isUnit_T 1)
  rw [incl_affineContraction]
  refine (cancel_epi (linesMap T_one_sq)).1 (coprod.hom_ext ?_ ?_)
  · refine ((inl_linesMap_assoc T_one_sq _).trans (linePoint_comp_assoc ℂ (restrictLine T_one_sq)
      ((doubleCover ℂ hb).res 0 contractionCoord) _)).trans ?_
    have h : restrictLine T_one_sq ((doubleCover ℂ hb).res 0 contractionCoord) = T 1 := by
      change toLaurent (Polynomial.C (2⁻¹ : ℂ) * X) + toLaurent (Polynomial.C (2⁻¹ : ℂ)) * 1 * T 1 =
        T 1
      rw [← toLaurent_X, mul_one, ← map_mul, ← map_add, ← add_mul, ← map_add]
      norm_num
    have h₁ : linePoint ℂ (T 1 : ℂ[T;T⁻¹]) ≫ projectiveLine.chart ℂ 0 =
        linePoint ℂ (T (-1) : ℂ[T;T⁻¹]) ≫ projectiveLine.chart ℂ 1 :=
      linePoint_chart_eq ℂ (by rw [← T_add]; rfl)
    rw [h, h₁, ← inverseCoordinate_X, ← linePoint_comp_assoc, ← inl_infinityContraction]
    exact (inl_linesMap_incl_assoc hb infinityContraction).symm
  · refine ((inr_linesMap_assoc T_one_sq _).trans (linePoint_comp_assoc ℂ
      (restrictLine ((neg_sq _).trans T_one_sq))
        ((doubleCover ℂ hb).res 0 contractionCoord) _)).trans ?_
    have h : restrictLine ((neg_sq _).trans T_one_sq)
        ((doubleCover ℂ hb).res 0 contractionCoord) = 0 := by
      change toLaurent (Polynomial.C (2⁻¹ : ℂ) * X) +
        toLaurent (Polynomial.C (2⁻¹ : ℂ)) * 1 * -T 1 = 0
      rw [← toLaurent_X, mul_one, map_mul]
      ring
    have h₁ : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹])) ≫ zeroPoint =
        Spec.map (CommRingCat.ofHom inverseCoordinate.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) ≫ zeroPoint := by
      rw [← Spec.map_comp_assoc]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun r => (inverseCoordinate.commutes r).symm)
    rw [h, linePoint_zero, h₁, ← inr_infinityContraction]
    exact (inr_linesMap_incl_assoc hb infinityContraction).symm

/-- A map given by a coordinate is one over `ℂ`. -/
@[reassoc]
theorem linePoint_chart_hom {L : Type} [CommRing L] [Algebra ℂ L] (t : L) (i : Fin 2) :
    linePoint ℂ t ≫ projectiveLine.chart ℂ i ≫ (projectiveLine ℂ).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ L)) := by
  rw [projectiveLine.chart_hom, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (MvPolynomial.aeval _).comp_algebraMap)

/-- The point zero is one over `ℂ`. -/
theorem zeroPoint_hom : zeroPoint ≫ (projectiveLine ℂ).hom = 𝟙 _ :=
  (Category.assoc _ _ _).trans ((linePoint_chart_hom (0 : ℂ) 0).trans (Spec.map_id _))

/-- The contraction near infinity is a map over `ℂ`. -/
theorem infinityContraction_hom : infinityContraction ≫ (projectiveLine ℂ).hom =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (SqrtAlgebra ℂ[X] ((X ^ 2).reflect (2 * 1))))) := by
  have := isIso_linesMap one_sq_eq_reflect isUnit_one
  have h (f : SqrtAlgebra ℂ[X] ((X ^ 2).reflect (2 * 1)) →ₐ[ℂ] ℂ[X]) :
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) =
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (SqrtAlgebra ℂ[X] ((X ^ 2).reflect (2 * 1))))) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap.symm)
  refine (cancel_epi (linesMap one_sq_eq_reflect)).1 (coprod.hom_ext ?_ ?_)
  · rw [inl_infinityContraction_assoc, linePoint_chart_hom, inl_linesMap_assoc]
    exact h _
  · rw [inr_infinityContraction_assoc, zeroPoint_hom, Category.comp_id, inr_linesMap_assoc]
    exact h _

/-- Maps of the charts that agree on the common part give a map of the glued scheme. -/
theorem LineGluing.exists_hom (D : LineGluing ℂ) {Y : Scheme.{0}} (f₀ : Spec (.of (D.A 0)) ⟶ Y)
    (f₁ : Spec (.of (D.A 1)) ⟶ Y) (h : D.incl 0 ≫ f₀ = D.incl 1 ≫ f₁) :
    ∃ φ : D.glued ⟶ Y, D.chart 0 ≫ φ = f₀ ∧ D.chart 1 ≫ φ = f₁ :=
  ⟨pushout.desc f₀ f₁ h, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

/-- The double cover is an isomorphism on the first line. -/
theorem firstLine_toLine {m : ℕ} (hb : ((X : ℂ[X]) ^ 2).natDegree ≤ 2 * m) :
    firstLine hb ≫ (doubleCover ℂ hb).toLine =
      linePoint ℂ (X : ℂ[X]) ≫ projectiveLine.chart ℂ 0 := by
  have h : affinePart hb ≫ (doubleCover ℂ hb).toLine = linePoint ℂ
      (algebraMap ℂ[X] (SqrtAlgebra ℂ[X] (X ^ 2)) X) ≫ projectiveLine.chart ℂ 0 :=
    (doubleCover ℂ hb).chart_toLine 0
  rw [firstLine, Category.assoc, h, linePoint_comp_assoc, restrictLine_algebraMap]

/-- A map that agrees with the double cover on the first line is not constant. -/
theorem ne_constant_of_firstLine {m : ℕ} (hb : ((X : ℂ[X]) ^ 2).natDegree ≤ 2 * m)
    {φ : (doubleCover ℂ hb).glued ⟶ (projectiveLine ℂ).left}
    (h : firstLine hb ≫ φ = firstLine hb ≫ (doubleCover ℂ hb).toLine)
    (y : Spec (.of ℂ) ⟶ (projectiveLine ℂ).left) : φ ≠ (φ ≫ (projectiveLine ℂ).hom) ≫ y := by
  intro hy
  rw [firstLine_toLine] at h
  have h₁ (t : ℂ) : linePoint ℂ t ≫ projectiveLine.chart ℂ 0 = y := by
    have h₂ : Spec.map (CommRingCat.ofHom (aeval (R := ℂ) t).toRingHom) ≫ firstLine hb ≫ φ =
        linePoint ℂ t ≫ projectiveLine.chart ℂ 0 := by
      rw [h, linePoint_comp_assoc, aeval_X]
    have h₃ := h₂
    rw [hy, Category.assoc, ← Category.assoc (firstLine hb), ← Category.assoc (Spec.map _), h₂,
      Category.assoc, linePoint_chart_hom_assoc] at h₃
    exact h₃.symm.trans ((congrArg (· ≫ y) (Spec.map_id _)).trans (Category.id_comp y))
  have h₂ := (cancel_mono _).1 ((h₁ 0).trans (h₁ 1).symm)
  have h₃ := ConcreteCategory.congr_hom (Spec.map_injective h₂) (MvPolynomial.X 0)
  simp at h₃

/-- **The contraction of one of two lines that meet in a point**: a map to the projective line that
agrees with the double cover on the first line and is constant on the second one. -/
theorem exists_contraction : ∃ φ : (doubleCover ℂ hb).glued ⟶ (projectiveLine ℂ).left,
    φ ≫ (projectiveLine ℂ).hom = (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom ∧
      firstLine hb ≫ φ = firstLine hb ≫ (doubleCover ℂ hb).toLine ∧
        secondLine hb ≫ φ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) ≫ zeroPoint := by
  obtain ⟨φ, h₀, h₁⟩ := (doubleCover ℂ hb).exists_hom affineContraction infinityContraction
    (contraction_condition hb)
  change affinePart hb ≫ φ = _ at h₀
  refine ⟨φ, (doubleCover ℂ hb).hom_ext fun i => ?_, ?_, ?_⟩
  · rw [LineGluing.chart_toLine_hom, ← Category.assoc]
    match i with
    | 0 => exact (congrArg (· ≫ (projectiveLine ℂ).hom) h₀).trans ((Category.assoc _ _ _).trans
        (linePoint_chart_hom _ 0))
    | 1 => exact (congrArg (· ≫ (projectiveLine ℂ).hom) h₁).trans infinityContraction_hom
  · rw [firstLine_toLine, firstLine, Category.assoc, h₀, affineContraction, linePoint_comp_assoc,
      restrictLine_contractionCoord]
  · rw [secondLine, Category.assoc, h₀, affineContraction, linePoint_comp_assoc,
      restrictLine_neg_contractionCoord, linePoint_zero]

end FurtherNotions.StableMap
