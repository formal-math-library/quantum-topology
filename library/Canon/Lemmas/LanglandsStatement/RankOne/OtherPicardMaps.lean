import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiDegree
import Canon.Lemmas.LanglandsStatement.RankOne.PointBundleMaps

/-!
# Maps to the Picard stack of a curve that are not the natural ones

On a smooth projective curve over an algebraically closed field the line bundle `O(x)` of a point is
not trivial.  So the constant map at the trivial line bundle does not have the values of an
Abel–Jacobi map, and the first projection of the square of the Picard stack does not have those of
the tensor product.

## Main results

* `LanglandsStatement.RankOne.graphIdealClass_ne_one`.
* `LanglandsStatement.RankOne.not_hasPointValues_constantPicardMap`.
* `LanglandsStatement.RankOne.not_hasTensorValues_picardSquareFst`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open DerivedGeometry ClassicalLanglands ClassicalLanglands.Picard
open AlgebraicGeometry.Scheme.LineClass (along along_one mk_eq_one_iff)

namespace LanglandsStatement.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The ideal of a rational point is not trivial: its inverse has degree one. -/
theorem graphIdealClass_ne_one (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X) :
    Autoduality.graphIdealClass y ≠ 1 := fun h => by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let S := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  obtain ⟨ev, hev, -, hone⟩ := exists_hasLineDegree_iff C S.hom
  exact zero_ne_one (Autoduality.eq_one_of_hasLineDegree C y
    (Scheme.LineBundle.trivial (X ⊗ S).left)
    ((one_mul (Autoduality.graphIdealClass y)).trans h) ((hev _ 0).2 hone))

variable (X) in
/-- A curve has a rational point. -/
theorem nonempty_rationalPoint :
    Nonempty ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ X) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have := C.toTwoChartCurve.infinite_point
  obtain ⟨g⟩ : Nonempty (C.toTwoChartCurve.A →ₐ[k] k) := inferInstance
  exact ⟨(C.exists_rationalPoint_ofPoint_eq (Sum.inl (g.comp C.toTwoChartCurve.i₁))).choose⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The constant map has the class `1`. -/
theorem pointBundleClass_constantPicardMap (b : (schemePrestack X).obj)
    (h : (picardPrestack X).p.obj ((constantPicardMap X).obj b) = CommAlgCat.of k k) :
    pointBundleClass ((constantPicardMap X).obj b) h = 1 :=
  (congrArg (along _) (mk_eq_one_iff.2 ⟨Scheme.Modules.pullbackUnitIso _⟩)).trans (along_one _)

variable (X)

/-- **The constant map at the trivial line bundle is no Abel–Jacobi map.** -/
theorem not_hasPointValues_constantPicardMap : ¬ HasPointValues (constantPicardMap X) := fun h => by
  obtain ⟨y⟩ := nonempty_rationalPoint X
  obtain ⟨G, hG⟩ := exists_pointBundleClass_abelJacobi h y
  exact graphIdealClass_ne_one y (inv_eq_one.1 (hG.symm.trans
    (pointBundleClass_constantPicardMap (G.obj (groundObject k)) _)))

/-- **The first projection is no tensor product map.** -/
theorem not_hasTensorValues_picardSquareFst
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a) : ¬ HasTensorValues (picardSquareFst X) := fun h => by
  obtain ⟨y⟩ := nonempty_rationalPoint X
  obtain ⟨G, hG⟩ := exists_pointBundleClass_abelJacobi ha y
  have e := pointBundleClass_prodLift h (G.comp (constantPicardMap X)) (G.comp a)
  have h₁ := pointBundleClass_constantPicardMap (G.obj (groundObject k))
    ((G.comp (constantPicardMap X)).w_obj _)
  exact graphIdealClass_ne_one y (inv_eq_one.1 (hG.symm.trans
    (mul_left_cancel (a := (1 : Scheme.LineClass _)) (by
      rw [mul_one]
      exact ((congrArg (· * _) h₁).symm.trans e.symm).trans h₁))))

end LanglandsStatement.RankOne

end
