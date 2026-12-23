import Canon.ClassicalLanglands.DiscreteDModule
import Canon.ClassicalLanglands.DModule.TopForm

/-!
# Functions, operators and forms on a discrete set of rational points

On `∐_Y Spec k` everything is determined at the points: a function, a differential operator or a
top form on an open is a family of scalars indexed by the points of the open, and a germ of an
operator at a point is a scalar.

## Main results

* `LanglandsSatake.DiscreteImage.dimensionLocus_zero_discretePoints`
* `LanglandsSatake.DiscreteImage.scalarsOn_bijective`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake.DiscreteImage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Y : Type u}

/-- The point of the component of `y`. -/
def pointAt (y : Y) : (discretePoints k Y).left :=
  pointInclusion k y default

theorem pointAt_mem (y : Y) : pointAt (k := k) y ∈ component k y :=
  (mem_component k).2 ⟨_, rfl⟩

theorem component_le_iff_mem {y : Y} {U : (discretePoints k Y).left.Opens} :
    component k y ≤ U ↔ pointAt (k := k) y ∈ U :=
  ⟨fun h => h (pointAt_mem y), component_le_of_mem k (pointAt_mem y)⟩

theorem exists_eq_pointAt (z : (discretePoints k Y).left) : ∃ y, z = pointAt (k := k) y := by
  obtain ⟨y, hy⟩ := exists_mem_component k z
  obtain ⟨a, rfl⟩ := (mem_component k).1 hy
  exact ⟨y, congrArg _ (Subsingleton.elim a default)⟩

theorem exists_pointsIn {U : (discretePoints k Y).left.Opens} {z : (discretePoints k Y).left}
    (hz : z ∈ U) : ∃ a : PointsIn k U, z = pointAt (k := k) a.1 := by
  obtain ⟨y, rfl⟩ := exists_eq_pointAt z
  exact ⟨⟨y, component_le_iff_mem.2 hz⟩, rfl⟩

/-- Functions on an open are determined at its points. -/
theorem sections_ext {U : (discretePoints k Y).left.Opens}
    {s t : Γ((discretePoints k Y).left, U)}
    (h : ∀ (y : Y) (hy : component k y ≤ U),
      restrictSections (discretePoints k Y) hy s = restrictSections (discretePoints k Y) hy t) :
    s = t := by
  refine (discretePoints k Y).left.sheaf.eq_of_locally_eq' (fun a : PointsIn k U => component k a.1)
    U (fun a => homOfLE a.2) (fun z hz => ?_) s t fun a => h a.1 a.2
  obtain ⟨a, rfl⟩ := exists_pointsIn hz
  exact Opens.mem_iSup.2 ⟨a, pointAt_mem a.1⟩

/-- The open of a point as a subscheme is the point. -/
theorem smoothOfRelativeDimension_component (y : Y) :
    SmoothOfRelativeDimension 0 ((component k y).ι ≫ (discretePoints k Y).hom) := by
  change SmoothOfRelativeDimension 0
    ((pointInclusion k y).opensRange.ι ≫ (discretePoints k Y).hom)
  rw [← Scheme.Hom.isoOpensRange_inv_comp (pointInclusion k y), Category.assoc,
    pointInclusion_hom, Category.comp_id]
  infer_instance

/-- A discrete set of rational points has dimension zero. -/
theorem dimensionLocus_zero_discretePoints : dimensionLocus (discretePoints k Y) 0 = ⊤ :=
  eq_top_iff.2 fun z _ => by
    obtain ⟨y, hy⟩ := exists_mem_component k z
    exact Opens.mem_sSup.2 ⟨component k y, smoothOfRelativeDimension_component y, hy⟩

/-- The scalar of a constant operator is the constant. -/
theorem operatorValue_algebraMap (y : Y) (c : k) :
    operatorValue k y (algebraMap k _ c) = c :=
  (Equiv.symm_apply_eq _).2 (Algebra.algebraMap_eq_smul_one c).symm

/-- An operator on the point is its scalar. -/
theorem operatorValue_bijective (y : Y) : Function.Bijective (operatorValue k y) :=
  ⟨fun P Q h => by rw [eq_algebraMap_operatorValue k P, h, ← eq_algebraMap_operatorValue k Q],
    fun c => ⟨_, operatorValue_algebraMap y c⟩⟩

/-- The scalars of a restricted operator are those of the operator. -/
theorem scalarsOn_restrict {U U' : (discretePoints k Y).left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn (discretePoints k Y) U) (a : PointsIn k U') :
    scalarsOn k U' (restrictOperators _ h P) a = scalarsOn k U P ⟨a.1, a.2.trans h⟩ :=
  rfl

/-- **An operator on an open is the family of its scalars at the points.** -/
theorem scalarsOn_bijective (U : (discretePoints k Y).left.Opens) :
    Function.Bijective (scalarsOn k (Y := Y) U) := by
  have h := toFamily_app_bijective k
    (SheafOfModules.unit (differentialOperatorSheaf (discretePoints k Y))) U
  exact (Function.Bijective.piMap fun a : PointsIn k U => operatorValue_bijective (k := k) a.1).comp h

/-- An operator on an open is the constant `c` near a point where its scalar is `c`. -/
theorem restrictOperators_eq_algebraMap {U : (discretePoints k Y).left.Opens}
    (P : differentialOperatorsOn (discretePoints k Y) U) (a : PointsIn k U) :
    restrictOperators _ a.2 P = algebraMap k _ (scalarsOn k U P a) :=
  eq_algebraMap_operatorValue k _

end LanglandsSatake.DiscreteImage
