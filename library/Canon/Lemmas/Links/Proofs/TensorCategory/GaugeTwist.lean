/-
Gauge transformations of a monoidal category as new monoidal structures and as twisted constraints.
-/
import Canon.Lemmas.Ocneanu.Twist
import Canon.Published.TensorCategory.GaugeTransform

/-!
# Gauge transformations of associativity and unit constraints

An automorphism `u` of the tensor product functor of a monoidal category `C` and an automorphism
`ε` of its unit object change the associativity and unit constraints of `C`.  The result
`Published.TensorCategory.gaugeTransform` is a new monoidal structure on `C`.  The construction
`TensorCat.Ocneanu.Constraint.gaugeTwist` takes any constraints on the tensor product of `C` to new
ones, and has `u` and `ε` together as a unit of the algebra of gauges.

Constraints are read as monoidal structures by `toMonoidal`, and units of the algebra of gauges as
pairs of automorphisms by `unitsEquiv`.  Then the two constructions are equal, and so are the two
tensor structures on the identity functor from the old to the new monoidal category.  The algebra
of gauges needs a preadditive category; the gauge transform does not.
-/

open CategoryTheory MonoidalCategory TensorCat.Ocneanu

namespace Published.Links.GaugeTwist

open Published.TensorCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A system of constraints on `C`, as a monoidal structure on the category `C` with the tensor
product and the unit object of `C`. -/
@[instance_reducible]
def toMonoidal (x : Constraint C) : MonoidalCategory C :=
  inferInstanceAs (MonoidalCategory (Twisted x))

/-- The constraints of `C` itself give the monoidal structure of `C`. -/
theorem toMonoidal_std : toMonoidal (Constraint.std C) = ‹MonoidalCategory C› :=
  rfl

/-- Constraints are determined by the monoidal structure that they give. -/
theorem toMonoidal_injective : Function.Injective (toMonoidal (C := C)) := by
  intro x y h
  have h' := congrArg (fun M => M.toMonoidalCategoryStruct) h
  injection h' with _ _ _ _ _ ha hl hr
  replace ha : x.assoc = y.assoc := ha
  replace hl : x.leftUnitor = y.leftUnitor := hl
  replace hr : x.rightUnitor = y.rightUnitor := hr
  cases x
  cases y
  cases ha
  cases hl
  cases hr
  rfl

variable [Preadditive C]

/-- The units of the algebra of gauges are the pairs of an automorphism of the tensor product
functor and an automorphism of the unit object. -/
def unitsEquiv : (Gauge C)ˣ ≃ (tensor C ≅ tensor C) × (𝟙_ C ≅ 𝟙_ C) where
  toFun u := (NatIso.ofComponents (fun X => Gauge.unitsMIso u X.1 X.2)
    fun f => (u : Gauge C).m_naturality f.1 f.2, Gauge.unitsEIso u)
  invFun p :=
    { val := ⟨fun X Y => p.1.hom.app (X, Y), p.2.hom,
        fun f g => p.1.hom.naturality (X := (_, _)) (Y := (_, _)) (f, g)⟩
      inv := ⟨fun X Y => p.1.inv.app (X, Y), p.2.inv,
        fun f g => p.1.inv.naturality (X := (_, _)) (Y := (_, _)) (f, g)⟩
      val_inv := Gauge.ext (funext₂ fun X Y => p.1.hom_inv_id_app (X, Y)) p.2.hom_inv_id
      inv_val := Gauge.ext (funext₂ fun X Y => p.1.inv_hom_id_app (X, Y)) p.2.inv_hom_id }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Twisting constraints by a unit of the algebra of gauges, by
`TensorCat.Ocneanu.Constraint.gaugeTwist`, is the gauge transformation
`Published.TensorCategory.gaugeTransform` by the corresponding pair of automorphisms. -/
theorem toMonoidal_gaugeTwist (x : Constraint C) (u : (Gauge C)ˣ) :
    toMonoidal (x.gaugeTwist u) =
      @gaugeTransform C _ (toMonoidal x) (unitsEquiv u).1 (unitsEquiv u).2 :=
  rfl

/-- For the constraints of `C` itself this is the gauge transform of the monoidal category `C`. -/
theorem toMonoidal_gaugeTwist_std (u : (Gauge C)ˣ) :
    toMonoidal ((Constraint.std C).gaugeTwist u) =
      gaugeTransform (unitsEquiv u).1 (unitsEquiv u).2 :=
  rfl

/-- The associativity constraint `TensorCat.Ocneanu.GaugeAux.assoc` is that of the gauge transform
`Published.TensorCategory.gaugeTransform`. -/
theorem gaugeAux_assoc_eq (x : Constraint C) (u : (Gauge C)ˣ) (X Y Z : C) :
    GaugeAux.assoc x u X Y Z = @MonoidalCategoryStruct.associator C _
      (@gaugeTransform C _ (toMonoidal x) (unitsEquiv u).1
        (unitsEquiv u).2).toMonoidalCategoryStruct X Y Z :=
  rfl

/-- The right unit constraint `TensorCat.Ocneanu.GaugeAux.rightUnitor` is that of the gauge
transform `Published.TensorCategory.gaugeTransform`. -/
theorem gaugeAux_rightUnitor_eq (x : Constraint C) (u : (Gauge C)ˣ) (X : C) :
    GaugeAux.rightUnitor x u X = @MonoidalCategoryStruct.rightUnitor C _
      (@gaugeTransform C _ (toMonoidal x) (unitsEquiv u).1
        (unitsEquiv u).2).toMonoidalCategoryStruct X :=
  rfl

/-- The tensor structure `TensorCat.Ocneanu.Constraint.twistCoreMonoidal` of the identity functor
is `Published.TensorCategory.gaugeTransformCoreMonoidal`. -/
theorem twistCoreMonoidal_eq (x : Constraint C) (u : (Gauge C)ˣ) :
    x.twistCoreMonoidal u =
      @gaugeTransformCoreMonoidal C _ (toMonoidal x) (unitsEquiv u).1 (unitsEquiv u).2 :=
  rfl

end Published.Links.GaugeTwist
