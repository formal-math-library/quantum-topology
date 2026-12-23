import Canon.LanglandsStatement.RootedGlobalChain
import Canon.Lemmas.LanglandsStatement.RunDetTrivialGroup
import Canon.Lemmas.LanglandsStatement.ZeroSections

/-!
# Unit roots for groups with no Lie algebra

The unit line with multiplication is a square root of the trivial line at every cut of a chain on
the curve and, for a group with no Lie algebra, of every relative determinant of a run.  These are
the simplest chains with roots on either side.  On discs the squares may be multiplied by a scalar
for each step.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace LanglandsStatement.DetRatioTrivialGroup

section Curve

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The unit line as root of the trivial line at every cut. -/
@[reducible] def unitGlobal (A : GlobalChain.{u, w} X G) :
    RootedGlobalChain.{u, w} (StackLine.trivial (bunStack X G)) where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible _ := inferInstanceAs (Module.Invertible A.algebra A.algebra)
  square _ := LinearMap.mul A.algebra A.algebra
  square_surjective _ y := ⟨(1 : A.algebra) ⊗ₜ[A.algebra] y, one_mul (M := A.algebra) y⟩

end Curve

section Discs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] (B : ChainPoint.{u, w} X (hopfGroup k H))

/-- The product, as the square of the unit root of a run. -/
def runSquare (D : RootSet B.operation) : B.SquareMap D (ModuleCat.of B.algebra B.algebra) :=
  ((TensorProduct.lid B.algebra B.algebra).trans (runMultiple B D)).toLinearMap

/-- The square of the unit root is the multiple by the product. -/
theorem runSquare_tmul (D : RootSet B.operation) (x y : B.algebra) :
    runSquare B D (x ⊗ₜ y) = runMultiple B D (x * y) :=
  rfl

/-- The product of the unit roots of two runs. -/
def runProduct :
    ModuleCat.of B.algebra B.algebra ⊗[B.algebra] ModuleCat.of B.algebra B.algebra →ₗ[B.algebra]
      ModuleCat.of B.algebra B.algebra :=
  (TensorProduct.lid B.algebra B.algebra).toLinearMap

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- The product of unit roots is multiplication. -/
theorem runProduct_tmul (x y : B.algebra) : runProduct B (x ⊗ₜ y) = (x * y : B.algebra) :=
  rfl

/-- The unit line as root of every relative determinant, with multiplication as products. -/
@[reducible] def unitPoint : RootedChainPoint.{u, w} k H X where
  chain := B
  root _ := ModuleCat.of B.algebra B.algebra
  invertible _ := inferInstanceAs (Module.Invertible B.algebra B.algebra)
  square D := runSquare B D
  square_bijective D := ((TensorProduct.lid B.algebra B.algebra).trans (runMultiple B D)).bijective
  mul _ := runProduct B
  mul_bijective _ := (TensorProduct.lid B.algebra B.algebra).bijective
  square_mul h x₁ y₁ x₂ y₂ := (isRunComposite_runMultiple_iff h).2 (by
    change (x₁ * x₂ : B.algebra) * (y₁ * y₂) = (x₁ * y₁) * (x₂ * y₂)
    ring)
  mul_mul _ _ _ _ x y z := mul_assoc (x : B.algebra) y z
  mul_swap _ _ x y := mul_comm (y : B.algebra) x

/-- The scalar `d` for each step of a run. -/
def stepUnit (d : kˣ) (D : RootSet B.operation) : (B.algebra)ˣ :=
  Units.map (algebraMap k B.algebra) (d ^ D.carrier.ncard)

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Over two runs in succession the scalars multiply. -/
theorem stepUnit_split (d : kˣ) {D₁ D₂ D₃ : RootSet B.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    stepUnit B d D₃ = stepUnit B d D₁ * stepUnit B d D₂ := by
  simp only [stepUnit]
  rw [← h.union_eq, Set.ncard_union_eq h.disjoint, pow_add, map_mul]

/-- The product times a unit, as a square of the unit root of a run. -/
def scaledSquare (D : RootSet B.operation) (c : (B.algebra)ˣ) :
    B.SquareMap D (ModuleCat.of B.algebra B.algebra) :=
  (((TensorProduct.lid B.algebra B.algebra).trans (LinearEquiv.smulOfUnit c)).trans
    (runMultiple B D)).toLinearMap

/-- The unit line as root of every relative determinant, where squares are products times `d` for
each step. -/
@[reducible] def scaledPoint (d : kˣ) : RootedChainPoint.{u, w} k H X where
  chain := B
  root _ := ModuleCat.of B.algebra B.algebra
  invertible _ := inferInstanceAs (Module.Invertible B.algebra B.algebra)
  square D := scaledSquare B D (stepUnit B d D)
  square_bijective D := (((TensorProduct.lid B.algebra B.algebra).trans
    (LinearEquiv.smulOfUnit (stepUnit B d D))).trans (runMultiple B D)).bijective
  mul _ := runProduct B
  mul_bijective _ := (TensorProduct.lid B.algebra B.algebra).bijective
  square_mul {D₁ D₂ D₃} h x₁ y₁ x₂ y₂ := (isRunComposite_runMultiple_iff h).2 (by
    change (stepUnit B d D₃ : B.algebra) * ((x₁ * x₂ : B.algebra) * (y₁ * y₂)) =
      ((stepUnit B d D₁ : B.algebra) * (x₁ * y₁)) * ((stepUnit B d D₂ : B.algebra) * (x₂ * y₂))
    rw [stepUnit_split B d h, Units.val_mul]
    ring)
  mul_mul _ _ _ _ x y z := mul_assoc (x : B.algebra) y z
  mul_swap _ _ x y := mul_comm (y : B.algebra) x

end Discs

end LanglandsStatement.DetRatioTrivialGroup

end
