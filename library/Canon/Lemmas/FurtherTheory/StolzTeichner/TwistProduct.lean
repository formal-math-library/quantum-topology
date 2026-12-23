import Canon.FurtherTheory.StolzTeichner.FieldTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.Families
import Canon.Lemmas.FurtherTheory.StolzTeichner.HomogeneousScalars

/-!
# Tensor products of twists

## Main definitions

* `FurtherTheory.Twist.Product T T' P`: the data that make `P` the tensor product of the twists `T`
  and `T'`.
* `FurtherTheory.constantProduct T`: the constant twist is a unit for the tensor product.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- The data that make the twist `P` the tensor product of the twists `T` and `T'`: so are the
families of all bordisms, compatibly with maps, gluing and disjoint unions. -/
structure Twist.Product (T T' P : Twist.{u} K Z) where
  /-- The product of sections. -/
  mul : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over K Z S} (B : Bordism.Over A₀ A₁),
    Bilinear (T.obj B) (T'.obj B) (P.obj B)
  isTensor_mul : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over K Z S} (B : Bordism.Over A₀ A₁),
    (mul B).IsTensor
  map_mul : ∀ {S' S : CSManifold.{u}} {f : CSManifold.Hom S' S} {A₀' A₁' : Collar.Over K Z S'}
    {A₀ A₁ : Collar.Over K Z S} {B' : Bordism.Over A₀' A₁'} {B : Bordism.Over A₀ A₁}
    (φ : Map f B' B) U x y, (P.map φ).app U ((mul B).app U x y) =
      (mul B').app _ ((T.map φ).app U x) ((T'.map φ).app U y)
  glue_mul : ∀ {S : CSManifold.{u}} {A₀ A₁ A₂ : Collar.Over K Z S} {B₁ : Bordism.Over A₀ A₁}
    {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂} (k : Gluing B₁ B₂ B) U x₂ y₂ x₁ y₁ p q,
      (T'.obj B₂).HasDegree y₂ p → (T.obj B₁).HasDegree x₁ q →
        (P.glue k).app U ((mul B₂).app U x₂ y₂) ((mul B₁).app U x₁ y₁) = (-1 : ℤ) ^ (p * q) •
          (mul B).app U ((T.glue k).app U x₂ x₁) ((T'.glue k).app U y₂ y₁)
  mul_one : ∀ {S : CSManifold.{u}} (A : Collar.Over K Z S),
    (mul (refl A)).app ⊤ (T.one A) (T'.one A) = P.one A
  union_mul : ∀ {S : CSManifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : Collar.Over K Z S}
    {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁} (w : Union B C D)
    U x y x' y' p q, (T'.obj B).HasDegree y p → (T.obj C).HasDegree x' q →
      (P.union w).app U ((mul B).app U x y) ((mul C).app U x' y') = (-1 : ℤ) ^ (p * q) •
        (mul D).app U ((T.union w).app U x x') ((T'.union w).app U y y')

variable {T T' P : Twist.{u} K Z}

/-- The pullback of a tensor product of twists along a smooth map. -/
def Twist.Product.pullback (m : T.Product T' P) (g : C^∞⟮I, X; K, Z⟯) :
    (T.pullback g).Product (T'.pullback g) (P.pullback g) where
  mul B := m.mul (B.push g)
  isTensor_mul B := m.isTensor_mul (B.push g)
  map_mul φ := m.map_mul (φ.push g)
  glue_mul k := m.glue_mul (k.push g)
  mul_one A := m.mul_one (A.push g)
  union_mul w := m.union_mul (w.push g)

/-- The constant twist is a unit for the tensor product. -/
def constantProduct (T : Twist.{u} K Z) : (constantTwist K Z).Product T T where
  mul B := smulBilinear (T.obj B)
  isTensor_mul _ := isTensor_smulBilinear _
  map_mul φ U x y := (T.map φ).app_smul U x y
  glue_mul {S} _ _ _ _ _ _ k U x₂ _ _ y₁ _ _ hp hq :=
    (T.glue k).app_smul_smul (show S.functions U from x₂) hp hq y₁
  mul_one {S} A := one_smul (S.functions ⊤) (T.one A)
  union_mul {S} _ _ _ _ _ _ _ _ _ w U x _ _ y' _ _ hp hq :=
    (T.union w).app_smul_smul (show S.functions U from x) hp hq y'

end FurtherTheory

end
