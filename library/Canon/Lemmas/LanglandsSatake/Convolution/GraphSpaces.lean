import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.LanglandsSatake.Convolution.CodimensionPairing
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeSurjective
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothSpaces

/-!
# The graphs as smooth spaces and the kinds of classes on them

The graph ambients with their compositions are smooth spaces with smooth multiplications,
associative. Along them the classes of the windows of the Satake category are the families graded
by codimension into the external products of the lifts: they contain zero, are stable under maps
of the windows on both sides, and are even.

## Main definitions

* `LanglandsSatake.graphSpace`, `LanglandsSatake.graphMult`, `LanglandsSatake.windowKinds`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The graph ambient of a window as a smooth space. -/
abbrev graphSpace (a b : ℕ) : SmoothSpace k :=
  ⟨graphAmbient ρ a b, smooth_graphAmbient ρ a b⟩

/-- The composition of graphs as a map of smooth spaces. -/
abbrev graphMult (a b c : ℕ) :
    (graphSpace ρ b c).prod (graphSpace ρ a b) ⟶ graphSpace ρ a c :=
  ⟨graphComp ρ a b c, smooth_graphComp ρ a b c⟩

/-- The multiplications are associative along the associativity of products. -/
theorem graphMult_assoc (a b c d : ℕ)
    (α : ((graphSpace ρ c d).prod (graphSpace ρ b c)).prod (graphSpace ρ a b) ⟶
      (graphSpace ρ c d).prod ((graphSpace ρ b c).prod (graphSpace ρ a b)))
    (hα : α.map = (Limits.prod.associator _ _ _).hom) :
    α ≫ SmoothSpace.prodMap (𝟙 _) (graphMult ρ a b c) ≫ graphMult ρ a c d =
      SmoothSpace.prodMap (graphMult ρ b c d) (𝟙 _) ≫ graphMult ρ a b d :=
  SmoothSpace.hom_ext <| by
    simp only [SmoothSpace.comp_map, hα]
    exact (graphComp_assoc ρ a b c d).symm

variable [CharZero k] [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)

omit [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Extensions of modules on pairs of composable graphs. -/
theorem hasExt_graphPairs (a b c : ℕ) : HasExt.{u} (SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b))) :=
  SheafOfModules.hasExt _

attribute [local instance 10000] hasExt_graphPairs

/-- The classes of three windows: the families graded by codimension along the composition. -/
def windowKinds {a b c : ℕ} (Z : (windowModules ρ P a c).FullSubcategory)
    (Y : (windowModules ρ P b c).FullSubcategory) (Y' : (windowModules ρ P a b).FullSubcategory) :
    AddSubgroup (∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((moduleWindowLift ρ P a c).obj Z))
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj Y)).obj ((moduleWindowLift ρ P a b).obj Y')) n) :=
  codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
    ((moduleWindowLift ρ P a c).obj Z)
    (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
      ((moduleWindowLift ρ P b c).obj Y)).obj ((moduleWindowLift ρ P a b).obj Y'))

variable {ρ P} {a b c : ℕ}

/-- Membership in the kinds, unfolded. -/
theorem mem_windowKinds_iff {Z : (windowModules ρ P a c).FullSubcategory}
    {Y : (windowModules ρ P b c).FullSubcategory} {Y' : (windowModules ρ P a b).FullSubcategory}
    {x} : x ∈ windowKinds ρ P Z Y Y' ↔ x ∈ codimensionClasses (graphComp ρ a b c)
      (jetsDimension k H (2 * b)) ((moduleWindowLift ρ P a c).obj Z)
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj Y)).obj ((moduleWindowLift ρ P a b).obj Y')) := Iff.rfl

/-- The kinds are stable under maps before them. -/
theorem gradedPre_mem_windowKinds {Z Z' : (windowModules ρ P a c).FullSubcategory}
    {Y : (windowModules ρ P b c).FullSubcategory} {Y' : (windowModules ρ P a b).FullSubcategory}
    (f : Z' ⟶ Z) {x} (hx : x ∈ windowKinds ρ P Z Y Y') :
    gradedPre ((modulePullback (graphComp ρ a b c)).map ((moduleWindowLift ρ P a c).map f)) x ∈
      windowKinds ρ P Z' Y Y' :=
  mem_windowKinds_iff.2 (gradedPre_mem_codimensionClasses (f := graphComp ρ a b c)
    (δ := jetsDimension k H (2 * b)) (M := (moduleWindowLift ρ P a c).obj Z)
    (M' := (moduleWindowLift ρ P a c).obj Z') _ (mem_windowKinds_iff.1 hx))

/-- The kinds are stable under maps after them. -/
theorem gradedPost_mem_windowKinds {Z : (windowModules ρ P a c).FullSubcategory}
    {Y Y₁ : (windowModules ρ P b c).FullSubcategory}
    {Y' Y₁' : (windowModules ρ P a b).FullSubcategory}
    (g : ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj Y)).obj ((moduleWindowLift ρ P a b).obj Y') ⟶
      ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj Y₁)).obj ((moduleWindowLift ρ P a b).obj Y₁'))
    {x} (hx : x ∈ windowKinds ρ P Z Y Y') : gradedPost x g ∈ windowKinds ρ P Z Y₁ Y₁' :=
  mem_windowKinds_iff.2 (gradedPost_mem_codimensionClasses g (mem_windowKinds_iff.1 hx))

/-- The kinds are even. -/
theorem isEven_of_mem_windowKinds {Z : (windowModules ρ P a c).FullSubcategory}
    {Y : (windowModules ρ P b c).FullSubcategory} {Y' : (windowModules ρ P a b).FullSubcategory}
    {x} (hx : x ∈ windowKinds ρ P Z Y Y') : IsEven x :=
  have := smooth_graphAmbient ρ a c
  isEven_of_mem_codimensionClasses_graphComp ρ a b c b (mem_windowKinds_iff.1 hx)

end LanglandsSatake

end
