import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# The pairing data of the windows on the graphs

With the graphs as spaces, their compositions as multiplications and the families graded by
codimension as classes, the lifts of the windows are pairing data in the graded classes of
D-modules on smooth spaces, for any associativity of their external products with the pentagon.
The windows contain zero, and the lifts of a window out of order vanish.

## Main definitions

* `LanglandsSatake.graphClassCategory`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod


namespace AssociatorSystem

universe w v v' u' v'' u''

open PullbackSystem

/-- The associativity of a system satisfies the pentagon on its graded classes. -/
def IsPentagon {V : Type u'} [Category.{v'} V] {M : V → Type (u + 1)} [∀ P, Category.{v} (M P)]
    [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
    {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E) : Prop :=
  ∀ X Y Z T : Φ.Classes,
    E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
        E.prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u + 1)} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} (E : ExternalSystem Φ) {S : ℕ → ℕ → Type u''}
  [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V) (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Abelian.Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))

/-- Kinds of families on lifted windows are stable under maps before them. -/
def IsPreStable : Prop :=
  ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
    x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y

/-- Kinds of families on lifted windows are stable under maps after them. -/
def IsPostStable : Prop :=
  ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y') {x},
    x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y'

end AssociatorSystem

section Kinds

universe v'' u''

variable {k : Type u} [Field k] [CharZero k] {S : ℕ → ℕ → Type u''}
  [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → SmoothSpace k)
  (L : ∀ a b, S a b ⥤ (O a b).Modules)
  (μ : ∀ a b c, ((smoothExternalSystem k).tensor.obj (O b c)).obj (O a b) ⟶ O a c) (d : ℕ → ℕ)

/-- The families graded by codimension along the multiplications, as classes of the system. -/
def codimensionKinds {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b) :
    Set (∀ n, Abelian.Ext (((smoothPullbackSystem k).pull (μ a b c)).obj ((L a c).obj Z))
      ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj X)).obj ((L a b).obj Y))
        n) :=
  SetLike.coe (codimensionClasses (μ a b c).map (d b) ((L a c).obj Z)
    ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj X)).obj ((L a b).obj Y)))

/-- They are stable under maps before them. -/
theorem gradedPre_mem_codimensionKinds :
    AssociatorSystem.IsPreStable (smoothExternalSystem k) O L μ (codimensionKinds O L μ d) :=
  fun {a b c Z' Z _ _} _ {_} hx =>
    gradedPre_mem_codimensionClasses (f := (μ a b c).map) (δ := d b) (M := (L a c).obj Z)
      (M' := (L a c).obj Z') _ hx

/-- They are stable under maps after them. -/
theorem gradedPost_mem_codimensionKinds :
    AssociatorSystem.IsPostStable (smoothExternalSystem k) O L μ (codimensionKinds O L μ d) :=
  fun {_ _ _ _ _ _ _ _} _ _ {_} hx => gradedPost_mem_codimensionClasses _ hx

/-- The pairing data of lifted windows by families graded by codimension. -/
abbrev codimensionClassCategory (N : AssociatorSystem (smoothExternalSystem k))
    (hpent : N.IsPentagon) :
    Window.ClassCategory S (smoothPullbackSystem k).Classes :=
  N.classCategory O L μ (codimensionKinds O L μ d) hpent
    (gradedPre_mem_codimensionKinds O L μ d) (gradedPost_mem_codimensionKinds O L μ d)

end Kinds

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ)

/-- The lifts of a window out of order vanish. -/
theorem isZero_moduleWindowLift_of_not_le {a b : ℕ} (hab : ¬a ≤ b)
    (X : (windowModules ρ P a b).FullSubcategory) : IsZero ((moduleWindowLift ρ P a b).obj X) :=
  (graphLift ρ a b).map_isZero (X.property.2.2.resolve_left hab)

/-- **The pairing data of the windows on the graphs.** -/
abbrev graphClassCategory (N : AssociatorSystem (smoothExternalSystem k))
    (hpent : N.IsPentagon) :
    Window.ClassCategory (fun a b => (windowModules ρ P a b).FullSubcategory)
      (smoothPullbackSystem k).Classes :=
  codimensionClassCategory (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
    (fun b => jetsDimension k H (2 * b)) N hpent

variable {ρ P}

/-- The kinds are those of three windows. -/
theorem codimensionKinds_graph {a b c : ℕ} (Z : (windowModules ρ P a c).FullSubcategory)
    (X : (windowModules ρ P b c).FullSubcategory) (Y : (windowModules ρ P a b).FullSubcategory) :
    codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        (fun b => jetsDimension k H (2 * b)) Z X Y =
      SetLike.coe (windowKinds ρ P Z X Y) :=
  rfl

end LanglandsSatake

end
