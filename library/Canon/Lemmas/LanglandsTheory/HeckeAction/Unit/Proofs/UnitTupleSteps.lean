import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.RestrictionClass
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitChains
import Canon.Lemmas.LanglandsTheory.UnitSection.TupleChains

/-!
# Chains of two steps without modifications over the points of the curve

Over a point of the curve the trivial bundles with the roots of square one are chains of two
steps, of their parts and of one colour, related by the maps of operations of the steps, and the
chain of one colour is that of the unit section.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.exists_tupleUnitSteps`
-/

universe u v

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad HopfAlgebra
open LanglandsTheory.Hecke (NatOver IsMapOver)
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.UnitAssociative (stepPart toStepPart stepSpan spanToPart spanToIdentity)
open LanglandsTheory.UnitChains (rootedChains)
open LanglandsStatement.FactorisationOperation (Label colour labelMap)

noncomputable section

set_option linter.unusedSectionVars false

namespace LanglandsTheory

open UnitSection

section Fibres

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {Z : ClassicalPrestack k} {ρ σ : B}

/-- A functor to objects over one operation, as a morphism to their prestack. -/
def toOperationFibre (T : Z.toBasedCategory.obj ⥤ C) (hT : ∀ e, (p.obj (T.obj e)).1 = ρ)
    (hT' : ∀ {a b} (f : a ⟶ b), (p ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 ρ) (T.map f))
    (hw : T ⋙ p ⋙ CategoryTheory.Prod.snd _ _ = Z.toBasedCategory.p) :
    Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory where
  obj e := ⟨T.obj e, hT e⟩
  map f := ⟨T.map f, hT' f⟩
  map_id e := Subtype.ext (T.map_id e)
  map_comp f g := Subtype.ext (T.map_comp f g)
  w := hw

/-- A transformation over a map of operations relates the morphisms. -/
theorem natOver_toOperationFibre {g : ρ ⟶ σ} {T T' : Z.toBasedCategory.obj ⥤ C} {hT hT'}
    {hw : T ⋙ p ⋙ CategoryTheory.Prod.snd _ _ = Z.toBasedCategory.p} {hU hU'}
    {hw' : T' ⋙ p ⋙ CategoryTheory.Prod.snd _ _ = Z.toBasedCategory.p}
    (η : T ⟶ T') (hη : ∀ e, IsMapOver p g (η.app e)) :
    NatOver g (toOperationFibre (hlift := hlift) (hfac := hfac) T hT hT' hw)
      (toOperationFibre (hlift := hlift) (hfac := hfac) T' hU hU' hw') :=
  ⟨η.app, hη, fun _ _ f => η.naturality f⟩

end Fibres

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)

/-- The trivial chains over an operation with one cluster, functorially in the point. -/
def tupleChains {ρ : FactorisationOperation.{u + 1}}
    (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j) :
    (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory.obj ⥤
      RootedChainPoint.{u, u + 1} k H X where
  obj := tupleChain hH hρ
  map f := tupleChainMap hH hρ hρ (𝟙 ρ) f
  map_id e := tupleChainMap_id hH hρ e
  map_comp f g := (congrArg (fun o => tupleChainMap hH hρ hρ o (f ≫ g))
    (Category.id_comp (𝟙 ρ)).symm).trans (tupleChainMap_comp hH hρ hρ hρ (𝟙 ρ) (𝟙 ρ) f g)

/-- Their maps over a map of operations. -/
def tupleChainsMap {ρ σ : FactorisationOperation.{u + 1}}
    (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j) (hσ : ∀ i j : Label σ, (colour σ).cluster i j)
    (o : ρ ⟶ σ) : tupleChains hH (X := X) hρ ⟶ tupleChains hH hσ where
  app e := tupleChainMap hH hρ hσ o (𝟙 e)
  naturality _ e' f := (tupleChainMap_comp hH hρ hρ hσ (𝟙 ρ) o f (𝟙 e')).symm.trans
    ((congrArg₂ (fun o' f' => tupleChainMap hH hρ hσ o' f')
      ((Category.id_comp o).trans (Category.comp_id o).symm)
      ((Category.comp_id f).trans (Category.id_comp f).symm)).trans
        (tupleChainMap_comp hH hρ hσ hσ o (𝟙 σ) (𝟙 _) f))

/-- They lie over the identity of the operation. -/
theorem isHomLift_tupleChains {ρ : FactorisationOperation.{u + 1}}
    (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j)
    {e e' : (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory.obj} (f : e ⟶ e') :
    (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 ρ)
      ((tupleChains hH hρ).map f) :=
  IsHomLift.of_fac' (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) _ _ rfl rfl
      (show 𝟙 ρ = 𝟙 ρ ≫ 𝟙 ρ ≫ 𝟙 ρ from
        ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The same, as a morphism to the chains with roots over the operation. -/
def tupleFunctor {ρ : FactorisationOperation.{u + 1}}
    (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j) :
    (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ rootedChains hR hR' ρ :=
  toOperationFibre (tupleChains hH hρ) (fun _ => rfl) (isHomLift_tupleChains hH hρ) rfl

/-- They are natural in maps of operations. -/
theorem natOver_tupleFunctor {ρ σ : FactorisationOperation.{u + 1}}
    (hρ : ∀ i j : Label ρ, (colour ρ).cluster i j) (hσ : ∀ i j : Label σ, (colour σ).cluster i j)
    (o : ρ ⟶ σ) :
    NatOver o (tupleFunctor hH hR hR' (X := X) hρ) (tupleFunctor hH hR hR' hσ) :=
  natOver_toOperationFibre (tupleChainsMap hH hρ hσ o) fun _ => ⟨rfl, rfl, rfl, Prod.ext
    ((Category.id_comp _).trans (Category.comp_id o)).symm rfl⟩

/-- From free roots of square one with products to free roots without split runs. -/
def toFreeRoots (A B : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
    (hs : ∀ D, Function.Bijective (s D))
    (hmul : ∀ {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
      s D₃ a₃ = s D₁ a₁ * s D₂ a₂ → A.IsRunComposite h a₁ a₂ a₃)
    (s' : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
    (hs' : ∀ D, Function.Bijective (s' D))
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (hns' : ∀ D₁ D₂ D₃ : RootSet B.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (f : ChainPoint.Hom A B)
    (hpush : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D),
      ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D) (ω' : B.RunDet D'),
      ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω)) :
    multiplicativeRoots A s hs hmul ⟶ freeRooted B s' hs' hns' where
  chain := f
  root _ :=
    { toFun := fun a => f.map.hom a
      map_add' := map_add f.map.hom
      map_smul' := map_mul f.map.hom }
  span_root _ := top_unique fun (b : B.algebra) _ => by
    have h : (b • (f.map.hom 1) : B.algebra) = b := by rw [map_one, smul_eq_mul, mul_one]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : A.algebra), rfl⟩)
  root_square h a b := isRunPushed_freeSquare A s hs B s' hs' f h (hpush h) (hscalar h) a b
  root_mul _ _ _ h := (hns _ _ _ h).elim

/-- Maps of trivial chains without split runs map roots of square one to those of the free roots. -/
def toTrivialRooted {R R' : CommAlgCat.{u} k} (ρ ρ' : FactorisationOperation.{u + 1})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
    (x' : Label ρ' → (testScheme R' ⟶ X)) (hx' : IsClusterDisjoint X (colour ρ') x')
    (hns : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (hns' : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ' x' hx').operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃)
    (f : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ' x' hx')) :
    trivialRoots ρ x hx hH ⟶ trivialRooted H hH ρ' x' hx' hns' :=
  toFreeRoots (trivialChain H ρ x hx) (trivialChain H ρ' x' hx')
    (fun D => runScalar H ρ x hx D) (fun D => runScalar_bijective hH ρ x hx D)
    (fun h _ _ _ e => isRunComposite_of_runScalar_eq_mul ρ x hx hH h e)
    (fun D => runScalar H ρ' x' hx' D) (fun D => runScalar_bijective hH ρ' x' hx' D) hns hns' f
    (exists_isRunPushed_trivialChain ρ x hx hH ρ' x' hx' f)
    fun h _ _ hω => runScalar_of_isRunPushed hH ρ x hx ρ' x' hx' f h hω

/-- The map from the trivial chain of one colour to that of the unit section. -/
def toUnitRooted
    (hρ : ∀ i j : Label (wholeIdentity.{u} 0), (colour (wholeIdentity.{u} 0)).cluster i j)
    (e : (pointsStack X (ULift.{u} (Fin 1))).obj) :
    tupleChain hH hρ e ⟶ unitRooted hH fun i : Fin 1 => e.2 ⟨i⟩ :=
  toTrivialRooted hH (wholeIdentity.{u} 0) (wholeIdentity.{u} 0) (fun _ => e.2 ⟨0⟩)
    (fun i j h => absurd (hρ i j) h) (fun i : Fin 1 => e.2 ⟨i⟩) (disjoint_tuple _)
    (fun _ _ _ => not_isSplit) (fun _ _ _ => not_isSplit)
    (trivialChainMap H (wholeIdentity.{u} 0) (fun _ => e.2 ⟨0⟩) (fun i j h => absurd (hρ i j) h)
      (𝟙 _) (𝟙 e.1) (fun i : Fin 1 => e.2 ⟨i⟩) (disjoint_tuple _) fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrFun (𝟙 e : e ⟶ e).2 ⟨0⟩).symm)

/-- Two composites of maps of chains of trivial bundles over equal composites agree. -/
theorem trivialChainMap_comp_eq_comp {R S S' T : CommAlgCat.{u} k}
    {ρ ρ₁ ρ₂ ρ' : FactorisationOperation.{u + 1}} (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) (y : Label ρ₁ → (testScheme S ⟶ X))
    (hy : IsClusterDisjoint X (colour ρ₁) y) (y' : Label ρ₂ → (testScheme S' ⟶ X))
    (hy' : IsClusterDisjoint X (colour ρ₂) y') (z : Label ρ' → (testScheme T ⟶ X))
    (hz : IsClusterDisjoint X (colour ρ') z) (o : ρ ⟶ ρ₁) (o₁ : ρ₁ ⟶ ρ') (o₂ : ρ ⟶ ρ₂)
    (o₃ : ρ₂ ⟶ ρ') (g : R ⟶ S) (g₁ : S ⟶ T) (g₂ : R ⟶ S') (g₃ : S' ⟶ T)
    (h : ∀ i, y i = testHom g ≫ x (labelMap o i))
    (h₁ : ∀ i, z i = testHom g₁ ≫ y (labelMap o₁ i))
    (h₂ : ∀ i, y' i = testHom g₂ ≫ x (labelMap o₂ i))
    (h₃ : ∀ i, z i = testHom g₃ ≫ y' (labelMap o₃ i))
    (h₀ : ∀ i, z i = testHom (g ≫ g₁) ≫ x (labelMap (o ≫ o₁) i))
    (eo : o ≫ o₁ = o₂ ≫ o₃) (eg : g ≫ g₁ = g₂ ≫ g₃) :
    ChainPoint.Hom.comp (trivialChainMap H ρ x hx o g y hy h)
        (trivialChainMap H ρ₁ y hy o₁ g₁ z hz h₁) =
      ChainPoint.Hom.comp (trivialChainMap H ρ x hx o₂ g₂ y' hy' h₂)
        (trivialChainMap H ρ₂ y' hy' o₃ g₃ z hz h₃) := by
  rw [← trivialChainMap_comp_operations x hx y hy z hz o o₁ g g₁ h h₁ h₀,
    ← trivialChainMap_comp_operations x hx y' hy' z hz o₂ o₃ g₂ g₃ h₂ h₃
      fun i => eg ▸ eo ▸ h₀ i]
  congr 1

/-- A natural family of maps to the chains of points of the Grassmannian relates the morphisms. -/
theorem natOver_rootsOverColour {Z : ClassicalPrestack k} {n : ℕ}
    (Φ : Z.toBasedCategory ⥤ᵇ (grassmannianGerbe k H X n).toBasedCategory)
    {T : Z.toBasedCategory.obj ⥤ RootedChainPoint.{u, u + 1} k H X}
    {hT : ∀ e, ((RootedChainPoint.toBase k H X).obj (T.obj e)).1 =
      ColourOperation.toFactorisation.obj (colourIdentity.{u} n)}
    {hT' : ∀ {a b} (f : a ⟶ b), (RootedChainPoint.toBase k H X ⋙
      CategoryTheory.Prod.fst _ _).IsHomLift
        (𝟙 (ColourOperation.toFactorisation.obj (colourIdentity.{u} n))) (T.map f)}
    {hw : T ⋙ RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _ = Z.toBasedCategory.p}
    (η : ∀ e, T.obj e ⟶ (Φ.obj e).obj.point)
    (hη : ∀ e, IsMapOver (RootedChainPoint.toBase k H X)
      (𝟙 (ColourOperation.toFactorisation.obj (colourIdentity.{u} n))) (η e))
    (hn : ∀ ⦃a b⦄ (f : a ⟶ b), T.map f ≫ η b = η a ≫ (Φ.map f).hom.hom) :
    NatOver (𝟙 _) (toOperationFibre (hlift := hR) (hfac := hR') T hT hT' hw)
      (Φ.comp (rootsOverColour hR hR' n)) :=
  ⟨η, hη, hn⟩

/-- It is natural in the point. -/
theorem natOver_toUnitRooted :
    NatOver (𝟙 _) (tupleFunctor hH hR hR' (X := X)
        (ρ := ColourOperation.toFactorisation.obj (colourIdentity.{u} 0)) fun _ _ => trivial)
      ((UnitSection.unitSection hH (X := X) (n := 0)).comp (rootsOverColour hR hR' 0)) := by
  refine natOver_rootsOverColour hR hR' (UnitSection.unitSection hH)
    (T := tupleChains hH fun _ _ => trivial) (hT := fun _ => rfl)
    (hT' := isHomLift_tupleChains hH fun _ _ => trivial) (hw := rfl)
    (fun e => toUnitRooted hH (fun _ _ => trivial) e) (fun _ => ⟨rfl, rfl, rfl,
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm rfl⟩) fun e e' f => ?_
  refine RootedChainPoint.Hom.ext' ?_ fun h h' a => ?_
  · exact trivialChainMap_comp_eq_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrFun (f ≫ 𝟙 e').2 ⟨0⟩).symm) rfl
      ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
  · refine (RootedChainPoint.Hom.comp_root _ _ h h.of_comp (RootSet.isComap_comap _ _) a).trans ?_
    exact (RootedChainPoint.Hom.comp_root _ _ h' h'.of_comp (RootSet.isComap_comap _ _) a).symm

/-- **Chains of two steps without modifications over the points of the curve.** -/
theorem exists_tupleUnitSteps :
    ∃ (ψ : (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
        rootedChains hR hR' (stepsOperation.{u} 1))
      (part : ∀ i : Fin 2, (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
        rootedChains hR hR' (stepPart.{u} i))
      (span : ∀ i : Fin 2, (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
        rootedChains hR hR' (stepSpan.{u} i))
      (ζ : (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory ⥤ᵇ
        rootedChains hR hR' (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))),
      NatOver pairToIdentity ψ ζ ∧ (∀ i, NatOver (toStepPart i) ψ (part i)) ∧
        (∀ i, NatOver (spanToPart i) (span i) (part i)) ∧
        (∀ i, NatOver (spanToIdentity i) (span i) ζ) ∧
        NatOver (𝟙 _) ζ
          ((UnitSection.unitSection hH (X := X) (n := 0)).comp (rootsOverColour hR hR' 0)) :=
  ⟨tupleFunctor hH hR hR' fun _ _ => trivial,
    fun _ => tupleFunctor hH hR hR' fun _ _ => trivial,
    fun _ => tupleFunctor hH hR hR' fun _ _ => trivial,
    tupleFunctor hH hR hR' (ρ := ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))
      fun _ _ => trivial,
    natOver_tupleFunctor hH hR hR' _ _ _, fun _ => natOver_tupleFunctor hH hR hR' _ _ _,
    fun _ => natOver_tupleFunctor hH hR hR' _ _ _, fun _ => natOver_tupleFunctor hH hR hR' _ _ _,
    natOver_toUnitRooted hH hR hR'⟩

end LanglandsTheory
end
