import Canon.HigherCat.InftyNCat
import Canon.Lemmas.Checks.Localization.Diagrams
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.CellIndices
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.KanExtension
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance

/-!
# Functors into spaces of coherent transformations

Let `F` and `G` be diagrams of simplicial sets over the multi-indices, along a functor `P`.  The
functors from an `(∞, n)`-category `E` to the space of coherent transformations from `F` to `G` are
the coherent transformations from the product of `F` with `E` to `G`: the space has the universal
property of an internal hom.

The walking cells are corepresented on a quotient of the category of multi-indices, and an
`(∞, n)`-category is, up to equivalence, the restriction of a diagram on the quotient.  For such a
restriction both sides are classes of coherent transformations out of the diagram on the quotient.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.classEquiv`: the isomorphism classes of functors between two
  `(∞, n)`-categories as path components of coherent transformations.
* `FurtherTheorems.TangleHypothesis.classesIso`: the natural bijection of path components.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Checks.DiagramLocalization (IsReplete)
open Checks.FunctorSpace (directionSpace transformations)
open Published3.VogtTheorem (levelwise)

namespace FurtherTheorems.TangleHypothesis

variable {D : Type} [SmallCategory D]

noncomputable section

section Naturality

variable {I : Type*} [Category* I]

/-- A natural weak equivalence is a natural bijection of path components. -/
def componentsIso {S T : I ⥤ SSet.{u}} (α : S ⟶ T) (h : ∀ i, IsWeakEquivalence (α.app i)) :
    S ⋙ SSet.π₀Functor ≅ T ⋙ SSet.π₀Functor :=
  have : ∀ i, IsIso ((Functor.whiskerRight α SSet.π₀Functor).app i) := fun i =>
    (isIso_iff_bijective _).2 (h i).bijective_mapπ₀
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight α SSet.π₀Functor)
  asIso (Functor.whiskerRight α SSet.π₀Functor)

/-- Equivalent sources have the same components of coherent transformations. -/
def sourceClassesIso {Φ Ψ : I ⥤ D ⥤ SSet.{u}} (α : Φ ⟶ Ψ)
    (hα : ∀ i d, IsWeakEquivalence ((α.app i).app d)) {G : D ⥤ SSet.{u}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    Ψ.op ⋙ transformations G ⋙ SSet.π₀Functor ≅ Φ.op ⋙ transformations G ⋙ SSet.π₀Functor :=
  componentsIso (Functor.whiskerRight (NatTrans.op α) (transformations G)) fun i =>
    HigherFusion.coherentNat.isWeakEquivalence_precomp (α.app i.unop) (hα i.unop) hG

/-- Equivalent targets have the same components of coherent transformations. -/
def targetClassesIso (Φ : I ⥤ D ⥤ SSet.{u}) {G G' : D ⥤ SSet.{u}} (β : G ⟶ G')
    (hβ : ∀ d, IsWeakEquivalence (β.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) :
    Φ.op ⋙ transformations G ⋙ SSet.π₀Functor ≅ Φ.op ⋙ transformations G' ⋙ SSet.π₀Functor :=
  componentsIso (S := Φ.op ⋙ transformations G) (T := Φ.op ⋙ transformations G')
    { app := fun i => coherentNat.postcomp (Φ.obj i.unop) β
      naturality := fun _ _ f => coherentNat.precomp_postcomp (Φ.map f.unop) β } fun i =>
    isWeakEquivalence_postcomp (Φ.obj i.unop) β hβ hG hG'

/-- The coherent transformations out of the values of a functor of diagrams that is represented. -/
def Represents.componentsIso {C : Type} [SmallCategory C] {Φ : (C ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u}}
    {G : D ⥤ SSet.{u}} {X : C ⥤ SSet.{u}} (R : Represents Φ G X) (Ψ : I ⥤ C ⥤ SSet.{u})
    (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hΦ : ∀ Q d, IsWeakEquivalence ((Φ.map (coherentBar.counit Q)).app d)) :
    (Ψ ⋙ Φ).op ⋙ transformations G ⋙ SSet.π₀Functor ≅
      Ψ.op ⋙ transformations X ⋙ SSet.π₀Functor :=
  TangleHypothesis.componentsIso (S := (Ψ ⋙ Φ).op ⋙ transformations G)
    (T := Ψ.op ⋙ transformations X)
    { app := fun i => R.transpose (Ψ.obj i.unop)
      naturality := fun _ _ f => R.precomp_transpose (Ψ.map f.unop) } fun i =>
    R.isWeakEquivalence_transpose hG (hΦ (Ψ.obj i.unop))

end Naturality

variable {n : ℕ}

/-- The underlying n-uple simplicial space of an `(∞, n)`-category. -/
abbrev toSpaces (n : ℕ) : InftyNCat.{u} n ⥤ NUpleSimplicialSpace.{u} n :=
  ObjectProperty.ι _

/-- The `(∞, n)`-categories are closed under levelwise weak homotopy equivalences. -/
theorem isReplete_toSpaces : IsReplete (toSpaces.{u} n) where
  kanComplex E k := E.property.2.1 k.unop
  exists_iso {E Z} f hZ hf := ⟨⟨Z, (isCompleteNFoldSegal_iff_of_isWeakEquivalence f hf
    (fun k => E.property.2.1 k.unop) hZ).1 E.property⟩, ⟨Iso.refl _⟩⟩

instance : (levelwiseWeakEquivalences.{u} n).Q.IsLocalization
    ((levelwise _).inverseImage (toSpaces.{u} n)) := by
  have h : (levelwise _).inverseImage (toSpaces.{u} n) = levelwiseWeakEquivalences n := by
    ext E E' f
    exact ⟨fun h k => h (op k), fun h k => h k.unop⟩
  rw [h]
  infer_instance

/-- The isomorphism classes of functors between two `(∞, n)`-categories are the path components of
the coherent transformations. -/
def classEquiv (a b : InftyNCat.{u} n) : ((levelwiseWeakEquivalences.{u} n).Q.obj a ⟶
    (levelwiseWeakEquivalences.{u} n).Q.obj b) ≃ SSet.π₀ (coherentNat a.obj b.obj) :=
  (Checks.DiagramLocalization.exists_equiv isReplete_toSpaces _ b).choose a

/-- Composition with a strict map in front is restriction. -/
theorem classEquiv_map_comp {a a' b : InftyNCat.{u} n} (f : a ⟶ a')
    (m : (levelwiseWeakEquivalences.{u} n).Q.obj a' ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj b) :
    classEquiv a b ((levelwiseWeakEquivalences.{u} n).Q.map f ≫ m) =
      SSet.mapπ₀ (coherentNat.precomp f.hom b.obj) (classEquiv a' b m) :=
  (Checks.DiagramLocalization.exists_equiv isReplete_toSpaces _ b).choose_spec.2 f m

/-- The walking cells see all of an `(∞, n)`-category. -/
theorem isWeakEquivalence_ranRestrict (E : InftyNCat.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((ranRestrict (toCells n)).app E.obj).app k) :=
  (cobar.isWeakEquivalence_eval E.obj k).of_comp_right
    ((congrArg IsWeakEquivalence (ranRestrict_eval (toCells n) E.obj k)).mpr
      (isWeakEquivalence_evalAt_toCells (fun k => E.property.2.1 k.unop) E.property.1.2 k))

variable {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F G : D ⥤ SSet.{u}}
  (hG : ∀ d, SSet.KanComplex (G.obj d))
  (hP : ∀ i k, IsEssentiallyConstant ((freezeFunctor i k).op ⋙ coherentHom P F G))

include hG hP in
/-- The coherent transformations out of the products with the cells are their own right Kan
extension. -/
theorem isWeakEquivalence_ranUnit (c : CellIndex n) : IsWeakEquivalence
    ((ranUnit (toCells n) (directionSpace (P ⋙ toCells n) F G)).app c) := by
  have := NatIso.isIso_of_isIso_app (ofCellDiagram P F G)
  refine (isWeakEquivalence_evalAt_toCells
    (X := toCells n ⋙ directionSpace (P ⋙ toCells n) F G)
    (fun _ => coherentNat.kanComplex_of_kanComplex hG) (fun i k =>
      (hP i k).of_iso (Functor.isoWhiskerLeft _ (asIso (ofCellDiagram P F G)).symm))
    (op c.unop.as)).of_comp_right ((congrArg IsWeakEquivalence
      (ranUnit_evalAt (toCells n) (directionSpace (P ⋙ toCells n) F G) (op c.unop.as))).mpr
        (isWeakEquivalence_id _))

/-- **The classes of functors into the space of coherent transformations** are the classes of
coherent transformations out of the products. -/
def classesIso :
    (toSpaces n).op ⋙ transformations (coherentHom P F G) ⋙ SSet.π₀Functor ≅
      (toSpaces n ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj P ⋙ tensorLeft F).op ⋙
        transformations G ⋙ SSet.π₀Functor :=
  let ι := toSpaces.{u} n
  let q := toCells n
  let X := directionSpace (P ⋙ q) F G
  let res := (Functor.whiskeringLeft _ _ SSet.{u}).obj q
  let prod := (Functor.whiskeringLeft _ _ SSet.{u}).obj P ⋙ tensorLeft F
  have hX : ∀ k, SSet.KanComplex (X.obj k) := fun _ => coherentNat.kanComplex_of_kanComplex hG
  have hU : ∀ k, SSet.KanComplex ((coherentHom P F G).obj k) :=
    fun _ => coherentNat.kanComplex_of_kanComplex hG
  -- the source is the restriction of a diagram on the cells
  (sourceClassesIso (Φ := ι) (Ψ := ι ⋙ cobarFunctor) (Functor.whiskerLeft ι toCobar)
    (fun E => cobar.isWeakEquivalence_unit_app E.obj) hU).symm ≪≫
  sourceClassesIso (Φ := ι ⋙ ranFunctor q ⋙ res) (Ψ := ι ⋙ cobarFunctor)
    (Functor.whiskerLeft ι (ranRestrict q)) isWeakEquivalence_ranRestrict hU ≪≫
  (targetClassesIso (ι ⋙ ranFunctor q ⋙ res) (ofCellDiagram P F G)
    (fun _ => isWeakEquivalence_of_isIso _) (fun _ => hX _) hU).symm ≪≫
  -- both sides are the transformations from that diagram to the ones on the cells
  (representsRan q (q ⋙ X)).componentsIso (ι ⋙ ranFunctor q) (fun _ => hX _)
    (fun Q _ => coherentBar.isWeakEquivalence_counit_app Q _) ≪≫
  (targetClassesIso (ι ⋙ ranFunctor q) (ranUnit q X) (isWeakEquivalence_ranUnit hG hP) hX
    fun _ => coherentNat.kanComplex_of_kanComplex fun _ => hX _).symm ≪≫
  ((representsDirection (P ⋙ q) F G).componentsIso (ι ⋙ ranFunctor q) hG
    fun Q _ => (coherentBar.isWeakEquivalence_counit_app Q _).tensor_left _).symm ≪≫
  -- back to the source itself
  (sourceClassesIso (Φ := ι ⋙ ranFunctor q ⋙ res ⋙ prod) (Ψ := ι ⋙ cobarFunctor ⋙ prod)
    (Functor.whiskerLeft ι (Functor.whiskerRight (ranRestrict q) prod))
    (fun E d => (isWeakEquivalence_ranRestrict E (P.obj d)).tensor_left _) hG).symm ≪≫
  sourceClassesIso (Φ := ι ⋙ prod) (Ψ := ι ⋙ cobarFunctor ⋙ prod)
    (Functor.whiskerLeft ι (Functor.whiskerRight toCobar prod))
    (fun E d => (cobar.isWeakEquivalence_unit_app E.obj (P.obj d)).tensor_left _) hG

end

end FurtherTheorems.TangleHypothesis
