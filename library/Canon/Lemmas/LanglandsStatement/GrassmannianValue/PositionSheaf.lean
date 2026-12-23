import Canon.Lemmas.LanglandsStatement.GrassmannianValue.ChainSheaf
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.HalfTwistedSimple
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.TwistedOrigin
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.TorusSheaf

/-!
# Half-twisted sheaves from functions on the chains of a torus

The relative determinants of a torus are trivial, so a chain of one modification with its root is a
point of the gerbe of square roots over the final prestack.  With a function on the chains it is one
over the affine line.  The half-twisted crystal there at the origin gives a half-twisted sheaf on
the local Hecke stack, supported where the function is zero.

## Main results

* `LanglandsStatement.exists_halfTwisted_of_function`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory HopfAlgebra SSet LanglandsTheory
  SatakeTheory
open DerivedGeometry.ClassicalPrestack (classicalPoints classicalPointAt)

namespace LanglandsStatement

open FactorisationOperation

section Element

variable {k : Type u} [Field k]

/-- A square root over the final prestack with a number, as one over the affine line. -/
def rootWithElement (Q : SquareRootPoint (baseLine k))
    (a : (ClassicalPrestack.base k).p.obj Q.point) : SquareRootPoint (affineLineLine k) where
  point := ⟨Q.point, a⟩
  root := Q.root
  invertible := Q.invertible
  square := Q.square
  square_surjective := Q.square_surjective

/-- The trivial root with the number zero. -/
theorem rootWithElement_zero {Q : SquareRootPoint (baseLine k)} {R : CommAlgCat.{u} k}
    (hQ : Q = sqrtSectionPoint (trivialIso k) R) :
    rootWithElement Q 0 = (trivialRoots k).obj ⟨R, 0⟩ := by
  subst hQ
  rfl

end Element

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Map

variable (F : FreeRuns.{u, u + 1} k H X)

/-- A chain of one modification has one root. -/
theorem singleRoot_forgetBundles (A : (reducedModification k H X).FullSubcategory) :
    singleRoot k X (F.forgetBundles.obj A.obj) := by
  have h : A.obj.chain.operation = identity (heckeColour 0) := A.property.2
  change Nonempty (RootSet A.obj.chain.operation) ∧ Subsingleton (RootSet A.obj.chain.operation)
  rw [h]
  exact ⟨nonempty_rootSet_of_hom_eq_id _ _ rfl, subsingleton_rootSet_of_hom_eq_id _ _⟩

/-- A chain of one modification for a torus, as one of the trivial group. -/
def toSingleRoot :
    (reducedModification k H X).FullSubcategory ⥤ (singleRoot k X).FullSubcategory where
  obj A := ⟨F.forgetBundles.obj A.obj, singleRoot_forgetBundles F A⟩
  map f := ObjectProperty.homMk (F.forgetBundles.map f.hom)
  map_id A := ObjectProperty.hom_ext _ (F.forgetBundles.map_id A.obj)
  map_comp f g := ObjectProperty.hom_ext _ (F.forgetBundles.map_comp f.hom g.hom)

/-- A chain of one modification for a torus, as a point of the gerbe over the final prestack. -/
abbrev rootToGerbe :
    (reducedModification k H X).FullSubcategory ⥤ (squareRootGerbe (baseLine k)).obj :=
  toSingleRoot F ⋙ singleRootToGerbe k X

/-- Free roots go to trivial roots. -/
theorem rootToGerbe_obj_of_eq {A : (reducedModification k H X).FullSubcategory}
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hA : A.obj = F.rootedOf C) :
    (rootToGerbe F).obj A = sqrtSectionPoint (trivialIso k) C.algebra := by
  have h (B : RootedChainPoint.{u, u + 1} k k X) (hB : singleRoot k X B)
      (hB' : B = TrivialGroupChain.rootedOf (bareChain C)) :
      (singleRootToGerbe k X).obj ⟨B, hB⟩ = sqrtSectionPoint (trivialIso k) C.algebra := by
    subst hB'
    exact singleRootToGerbe_rootedOf (bareChain C) hB
  exact h _ (singleRoot_forgetBundles F A)
    ((congrArg F.forgetBundles.obj hA).trans (F.bareRooted_rootedOf C))

variable (e : ∀ A : (reducedModification k H X).FullSubcategory, A.obj.chain.algebra)
  (he : ∀ {A B : (reducedModification k H X).FullSubcategory} (f : A ⟶ B),
    f.hom.chain.map.hom (e A) = e B)

/-- **A chain with a function, as a point of the gerbe** of square roots over the affine line. -/
def toLineGerbe : (reducedModification k H X).FullSubcategory ⥤
    (squareRootGerbe (affineLineLine k)).obj where
  obj A := rootWithElement ((rootToGerbe F).obj A) (e A)
  map f :=
    { point := CategoryOfElements.homMk _ _ f.hom.chain.map (he f)
      root := ((rootToGerbe F).map f).root
      root_smul := ((rootToGerbe F).map f).root_smul
      span_range_root := ((rootToGerbe F).map f).span_range_root
      map_square := ((rootToGerbe F).map f).map_square }
  map_id A := SquareRootPoint.Hom.ext rfl <| by
    have h := congrArg SquareRootPoint.Hom.root ((rootToGerbe F).map_id A)
    exact h
  map_comp f g := SquareRootPoint.Hom.ext rfl <| by
    have h := congrArg SquareRootPoint.Hom.root ((rootToGerbe F).map_comp f g)
    exact h

/-- It is over the algebras. -/
theorem toLineGerbe_comp :
    toLineGerbe F e he ⋙ (squareRootGerbe (affineLineLine k)).p = modificationAlgebra k H X :=
  rfl

/-- A change of the sign of the root goes to minus one. -/
theorem toLineGerbe_map_isNegation {A : (reducedModification k H X).FullSubcategory} (f : A ⟶ A)
    (hf : RootedChainPoint.IsNegation f.hom) : (toLineGerbe F e he).map f =
      (gerbeNeg (affineLineLine k)).hom.app ((toLineGerbe F e he).obj A) := by
  have h := congrArg SquareRootPoint.Hom.root (singleRootToGerbe_map_isNegation
    ((toSingleRoot F).map f) (F.isNegation_forgetBundles hf))
  exact SquareRootPoint.Hom.ext (CategoryOfElements.ext _ _ _
    (congrArg (fun g : ChainPoint.Hom _ _ => g.map) hf.2.2.1)) h

end Map

section Sheaf

variable [CharZero k] (F : FreeRuns.{u, u + 1} k H X)
  (e : ∀ A : (reducedModification k H X).FullSubcategory, A.obj.chain.algebra)
  (he : ∀ {A B : (reducedModification k H X).FullSubcategory} (f : A ⟶ B),
    f.hom.chain.map.hom (e A) = e B)

omit [CharZero k] in
/-- Sheaves with the same module at two points have the same value there. -/
theorem pointValue_congr [Algebra ℚ k] {Y Z : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {z : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex R)
    (hz : (Prestack.dgPoints.algebra Z).app _ z = algebraVertex R)
    {M : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {N : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : (Prestack.sectionMap _ M).app _ y = (Prestack.sectionMap _ N).app _ z) :
    (Prestack.pointValue hy).app _ M = (Prestack.pointValue hz).app _ N :=
  Subtype.ext (Subtype.ext ((Prestack.pointValue_eq_sectionMap hy M).trans
    (h.trans (Prestack.pointValue_eq_sectionMap hz N).symm)))

include he in
/-- **A half-twisted sheaf from a function on the chains of a torus**: it vanishes where the
function is a unit, and at free roots where it is zero its value is the algebra. -/
theorem exists_halfTwisted_of_function :
    ∃ (M : (localHeckeSheaves k H X) _⦋0⦌) (hM : M.1 = heckePart), IsHalfTwisted M ∧
      ∀ (x : testScheme (CommAlgCat.of k k) ⟶ X)
        (y : (Prestack.dgPoints (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌)
        (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R),
        (IsUnit (e ⟨_, reducedModification_deRhamPointObject y⟩) →
          IsZeroVertex _ ((Prestack.pointValue hy).app _ (fibreRestriction M hM x))) ∧
        ∀ C, (deRhamPointObject _ y).obj.obj.point = F.rootedOf C →
          e ⟨_, reducedModification_deRhamPointObject y⟩ = 0 → Nonempty
            (stableUnit R ≅ (stableValue hy).obj (stableObj _ (fibreRestriction M hM x))) := by
  obtain ⟨G, hG, hu, h₀⟩ := exists_halfTwisted_origin k
  refine ⟨chainSheaf (toLineGerbe F e he) (toLineGerbe_comp F e he) G, rfl,
    isHalfTwisted_chainSheaf _ _ (toLineGerbe_map_isNegation F e he) hG, fun x y R hy => ?_⟩
  obtain ⟨z, hz, ha, hv⟩ := exists_sectionMap_chainSheaf (toLineGerbe F e he)
    (toLineGerbe_comp F e he) y
  rw [hy] at ha
  refine ⟨fun h => ?_, fun C hC h => ?_⟩
  · rw [pointValue_congr hy ha (hv G)]
    exact (Prestack.underlyingEvaluation_iff_pointValue ha fun T f => IsZeroVertex T (f.app _ G)).1
      (hu z (by rw [hz]; exact h))
  · replace hz : classicalPointAt z = (trivialRoots k).obj ⟨C.algebra, 0⟩ :=
      hz.trans ((congrArg (rootWithElement _) h).trans
        (rootWithElement_zero (rootToGerbe_obj_of_eq F hC)))
    have hC' := (congrArg (squareRootGerbe (affineLineLine k)).p.obj hz).symm.trans
      (ClassicalPrestack.obj_classicalPointAt ha)
    let c : (Prestack.dgPoints (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ :=
      ⟨(⟨(ComposableArrows.mk₀ ⟨C.algebra, 0⟩, (toAnimated k).app _ (algebraVertex R)),
        ComposableArrows.ext₀ hC'⟩, algebraVertex R), rfl⟩
    obtain rfl : (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (trivialRoots k))).app _ c =
        z := dgPoint_ext ((ComposableArrows.ext₀ hz.symm)) ha.symm
    obtain ⟨i⟩ := (Prestack.underlyingEvaluation_iff_pointValue (w := c) rfl fun _ f => Nonempty
      (hoObj (f.app _ ((ClassicalPrestack.dmodPullback (trivialRoots k)).app _ G)) ≅
        hoObj (f.app _ (Prestack.structureSheaf _)))).1 (h₀ c rfl)
    have e₁ := (pointValue_congr hy ha (hv G)).trans (pointValue_congr ha (z := c) rfl
      (sectionMap_underlyingPullback_app (ClassicalPrestack.deRhamMap (trivialRoots k)) G c).symm)
    exact ⟨eqToIso (stableValue_structureSheaf (w := c) rfl).symm ≪≫ i.symm ≪≫
      eqToIso (congrArg hoObj e₁.symm)⟩

end Sheaf

end LanglandsStatement

end
