import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColourBijective
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionMiddle
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddlePoints
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Arrows out of tuples along trivial modifications, from arrows between sheaves

Pullback of tuples of sheaves along a map of prestacks is bijective on the arrows, over a map into
one point, from a tuple to a sheaf as soon as pullback of sheaves is bijective on the arrows to
this sheaf from the products of the tuple.  Under the identifications with de Rham prestacks this
gives the same for pullback along the points with trivial modification.

## Main results

* `LanglandsTheory.existsUnique_lift_of_sheafPullback`
* `LanglandsTheory.existsUnique_lift_middleMap`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators ClassicalLanglands
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral

noncomputable section

namespace LanglandsTheory

section Sheaves

variable {k : Type u} [Field k] [CharZero k]

/-- Bijectivity on arrows passes along equivalences. -/
theorem bijective_map_of_equivalences {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {F : C ⥤ D} {F' : C' ⥤ D'} {A : C ⥤ C'} [A.IsEquivalence]
    {A' : D ⥤ D'} [A'.IsEquivalence] (e : A ⋙ F' ≅ F ⋙ A') {t W : C'} {M N : C}
    (i : A.obj M ≅ t) (j : A.obj N ≅ W)
    (h : Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) :
    Function.Bijective (F'.map : (t ⟶ W) → (F'.obj t ⟶ F'.obj W)) := by
  let a : (M ⟶ N) ≃ (t ⟶ W) :=
    (Functor.FullyFaithful.ofFullyFaithful A).homEquiv.trans (i.homCongr j)
  let b : (F.obj M ⟶ F.obj N) ≃ (F'.obj t ⟶ F'.obj W) :=
    (Functor.FullyFaithful.ofFullyFaithful A').homEquiv.trans
      (((e.app M).symm ≪≫ F'.mapIso i).homCongr ((e.app N).symm ≪≫ F'.mapIso j))
  have key : ∀ f, F'.map (a f) = b (F.map f) := fun f => by
    have hn := e.inv.naturality f
    simp only [Functor.comp_map] at hn
    simp [a, b, Iso.homCongr, Functor.FullyFaithful.homEquiv]
    rw [reassoc_of% hn]
    simp
  rw [show (F'.map : (t ⟶ W) → _) = b ∘ F.map ∘ a.symm from funext fun g => by simp [← key]]
  exact b.bijective.comp (h.comp a.symm.bijective)

/-- **Pullback of tuples of sheaves is bijective on arrows over a map into one point** where
pullback of sheaves is on the arrows between the product and the end. -/
theorem existsUnique_lift_of_sheafPullback {Z W : Prestack k} (φ : Z ⟶ W)
    {x b : SectionsHo (moduleFamilyProj k) (dgPoints.algebra W)} {c : FinPtd.{u + 1}}
    {ψ : c ⟶ FinPtd.of.{u + 1} 1}
    (hbij : ∀ (M N : qcohHo.obj (op W)) (v : x ⟶ ((toSheafColours W).obj M).1),
      IsUniversalArrow (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra W)) v →
      (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra W)).IsHomLift ψ v →
      Nonempty (((toSheafColours W).obj N).1 ≅ b) →
        Function.Bijective ((sheafPullback φ).map : (M ⟶ N) → _))
    (g : (sectionsFunctor (moduleFamilyProj k) (dgPointsMap φ) (dgPointsMap_algebra φ)).obj x ⟶
      (sectionsFunctor (moduleFamilyProj k) (dgPointsMap φ) (dgPointsMap_algebra φ)).obj b)
    (hg : (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra Z)).IsHomLift ψ g) :
    ∃! r : x ⟶ b, (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra W)).IsHomLift ψ r ∧
      (sectionsFunctor (moduleFamilyProj k) (dgPointsMap φ) (dgPointsMap_algebra φ)).map r = g := by
  have key : ∀ (F : sectionsOn (moduleFamilyProj k) (dgPoints.algebra W) ⟶
      sectionsOn (moduleFamilyProj k) (dgPoints.algebra Z)) (_ : F = Prestack.pullback φ)
      (g : (Truncated.mapHomotopyCategory ((truncation 2).map F)).obj x ⟶
        (Truncated.mapHomotopyCategory ((truncation 2).map F)).obj b),
      (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra Z)).IsHomLift ψ g →
      ∃! r : x ⟶ b, (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra W)).IsHomLift ψ r ∧
        (Truncated.mapHomotopyCategory ((truncation 2).map F)).map r = g := by
    rintro F rfl g hg
    refine existsUnique_lift_of_colourFunctor (isOperatorCategory_homotopyIndex (sheafTensor W))
      (isOperatorCategory_homotopyIndex (sheafTensor Z))
      (ofSymMon (isSymmetricMonoidalFunctor_pullback φ)) (fun hb t v hv hv' => ?_) g hg
    have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
    have : (toSheafColours W).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor W)
    let i := (toSheafColours W).objObjPreimageIso t
    let j := (toSheafColours W).objObjPreimageIso (⟨b, hb⟩ : Colour _)
    have hv'' : (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra W)).IsHomLift ψ
        (v ≫ i.inv.1) := by
      have : (homotopyIndex (sheafTensor W).proj).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i.inv.1 :=
        i.inv.2
      exact (Category.comp_id ψ) ▸ (@CategoryTheory.IsHomLift.comp _ _ _ _
        (homotopyIndex (sheafTensor W).proj) _ _ _ _ _ _ ψ (𝟙 _) v i.inv.1 hv' this)
    have : IsIso i.inv.1 := ⟨i.hom.1, congrArg Subtype.val i.inv_hom_id,
      congrArg Subtype.val i.hom_inv_id⟩
    exact bijective_map_of_equivalences (A := toSheafColours W) (A' := toSheafColours Z)
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)) i j
      (hbij _ _ (v ≫ i.inv.1) (hv.comp (isUniversalArrow_of_isIso _)) hv''
        ⟨⟨j.hom.1, j.inv.1, congrArg Subtype.val j.hom_inv_id,
          congrArg Subtype.val j.inv_hom_id⟩⟩)
  exact key _ (sectionsPullback_dgPointsMap φ) g hg

end Sheaves

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- Sections on the points over the Hecke map, as tuples of sheaves on its prestack of chains. -/
abbrev actedSheaves :
    SectionsHo (moduleFamilyProj k) (operationPoints.base (globalOperations χ hχ)
        (globalBase χ hχ) (actedOperation.{u} n)) ⥤
      SectionsHo (moduleFamilyProj k) (dgPoints.algebra (chainPrestack χ hχ hG
        (actedOperation.{u} n)).deRham) :=
  sectionsFunctor (moduleFamilyProj k) (operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom
    (operationSpaceIso_hom_base χ hχ hG _)

/-- **Pullback along trivial modifications is bijective on arrows over a map into one point**
where pullback of sheaves on the prestacks of chains is on those from the product to the end. -/
theorem existsUnique_lift_middleMap
    {a b : SectionsHo (moduleFamilyProj k) (operationPoints.base (globalOperations χ hχ)
      (globalBase χ hχ) (actedOperation.{u} n))}
    {c : FinPtd.{u + 1}} {ψ : c ⟶ FinPtd.of.{u + 1} 1}
    (hbij : ∀ (M N : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham))
      (v : (actedSheaves χ hχ n hG).obj a ⟶ ((toSheafColours _).obj M).1),
      IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v →
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ v →
      Nonempty (((toSheafColours _).obj N).1 ≅ (actedSheaves χ hχ n hG).obj b) →
        Function.Bijective ((sheafPullback
          (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG))).map : (M ⟶ N) → _))
    (g : (sectionsFunctor (moduleFamilyProj k)
        ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
        ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
          (unitPoints_algebras χ hχ n))).obj a ⟶
      (sectionsFunctor (moduleFamilyProj k)
        ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
        ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
          (unitPoints_algebras χ hχ n))).obj b)
    (hg : (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ g) :
    ∃! r : a ⟶ b, (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ r ∧
      (sectionsFunctor (moduleFamilyProj k)
        ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
        ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
          (unitPoints_algebras χ hχ n))).map r = g := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let e₁ := operationSpaceIso χ hχ hG (droppedOperation.{u} n)
  let e₂ := operationSpaceIso χ hχ hG (actedOperation.{u} n)
  have h₁ : e₁.inv ≫ dgPoints.algebra (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham =
      operationPoints.base (globalOperations χ hχ) (globalBase χ hχ) (droppedOperation.{u} n) := by
    rw [← operationSpaceIso_hom_base χ hχ hG]
    exact e₁.inv_hom_id_assoc _
  have := isEquivalence_sectionsFunctor_of_isIso (p := moduleFamilyProj k) e₁.inv h₁
  have : (actedSheaves χ hχ n hG).IsEquivalence :=
    isEquivalence_sectionsFunctor_of_isIso (p := moduleFamilyProj k) e₂.hom _
  refine existsUnique_lift_of_conjugate (A := actedSheaves χ hχ n hG)
    (M := sectionsFunctor (moduleFamilyProj k)
      (dgPointsMap (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG)))
      (dgPointsMap_algebra _))
    (C := sectionsFunctor (moduleFamilyProj k) e₁.inv h₁) ?_ (sectionsFunctor_index _ _ _)
    (sectionsFunctor_index _ _ _) ψ rfl
    (fun g hg => existsUnique_lift_of_sheafPullback _ hbij g hg) g hg
  refine Eq.trans ?_ ((congrArg (actedSheaves χ hχ n hG ⋙ ·)
    (sectionsFunctor_comp _ _ _ e₁.inv h₁)).trans (sectionsFunctor_comp _ _ _ _ _)).symm
  refine sectionsFunctor_congr _ ?_ _ _
  rw [Category.assoc, ← operationSpaceIso_middleMap χ hχ n hG]
  exact (e₁.inv_hom_id_assoc _).symm

end LanglandsTheory

end
