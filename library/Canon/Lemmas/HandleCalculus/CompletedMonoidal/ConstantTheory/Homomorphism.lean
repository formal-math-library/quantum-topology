/-
The constant symmetric monoidal homomorphism at the unit category of the completed product.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.ConstantTheory.Points
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic

/-!
# The constant homomorphism at the unit category

For every symmetric monoidal bicategory `M` the homomorphism to the Cauchy complete linear
categories with value the unit category on objects and the identity on 1-cells is symmetric
monoidal, with the left unitor `1 ⊠ 1 ↦ 1` as comparison.  All its cells are identities at the
pure tensors of the object `1`, so all its axioms hold.

* `Completed.constHom k M`: this homomorphism.
-/

universe w v u₁ u

open CategoryTheory Bicategory Limits TensorCat TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
-- the structure cells of a coherence axiom are found to be identities by instance search
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace HandleCalculus.CompletedTensor.Completed

variable (k : Type u) [Field k] (M : SymMonBicat.{w, v, u₁})

/-- The constant pseudofunctor at the unit category. -/
abbrev constPseudofunctor : M.carrier ⥤ᵖ TwoVect.{u, u, u + 1} k where
  obj _ := unitCat k
  map _ := 𝟙 (unitCat k)
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 (unitCat k))).symm
  map₂_whisker_left _ := by intros; simp
  map₂_whisker_right _ _ := by simp
  map₂_associator _ _ _ := EqAlong.ext denseOnePoint (by infer_instance) (by infer_instance)
  map₂_left_unitor _ := EqAlong.ext denseOnePoint (by infer_instance) (by infer_instance)
  map₂_right_unitor _ := EqAlong.ext denseOnePoint (by infer_instance) (by infer_instance)

/-- The source `(F, F) ⊠` of the comparison. -/
abbrev constSource : M.carrier × M.carrier ⥤ᵖ TwoVect.{u, u, u + 1} k :=
  ((constPseudofunctor k M).prod (constPseudofunctor k M)).comp (assocData k).tensor

/-- The target `F (⊗)` of the comparison. -/
abbrev constTarget : M.carrier × M.carrier ⥤ᵖ TwoVect.{u, u, u + 1} k :=
  M.monoidal.tensor.comp (constPseudofunctor k M)

/-- The naturality cell of the comparison: `(1 ⊠ 1) ≫ l ≅ l ≫ 1`. -/
def constChiCell :
    tensorHom (𝟙 (unitCat k)) (𝟙 (unitCat k)) ≫ leftHom (unitCat k) ≅
      leftHom (unitCat k) ≫ 𝟙 (unitCat k) :=
  pureIso denseOnePoint₂ _ _

/-- The naturality cell of the inverse comparison: `1 ≫ l⁻¹ ≅ l⁻¹ ≫ (1 ⊠ 1)`. -/
def constChiInvCell :
    𝟙 (unitCat k) ≫ leftInvHom (unitCat k) ≅
      leftInvHom (unitCat k) ≫ tensorHom (𝟙 (unitCat k)) (𝟙 (unitCat k)) :=
  pureIso denseOnePoint _ _

instance eqAlong_constChiCell : EqAlong (onePoint₂ k) (constChiCell k).hom :=
  eqAlong_pureIso denseOnePoint₂ _ _

instance eqAlong_constChiInvCell : EqAlong (onePoint k) (constChiInvCell k).hom :=
  eqAlong_pureIso denseOnePoint _ _

/-- The comparison `1 ⊠ 1 ↦ 1`. -/
def constChiHom : constSource k M ⟶ constTarget k M where
  app _ := leftHom (unitCat k)
  naturality _ := constChiCell k
  naturality_naturality _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance
  naturality_id _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance
  naturality_comp _ _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance

/-- The inverse comparison `1 ↦ 1 ⊠ 1`. -/
def constChiInv : constTarget k M ⟶ constSource k M where
  app _ := leftInvHom (unitCat k)
  naturality _ := constChiInvCell k
  naturality_naturality _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only
    refine EqAlong.ext denseOnePoint ?_ ?_ <;> infer_instance
  naturality_id _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom]
    refine EqAlong.ext denseOnePoint ?_ ?_ <;> infer_instance
  naturality_comp _ _ := by
    delta constSource constTarget
    delta constPseudofunctor Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
      PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp
      Prefunctor.comp Function.comp assocData tensor
    dsimp only [Iso.prod_hom]
    refine EqAlong.ext denseOnePoint ?_ ?_ <;> infer_instance

/-- The unit `1 ≅ l ≫ l⁻¹` at the unit category. -/
def constUnitCell :
    𝟙 (prodObj (unitCat k) (unitCat k)) ≅ leftHom (unitCat k) ≫ leftInvHom (unitCat k) :=
  pureIso denseOnePoint₂ _ _

/-- The counit `l⁻¹ ≫ l ≅ 1` at the unit category. -/
def constCounitCell : leftInvHom (unitCat k) ≫ leftHom (unitCat k) ≅ 𝟙 (unitCat k) :=
  pureIso denseOnePoint _ _

instance eqAlong_constUnitCell : EqAlong (onePoint₂ k) (constUnitCell k).hom :=
  eqAlong_pureIso denseOnePoint₂ _ _

instance eqAlong_constCounitCell : EqAlong (onePoint k) (constCounitCell k).hom :=
  eqAlong_pureIso denseOnePoint _ _

/-- The comparison as an equivalence. -/
def constChi : Bicategory.Equivalence (constSource k M) (constTarget k M) where
  hom := constChiHom k M
  inv := constChiInv k M
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => constUnitCell k) (fun {a b} f => by
    change tensorHom (𝟙 (unitCat k)) (𝟙 (unitCat k)) ◁ (constUnitCell k).hom ≫
        ((α_ _ _ _).inv ≫ (constChiCell k).hom ▷ leftInvHom (unitCat k) ≫ (α_ _ _ _).hom ≫
          leftHom (unitCat k) ◁ (constChiInvCell k).hom ≫ (α_ _ _ _).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫
        (constUnitCell k).hom ▷ tensorHom (𝟙 (unitCat k)) (𝟙 (unitCat k))
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => constCounitCell k) (fun {a b} f => by
    change 𝟙 (unitCat k) ◁ (constCounitCell k).hom ≫ ((ρ_ _).hom ≫ (λ_ _).inv) =
      ((α_ _ _ _).inv ≫ (constChiInvCell k).hom ▷ leftHom (unitCat k) ≫ (α_ _ _ _).hom ≫
          leftInvHom (unitCat k) ◁ (constChiCell k).hom ≫ (α_ _ _ _).inv) ≫
        (constCounitCell k).hom ▷ 𝟙 (unitCat k)
    refine EqAlong.ext denseOnePoint ?_ ?_ <;> infer_instance)
  left_triangle := by
    refine Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext (fun _ => ?_))
    change leftZigzag (constUnitCell k).hom (constCounitCell k).hom =
      (λ_ (leftHom (unitCat k))).hom ≫ (ρ_ (leftHom (unitCat k))).inv
    dsimp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance

/-- The associativity cell at the unit category. -/
def constOmegaCell :
    tensorHom (leftHom (unitCat k)) (𝟙 (unitCat k)) ≫ leftHom (unitCat k) ≫ 𝟙 (unitCat k) ≅
      assocHom (unitCat k) (unitCat k) (unitCat k) ≫
        tensorHom (𝟙 (unitCat k)) (leftHom (unitCat k)) ≫ leftHom (unitCat k) :=
  pureIso denseOnePoint₃ _ _

/-- The left unit cell at the unit category. -/
def constGammaCell : leftHom (unitCat k) ≅
    tensorHom (𝟙 (unitCat k)) (𝟙 (unitCat k)) ≫ leftHom (unitCat k) ≫ 𝟙 (unitCat k) :=
  pureIso denseOnePoint₂ _ _

/-- The right unit cell at the unit category. -/
def constDeltaCell :
    tensorHom (𝟙 (unitCat k)) (𝟙 (unitCat k)) ≫ leftHom (unitCat k) ≫ 𝟙 (unitCat k) ≅
      rightHom (unitCat k) :=
  pureIso denseOnePoint₂ _ _

/-- The braiding cell at the unit category. -/
def constBraidCell : braidHom (unitCat k) (unitCat k) ≫ leftHom (unitCat k) ≅
    leftHom (unitCat k) ≫ 𝟙 (unitCat k) :=
  pureIso denseOnePoint₂ _ _

instance eqAlong_constOmegaCell :
    EqAlong (tens (onePoint₂ k) (onePoint k)) (constOmegaCell k).hom :=
  eqAlong_pureIso denseOnePoint₃ _ _

instance eqAlong_constGammaCell : EqAlong (onePoint₂ k) (constGammaCell k).hom :=
  eqAlong_pureIso denseOnePoint₂ _ _

instance eqAlong_constDeltaCell : EqAlong (onePoint₂ k) (constDeltaCell k).hom :=
  eqAlong_pureIso denseOnePoint₂ _ _

instance eqAlong_constBraidCell : EqAlong (onePoint₂ k) (constBraidCell k).hom :=
  eqAlong_pureIso denseOnePoint₂ _ _

variable {M}

/-- The associativity cell is natural. -/
theorem constOmega_natural :
    AssocCellNatural (S' := assocData k) (constChiHom k M) (fun _ _ _ => constOmegaCell k) :=
  fun _ _ _ => by
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat]
    refine EqAlong.ext denseOnePoint₃ ?_ ?_ <;> infer_instance

/-- The left unit cell is natural. -/
theorem constGamma_natural :
    LeftUnitCellNatural (S' := assocData k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (constChiHom k M) (𝟙 (unitCat k)) (fun _ => constGammaCell k) :=
  fun _ => by
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, tensorUnit_unit, tensorUnit_lNat]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance

/-- The right unit cell is natural. -/
theorem constDelta_natural :
    RightUnitCellNatural (S' := assocData k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (constChiHom k M) (𝟙 (unitCat k)) (fun _ => constDeltaCell k) :=
  fun _ => by
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, tensorUnit_unit, tensorUnit_rNat]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance

theorem tensorUnit_rInvApp (A : TwoVect.{u, u, u + 1} k) :
    (tensorUnit k).rInvApp A = rightInvHom A := rfl

instance eqAlong_rCounitIso {I : Type (u + 1)} [Category.{u} I] {A : TwoVect.{u, u, u + 1} k}
    (P : I ⥤ Ob A) : EqAlong P ((tensorUnit k).rCounitIso A).hom :=
  eqAlong_rightCounit P

instance eqAlong_μFig :
    EqAlong (onePoint₂ k) ((twoUnitors k).μFig (unitCat k) (unitCat k)).hom := by
  delta TwoUnitors.μFig
  dsimp only [twoUnitors, TwoUnitors.ofInverse_middleApp, assocData_tensorHom, tensorUnit_rInvApp]
  infer_instance

/-- The axiom (HTA1) of the constant homomorphism. -/
theorem const_hta1 :
    HTA1 (S' := assocData k) (constChiHom k M) (fun _ _ _ => constOmegaCell k)
      M.monoidal.pentagonator pentagonator :=
  fun _ _ _ _ => by
    delta hta1Left hta1Right hta1Source hta1Target ωFig TensorAssociator.tensorIso33
      constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat, pentagonator_app,
      tensor_map, bicategoricalComp, BicategoricalCoherence.iso]
    refine EqAlong.ext denseOnePoint₄ ?_ ?_ <;> infer_instance

/-- The axiom (HTA2) of the constant homomorphism. -/
theorem const_hta2 :
    HTA2 (S' := assocData k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (constChiHom k M) (𝟙 (unitCat k)) (fun _ _ _ => constOmegaCell k)
      (fun _ => constGammaCell k) (fun _ => constDeltaCell k)
      M.monoidal.twoUnitors (twoUnitors k) :=
  fun _ _ => by
    delta hta2Left hta2Right hta2Source ωFig γFig δFig TensorAssociator.tensorIso33
      TensorAssociator.tensorIso13 constChiHom constSource constTarget constPseudofunctor
      tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, assocData_assocNat, tensorUnit_unit,
      tensorUnit_rInvApp, tensor_map, bicategoricalComp, BicategoricalCoherence.iso]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance

/-- The braided structure of the completed product, unbundled. -/
abbrev completedBraided : BraidedMonoidalBicategory (assocData.{u} k) pentagonator
    pentagonator_associahedron (tensorUnit k) (twoUnitors k) :=
  (symmetricStructure k (tensorUnit k) (twoUnitors k)).toBraidedMonoidalBicategory

/-- The braiding cell is natural. -/
theorem constBraid_natural :
    BraidingCellNatural (Br := M.sylleptic.toBraidedMonoidalBicategory)
      (Br' := completedBraided k) (constChiHom k M) (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    dsimp only [completedBraided, symmetricStructure]
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, braiding_bApp, braiding_bNat]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance

/-- The axiom (BHA1) of the constant homomorphism. -/
theorem const_bha1 (A B C : M.carrier) :
    (bha1a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := completedBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k) (fun _ _ => constBraidCell k) A B C).hom =
    (bha1b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := completedBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k)
      (fun _ _ => constBraidCell k) A B C).hom := by
    dsimp only [completedBraided, symmetricStructure]
    delta bha1a bha1b constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocApp, braiding_bApp, braiding_bNat,
      hexagonators_hexR]
    refine EqAlong.ext denseOnePoint₃ ?_ ?_ <;> infer_instance

/-- The axiom (BHA2) of the constant homomorphism. -/
theorem const_bha2 (A B C : M.carrier) :
    (bha2a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := completedBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k) (fun _ _ => constBraidCell k) A B C).hom =
    (bha2b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := completedBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k)
      (fun _ _ => constBraidCell k) A B C).hom := by
    dsimp only [completedBraided, symmetricStructure]
    delta bha2a bha2b ωStar constChiHom constSource constTarget constPseudofunctor
      tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [assocData_tensorHom, assocData_assocInvApp, braiding_bApp, braiding_bNat,
      hexagonators_hexS]
    refine EqAlong.ext denseOnePoint₃' ?_ ?_ <;> infer_instance

/-- The sylleptic structure of the completed product, unbundled. -/
abbrev completedSylleptic : SyllepticMonoidalBicategory (assocData.{u} k) pentagonator
    pentagonator_associahedron (tensorUnit k) (twoUnitors k) :=
  (symmetricStructure k (tensorUnit k) (twoUnitors k)).toSyllepticMonoidalBicategory

/-- The axiom (SHA1) of the constant homomorphism. -/
theorem const_sha1 :
    SyllepsisCompatible (Sy := M.sylleptic) (Sy' := completedSylleptic k) (χ := constChiHom k M)
      (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    dsimp only [completedSylleptic, symmetricStructure, Syllepsis.fullTwistIso, syllepsis]
    delta constChiHom constSource constTarget constPseudofunctor tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only [braiding_bApp]
    refine EqAlong.ext denseOnePoint₂ ?_ ?_ <;> infer_instance

variable (M) in
/-- The constant symmetric monoidal homomorphism at the unit category. -/
def constHom : SymmetricMonoidalHomomorphism M (completedStructure k).toSymMonBicat where
  toPseudofunctor := constPseudofunctor k M
  χ := constChi k M
  ι := Bicategory.Equivalence.id (unitCat k)
  ω _ _ _ := constOmegaCell k
  ω_naturality := constOmega_natural k
  γ _ := constGammaCell k
  γ_naturality := constGamma_natural k
  δ _ := constDeltaCell k
  δ_naturality := constDelta_natural k
  hta1 := const_hta1 k
  hta2 := const_hta2 k
  u _ _ := constBraidCell k
  u_naturality := constBraid_natural k
  bha1 := const_bha1 k
  bha2 := const_bha2 k
  sha1 := const_sha1 k

end HandleCalculus.CompletedTensor.Completed
