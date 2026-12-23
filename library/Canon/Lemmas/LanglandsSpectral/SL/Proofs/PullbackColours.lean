import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.Assembly
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionMap

/-!
# The monoidal homotopy categories of quasi-coherent sheaves

Over a field of characteristic zero the homotopy categories of quasi-coherent sheaves on prestacks
are symmetric monoidal and pullback is a braided monoidal functor.  Pullback along equal
composites gives monoidal isomorphisms whose components are identifications of objects.

## Main definitions and results

* `LanglandsSpectral.sheafColours`, `LanglandsSpectral.colourPullback`: categories and pullback.
* `LanglandsSpectral.exists_colourPullback_square`, `LanglandsSpectral.exists_colourPullback_id`:
  the isomorphisms.
* `LanglandsSpectral.isUniversalArrowTo_colourPullback_iff`: universal arrows.
* `LanglandsSpectral.isUniversalArrowTo_colourPullback_push`: base change.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- The symmetric monoidal infinity-category of quasi-coherent sheaves on a prestack. -/
abbrev sheafTensor (Y : Prestack k) : SymmetricMonoidalInfinityCategory :=
  ⟨_, qcohProj Y,
    haveI := quasicategory_dgAlgebra k
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩

/-- Pullback is a symmetric monoidal functor. -/
theorem isSymmetricMonoidalFunctor_pullback {X Y : Prestack k} (φ : X ⟶ Y) :
    IsSymmetricMonoidalFunctor (sheafTensor Y) (sheafTensor X) (Prestack.pullback φ) :=
  have := quasicategory_dgAlgebra k
  isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) φ

/-- The monoidal homotopy category of quasi-coherent sheaves on a prestack. -/
abbrev sheafColours (Y : Prestack k) :=
  Colours (isOperatorCategory_homotopyIndex (sheafTensor Y))

/-- Pullback, as a monoidal functor of homotopy categories. -/
abbrev colourPullback {X Y : Prestack k} (φ : X ⟶ Y) : sheafColours Y ⥤ sheafColours X :=
  colourMap (isSymmetricMonoidalFunctor_pullback φ)

/-- The comparison of homotopy categories of sheaves with the monoidal ones. -/
abbrev toSheafColours (Y : Prestack k) : qcohHo.obj (op Y) ⥤ sheafColours Y :=
  underlyingToColours (sheafTensor Y)

variable {X Y Y' Z : Prestack k}

/-- Pullbacks along equal composites are the same on objects. -/
theorem colourPullback_obj_eq {φ : X ⟶ Y} {ψ : Y ⟶ Z} {φ' : X ⟶ Y'} {ψ' : Y' ⟶ Z}
    (w : φ ≫ ψ = φ' ≫ ψ') (A : sheafColours Z) :
    (colourPullback ψ ⋙ colourPullback φ).obj A =
      (colourPullback ψ' ⋙ colourPullback φ').obj A :=
  Subtype.ext (congrArg (fun f : _ ⟶ _ =>
    (Truncated.mapHomotopyCategory ((truncation 2).map f)).obj A.1)
      (((pullback_comp φ ψ).symm.trans ((congrArg Prestack.pullback w).trans
        (pullback_comp φ' ψ')))))

/-- **Equal composites give monoidal isomorphisms of pullbacks.** -/
theorem exists_colourPullback_square {φ : X ⟶ Y} {ψ : Y ⟶ Z} {φ' : X ⟶ Y'} {ψ' : Y' ⟶ Z}
    (w : φ ≫ ψ = φ' ≫ ψ') :
    ∃ e : colourPullback ψ ⋙ colourPullback φ ≅ colourPullback ψ' ⋙ colourPullback φ',
      NatTrans.IsMonoidal e.hom ∧
        ∀ A, e.hom.app A = eqToHom (colourPullback_obj_eq w A) := by
  obtain ⟨e, he, happ⟩ := exists_strictColourSquare (isSymmetricMonoidalFunctor_pullback ψ')
    (isSymmetricMonoidalFunctor_pullback ψ) (isSymmetricMonoidalFunctor_pullback φ')
    (isSymmetricMonoidalFunctor_pullback φ)
    ((pullback_comp φ ψ).symm.trans ((congrArg Prestack.pullback w).trans (pullback_comp φ' ψ')))
  exact ⟨e, he, fun A => (happ A).choose_spec⟩

/-- Pullback along a composite equal to the identity is the identity on objects. -/
theorem colourPullback_obj_eq_self {φ : X ⟶ Y} {ψ : Y ⟶ X} (w : φ ≫ ψ = 𝟙 X)
    (A : sheafColours X) : (colourPullback ψ ⋙ colourPullback φ).obj A = A :=
  Subtype.ext ((congrArg (fun f : _ ⟶ _ =>
    (Truncated.mapHomotopyCategory ((truncation 2).map f)).obj A.1)
      ((pullback_comp φ ψ).symm.trans ((congrArg Prestack.pullback w).trans (pullback_id X)))))

/-- **A composite equal to the identity gives a monoidal isomorphism with the identity.** -/
theorem exists_colourPullback_id {φ : X ⟶ Y} {ψ : Y ⟶ X} (w : φ ≫ ψ = 𝟙 X) :
    ∃ e : colourPullback ψ ⋙ colourPullback φ ≅ 𝟭 (sheafColours X),
      NatTrans.IsMonoidal e.hom ∧
        ∀ A, e.hom.app A = eqToHom (colourPullback_obj_eq_self w A) := by
  have hR : (ofSymMon (isSymmetricMonoidalFunctor_pullback ψ)).comp
      (ofSymMon (isSymmetricMonoidalFunctor_pullback φ)) = OperatorMap.id _ :=
    OperatorMap.ext' ((congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm.trans
      ((congrArg (fun f : _ ⟶ _ => (SSet.hoFunctor.map f).toFunctor)
        ((pullback_comp φ ψ).symm.trans
          ((congrArg Prestack.pullback w).trans (pullback_id X)))).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))))
  let hP := isOperatorCategory_homotopyIndex (sheafTensor X)
  let hP' := isOperatorCategory_homotopyIndex (sheafTensor Y)
  refine ⟨(colourFunctorComp hP hP' hP _ _).symm ≪≫ colourFunctorCongr hP hP hR ≪≫
    colourFunctorId hP, ?_, fun A => ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, colourFunctorCongr_app]
  dsimp [colourFunctorComp, colourFunctorId]
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- Pullback of monoidal homotopy categories is full when that of homotopy categories is. -/
theorem full_colourPullback (φ : X ⟶ Y) [(sheafPullback φ).Full] :
    (colourPullback φ).Full := by
  have : (toSheafColours X).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor X)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  have h : (sheafPullback φ ⋙ toSheafColours X).Full := inferInstance
  have : (toSheafColours Y ⋙ colourPullback φ).Full :=
    Functor.Full.of_iso (F := sheafPullback φ ⋙ toSheafColours X)
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm
  refine ⟨fun {A B} g => ?_⟩
  let i := (toSheafColours Y).objObjPreimageIso A
  let j := (toSheafColours Y).objObjPreimageIso B
  obtain ⟨h, hh⟩ := (toSheafColours Y ⋙ colourPullback φ).map_surjective
    ((colourPullback φ).map i.hom ≫ g ≫ (colourPullback φ).map j.inv)
  refine ⟨i.inv ≫ (toSheafColours Y).map h ≫ j.hom, ?_⟩
  rw [Functor.comp_map] at hh
  rw [Functor.map_comp, Functor.map_comp, hh]
  simp [← Functor.map_comp_assoc, ← Functor.map_comp]

/-- Universal arrows of monoidal homotopy categories are those of homotopy categories. -/
theorem isUniversalArrowTo_colourPullback_iff (φ : X ⟶ Y) {M : qcohHo.obj (op X)}
    {N : qcohHo.obj (op Y)} (η : M ⟶ (sheafPullback φ).obj N) :
    Functor.IsUniversalArrowTo (colourPullback φ) (N := (toSheafColours Y).obj N)
        ((toSheafColours X).map η ≫
          (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).inv.app N) ↔
      (sheafPullback φ).IsUniversalArrowTo η :=
  have := isEquivalence_underlyingToColours (sheafTensor X)
  have := isEquivalence_underlyingToColours (sheafTensor Y)
  Functor.IsUniversalArrowTo.map_equivalence_iff
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm η

/-- Pullback of monoidal homotopy categories is faithful when that of homotopy categories is. -/
theorem faithful_colourPullback (φ : X ⟶ Y) [(sheafPullback φ).Faithful] :
    (colourPullback φ).Faithful := by
  have : (toSheafColours X).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor X)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  have h : (sheafPullback φ ⋙ toSheafColours X).Faithful := inferInstance
  have : (toSheafColours Y ⋙ colourPullback φ).Faithful :=
    Functor.Faithful.of_iso (F := sheafPullback φ ⋙ toSheafColours X)
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm
  refine ⟨fun {A B} f g e => ?_⟩
  let i := (toSheafColours Y).objObjPreimageIso A
  let j := (toSheafColours Y).objObjPreimageIso B
  obtain ⟨f', hf⟩ := (toSheafColours Y).map_surjective (i.hom ≫ f ≫ j.inv)
  obtain ⟨g', hg⟩ := (toSheafColours Y).map_surjective (i.hom ≫ g ≫ j.inv)
  have h' : f' = g' := (toSheafColours Y ⋙ colourPullback φ).map_injective (by
    simp only [Functor.comp_map, hf, hg, Functor.map_comp, e])
  rw [← cancel_epi i.hom, ← cancel_mono j.inv]
  simpa only [Category.assoc] using hf.symm.trans ((congrArg _ h').trans hg)

/-- Pullback carries the class of a map to the class of its pullback. -/
theorem colourPullback_map_toSheafColours (φ : X ⟶ Y) {M N : qcohHo.obj (op Y)} (f : M ⟶ N) :
    (colourPullback φ).map ((toSheafColours Y).map f) =
      (toSheafColours X).map ((sheafPullback φ).map f) :=
  (Category.comp_id _).symm.trans
    (((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).hom.naturality f).trans
      (Category.id_comp _))

/-- A pulled back arrow of monoidal homotopy categories, read in homotopy categories. -/
theorem colourPullback_map_preimage_comp {a : X ⟶ Y} {f : Y ⟶ Z} {b : X ⟶ Y'} {g : Y' ⟶ Z}
    (w : a ≫ f = b ≫ g) {M : qcohHo.obj (op Y)} {N : qcohHo.obj (op Z)}
    (η : M ⟶ (sheafPullback f).obj N) :
    (toSheafColours X).map ((sheafPullback a).map η ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w) N)) ≫
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback b)).inv.app
        ((sheafPullback g).obj N) =
      (colourPullback a).map ((toSheafColours Y).map η ≫
          (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)).inv.app N) ≫
        eqToHom (colourPullback_obj_eq w ((toSheafColours Z).obj N)) := by
  refine (Category.comp_id _).trans ((Functor.map_comp _ _ _).trans ?_)
  exact congrArg₂ (· ≫ ·) ((colourPullback_map_toSheafColours a η).symm.trans
    (congrArg (colourPullback a).map (Category.comp_id _).symm)) (eqToHom_map _ _)

/-- **Base change in monoidal homotopy categories**, where it holds in homotopy categories. -/
theorem isUniversalArrowTo_colourPullback_push {a : X ⟶ Y} {f : Y ⟶ Z} {b : X ⟶ Y'}
    {g : Y' ⟶ Z} (w : a ≫ f = b ≫ g)
    (h : ∀ {M : qcohHo.obj (op Y)} {N : qcohHo.obj (op Z)} (η : M ⟶ (sheafPullback f).obj N),
      (sheafPullback f).IsUniversalArrowTo η → IsKeptUniversal w η)
    {A : sheafColours Y} {R : sheafColours Z} {θ : A ⟶ (colourPullback f).obj R}
    (hθ : (colourPullback f).IsUniversalArrowTo θ)
    {e : colourPullback f ⋙ colourPullback a ≅ colourPullback g ⋙ colourPullback b}
    (he : ∀ B, e.hom.app B = eqToHom (colourPullback_obj_eq w B)) :
    (colourPullback b).IsUniversalArrowTo ((colourPullback a).map θ ≫ e.hom.app R) := by
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
  let i := (toSheafColours Y).objObjPreimageIso A
  let j := (toSheafColours Z).objObjPreimageIso R
  let N := (toSheafColours Z).objPreimage R
  let ν := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)
  obtain ⟨η, hη⟩ := (toSheafColours Y).map_surjective
    (i.hom ≫ θ ≫ (colourPullback f).map j.inv ≫ ν.hom.app N)
  have hη' : (toSheafColours Y).map η ≫ ν.inv.app N =
      (i.hom ≫ θ) ≫ (colourPullback f).map j.inv :=
    (congrArg (· ≫ ν.inv.app N) hη).trans ((Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (θ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg ((colourPullback f).map j.inv ≫ ·) (Iso.hom_inv_id_app ν N)))))).trans
          ((congrArg (fun m => i.hom ≫ θ ≫ m) (Category.comp_id _)).trans
            (Category.assoc _ _ _).symm)))
  have hu : (sheafPullback f).IsUniversalArrowTo η := by
    refine (isUniversalArrowTo_colourPullback_iff f η).1 ?_
    exact (congrArg (Functor.IsUniversalArrowTo (colourPullback f)) hη').mpr
      ((Functor.IsUniversalArrowTo.postcomp_iff j.inv _).2
        ((Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 hθ))
  have hk := (isUniversalArrowTo_colourPullback_iff b _).2 (h η hu)
  have hn := e.hom.naturality j.inv
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  have key : (colourPullback a).map ((toSheafColours Y).map η ≫ ν.inv.app N) ≫
        eqToHom (colourPullback_obj_eq w ((toSheafColours Z).obj N)) =
      (colourPullback a).map i.hom ≫ ((colourPullback a).map θ ≫ e.hom.app R) ≫
        (colourPullback b).map ((colourPullback g).map j.inv) := by
    rw [hη', ← he]
    simp only [Functor.map_comp, Category.assoc]
    exact congrArg (fun m => (colourPullback a).map i.hom ≫ (colourPullback a).map θ ≫ m) hn
  refine (Functor.IsUniversalArrowTo.postcomp_iff ((colourPullback g).map j.inv) _).1
    ((Functor.IsUniversalArrowTo.precomp_iff ((colourPullback a).map i.hom) _).1 ?_)
  exact (congrArg (Functor.IsUniversalArrowTo (colourPullback b))
    ((colourPullback_map_preimage_comp w η).trans key)).mp hk

end LanglandsSpectral
