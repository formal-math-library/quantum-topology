import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Operators.TensorRight
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Tensoring with the desuspended unit

In a stable tensor category whose tensor product preserves colimits in each variable, a suspension
square with first corner the unit gives, tensored with every object, a suspension square with
that object at the first corner, naturally in the object.  So tensoring with the suspension of
the unit is the suspension, and tensoring with the desuspended unit is desuspension, naturally.

See more: Lurie, *Higher algebra*, Section 1.1.2 and Example 4.8.1.23.

## Main results

* `InfinityCat.Operators.nonempty_tensorRight_unit_shift_iso`: tensoring with `𝟙⟦-1⟧` is `⟦-1⟧`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityFoundations

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} [Quasicategory (underlyingSSet C)]

/-- A suspension square tensored with each object gives a map to the suspension squares. -/
theorem exists_tensorSuspensionSquare
    {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C}
    (hT : PreservesColimitsInEachVariable.{w} T) (hz : ∃ z, IsZeroVertex (underlyingSSet C) z)
    (S : (suspensionDiagrams (underlyingSSet C) : SSet.{u}) _⦋0⦌) :
    ∃ Z : underlyingSSet C ⟶ (suspensionDiagrams (underlyingSSet C) : SSet.{u}),
      ∀ q, Z ≫ (suspensionDiagrams (underlyingSSet C)).ι ≫ evalAt (underlyingSSet C) q =
        lift (𝟙 _) (SSet.const ((homOfVertex S.1).app _ q)) ≫ T := by
  let A : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ underlyingSSet C ⟶ underlyingSSet C :=
    lift (snd _ _) (fst _ _ ≫ homOfVertex S.1) ≫ T
  have hsq : ∀ x, homOfVertex ((MonoidalClosed.curry A).app _ x) =
      homOfVertex S.1 ≫ lift (SSet.const x) (𝟙 _) ≫ T := fun x => by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
    simp only [A, ← Category.assoc]
    congr 1
  have hmem : ∀ x, (MonoidalClosed.curry A).app _ x ∈
      (suspensionDiagrams (underlyingSSet C)).obj (op ⦋0⦌) := fun x => by
    have h := mem_suspensionDiagrams_map (F := lift (SSet.const x) (𝟙 _) ≫ T)
      ((preservesSmallColimits_iff _).1 (hT.2 x) _ fun _ => inferInstance)
      (fun y hy => isZeroVertex_app_of_preservesSmallColimits (hT.2 x) hz hy) S.2
    rwa [← diagramVertex_homOfVertex_eq S.1, ihom_map_app_diagramVertex, ← hsq,
      diagramVertex_homOfVertex_eq] at h
  have hrange : Subcomplex.range (MonoidalClosed.curry A) ≤
      suspensionDiagrams (underlyingSSet C) :=
    range_le_fullSubcomplex (P := {v | IsCoexactTriangle (underlyingSSet C) v ∧
        IsZeroVertex (underlyingSSet C) (squareCorner (underlyingSSet C) v 1 0)})
      (MonoidalClosed.curry A) fun x => by
      have h := hmem x
      rwa [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at h
  refine ⟨Subcomplex.lift _ hrange, fun q => ?_⟩
  rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry, comp_lift_assoc,
    lift_snd, lift_fst_assoc, const_comp]

variable [HasShift (hoFunctor.obj (underlyingSSet C)) ℤ]
  [HasShift (Colours (isOperatorCategory_homotopyIndex C)) ℤ]

/-- **Tensoring with the desuspended unit is desuspension.** -/
theorem nonempty_tensorRight_unit_shift_iso
    (L : hoFunctor.obj (underlyingSSet C) ⥤ Colours (isOperatorCategory_homotopyIndex C))
    [L.CommShift ℤ] (hL : L = underlyingToColours C)
    (φ : SuspensionIso (underlyingSSet C)
      (shiftFunctor (hoFunctor.obj (underlyingSSet C)) (1 : ℤ)))
    (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hz : ∃ z, IsZeroVertex (underlyingSSet C) z)
    (hspan : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (underlyingSSet C)) :
    Nonempty (tensorRight ((𝟙_ (Colours (isOperatorCategory_homotopyIndex C)))⟦(-1 : ℤ)⟧) ≅
      shiftFunctor (Colours (isOperatorCategory_homotopyIndex C)) (-1 : ℤ)) := by
  let K := Colours (isOperatorCategory_homotopyIndex C)
  have : L.IsEquivalence := hL ▸ isEquivalence_underlyingToColours C
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  obtain ⟨b, hb⟩ := exists_fibreObj_eq C (𝟙_ K).1 (𝟙_ K).2
  obtain ⟨S, hS⟩ := exists_suspensionSquare hz hspan b
  obtain ⟨Z, hZ⟩ := exists_tensorSuspensionSquare (hC T hT) hz S
  let e := (homOfVertex S.1).app _ (unitSquareVertex 0 0)
  let e' := (homOfVertex S.1).app _ (unitSquareVertex 1 1)
  have he : e = b := (homOfVertex_app_app
    (suspensionDiagrams (underlyingSSet C)).ι S (unitSquareVertex 0 0)).trans hS
  let F := fun c => (hoFunctor.map (lift (𝟙 (underlyingSSet C)) (SSet.const c) ≫ T)).toFunctor
  let ν : F e ⋙ shiftFunctor _ (1 : ℤ) ≅ F e' :=
    eqToIso (congrArg (fun g => (hoFunctor.map g).toFunctor ⋙ shiftFunctor _ (1 : ℤ))
      (hZ (unitSquareVertex 0 0)).symm) ≪≫
      eqToIso (congrArg (fun g => g.toFunctor ⋙ shiftFunctor _ (1 : ℤ))
        (hoFunctor.map_comp Z (suspensionSource (underlyingSSet C)))) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ φ.toIso ≪≫
      eqToIso (congrArg (fun g => g.toFunctor) (hoFunctor.map_comp Z (suspensionTarget (underlyingSSet C))).symm) ≪≫
      eqToIso (congrArg (fun g => (hoFunctor.map g).toFunctor) (hZ (unitSquareVertex 1 1)))
  have hu : objColour e = 𝟙_ K := Subtype.ext ((congrArg (fibreObj C) he).trans hb)
  have iL : ∀ c, Nonempty (L ⋙ tensorRight (objColour c) ≅ F c ⋙ L) := fun c => by
    subst hL
    exact nonempty_tensorRight_iso hT c
  obtain ⟨i₀⟩ := iL e
  obtain ⟨i₁⟩ := iL e'
  let j : L ⋙ tensorRight (objColour e') ≅ L ⋙ shiftFunctor K (1 : ℤ) :=
    i₁ ≪≫ Functor.isoWhiskerRight ν.symm L ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F e) (L.commShiftIso (1 : ℤ)) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i₀.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft L (Functor.isoWhiskerRight
        (eqToIso (congrArg tensorRight hu) ≪≫ rightUnitorNatIso K) _ ≪≫ Functor.leftUnitor _)
  let R : tensorRight (objColour e') ≅ shiftFunctor K (1 : ℤ) :=
    ((Functor.whiskeringLeft _ _ _).obj L).preimageIso j
  let N : K := (𝟙_ K)⟦(-1 : ℤ)⟧
  let hN : N ⊗ objColour e' ≅ 𝟙_ K := R.app N ≪≫
    ((shiftFunctorCompIsoId K (-1 : ℤ) 1 (by lia)).app _)
  let k : tensorRight N ⋙ shiftFunctor K (1 : ℤ) ≅ 𝟭 K :=
    Functor.isoWhiskerLeft _ R.symm ≪≫ (tensorRightTensor N (objColour e')).symm ≪≫
      (curriedTensor K).flip.mapIso hN ≪≫ rightUnitorNatIso K
  exact ⟨(Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorCompIsoId K (1 : ℤ) (-1) (by lia)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight k _ ≪≫ Functor.leftUnitor _⟩

end Operators

end InfinityCat
