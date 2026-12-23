import Canon.Lemmas.CategoryTheory.Triangulated.TransportEquivalence
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Operators.TensorRight
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The monoidal homotopy category of a presentable stable tensor category

Let the underlying infinity-category of a presentably symmetric monoidal infinity-category be
stable, with its homotopy category triangulated by cofibre sequences.  Then the monoidal homotopy
category is triangulated too, the comparison being exact, it has small coproducts, and tensoring
with an object is exact and preserves them.

See more: Lurie, *Higher algebra*, Section 4.8.2.

## Main results

* `InfinityCat.Operators.exists_triangulated_monoidal`: the structure.
* `InfinityCat.Operators.exists_triangulated_monoidal_of_cocomplete`: the same with cocompleteness
  in place of presentability.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} [UnivLE.{w, u}]
  [HasShift (hoFunctor.obj (underlyingSSet C)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet C))]
  [Preadditive (hoFunctor.obj (underlyingSSet C))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet C))]

/-- The monoidal homotopy category of a cocomplete stable tensor category is triangulated, with
coproducts, and tensoring is exact and preserves coproducts. -/
theorem exists_triangulated_monoidal_of_cocomplete [Quasicategory (underlyingSSet C)]
    (hco : SSet.IsCocomplete.{w} (underlyingSSet C))
    (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hz : ∃ z, IsZeroVertex (underlyingSSet C) z)
    (φ : SuspensionIso (underlyingSSet C)
      (shiftFunctor (hoFunctor.obj (underlyingSSet C)) (1 : ℤ)))
    (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet C)),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T) :
    ∃ (_ : Preadditive (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : HasShift (Colours (isOperatorCategory_homotopyIndex C)) ℤ)
      (_ : HasZeroObject (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : ∀ n : ℤ, (shiftFunctor (Colours (isOperatorCategory_homotopyIndex C)) n).Additive)
      (_ : Pretriangulated (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : ∀ X : Colours (isOperatorCategory_homotopyIndex C), (tensorRight X).CommShift ℤ)
      (L : hoFunctor.obj (underlyingSSet C) ⥤ Colours (isOperatorCategory_homotopyIndex C))
      (_ : L.CommShift ℤ),
      L = underlyingToColours C ∧ L.IsTriangulated ∧
        (∀ X : Colours (isOperatorCategory_homotopyIndex C), (tensorRight X).IsTriangulated) ∧
        HasCoproducts.{w} (Colours (isOperatorCategory_homotopyIndex C)) ∧
        (∀ (X : Colours (isOperatorCategory_homotopyIndex C)) (J : Type w),
          Limits.PreservesColimitsOfShape (Discrete J) (tensorRight X)) ∧
        (IsTriangulated (hoFunctor.obj (underlyingSSet C)) →
          IsTriangulated (Colours (isOperatorCategory_homotopyIndex C))) := by
  have hspan : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (underlyingSSet C) :=
    hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance
  let E : hoFunctor.obj (underlyingSSet C) ≌ Colours (isOperatorCategory_homotopyIndex C) :=
    (underlyingToColours C).asEquivalence
  obtain ⟨_, _, _, _, _, _, _, hL, hG, htri⟩ := E.exists_pretriangulated
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  have key : ∀ X : Colours (isOperatorCategory_homotopyIndex C),
      ∃ h : (tensorRight X).CommShift ℤ, (tensorRight X).IsTriangulated ∧
        ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) (tensorRight X) := by
    intro X
    obtain ⟨b, hb⟩ := exists_fibreObj_eq C X.1 X.2
    obtain rfl : X = objColour b := Subtype.ext hb.symm
    obtain ⟨i⟩ := nonempty_tensorRight_iso hT b
    let F := lift (𝟙 (underlyingSSet C)) (SSet.const b) ≫ T
    have hF : SSet.PreservesSmallColimits.{w} F := (hC T hT).1 b
    obtain ⟨_, hM⟩ := exists_isTriangulated_of_preservesSmallColimits hF hz φ φ hz hspan hd hd
    let M := (hoFunctor.map F).toFunctor
    let e : E.inverse ⋙ M ⋙ E.functor ≅ tensorRight (objColour b) :=
      Functor.isoWhiskerLeft E.inverse i.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _
    let : (tensorRight (objColour b)).CommShift ℤ := Functor.CommShift.ofIso e ℤ
    have := Functor.CommShift.ofIso_compatibility e ℤ
    have : ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) M := fun J =>
      DiscreteDiagram.preservesCoproducts F hco
        (fun S _ => (preservesSmallColimits_iff F).1 hF _ fun _ => ‹Small.{w} S›) J
    exact ⟨inferInstance, Functor.isTriangulated_of_iso e,
      fun J => preservesColimitsOfShape_of_natIso e⟩
  choose hs hX hJ using key
  have hadd : ∀ X : Colours (isOperatorCategory_homotopyIndex C), (tensorRight X).Additive :=
    fun X => inferInstance
  have : MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex C)) :=
    { whiskerLeft_zero := fun {X Y Z} => by
        have : (tensorLeft X).Additive :=
          Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X).symm
        exact (tensorLeft X).map_zero Y Z
      zero_whiskerRight := fun {X Y Z} => (tensorRight X).map_zero Y Z
      whiskerLeft_add := fun {X Y Z} f g => by
        have : (tensorLeft X).Additive :=
          Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X).symm
        exact (tensorLeft X).map_add
      add_whiskerRight := fun {X Y Z} f g => (tensorRight X).map_add }
  have hcop : HasCoproducts.{w} (hoFunctor.obj (underlyingSSet C)) :=
    DiscreteDiagram.hasCoproducts.{w} hco
  exact ⟨_, _, inferInstance, inferInstance, _, inferInstance, hs, E.functor, inferInstance,
    rfl, hL, hX,
    fun J => @Adjunction.hasColimitsOfShape_of_equivalence _ _ _ _ _ _ E.inverse _ (hcop J), hJ,
    htri⟩

/-- The monoidal homotopy category of a presentable stable tensor category is triangulated, with
coproducts, and tensoring is exact and preserves coproducts. -/
theorem exists_triangulated_monoidal (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hz : ∃ z, IsZeroVertex (underlyingSSet C) z)
    (φ : SuspensionIso (underlyingSSet C)
      (shiftFunctor (hoFunctor.obj (underlyingSSet C)) (1 : ℤ)))
    (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet C)),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T) :
    ∃ (_ : Preadditive (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : HasShift (Colours (isOperatorCategory_homotopyIndex C)) ℤ)
      (_ : HasZeroObject (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : ∀ n : ℤ, (shiftFunctor (Colours (isOperatorCategory_homotopyIndex C)) n).Additive)
      (_ : Pretriangulated (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex C)))
      (_ : ∀ X : Colours (isOperatorCategory_homotopyIndex C), (tensorRight X).CommShift ℤ)
      (L : hoFunctor.obj (underlyingSSet C) ⥤ Colours (isOperatorCategory_homotopyIndex C))
      (_ : L.CommShift ℤ),
      L = underlyingToColours C ∧ L.IsTriangulated ∧
        (∀ X : Colours (isOperatorCategory_homotopyIndex C), (tensorRight X).IsTriangulated) ∧
        HasCoproducts.{w} (Colours (isOperatorCategory_homotopyIndex C)) ∧
        (∀ (X : Colours (isOperatorCategory_homotopyIndex C)) (J : Type w),
          Limits.PreservesColimitsOfShape (Discrete J) (tensorRight X)) ∧
        (IsTriangulated (hoFunctor.obj (underlyingSSet C)) →
          IsTriangulated (Colours (isOperatorCategory_homotopyIndex C))) := by
  obtain ⟨_, hP⟩ := hC.1
  exact exists_triangulated_monoidal_of_cocomplete hP.1 hC.2 hz φ hd

end Operators

end InfinityCat
