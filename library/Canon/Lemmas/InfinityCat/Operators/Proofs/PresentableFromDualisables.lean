import Canon.Lemmas.CategoryTheory.Triangulated.LocallySmallConservative
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.PresentableCriterion
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Operators.Proofs.PerfectFromProjections
import Canon.Lemmas.InfinityCat.SmallHomotopySubcategory
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Presentability from a presentable factor and dualisable objects

Let `p : A ⟶ W` be a symmetric monoidal functor of cocomplete stable tensor categories whose right
adjoint preserves small colimits, with `A` presentable.  If a small family of dualisable objects
of `W` together with the values of `p` detects zero objects, then tensoring with their duals
followed by the right adjoint gives jointly conservative cocontinuous right adjoints, so `W` is
presentable; the duals of the family need not be compact.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, proof of Proposition 3.24.

## Main results

* `InfinityCat.Operators.isPresentable_of_dualisables`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
  CartesianMonoidalCategory Simplicial SSet InfinityFoundations Opposite

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

variable {A W : SymmetricMonoidalInfinityCategory.{u + 1}}
  {p : A.total ⟶ W.total} (hp : IsSymMonFunctor A.proj W.proj p)

/-- **Presentability from a presentable factor and dualisable objects.** -/
theorem isPresentable_of_dualisables (hstA : SSet.IsStableCategory (underlyingSSet A))
    (hstW : SSet.IsStableCategory (underlyingSSet W))
    (hcoW : SSet.IsCocomplete.{u} (underlyingSSet W))
    (hT : ∀ T, W.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
    {hA₀ : Quasicategory (underlyingSSet A)} {hW₀ : Quasicategory (underlyingSSet W)}
    (hA : InfinityCat.IsPresentable.{u} (underlyingSSet A))
    {G : (⟨_, hW₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hA₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (InfinityCat.underlyingMap p hp.1)) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    {ι : Type u} (c : ι → Colours (isOperatorCategory_homotopyIndex W))
    (hc : ∀ j, ∃ d, Nonempty (ExactPairing (c j) d))
    (hdet : ∀ Z, (∀ (a : Colours (isOperatorCategory_homotopyIndex A)) j,
      Subsingleton ((homotopyColours hp).obj a ⊗ c j ⟶ Z)) → IsZero Z) :
    InfinityCat.IsPresentable.{u} (underlyingSSet W) := by
  obtain ⟨T, hT'⟩ := exists_tensorProduct W
  choose d hd using hc
  choose x hx using fun j : ι => exists_fibreObj_eq W (c j).1 (c j).2
  choose y hy using fun j : ι => exists_fibreObj_eq W (d j).1 (d j).2
  have hx' : ∀ j, objColour (x j) = c j := fun j => Subtype.ext (hx j)
  have hy' : ∀ j, objColour (y j) = d j := fun j => Subtype.ext (hy j)
  let Aq : SSet.QCat.{u + 1} := ⟨underlyingSSet A, hA₀⟩
  let Wq : SSet.QCat.{u + 1} := ⟨underlyingSSet W, hW₀⟩
  let P : Aq ⟶ Wq := ObjectProperty.homMk (InfinityCat.underlyingMap p hp.1)
  let tensor : (underlyingSSet W) _⦋0⦌ → (Wq ⟶ Wq) := fun z =>
    ObjectProperty.homMk (lift (SSet.const z) (𝟙 (underlyingSSet W)) ≫ T)
  let F : ∀ _ : ι, Aq ⟶ Wq := fun j => P ≫ tensor (x j)
  let R : ∀ _ : ι, Wq ⟶ Aq := fun j => tensor (y j) ≫ G
  have hadj : ∀ j, Nonempty (InfinityCat.Adjunction (F j) (R j)) := fun j => by
    let _ : ExactPairing (objColour (x j)) (objColour (y j)) := by
      rw [hx', hy']; exact (hd j).some
    let _ : ExactPairing (objColour (y j)) (objColour (x j)) :=
      BraidedCategory.exactPairing_swap _ _
    obtain ⟨a⟩ := exists_adjunction_of_exactPairing hT' (x j) (y j)
    exact InfinityCat.Adjunction.nonempty_comp adj a
  have hRc : ∀ j, SSet.PreservesSmallColimits.{u} (R j).hom := fun j K hK q v hv =>
    ((hT T hT').2 (y j) K hK q v hv).comp fun _ hh' => hG K hK _ _ hh'
  -- the triangulated homotopy categories
  let _ : HasShift (hoFunctor.obj (underlyingSSet W)) ℤ := suspensionHasShift hstW
  let _ : Preadditive (hoFunctor.obj (underlyingSSet W)) := hoPreadditive hstW
  have := hasZeroObject_hoFunctor hstW.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet W)) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hstW n
  let φW := suspensionShiftIso hstW
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet W)) := cofiberPretriangulated hstW φW
  have : CategoryTheory.IsTriangulated (hoFunctor.obj (underlyingSSet W)) :=
    isTriangulated_of_isCofiberTriangle φW hstW fun _ => Iff.rfl
  let _ : HasShift (hoFunctor.obj (underlyingSSet A)) ℤ := suspensionHasShift hstA
  let _ : Preadditive (hoFunctor.obj (underlyingSSet A)) := hoPreadditive hstA
  have := hasZeroObject_hoFunctor hstA.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet A)) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hstA n
  let φA := suspensionShiftIso hstA
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet A)) := cofiberPretriangulated hstA φA
  let rh : ∀ _ : ι, hoFunctor.obj (underlyingSSet W) ⥤ hoFunctor.obj (underlyingSSet A) :=
    fun j => (hoFunctor.map (R j).hom).toFunctor
  choose hsh htr using fun j => exists_isTriangulated_of_preservesSmallColimits (hRc j)
    hstA.exists_zero φW φA hstW.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcoW fun _ => inferInstance) (fun _ => Iff.rfl)
    fun _ => Iff.rfl
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet W)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hcoW
  have : ∀ j, Limits.PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (rh j) := fun j =>
    DiscreteDiagram.preservesCoproducts (R j).hom hcoW (fun S _ =>
      (preservesSmallColimits_iff _).1 (hRc j) _ fun _ => small_map (β := S) (Equiv.refl _)) _
  let _ : ∀ j, (rh j).CommShift ℤ := hsh
  have : ∀ j, (rh j).IsTriangulated := htr
  -- the right adjoints detect zero objects
  obtain ⟨r, ⟨ar⟩, ⟨er⟩⟩ := exists_adjunction_homotopyColours hp adj
  have := isEquivalence_underlyingToColours A
  have := isEquivalence_underlyingToColours W
  have hzero : ∀ X, (∀ j, IsZero ((rh j).obj X)) → IsZero X := by
    intro X hX
    obtain ⟨v, rfl⟩ : ∃ v : (underlyingSSet W) _⦋0⦌, Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (underlyingSSet W)) v = X :=
      Truncated.HomotopyCategory.mk_surjective X
    refine IsZero.of_full_of_faithful_of_isZero (underlyingToColours W) _
      (hdet (objColour v) fun a j => ?_)
    let _ : ExactPairing (c j) (d j) := (hd j).some
    let w := (lift (SSet.const (y j)) (𝟙 _) ≫ T).app _ v
    obtain ⟨i⟩ := nonempty_tensor_objColour_iso hT' (SSet.const (y j)) (𝟙 _) v
    let L := underlyingToColours A
    have : Subsingleton ((homotopyColours hp).obj a ⟶ objColour w) :=
      (((ar.homEquiv _ _).trans ((L.objObjPreimageIso a).symm.homCongr (er.app (hoObj w)))).trans
        (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.symm).subsingleton_congr.2
          ⟨fun f g => (hX j).eq_of_tgt f g⟩
    let e : objColour v ⊗ d j ≅ objColour w :=
      (β_ _ _) ≪≫ (eqToIso ((congrArg objColour (const_app_vertex (y j) v)).trans (hy' j)).symm ⊗ᵢ
        Iso.refl (objColour v)) ≪≫ i
    exact ((tensorRightHomEquiv _ (c j) (d j) _).trans
      ((Iso.refl _).homCongr e)).subsingleton_congr.2 ‹_›
  -- small sets of maps
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet A)) :=
    locallySmall_hoFunctor hA.2.1
  have hloc : LocallySmall.{u} (hoFunctor.obj (underlyingSSet W)) :=
    Triangulated.CompactLocalizing.locallySmall_of_conservative rh
      (fun j => (hadj j).some.homotopyCategoryAdjunction) hzero
  have hfill : HasSmallFillers.{u} (underlyingSSet W) := hasSmallFillers_of_locallySmall
    (exists_small_homSpace_of_small_hom.{u, u + 1}
      (fun n => hasColimitsOfShape_of_isCocomplete hcoW fun _ => inferInstance)
      fun a b => hloc.hom_small _ _)
  refine isPresentable_of_adjunctions (P := ⟨_, hW₀⟩) (X := fun _ : ι => ⟨_, hA₀⟩) hcoW hfill
    (fun _ => hA) (fun j => (hadj j).some) hRc fun v v' e he => ?_
  refine (isInvertibleEdge_iff_isIso_class e).2 ?_
  let f : hoObj v ⟶ hoObj v' := Truncated.HomotopyCategory.homMk e
  change IsIso f
  obtain ⟨Z, g, h, hdist⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hdist).1 (hzero Z fun j => ?_)
  exact (Triangle.isZero₃_iff_isIso₁ _ ((rh j).map_distinguished _ hdist)).2
    ((isInvertibleEdge_iff_isIso_class (e.map (R j).hom)).1 (he j))

end InfinityCat.Operators
