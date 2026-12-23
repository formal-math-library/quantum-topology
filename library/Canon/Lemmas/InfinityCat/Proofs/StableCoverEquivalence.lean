import Canon.Lemmas.CategoryTheory.Triangulated.CoverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Equivalences of stable infinity-categories are local on a finite cover

Let a functor of cocomplete stable infinity-categories be given, with colimit preserving
restrictions of both sides to finitely many members of a cover, which detect zero objects and on
which it is an equivalence, and with fully faithful right adjoints of the restrictions of the
source.  If morphisms into the images of objects extended from a member are their restrictions,
and these images restrict to zero where they should, the functor preserves colimits and is an
equivalence: this is descent for D-modules along a finite affine cover.

## Main results

* `InfinityCat.isEquivalence_of_stable_cover`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  InfinityFoundations

noncomputable section

namespace InfinityCat

/-- A colimit preserving functor of stable infinity-categories induces a triangulated functor of
homotopy categories for the shifts by suspension and cofibre triangles. -/
theorem exists_isTriangulated_suspension [UnivLE.{w, u}] {C D : SSet.{u}} {F : C ⟶ D}
    (hC : IsStableCategory C) (hD : IsStableCategory D) (hF : SSet.PreservesSmallColimits.{w} F)
    (hC' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) :
    letI := hC.quasicategory
    letI := hD.quasicategory
    letI := hasZeroObject_hoFunctor hC.exists_zero
    letI := hasZeroObject_hoFunctor hD.exists_zero
    letI := hoPreadditive hC
    letI := hoPreadditive hD
    letI := suspensionHasShift hC
    letI := suspensionHasShift hD
    letI := additive_shiftFunctor_hoFunctor hC
    letI := additive_shiftFunctor_hoFunctor hD
    letI := cofiberPretriangulated hC (suspensionShiftIso hC)
    letI := cofiberPretriangulated hD (suspensionShiftIso hD)
    ∃ h : (hoFunctor.map F).toFunctor.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (hoFunctor.map F).toFunctor h _ _ _ _ _ _ _ _ := by
  let := hC.quasicategory
  let := hD.quasicategory
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hasZeroObject_hoFunctor hD.exists_zero
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := additive_shiftFunctor_hoFunctor hC
  let := additive_shiftFunctor_hoFunctor hD
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  exact exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero (suspensionShiftIso hC)
    (suspensionShiftIso hD) hC.exists_zero hC' (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- **An equivalence of stable infinity-categories is local on a finite cover.** -/
theorem isEquivalence_of_stable_cover [UnivLE.{w, u}] {C S : SSet.QCat.{u}} {ι : Type}
    [Finite ι] {D T : ι → SSet.QCat.{u}} (hC : IsStableCategory C.obj)
    (hS : IsStableCategory S.obj) (hD : ∀ i, IsStableCategory (D i).obj)
    (hT : ∀ i, IsStableCategory (T i).obj)
    (hCc : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K C.obj)
    (hSc : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K S.obj)
    (hTc : ∀ i (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K (T i).obj)
    (F : C ⟶ S) (L : ∀ i, C ⟶ D i) (R : ∀ i, D i ⟶ C) (res : ∀ i, S ⟶ T i)
    (F' : ∀ i, D i ⟶ T i)
    (e : ∀ i, AreNaturallyEquivalent (L i ≫ F' i).hom (F ≫ res i).hom)
    (adj : ∀ i, (hoFunctor.map (L i).hom).toFunctor ⊣ (hoFunctor.map (R i).hom).toFunctor) [∀ i, ((hoFunctor.map (R i).hom).toFunctor).Full]
    [∀ i, ((hoFunctor.map (R i).hom).toFunctor).Faithful]
    (hL : ∀ i, SSet.PreservesSmallColimits.{w} (L i).hom)
    (hr : ∀ i, SSet.PreservesSmallColimits.{w} (res i).hom)
    (hF' : ∀ i, IsEquivalence (F' i).hom)
    (hC₀ : ∀ X, (∀ i, IsZero (((hoFunctor.map (L i).hom).toFunctor).obj X)) → IsZero X)
    (hS₀ : ∀ t, (∀ i, IsZero (((hoFunctor.map (res i).hom).toFunctor).obj t)) → IsZero t)
    (hbij : ∀ i t M, Function.Bijective (((hoFunctor.map (res i).hom).toFunctor).map :
      (t ⟶ ((hoFunctor.map F.hom).toFunctor).obj (((hoFunctor.map (R i).hom).toFunctor).obj M)) → _))
    (hker : ∀ i j t M, IsZero (((hoFunctor.map (res j).hom).toFunctor).obj t) →
      Nonempty (((hoFunctor.map (F' i).hom).toFunctor).obj M ≅ ((hoFunctor.map (res i).hom).toFunctor).obj t) →
        IsZero (((hoFunctor.map (res j).hom).toFunctor).obj
          (((hoFunctor.map F.hom).toFunctor).obj (((hoFunctor.map (R i).hom).toFunctor).obj M)))) :
    IsEquivalence F.hom := by
  have := C.property
  have := S.property
  have := fun i => (D i).property
  have := fun i => (T i).property
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hasZeroObject_hoFunctor hS.exists_zero
  let := fun i => hasZeroObject_hoFunctor (hD i).exists_zero
  let := fun i => hasZeroObject_hoFunctor (hT i).exists_zero
  let := hoPreadditive hC
  let := hoPreadditive hS
  let := fun i => hoPreadditive (hD i)
  let := fun i => hoPreadditive (hT i)
  let := suspensionHasShift hC
  let := suspensionHasShift hS
  let := fun i => suspensionHasShift (hD i)
  let := fun i => suspensionHasShift (hT i)
  let := additive_shiftFunctor_hoFunctor hC
  let := additive_shiftFunctor_hoFunctor hS
  let := fun i => additive_shiftFunctor_hoFunctor (hD i)
  let := fun i => additive_shiftFunctor_hoFunctor (hT i)
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hS (suspensionShiftIso hS)
  let := fun i => cofiberPretriangulated (hD i) (suspensionShiftIso (hD i))
  let := fun i => cofiberPretriangulated (hT i) (suspensionShiftIso (hT i))
  have hhorn : ∀ d, Small.{w} ((Λ[2, 0] : SSet.{u}).obj d) := fun _ => inferInstance
  choose hrc hrt using fun i =>
    exists_isTriangulated_suspension hS (hT i) (hr i) (hSc _ hhorn)
  have := hrt
  have hcons : ∀ ⦃x y : S.obj _⦋0⦌⦄ (f : Edge x y),
      (∀ i, IsInvertibleEdge (f.map (res i).hom)) → IsInvertibleEdge f := by
    intro x y f hf
    rw [isInvertibleEdge_iff_isIso_class]
    let φ : (hoObj x : hoFunctor.obj S.obj) ⟶ hoObj y :=
      Truncated.HomotopyCategory.homMk f.toTruncated
    obtain ⟨Z, g, h, hZ⟩ := Pretriangulated.distinguished_cocone_triangle φ
    refine (Triangle.isZero₃_iff_isIso₁ _ hZ).1 (hS₀ Z fun i => ?_)
    refine (Triangle.isZero₃_iff_isIso₁ _ ((hoFunctor.map (res i).hom).toFunctor.map_distinguished
      _ hZ)).2 ?_
    change IsIso (((hoFunctor.map (res i).hom).toFunctor).map (Truncated.HomotopyCategory.homMk f.toTruncated))
    exact (congrArg (fun k => IsIso k) (Truncated.mapHomotopyCategory_homMk
      ((truncation 2).map (res i).hom) f.toTruncated)).mpr
      ((isInvertibleEdge_iff_isIso_class (f.map (res i).hom)).1 (hf i))
  have hLF : ∀ i, SSet.PreservesSmallColimits.{w} (F ≫ res i).hom := fun i => by
    refine preservesSmallColimits_of_areNaturallyEquivalent (hTc i) ?_ (e i)
    rw [preservesSmallColimits_iff]
    intro K hK c x hc
    have h := preservesColimitsOfShape_of_isEquivalence (hF' i) K _ _
      ((preservesSmallColimits_iff _).1 (hL i) K hK c x hc)
    rw [Category.assoc] at h
    exact h
  have hF : SSet.PreservesSmallColimits.{w} F.hom := (preservesSmallColimits_iff _).2 fun K hK =>
    TwoCells.preservesColimitsOfShape_of_jointlyConservative res hcons (hSc K hK)
      (fun i => (preservesSmallColimits_iff _).1 (hr i) K hK)
      (fun i => (preservesSmallColimits_iff _).1 (hLF i) K hK)
  choose hLc hLt using fun i => exists_isTriangulated_suspension hC (hD i) (hL i) (hCc _ hhorn)
  obtain ⟨hFc, hFt⟩ := exists_isTriangulated_suspension hC hS hF (hCc _ hhorn)
  have := hLt
  have hE : ∀ i, ((hoFunctor.map (F' i).hom).toFunctor).IsEquivalence := fun i =>
    isEquivalence_hoFunctor_map (hF' i)
  let α : ∀ i, (hoFunctor.map (L i).hom).toFunctor ⋙ (hoFunctor.map (F' i).hom).toFunctor ≅
      (hoFunctor.map F.hom).toFunctor ⋙ (hoFunctor.map (res i).hom).toFunctor := fun i =>
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (L i).hom (F' i).hom)).symm ≪≫
      (e i).nonempty_iso_hoFunctor.some ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F.hom (res i).hom))
  have hho : ((hoFunctor.map F.hom).toFunctor).IsEquivalence :=
    Triangulated.isEquivalence_of_cover adj ((hoFunctor.map F.hom).toFunctor) (fun i => (hoFunctor.map (res i).hom).toFunctor)
      (fun i => (hoFunctor.map (F' i).hom).toFunctor) α hC₀ hS₀ hbij hker
  exact isEquivalence_of_homotopyCategory F (fun n => hCc _ fun _ => inferInstance)
    (fun n => (preservesSmallColimits_iff _).1 hF _ fun _ => inferInstance) hho

end InfinityCat
