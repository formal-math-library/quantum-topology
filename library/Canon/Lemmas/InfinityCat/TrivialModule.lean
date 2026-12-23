import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# The trivial action of the point on a category

The point, that is the identity of pointed finite sets as a symmetric monoidal infinity-category,
acts trivially on every category `D`: an object over a finite set with a marked point is that set
with an object of `D`.

## Main results

* `InfinityCat.TrivialModule.isCommutativeModule`
* `InfinityCat.TrivialModule.isCoCartesianEdge_of_isIso`: a morphism is coCartesian if its
  component in `D` is an isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.TrivialModule

variable (D : Type u) [Category.{0} D]

/-- The map of the module to the finite sets with a marked point. -/
abbrev toBase : nerve (MarkedFin.{u} Unit × D) ⟶ NMarked.{u} Unit :=
  nerveMap (CategoryTheory.Prod.fst _ _)

/-- The map of the module to the point forgets the object of `D` and the marked point. -/
abbrev toAlgebra : nerve (MarkedFin.{u} Unit × D) ⟶ NFin.{u} :=
  nerveMap (CategoryTheory.Prod.fst _ _ ⋙ MarkedFin.collapse)

variable {D}

/-- A morphism whose second component is an isomorphism is coCartesian. -/
theorem isCoCartesianEdge_of_isIso {x y : MarkedFin.{u} Unit × D} (f : x ⟶ y) [IsIso f.2] :
    IsCoCartesianEdge (toBase D) (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff _ f).2 fun _ g w hw =>
    ⟨(w, inv f.2 ≫ g.2), ⟨rfl, Prod.ext hw (IsIso.hom_inv_id_assoc f.2 g.2)⟩, fun _ hh =>
      Prod.ext hh.1 ((IsIso.eq_inv_comp f.2).2 (congrArg Prod.snd hh.2))⟩

/-- The module is coCartesian fibred over the finite sets with a marked point. -/
theorem isCoCartesianFibration_toBase : IsCoCartesianFibration (toBase D) := by
  refine ⟨innerFibration_nerveMap _, fun x f hf => ?_⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, c, f, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain rfl : b = x.1 := congrArg (fun s : ComposableArrows (MarkedFin.{u} Unit) 0 => s.obj 0) hf
  refine ⟨ComposableArrows.mk₁ ((f, 𝟙 x.2) : x ⟶ (c, x.2)), ?_, ?_, ?_⟩
  · exact ComposableArrows.ext₀ rfl
  · exact nerveMap_app_mk₁ _ _
  · have : IsIso ((f, 𝟙 x.2) : x ⟶ (c, x.2)).2 := inferInstanceAs (IsIso (𝟙 x.2))
    exact isCoCartesianEdge_of_isIso _

/-- The map of the module to the fibre product of the bases is an isofibration. -/
theorem isIsofibration_lift : IsIsofibration
    (pullback.lift (toAlgebra D) (toBase D) (Category.comp_id _) :
      _ ⟶ pullback (𝟙 NFin.{u}) (NMarked.collapse.{u} (ι := Unit))) := by
  have : Quasicategory (NMarked.{u} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} Unit)))
  have : Quasicategory (pullback (𝟙 NFin.{u}) (NMarked.collapse.{u} (ι := Unit))) :=
    quasicategory_of_iso (asIso (pullback.snd (𝟙 NFin.{u}) NMarked.collapse)).symm
  exact IsIsofibration.of_isPullback (t := 𝟙 _) (g := pullback.snd _ _)
    (isIsofibration_of_isCoCartesianFibration (isCoCartesianFibration_toBase (D := D)))
    (IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (pullback.lift_snd _ _ _).symm⟩)

/-- The map from the product of the nerves to the nerve of the product. -/
def pair : NMarked.{u} Unit ⊗ nerve D ⟶ nerve (MarkedFin.{u} Unit × D) where
  app n := ↾fun x => x.1.prod' x.2
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl

/-- Maps to the pairs are given by their components. -/
theorem hom_ext {K : SSet.{u}} {f g : K ⟶ nerve (MarkedFin.{u} Unit × D)}
    (h : f ≫ toBase D = g ≫ toBase D)
    (h' : f ≫ nerveMap (CategoryTheory.Prod.snd _ _) = g ≫ nerveMap (CategoryTheory.Prod.snd _ _)) :
    f = g := by
  have key : lift (toBase D) (nerveMap (CategoryTheory.Prod.snd _ _)) ≫ pair = 𝟙 _ := rfl
  rw [← Category.comp_id f, ← Category.comp_id g, ← key, comp_lift_assoc, comp_lift_assoc, h, h']

/-- An edge that keeps the object of `D` is coCartesian. -/
theorem isCoCartesianEdge_of_degenerate (e : (nerve (MarkedFin.{u} Unit × D)) _⦋1⦌)
    (d : (nerve D) _⦋0⦌)
    (h : (nerveMap (CategoryTheory.Prod.snd _ _)).app _ e = (nerve D).σ 0 d) :
    IsCoCartesianEdge (toBase D) e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso f.2 := by
    have hd : IsIso (ComposableArrows.hom ((nerve D).σ 0 d)) := by
      obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective d
      refine (congrArg (fun a : ComposableArrows D 1 => IsIso a.hom) (nerve.σ₀_mk₀_eq d)).mpr ?_
      exact inferInstanceAs (IsIso (𝟙 d))
    rw [← h] at hd
    exact hd
  exact isCoCartesianEdge_of_isIso f

variable (D) in
/-- The pairs over one set as pairs over another. -/
noncomputable def changeSet (m n : ℕ) :
    (fibre (toBase D) (NMarked.pt m) : SSet.{u}) ⟶ fibre (toBase D) (NMarked.pt n) :=
  Subcomplex.lift (lift (SSet.const (NMarked.pt n))
    ((fibre (toBase D) (NMarked.pt m)).ι ≫ nerveMap (CategoryTheory.Prod.snd _ _)) ≫ pair)
    (range_le_fibre _ _ _ rfl)

/-- The pairs over another set keep their objects of `D`. -/
theorem changeSet_ι (m n : ℕ) : changeSet D m n ≫ (fibre (toBase D) (NMarked.pt n)).ι =
    lift (SSet.const (NMarked.pt n))
      ((fibre (toBase D) (NMarked.pt m)).ι ≫ nerveMap (CategoryTheory.Prod.snd _ _)) ≫ pair :=
  Subcomplex.lift_ι _ _

/-- Changing the set back gives the pairs back. -/
theorem changeSet_comp (m n : ℕ) : changeSet D m n ≫ changeSet D n m = 𝟙 _ := by
  rw [← cancel_mono (fibre (toBase D) (NMarked.pt m)).ι, Category.assoc, changeSet_ι,
    Category.id_comp]
  refine hom_ext ?_ ?_
  · rw [fibre_ι_comp]
    rfl
  · change (changeSet D m n ≫ (fibre (toBase D) (NMarked.pt n)).ι) ≫
      nerveMap (CategoryTheory.Prod.snd _ _) = _
    rw [changeSet_ι]
    rfl

variable (D) in
/-- **The trivial action of the point on a category is a module.** -/
theorem isCommutativeModule : IsCommutativeModule (𝟙 NFin.{u}) (toBase D) (toAlgebra D) := by
  refine ⟨inferInstance, Category.comp_id _, isIsofibration_lift, isCoCartesianFibration_toBase,
    fun _ _ => isCoCartesianEdge_id _, fun n => ⟨changeSet D n 0, ⟨lift
      (snd _ _ ≫ SSet.yonedaEquiv.symm (NMarked.forgetEdge Unit n).edge)
      (fst _ _ ≫ (fibre (toBase D) (NMarked.pt n)).ι ≫ nerveMap (CategoryTheory.Prod.snd _ _)) ≫
        pair, ⟨rfl, fun k => ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · refine isCoCartesianEdge_of_degenerate _
      ((nerveMap (CategoryTheory.Prod.snd _ _)).app _ k.1) ?_
    exact congrArg (fun z : (fibre (toBase D) (NMarked.pt n) : SSet.{u}) _⦋1⦌ =>
      (nerveMap (CategoryTheory.Prod.snd _ _)).app _ z.1)
        (const_app_one (A := Δ[1]) k (SSet.yonedaEquiv (𝟙 Δ[1])))
  · refine hom_ext ?_ rfl
    rw [fibre_ι_comp]
    change ι₀ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (NMarked.forgetEdge Unit n).edge = _
    rw [ι₀_snd_yonedaEquiv_symm, (NMarked.forgetEdge Unit n).src_eq]
  · rw [changeSet_ι]
    refine hom_ext ?_ rfl
    exact (ι₁_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (NMarked.forgetEdge Unit n).tgt_eq)
  · have : IsIso (lift (fibreMapOver NMarked.collapse (toAlgebra D) (Category.comp_id _)
        (NMarked.pt n)) (changeSet D n 0)) :=
      ⟨snd _ _ ≫ changeSet D 0 n, by rw [lift_snd_assoc, changeSet_comp],
        CartesianMonoidalCategory.hom_ext _ _ (fibre_iso_hom_ext _ _ _ _ _)
          (by rw [Category.assoc, lift_snd, Category.assoc, changeSet_comp, Category.id_comp,
            Category.comp_id])⟩
    have := (isCoCartesianFibration_toBase (D := D)).1
    have := quasicategory_fibre (toBase D) (NMarked.pt n)
    exact isEquivalence_of_isIso _

end InfinityCat.TrivialModule
