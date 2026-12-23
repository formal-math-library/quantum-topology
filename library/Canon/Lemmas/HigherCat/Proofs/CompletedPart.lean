import Canon.Lemmas.HigherCat.HomSpaceFst
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.PartTwoMorphisms
import Canon.Lemmas.HigherCat.Proofs.LocallyFullyFaithful

/-!
# The completion of a part

Let `Z` be a part of a multi-simplicial space `X` that is a union of path components at every level
and contains every 2-dimensional cell whose source and target it contains.  The functor from the
completion of `Z` to the completion of `X` that extends the inclusion is an equivalence on the
spaces of 2-morphisms: the completion of `Z` has all the 2-morphisms and all the higher morphisms
that the completion of `X` has.

## Main results

* `HigherCat.IsFullOnTwoMorphisms.isDwyerKanEquivalence_of_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- **The completion of a part that is full on 2-morphisms is locally a full subcategory**: the
functor to the completion of the whole space is an equivalence on the spaces of 2-morphisms between
two 1-morphisms. -/
theorem IsFullOnTwoMorphisms.isDwyerKanEquivalence_of_isCompletion {n : ℕ}
    {Z X B C : NUpleSimplicialSpace.{u} (n + 1 + 1)} {σ : Z ⟶ X} (h : IsFullOnTwoMorphisms σ)
    (hσ : ∀ K, IsComponentwiseMono (σ.app K)) {i : (underlyingSegal (n + 1 + 1)).obj X ⟶ B}
    {j : (underlyingSegal (n + 1 + 1)).obj Z ⟶ C} (hi : IsCompletion i) (hj : IsCompletion j)
    {f : C ⟶ B} (hf : j ≫ f = (underlyingSegal (n + 1 + 1)).map σ ≫ i) (x y : C.Obj) (u v) :
    IsDwyerKanEquivalence (homSpaceMap (homSpaceMap f x y) u v) := by
  refine locallyFullyFaithful_of_comp hj.2.2 hj.1 hj.2.1 hi.2.1 (fun x x' u v => ?_) x y u v
  let τ := (underlyingSegal (n + 1 + 1)).map σ
  have := (isFullOnTwoMorphisms_underlyingSegal h hσ).isIso_homSpaceMap
    (isComponentwiseMono_underlyingSegal_map (n + 1 + 1) σ hσ) x x' u v
  have e : IsDwyerKanEquivalence (homSpaceMap (homSpaceMap τ x x' ≫ homSpaceMap i _ _) u v) := by
    rw [homSpaceMap_comp]
    exact IsDwyerKanEquivalence.isIso_comp _ ((hi.2.2.2 _ _).2 _ _)
  rw [hf, homSpaceMap_comp]
  exact e

/-- The images of the objects of a part in the completion of the whole space. -/
theorem objMap_comp_eq {n : ℕ} {Z X B C : NUpleSimplicialSpace.{u} n} {σ : Z ⟶ X} {i : X ⟶ B}
    {j : Z ⟶ C} {f : C ⟶ B} (hf : j ≫ f = σ ≫ i) (x : Z.Obj) :
    objMap i (objMap σ x) = objMap f (objMap j x) :=
  (congrArg (fun t : Z ⟶ B => objMap t x) hf).symm

/-- Let `Z` be a union of path components of `X`, and let `B` and `C` be completions of `X` and `Z`.
A 1-morphism of `B` between two objects of `Z` comes from `C` exactly if it comes from a cell of
`Z`. -/
theorem exists_arrow_iff {n : ℕ} {Z X B C : NUpleSimplicialSpace.{u} (n + 1 + 1)} {σ : Z ⟶ X}
    (hσ : ∀ K, IsComponentwiseMono (σ.app K)) {i : X ⟶ B} {j : Z ⟶ C} (hB : IsNFoldSegal B)
    (hj : IsDwyerKanEquivalence j) {f : C ⟶ B} (hf : j ≫ f = σ ≫ i)
    {P : (X.obj (op ((consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1))))) _⦋0⦌ → Prop}
    (hP : ∀ v, v ∈ Set.range ((σ.app _).app (op ⦋0⦌)) ↔ P v) (x y : Z.Obj)
    (g : (B.homSpace (objMap f (objMap j x)) (objMap f (objMap j y))).Obj) :
    (∃ c, IsEquivalentObj _ (objMap (homSpaceMap f (objMap j x) (objMap j y)) c) g) ↔
      ∃ v : (X.homSpace (objMap σ x) (objMap σ y)).Obj,
        P ((homSpaceFst _ _ _ (zeroIndex (n + 1))).app (op ⦋0⦌) v) ∧ IsEquivalentObj _
          (objMap (homSpaceMapOfEq i (objMap_comp_eq hf x) (objMap_comp_eq hf y)) v) g := by
  have hr (v) : v ∈ Set.range (objMap (homSpaceMap σ x y)) ↔ _ :=
    (mem_range_homSpaceMap_iff σ hσ x y (op (zeroIndex (n + 1))) ⦋0⦌ v).trans (hP _)
  have he (t) : objMap (homSpaceMap f (objMap j x) (objMap j y)) (objMap (homSpaceMap j x y) t) =
      objMap (homSpaceMapOfEq i (objMap_comp_eq hf x) (objMap_comp_eq hf y))
        (objMap (homSpaceMap σ x y) t) := by
    refine congrArg (fun φ => objMap φ t) (?_ : homSpaceMap j x y ≫ homSpaceMap f _ _ =
      homSpaceMap σ x y ≫ homSpaceMapOfEq i (objMap_comp_eq hf x) (objMap_comp_eq hf y))
    refine (homSpaceMap_comp _ _ _ _).symm.trans ?_
    refine (homSpaceMapOfEq_congr hf rfl rfl (objMap_comp_eq hf x) (objMap_comp_eq hf y)).trans ?_
    exact homSpaceMapOfEq_comp σ i rfl rfl _ _ _ _
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ := (hj.2 x y).1 c
    refine ⟨_, (hr _).1 ⟨t, rfl⟩, ?_⟩
    rw [← he]
    exact (IsEquivalentObj.map _ ht).trans_of_isNFoldSegal (hB.homSpace _ _) hc
  · rintro ⟨v, hv, hg⟩
    obtain ⟨t, rfl⟩ := (hr v).2 hv
    exact ⟨_, (he t).symm ▸ hg⟩

/-- **The 1-morphisms of the completion of a part** between two objects of the part are those of the
completion of the whole space that come from a cell of the part. -/
theorem exists_arrow_iff_of_isCompletion {n : ℕ} {Z X B C : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    {σ : Z ⟶ X} (hσ : ∀ K, IsComponentwiseMono (σ.app K))
    {i : (underlyingSegal (n + 1 + 1)).obj X ⟶ B} {j : (underlyingSegal (n + 1 + 1)).obj Z ⟶ C}
    (hi : IsCompletion i) (hj : IsCompletion j) {f : C ⟶ B}
    (hf : j ≫ f = (underlyingSegal (n + 1 + 1)).map σ ≫ i)
    {P : (X.obj (op ((consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1))))) _⦋0⦌ → Prop}
    (hP : ∀ v, v ∈ Set.range ((σ.app _).app (op ⦋0⦌)) ↔ P v)
    (x y : ((underlyingSegal (n + 1 + 1)).obj Z).Obj)
    (g : (B.homSpace (objMap f (objMap j x)) (objMap f (objMap j y))).Obj) :
    (∃ c, IsEquivalentObj _ (objMap (homSpaceMap f (objMap j x) (objMap j y)) c) g) ↔
      ∃ v : (((underlyingSegal (n + 1 + 1)).obj X).homSpace
          (objMap ((underlyingSegal (n + 1 + 1)).map σ) x)
          (objMap ((underlyingSegal (n + 1 + 1)).map σ) y)).Obj,
        P ((((underlyingSegalCounit (n + 1 + 1)).app X).app _).app (op ⦋0⦌)
          ((homSpaceFst _ _ _ (zeroIndex (n + 1))).app (op ⦋0⦌) v)) ∧ IsEquivalentObj _
            (objMap (homSpaceMapOfEq i (objMap_comp_eq hf x) (objMap_comp_eq hf y)) v) g :=
  exists_arrow_iff (isComponentwiseMono_underlyingSegal_map (n + 1 + 1) σ hσ) hi.2.1.1 hj.2.2 hf
    (fun v => (mem_range_underlyingSegal_map_iff (n + 1 + 1) σ hσ _ _ v).trans (hP _)) x y g

end HigherCat
