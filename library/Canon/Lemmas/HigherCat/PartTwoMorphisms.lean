import Canon.Lemmas.HigherCat.PartArrows
import Canon.Lemmas.HigherCat.UnderlyingSegalPart

/-!
# The 2-morphisms of a part

Let `Z` be a part of a multi-simplicial space `X` that is a union of path components at every level.
If a 2-dimensional cell of `X` lies in `Z` as soon as its source and its target do, then `Z` and `X`
have the same spaces of 2-morphisms between two 1-morphisms of `Z`, and so have the underlying
multi-fold Segal spaces.

## Main results

* `HigherCat.IsFullOnTwoMorphisms`: the condition.
* `HigherCat.IsFullOnTwoMorphisms.isIso_homSpaceMap`: the spaces of 2-morphisms.
* `HigherCat.isFullOnTwoMorphisms_underlyingSegal`: the underlying multi-fold Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ} {Z X : NUpleSimplicialSpace.{u} (n + 1 + 1)}

/-- The map of multi-indices from `(1, 0, K)` to `(1, 1, K)` of an end of a 2-dimensional cell. -/
def twoEnd (K : Fin n → SimplexCategory) (j : Fin 2) :
    (consFunctor (n + 1)).obj (⦋1⦌, (consFunctor n).obj (⦋0⦌, K)) ⟶
      (consFunctor (n + 1)).obj (⦋1⦌, (consFunctor n).obj (⦋1⦌, K)) :=
  (consFunctor (n + 1)).map ((𝟙 ⦋1⦌, (consFunctor n).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 K) :
      ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))) :
        ((⦋1⦌, (consFunctor n).obj (⦋0⦌, K)) : SimplexCategory × (Fin (n + 1) → SimplexCategory)) ⟶
          (⦋1⦌, (consFunctor n).obj (⦋1⦌, K)))

/-- A map of multi-simplicial spaces commutes with the restrictions of simplices. -/
theorem app_map_apply {m : ℕ} {A B : NUpleSimplicialSpace.{u} m} (ε : A ⟶ B)
    {K K' : (Fin m → SimplexCategory)ᵒᵖ} (φ : K ⟶ K') {L : SimplexCategoryᵒᵖ}
    (c : (A.obj K).obj L) :
    (ε.app K').app L ((A.map φ).app L c) = (B.map φ).app L ((ε.app K).app L c) :=
  congrArg (fun t => t.app L c) (ε.naturality φ)

/-- The image of the map `σ` contains every 2-dimensional cell whose source and target it
contains. -/
def IsFullOnTwoMorphisms (σ : Z ⟶ X) : Prop :=
  ∀ (K : Fin n → SimplexCategory)
    (c : (X.obj (op ((consFunctor (n + 1)).obj (⦋1⦌, (consFunctor n).obj (⦋1⦌, K))))) _⦋0⦌),
    (∀ j, (X.map (twoEnd K j).op).app (op ⦋0⦌) c ∈ Set.range ((σ.app _).app (op ⦋0⦌))) →
      c ∈ Set.range ((σ.app _).app (op ⦋0⦌))

/-- A part that is full on 2-morphisms has the same spaces of 2-morphisms between two of its
1-morphisms. -/
theorem IsFullOnTwoMorphisms.isIso_homSpaceMap {σ : Z ⟶ X} (h : IsFullOnTwoMorphisms σ)
    (hσ : ∀ K, IsComponentwiseMono (σ.app K)) (x y : Z.Obj) (u v : (Z.homSpace x y).Obj) :
    IsIso (homSpaceMap (homSpaceMap σ x y) u v) := by
  refine isIso_homSpaceMap_of_full _ (isComponentwiseMono_homSpaceMap _ hσ x y) u v
    fun K c hc => (mem_range_homSpaceMap_iff _ hσ x y _ ⦋0⦌ c).2 (h K.unop _ fun j => ?_)
  obtain ⟨p, hp⟩ := hc
  let φ (j : Fin 2) : op ((consFunctor n).obj (⦋1⦌, K.unop)) ⟶
      op ((consFunctor n).obj (⦋0⦌, K.unop)) := ((consFunctor n).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 K.unop) :
      ((⦋0⦌, K.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K.unop))).op
  have hj : ((X.homSpace (objMap σ x) (objMap σ y)).map (φ j)).app (op ⦋0⦌) c ∈
      Set.range (((homSpaceMap σ x y).app _).app (op ⦋0⦌)) := by
    fin_cases j
    exacts [⟨p.1, congrArg Prod.fst hp⟩, ⟨p.2, congrArg Prod.snd hp⟩]
  have hj' := (mem_range_homSpaceMap_iff _ hσ x y _ ⦋0⦌ _).1 hj
  rwa [show (hoPullback.fst _ _).app (op ⦋0⦌)
    (((X.homSpace (objMap σ x) (objMap σ y)).map (φ j)).app (op ⦋0⦌) c) = _ from
      congrArg (fun t => t.app (op ⦋0⦌) c) (homSpace_map_fst _ _ (φ j))] at hj'

/-- The underlying multi-fold Segal space of a part that is full on 2-morphisms is full on
2-morphisms. -/
theorem isFullOnTwoMorphisms_underlyingSegal {σ : Z ⟶ X} (h : IsFullOnTwoMorphisms σ)
    (hσ : ∀ K, IsComponentwiseMono (σ.app K)) :
    IsFullOnTwoMorphisms ((underlyingSegal (n + 1 + 1)).map σ) := by
  intro K c hc
  refine (mem_range_underlyingSegal_map_iff (n + 1 + 1) σ hσ _ _ _).2 (h K _ fun j => ?_)
  have hj := (mem_range_underlyingSegal_map_iff (n + 1 + 1) σ hσ _ _ _).1 (hc j)
  rwa [app_map_apply] at hj

end HigherCat
