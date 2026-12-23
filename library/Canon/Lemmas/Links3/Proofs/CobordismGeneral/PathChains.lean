/-
Chains of paths in a finite linear order as functors to Mathlib's categories of paths.
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentLimits.PathChains

/-!
# Chains of paths in the simplicial thickening

A chain of paths from `i` to `j` is a functor from a finite linear order to the category of paths
from `i` to `j` in Mathlib's simplicial thickening.  The paths to `j` from a new first element are
the paths from `⊥` to `j` in the linear order with `⊥` added.  In these terms the composition of
chains is composition with `SimplicialThickening.compFunctor`, and the image of a chain along a
monotone map is composition with `SimplicialThickening.functorMap`.

## Main results

* `Published3.Links.PathChains.pathFunctor_compChain`, `coneFunctor_coneCompChain`: composition.
* `Published3.Links.PathChains.pathFunctor_mapChain`, `coneFunctor_coneMapChain`: images.
-/

open CategoryTheory

namespace Published3.Links.PathChains

open CobordismGeneral.CoherentLimits

variable {m m' k : ℕ}

/-- There is at most one morphism between two paths. -/
instance {J : Type*} [LinearOrder J] {i j : SimplicialThickening J} (p q : i ⟶ j) :
    Subsingleton (p ⟶ q) :=
  ⟨fun f g => InducedCategory.hom_ext (Subsingleton.elim f.hom g.hom)⟩

/-- Chains of paths from `i` to `j` are functors to Mathlib's category of paths. -/
def pathFunctor {i j : Fin (m + 1)} : (Fin k →o Paths.{0} i j) ≃
    (Fin k ⥤ (SimplicialThickening.mk i ⟶ SimplicialThickening.mk j)) where
  toFun p :=
    { obj := fun l => Paths.equivThickeningPath i j (p l)
      map := fun h => ⟨⟨⟨p.monotone (leOfHom h)⟩⟩⟩ }
  invFun F := ⟨fun l => (Paths.equivThickeningPath i j).symm (F.obj l), fun _ _ h =>
    leOfHom (F.map (homOfLE h)).hom⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of chains of paths is composition in the simplicial thickening. -/
theorem pathFunctor_compChain {i j l : Fin (m + 1)} (p : Fin k →o Paths i j)
    (p' : Fin k →o Paths j l) :
    pathFunctor (compChain p p') =
      (pathFunctor p).prod' (pathFunctor p') ⋙ SimplicialThickening.compFunctor _ _ _ :=
  rfl

/-- The image of a chain of paths along a monotone map is the image in the simplicial
thickening. -/
theorem pathFunctor_mapChain (θ : Fin (m' + 1) →o Fin (m + 1)) {i j : Fin (m' + 1)}
    (p : Fin k →o Paths i j) :
    pathFunctor (mapChain θ p) = pathFunctor p ⋙ SimplicialThickening.functorMap θ _ _ :=
  rfl

/-- The paths to `j` from a new first element are the paths from `⊥` to `j` in the linear order
with `⊥` added. -/
def conePathEquiv (j : Fin (m + 1)) :
    ConePaths.{0} j ≃ SimplicialThickening.Path (⊥ : WithBot (Fin (m + 1))) j where
  toFun x :=
    { I := insert ⊥ (WithBot.some '' x.1)
      left := Set.mem_insert _ _
      right := Or.inr ⟨j, x.2.1, rfl⟩
      left_le := fun _ _ => bot_le
      le_right := by
        rintro _ (rfl | ⟨l, hl, rfl⟩)
        · exact bot_le
        · exact WithBot.coe_le_coe.2 (x.2.2 hl) }
  invFun f := ⟨WithBot.some ⁻¹' f.I, f.right, fun l hl => WithBot.coe_le_coe.1 (f.le_right _ hl)⟩
  left_inv x := ConePaths.ext (by ext l; simp)
  right_inv f := SimplicialThickening.Path.ext (by
    ext l
    induction l using WithBot.recBotCoe with
    | bot => simp [f.left]
    | coe l => simp)

/-- Chains of paths to `j` from a new first element are functors to Mathlib's category of paths
from `⊥` to `j`. -/
def coneFunctor {j : Fin (m + 1)} : (Fin k →o ConePaths.{0} j) ≃
    (Fin k ⥤ (SimplicialThickening.mk (⊥ : WithBot (Fin (m + 1))) ⟶
      SimplicialThickening.mk (j : WithBot (Fin (m + 1))))) where
  toFun p :=
    { obj := fun l => conePathEquiv j (p l)
      map := fun h => ⟨⟨⟨Set.insert_subset_insert (Set.image_mono (p.monotone (leOfHom h)))⟩⟩⟩ }
  invFun F := ⟨fun l => (conePathEquiv j).symm (F.obj l), fun _ _ h =>
    Set.preimage_mono (leOfHom (F.map (homOfLE h)).hom)⟩
  left_inv p := by
    ext1
    funext l
    exact (conePathEquiv j).symm_apply_apply (p l)
  right_inv F := CategoryTheory.Functor.ext (fun l => (conePathEquiv j).apply_symm_apply (F.obj l))
    fun _ _ _ => Subsingleton.elim _ _

/-- Composition of a chain of paths from the new first element with a chain of paths is composition
in the simplicial thickening. -/
theorem coneFunctor_coneCompChain {i j : Fin (m + 1)} (x : Fin k →o ConePaths i)
    (p : Fin k →o Paths i j) :
    coneFunctor (coneCompChain x p) =
      (coneFunctor x).prod' (pathFunctor p ⋙ SimplicialThickening.functorMap
        (⟨WithBot.some, WithBot.coe_mono⟩ : Fin (m + 1) →o WithBot (Fin (m + 1))) _ _) ⋙
        SimplicialThickening.compFunctor _ _ _ := by
  refine CategoryTheory.Functor.ext (fun l => ?_) fun _ _ _ => Subsingleton.elim _ _
  refine SimplicialThickening.Path.ext ?_
  change insert ⊥ (WithBot.some '' ((x l).1 ∪ (p l).1)) =
    insert ⊥ (WithBot.some '' (x l).1) ∪ WithBot.some '' (p l).1
  rw [Set.image_union, Set.insert_union]

/-- The image of a chain of paths from the new first element is the image in the simplicial
thickening along the monotone map with `⊥` added. -/
theorem coneFunctor_coneMapChain (θ : Fin (m' + 1) →o Fin (m + 1)) {j : Fin (m' + 1)}
    (x : Fin k →o ConePaths j) :
    coneFunctor (coneMapChain θ x) =
      coneFunctor x ⋙ SimplicialThickening.functorMap θ.withBotMap _ _ := by
  refine CategoryTheory.Functor.ext (fun l => ?_) fun _ _ _ => Subsingleton.elim _ _
  refine SimplicialThickening.Path.ext ?_
  change insert ⊥ (WithBot.some '' (θ '' (x l).1)) =
    WithBot.map θ '' insert ⊥ (WithBot.some '' (x l).1)
  rw [Set.image_insert_eq, Set.image_image, Set.image_image]
  rfl

end Published3.Links.PathChains
