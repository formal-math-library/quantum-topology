import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoPullbackFibration
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.TensorCat.TC.Presentation

/-!
# Adjoints in a space of arrows from adjoints among all arrows

* `isWeakEquivalence_pairedArrowsFst`: Forgetting the pair of objects is a weak equivalence.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace

open _root_.TensorCat.TCPresentation (homSpaceArrow)

namespace FusionFieldTheory.Converse

section Pairs

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The degenerate images of the objects in the levels with first index `0`. -/
def objectsDegen : NUpleSimplicialSpace.const n X.core ⟶ X.curry _⦋0⦌ where
  app k := X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op
  naturality k k' φ := by
    have h : toZero ((consFunctor n).obj (⦋0⦌, k'.unop)) =
        (consFunctor n).map ((𝟙 ⦋0⦌, φ.unop) :
          ((⦋0⦌, k'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
        toZero ((consFunctor n).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, X.map_comp]
    rfl

/-- The degenerate images of the pairs of objects. -/
noncomputable def pairsDegen :
    NUpleSimplicialSpace.const n (X.core ⊗ X.core) ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ where
  app k := (objectsDegen X).app k ⊗ₘ (objectsDegen X).app k
  naturality k k' φ := by
    have h := (objectsDegen X).naturality φ
    refine (Category.id_comp _).trans ?_
    refine (congrArg (fun t => t ⊗ₘ t) ((Category.id_comp _).symm.trans h)).trans ?_
    exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _ |>.symm

/-- The ends of arrows. -/
noncomputable def endsMap : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The arrows with paths from their ends to a varying pair of objects. -/
noncomputable def pairedArrows : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (endsMap X) (pairsDegen X)

/-- Forgetting the pair of objects. -/
noncomputable def pairedArrowsFst : pairedArrows X ⟶ X.curry _⦋1⦌ where
  app _ := hoPullback.fst _ _
  naturality _ _ _ := by
    dsimp only [pairedArrows, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

/-- The pair of objects of a paired arrow. -/
noncomputable def pairedArrowsSnd :
    pairedArrows X ⟶ NUpleSimplicialSpace.const n (X.core ⊗ X.core) where
  app _ := hoPullback.snd _ _
  naturality _ _ _ := by
    dsimp only [pairedArrows, hoPullbackFunctor]
    exact hoPullback.map_snd _ _ _ _ _

/-- The arrows from `x` to `y` among the paired arrows. -/
noncomputable def homSpaceToPaired (x y : X.Obj) : X.homSpace x y ⟶ pairedArrows X :=
  hoPullbackFunctor.map (𝟙 _)
    ((Functor.const _).map (SSet.const ((x, y) : (X.core ⊗ X.core) _⦋0⦌) : Δ[0] ⟶ _)) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      refine (Category.comp_id _).trans (NatTrans.ext (funext fun k => ?_))
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        exact (SSet.const_comp _ _).symm)

/-- The arrows from `x` to `y`, as paired arrows, have the same underlying arrows. -/
theorem homSpaceToPaired_fst (x y : X.Obj) :
    homSpaceToPaired X x y ≫ pairedArrowsFst X =
      homSpaceArrow X x y := by
  refine NatTrans.ext (funext fun k => ?_)
  dsimp [homSpaceToPaired, pairedArrowsFst, hoPullbackFunctor.map,
    homSpaceArrow, pairedArrows, hoPullbackFunctor, homSpace]
  exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

variable {X}

/-- Globularity makes the degenerate images of pairs weak equivalences. -/
theorem isWeakEquivalence_pairsDegen (hX : IsNFoldSegal X) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((pairsDegen X).app k) := by
  have hk : ∀ M, SSet.KanComplex (X.obj (op M)) := fun M => hX.1.kanComplex_obj 0 M
  have : SSet.KanComplex X.core := hk _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hk _
  have h : IsWeakEquivalence ((objectsDegen X).app k) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.2 0) _
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
  exact isWeakEquivalence_tensorHom_of_kanComplex h h

/-- The paired arrows have Kan levels. -/
theorem kanComplex_pairedArrows (hX : IsNFoldSegal X) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((pairedArrows X).obj k) := by
  have hk : ∀ M, SSet.KanComplex (X.obj (op M)) := fun M => hX.1.kanComplex_obj 0 M
  have : SSet.KanComplex X.core := hk _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hk _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := hk _
  have : SSet.KanComplex (((NUpleSimplicialSpace.const n (X.core ⊗ X.core))).obj k) :=
    kanComplex_tensor X.core X.core
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  exact kanComplex_hoPullback ((endsMap X).app k) ((pairsDegen X).app k)

/-- Forgetting the pair of objects is a weak equivalence. -/
theorem isWeakEquivalence_pairedArrowsFst (hX : IsNFoldSegal X)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((pairedArrowsFst X).app k) := by
  have hk : ∀ M, SSet.KanComplex (X.obj (op M)) := fun M => hX.1.kanComplex_obj 0 M
  have : SSet.KanComplex X.core := hk _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hk _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := hk _
  have := kanComplex_tensor X.core X.core
  have : SSet.KanComplex (((NUpleSimplicialSpace.const n (X.core ⊗ X.core))).obj k) :=
    kanComplex_tensor X.core X.core
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence ((endsMap X).app k)
    (isWeakEquivalence_pairsDegen hX k)

end Pairs

end FusionFieldTheory.Converse

end FurtherTheory.FusionLoops
