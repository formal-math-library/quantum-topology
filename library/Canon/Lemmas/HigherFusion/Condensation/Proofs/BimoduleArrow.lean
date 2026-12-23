import Canon.Lemmas.HigherFusion.Condensation.FullSubArrows
import Canon.Lemmas.HigherFusion.Condensation.FullSubComplete
import Canon.Lemmas.HigherFusion.Condensation.Proofs.TensorCondensation

/-!
# The arrow underlying a bimodule

The walking bimodule has an arrow `m = g₁ ∘ ν ∘ f₀` from `X₀` to `X₁`, and a bimodule carries it to
its underlying arrow. In a walking string of bimodules every edge gives such an arrow.

## Main definitions

* `HigherFusion.Condensation.bimoduleArrow n`: the arrow `m`.

## Main results

* `HigherFusion.Condensation.stringsArrowEquiv_arrowMap`: the arrows of the edges of a string.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The walking strings of bimodules are higher categories. -/
theorem isCompleteNFoldSegal_walkingBimoduleStrings (k : Fin (n + 1) → SimplexCategory) :
    IsCompleteNFoldSegal ((walkingBimoduleStrings.{u} n).obj k) :=
  isCompleteNFoldSegal_fullSub (isFreeOn_walkingChainsUnit k).1 _

/-- The inclusion of a full subobject is bijective on classes of arrows. -/
theorem bijective_arrowMap_fullSubι (X : NUpleSimplicialSpace.{u} (n + 1))
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) (x y : (fullSub X S).Obj) {x' y' : X.Obj}
    (hx : objMap (fullSubι X S) x = x') (hy : objMap (fullSubι X S) y = y') :
    Function.Bijective (arrowMap (fullSubι X S) hx hy) := by
  subst hx hy
  have : IsIso ((homSpaceMap (fullSubι X S) x y).app (op (zeroIndex n))) := inferInstance
  exact (isWeakEquivalence_of_isIso
    ((homSpaceMap (fullSubι X S) x y).app (op (zeroIndex n)))).bijective_mapπ₀

/-- The classes of arrows between two objects of the walking string at `k` are those of the walking
chain. -/
noncomputable def stringsArrowEquiv (k : Fin (n + 1) → SimplexCategory)
    (i j : ((vertexPoints.{u} n).obj k).Obj) :
    ArrowClass ((walkingBimoduleStrings.{u} n).obj k) (stringsObj k i) (stringsObj k j) ≃
      ArrowClass ((walkingChains.{u} n).obj k) (chainX k i) (chainX k j) :=
  Equiv.ofBijective (arrowMap ((walkingBimoduleStringsι.{u} n).app k) rfl rfl)
    (bijective_arrowMap_fullSubι _ _ _ _ _ _)

/-- **The arrow underlying the walking bimodule**, from `X₀` to `X₁`. -/
noncomputable def bimoduleArrow (n : ℕ) : ArrowClass (walkingBimodules.{u} n)
    (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) :=
  (stringsArrowEquiv (firstIndex n ⦋1⦌) ⟨0⟩ ⟨1⟩).symm (chainArrow (𝟙 ⦋1⦌) rfl rfl)

/-- An edge of a string carries the objects of the walking bimodule to its ends. -/
theorem objMap_stringsObj {m : ℕ} (α : ⦋1⦌ ⟶ ⦋m⦌) (v : Fin 2) {i : Fin (m + 1)}
    (hi : α.toOrderHom v = i) :
    objMap ((walkingBimoduleStrings.{u} n).map (firstHom n α)) (stringsObj (firstIndex n ⦋1⦌) ⟨v⟩) =
      stringsObj (firstIndex n ⦋m⦌) ⟨i⟩ := by
  subst hi
  exact Subtype.ext (objMap_chainX (firstHom n α) _)

/-- The edges of a walking chain carry the arrows `m` to each other. -/
theorem arrowMap_chainArrow {m : ℕ} (α : ⦋1⦌ ⟶ ⦋m⦌) :
    arrowMap ((walkingChains.{u} n).map (firstHom n α)) (objMap_chainX (firstHom n α) ⟨0⟩)
        (objMap_chainX (firstHom n α) ⟨1⟩) (chainArrow (𝟙 ⦋1⦌) rfl rfl) =
      chainArrow α rfl rfl := by
  have h := isNFoldSegal_walkingChains.{u} (firstIndex n ⦋1⦌)
  have h' := isNFoldSegal_walkingChains.{u} (firstIndex n ⦋m⦌)
  refine (arrowMap_arrowComp h h' _ _ (objMap_chainY (firstHom n α) ⟨1⟩) _ _ _).trans ?_
  refine congrArg₂ (arrowComp h') ((arrowMap_arrowComp h h' _ _
    (objMap_chainY (firstHom n α) ⟨0⟩) _ _ _).trans (congrArg₂ (arrowComp h') ?_ ?_)) ?_
  · exact arrowMap_chainProjection (firstHom n α) ⟨0⟩
  · exact arrowMap_chainEdge (𝟙 ⦋1⦌) α (Category.id_comp α) rfl rfl rfl rfl _ _
  · exact arrowMap_chainInclusion (firstHom n α) ⟨1⟩

/-- The arrow that an edge of a walking string carries the underlying arrow of the walking bimodule
to is `m_α`. -/
theorem stringsArrowEquiv_arrowMap {m : ℕ} (α : ⦋1⦌ ⟶ ⦋m⦌) {i j : Fin (m + 1)}
    (hi : α.toOrderHom 0 = i) (hj : α.toOrderHom 1 = j) :
    stringsArrowEquiv (firstIndex n ⦋m⦌) ⟨i⟩ ⟨j⟩
        (arrowMap ((walkingBimoduleStrings.{u} n).map (firstHom n α)) (objMap_stringsObj α 0 hi)
          (objMap_stringsObj α 1 hj) (bimoduleArrow n)) = chainArrow α hi hj := by
  subst hi hj
  let w := (walkingBimoduleStringsι.{u} n).naturality (firstHom n α)
  have hW : ∀ v : Fin 2, objMap ((walkingBimoduleStrings.{u} n).map (firstHom n α) ≫
      (walkingBimoduleStringsι.{u} n).app (firstIndex n ⦋m⦌)) (stringsObj (firstIndex n ⦋1⦌) ⟨v⟩) =
        chainX (firstIndex n ⦋m⦌) ⟨α.toOrderHom v⟩ := fun v =>
    congrArg (objMap ((walkingBimoduleStringsι.{u} n).app (firstIndex n ⦋m⦌)))
      (objMap_stringsObj α v rfl)
  have hC : ∀ v : Fin 2, objMap ((walkingBimoduleStringsι.{u} n).app (firstIndex n ⦋1⦌) ≫
      (walkingChains.{u} n).map (firstHom n α)) (stringsObj (firstIndex n ⦋1⦌) ⟨v⟩) =
        chainX (firstIndex n ⦋m⦌) ⟨α.toOrderHom v⟩ := fun v => objMap_chainX (firstHom n α) ⟨v⟩
  let b : ArrowClass ((walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋1⦌))
    (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) := bimoduleArrow n
  have h₁ := arrowMap_comp ((walkingBimoduleStrings.{u} n).map (firstHom n α))
    ((walkingBimoduleStringsι.{u} n).app (firstIndex n ⦋m⦌)) (objMap_stringsObj α 0 rfl)
    (objMap_stringsObj α 1 rfl) rfl rfl (hW 0) (hW 1) b
  have h₂ := arrowMap_comp ((walkingBimoduleStringsι.{u} n).app (firstIndex n ⦋1⦌))
    ((walkingChains.{u} n).map (firstHom n α)) rfl rfl (objMap_chainX (firstHom n α) ⟨0⟩)
    (objMap_chainX (firstHom n α) ⟨1⟩) (hC 0) (hC 1) b
  have h₃ := arrowMap_congr w (hW 0) (hW 1) (hC 0) (hC 1)
  refine h₁.symm.trans ((congrFun h₃ b).trans (h₂.trans (Eq.trans ?_ (arrowMap_chainArrow α))))
  exact congrArg _ ((stringsArrowEquiv.{u} (firstIndex n ⦋1⦌) ⟨0⟩ ⟨1⟩).apply_symm_apply _)

end HigherFusion.Condensation
