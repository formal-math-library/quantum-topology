import Canon.HigherFusion.Condensation.Proofs.FullSub.Hom
import Canon.Lemmas.HigherFusion.Condensation.Proofs.ChainPieces

/-!
# The condensation of a composite of bimodules onto their tensor product

In the walking chain on two edges the composite of the arrows `m_ij = g_j ∘ ν_ij ∘ f_i` for the two
edges condenses onto the one for the long edge. The condensation lies in the strings of bimodules,
the full part on the objects `X_j`.

## Main definitions

* `HigherFusion.Condensation.chainArrow α`: the arrow `m_ij`.
* `HigherFusion.Condensation.tensorCondensation n`: the condensation in the chain.
* `HigherFusion.Condensation.stringsCondensation n`: the condensation in the strings of bimodules.

## Main results

* `HigherFusion.Condensation.tensorCondensation_X` and
  `HigherFusion.Condensation.tensorCondensation_Y`: its source and its target.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n m : ℕ}

/-- The arrow `g_j ∘ ν_ij ∘ f_i : X_i ⟶ X_j` of the walking chain at `(m, 0, …, 0)`. -/
noncomputable def chainArrow (α : ⦋1⦌ ⟶ ⦋m⦌) {i j : Fin (m + 1)} (hi : α.toOrderHom 0 = i)
    (hj : α.toOrderHom 1 = j) : ArrowClass ((walkingChains.{u} n).obj (firstIndex n ⦋m⦌))
      (chainX (firstIndex n ⦋m⦌) ⟨i⟩) (chainX (firstIndex n ⦋m⦌) ⟨j⟩) :=
  arrowComp (isNFoldSegal_walkingChains (firstIndex n ⦋m⦌))
    (arrowComp (isNFoldSegal_walkingChains (firstIndex n ⦋m⦌))
      (chainProjection (firstIndex n ⦋m⦌) ⟨i⟩) (chainEdge α hi hj))
    (chainInclusion (firstIndex n ⦋m⦌) ⟨j⟩)

/-- The universal condensation of the composite of two bimodules onto their tensor product: in the
walking chain on two edges, the inner condensation of the middle condensation between the arrows
`ν₀₁ ∘ f₀` and `g₂ ∘ ν₁₂`. -/
noncomputable def tensorCondensation (n : ℕ) :
    SSet.π₀ (coherentNat (condensationShape.{u} n)
      (((walkingChains.{u} n).obj (firstIndex n ⦋2⦌)).homSpace (chainX _ ⟨0⟩) (chainX _ ⟨2⟩))) :=
  compositeCondensation (isFreeOn_walkingChainsUnit _).1 (chainCondensation _ ⟨1⟩)
    (objMap_chainCondensation_Y _ ⟨1⟩)
    (arrowComp (isNFoldSegal_walkingChains _) (chainProjection _ ⟨0⟩)
        (chainEdge (SimplexCategory.δ (2 : Fin 3)) (i := 0) (j := 1) rfl rfl))
    (arrowComp (isNFoldSegal_walkingChains _)
      (chainEdge (SimplexCategory.δ (0 : Fin 3)) (i := 1) (j := 2) rfl rfl)
      (chainInclusion _ ⟨2⟩))

/-- The universal condensation starts at the composite of the two bimodules. -/
theorem tensorCondensation_X (n : ℕ) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n))
        (objMap (condensationShapeUnit n) (condensationPresentationX n)))
          (tensorCondensation.{u} n) =
      arrowComp (isNFoldSegal_walkingChains _)
        (chainArrow (SimplexCategory.δ (2 : Fin 3)) (i := 0) (j := 1) rfl rfl)
        (chainArrow (SimplexCategory.δ (0 : Fin 3)) (i := 1) (j := 2) rfl rfl) := by
  refine (compositeCondensation_X _ _ (objMap_chainCondensation_X _ ⟨1⟩) _ _ _).trans ?_
  refine congrArg (arrowComp _ _) ?_
  exact (arrowComp_assoc _ _ _ _).symm

/-- The universal condensation ends at the tensor product. -/
theorem tensorCondensation_Y (n : ℕ) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n))
        (objMap (condensationShapeUnit n) (condensationPresentationY n)))
          (tensorCondensation.{u} n) =
      chainArrow (SimplexCategory.δ (1 : Fin 3)) (i := 0) (j := 2) rfl rfl := by
  refine (compositeCondensation_Y _ _ _ _ _).trans ((arrowComp_assoc _ _ _ _).symm.trans ?_)
  refine congrArg (fun t => arrowComp _ t (chainInclusion _ ⟨2⟩)) ?_
  exact (arrowComp_assoc _ _ _ _).trans (congrArg (arrowComp _ _) arrowComp_chainEdge)

/-- An isomorphism of targets is a bijection on the classes of functors. -/
theorem bijective_mapπ₀_postcomp_of_isIso {A S T : NUpleSimplicialSpace.{u} n} (f : S ⟶ T)
    [IsIso f] : Function.Bijective (SSet.mapπ₀ (coherentNat.postcomp A f)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨SSet.mapπ₀ (coherentNat.postcomp A (inv f)), fun c => ?_, fun c => ?_⟩ <;>
    rw [← SSet.mapπ₀_comp_apply, ← coherentNat.postcomp_comp] <;>
    simp [coherentNat.postcomp_id]

/-- The inclusion of the strings of bimodules in the chains is bijective on the classes of functors
to the spaces of arrows between the objects `X_j`. -/
theorem bijective_postcomp_stringsι (k : Fin (n + 1) → SimplexCategory)
    (A : NUpleSimplicialSpace.{u} n) (i j : ((vertexPoints.{u} n).obj k).Obj) :
    Function.Bijective (SSet.mapπ₀ (coherentNat.postcomp A
      (homSpaceMapOfEq ((walkingBimoduleStringsι.{u} n).app k) (x := stringsObj k i)
        (y := stringsObj k j) (x' := chainX k i) (y' := chainX k j) rfl rfl))) :=
  @bijective_mapπ₀_postcomp_of_isIso _ _ _ _ _ (isIso_homSpaceMap_fullSubι
    ((walkingChains.{u} n).obj k) (walkingChainsComponents k) (stringsObj k i) (stringsObj k j))

/-- The universal condensation as one in the strings of bimodules. -/
noncomputable def stringsCondensation (n : ℕ) : SSet.π₀ (coherentNat (condensationShape.{u} n)
    (((walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌)).homSpace
      (stringsObj _ ⟨0⟩) (stringsObj _ ⟨2⟩))) :=
  (Equiv.ofBijective _ (bijective_postcomp_stringsι (firstIndex n ⦋2⦌) _ ⟨0⟩ ⟨2⟩)).symm
    (tensorCondensation n)

/-- In the chain it is the universal condensation. -/
theorem postcomp_stringsCondensation (n : ℕ) :
    SSet.mapπ₀ (coherentNat.postcomp _ (homSpaceMapOfEq ((walkingBimoduleStringsι.{u} n).app
      (firstIndex n ⦋2⦌)) (x' := chainX _ ⟨0⟩) (y' := chainX _ ⟨2⟩) rfl rfl))
        (stringsCondensation n) = tensorCondensation n :=
  (Equiv.ofBijective _
    (bijective_postcomp_stringsι (firstIndex n ⦋2⦌) _ ⟨0⟩ ⟨2⟩)).apply_symm_apply _

end HigherFusion.Condensation
