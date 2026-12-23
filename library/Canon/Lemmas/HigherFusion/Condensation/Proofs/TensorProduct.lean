import Canon.Lemmas.HigherFusion.Condensation.Proofs.CondensateUniqueness
import Canon.Lemmas.HigherFusion.Condensation.Proofs.StringUniqueness
import Canon.Lemmas.HigherFusion.Condensation.Proofs.TensorUniqueness
import Canon.Lemmas.HigherFusion.Condensation.Proofs.TensorValues

/-!
# The composite of two bimodules is their tensor product

The arrow that underlies the composite of two bimodules is the condensate of the condensation monad
on the composite of their arrows.

## Main results

* `HigherFusion.Condensation.exists_isTensorMonad`: composition of bimodules is the tensor product.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- A condensation in a condensation complete category gives the condensates of its monad. -/
theorem isCondensateOf_precomp_iff {H : NUpleSimplicialSpace.{u} n} (hH : IsCompleteNFoldSegal H)
    (cH : IsCondensationComplete H) (ψ : SSet.π₀ (coherentNat (condensationShape.{u} n) H))
    (t : SSet.π₀ (H.obj (op (zeroIndex n)))) :
    IsCondensateOf (SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι n) H) ψ) t ↔
      t = SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (condensationShapeY n)) ψ := by
  refine ⟨fun ⟨ψ', h, ht⟩ => ?_, fun h => ⟨ψ, rfl, h.symm⟩⟩
  rw [← ht, (bijective_precomp_walkingCondensationMonadι hH cH).1 h]

/-- **The composite of two bimodules is their tensor product.** Let `F` be a composable string of
two bimodules `b₁`, `b₂` in a locally condensation complete category `C`, with the composite `b`.
There is exactly one condensation monad `ε` as in `IsTensorMonad`; it is a monad on the composite
of the arrows that underlie `b₁` and `b₂`, and an arrow is a condensate of it exactly when it is
equivalent to the arrow that underlies `b`. -/
theorem exists_isTensorMonad {C : NUpleSimplicialSpace.{u} (n + 1)} (hC : IsCompleteNFoldSegal C)
    (hloc : IsLocallyCondensationComplete C)
    (F : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌) ⟶ C)
    {b₁ b₂ b : walkingBimodules.{u} n ⟶ C}
    (hb₁ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ F = b₁)
    (hb₂ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ F = b₂)
    (hb : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (1 : Fin 3))) ≫ F = b)
    {x₀ x₁ x₂ : C.Obj} (h₀ : objMap b₁ (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) = x₀)
    (h₁ : objMap b₁ (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) = x₁)
    (h₁' : objMap b₂ (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) = x₁)
    (h₂ : objMap b₂ (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) = x₂)
    (h₀' : objMap b (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) = x₀)
    (h₂' : objMap b (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) = x₂) :
    ∃ ε : SSet.π₀ (coherentNat (walkingCondensationMonad.{u} n) (C.homSpace x₀ x₂)),
      (∀ ε', IsTensorMonad b₁ b₂ h₀ h₂ ε' ↔ ε' = ε) ∧
        SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (walkingMonadObj n)) ε =
          arrowComp hC.1 (arrowMap b₁ h₀ h₁ (bimoduleArrow n))
            (arrowMap b₂ h₁' h₂ (bimoduleArrow n)) ∧
        ∀ t, IsCondensateOf ε t ↔ t = arrowMap b h₀' h₂' (bimoduleArrow n) := by
  have hF₀ : objMap F (stringsObj _ ⟨0⟩) = x₀ := by
    rw [← h₀, ← hb₁]
    exact congrArg (objMap F) (objMap_stringsObj (SimplexCategory.δ (2 : Fin 3)) 0 rfl).symm
  have hF₂ : objMap F (stringsObj _ ⟨2⟩) = x₂ := by
    rw [← h₂, ← hb₂]
    exact congrArg (objMap F) (objMap_stringsObj (SimplexCategory.δ (0 : Fin 3)) 1 rfl).symm
  let ψ := SSet.mapπ₀ (coherentNat.postcomp _ (homSpaceMapOfEq F hF₀ hF₂)) (stringsCondensation n)
  obtain ⟨hX, hY⟩ := evalAt_stringsCondensation hC F hb₁ hb₂ hb h₀ h₁ h₁' h₂ h₀' h₂' hF₀ hF₂
  have hε : IsTensorMonad b₁ b₂ h₀ h₂
      (SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι n) _) ψ) := by
    intro K hK lK j G e₁ e₂
    refine (mapπ₀_precomp_postcomp _ _ _).symm.trans (congrArg _ ?_)
    refine (mapπ₀_postcomp_comp F j hF₀ hF₂ rfl rfl (congrArg (objMap j) hF₀)
      (congrArg (objMap j) hF₂) (stringsCondensation n)).symm.trans (Eq.trans ?_
        ((mapπ₀_postcomp_comp ((walkingBimoduleStringsι n).app _) G rfl rfl
          (objMap_chainX_eq e₁ 0 rfl h₀) (objMap_chainX_eq e₂ 1 rfl h₂)
          (objMap_chainX_eq e₁ 0 rfl h₀) (objMap_chainX_eq e₂ 1 rfl h₂)
          (stringsCondensation n)).trans (congrArg _ (postcomp_stringsCondensation n))))
    refine postcomp_eq_of_edges_eq hK lK ?_ ?_ _ _ _ _ _
    · rw [← Category.assoc, hb₁]
      exact e₁.symm
    · rw [← Category.assoc, hb₂]
      exact e₂.symm
  refine ⟨SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι n) _) ψ, fun ε' =>
    ⟨fun h => isTensorMonad_unique hC hloc F hb₁ hb₂ h₀ h₂ h hε, fun h => h ▸ hε⟩, ?_, fun t => ?_⟩
  · rw [← hX, ← SSet.mapπ₀_comp_apply, coherentNat.precomp_evalAt]
    rfl
  · rw [← hY]
    exact isCondensateOf_precomp_iff (isCompleteNFoldSegal_homSpace hC x₀ x₂) (hloc x₀ x₂) ψ t

end HigherFusion.Condensation
