import Canon.Lemmas.HigherFusion.Condensation.Proofs.BimoduleArrow

/-!
# The condensation that a string of two bimodules gives

A string of two composable bimodules carries the universal condensation to one of the composite of
the two underlying arrows onto the arrow that underlies the composite bimodule.

## Main definitions

* `HigherFusion.Condensation.stringsArrow α`: the arrow of an edge of a walking string of bimodules.

## Main results

* `HigherFusion.Condensation.evalAt_stringsCondensation`: the source and the target.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The value of a functor to a diagram is carried along by maps of the diagram. -/
theorem mapπ₀_evalAt_postcomp {A S T : NUpleSimplicialSpace.{u} n} (f : S ⟶ T) (x : A.Obj)
    (c : SSet.π₀ (coherentNat A S)) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) (SSet.mapπ₀ (coherentNat.postcomp A f) c) =
      SSet.mapπ₀ (f.app (op (zeroIndex n)))
        (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) c) := by
  rw [← SSet.mapπ₀_comp_apply, coherentNat.postcomp_evalAt, SSet.mapπ₀_comp_apply]

/-- The arrow of the edge `α` of a walking string of bimodules. -/
noncomputable def stringsArrow {m : ℕ} (α : ⦋1⦌ ⟶ ⦋m⦌) {i j : Fin (m + 1)}
    (hi : α.toOrderHom 0 = i) (hj : α.toOrderHom 1 = j) :
    ArrowClass ((walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋m⦌))
      (stringsObj (firstIndex n ⦋m⦌) ⟨i⟩) (stringsObj (firstIndex n ⦋m⦌) ⟨j⟩) :=
  arrowMap ((walkingBimoduleStrings.{u} n).map (firstHom n α)) (objMap_stringsObj α 0 hi)
    (objMap_stringsObj α 1 hj) (bimoduleArrow n)

/-- In the chain it is the arrow `m_ij`. -/
theorem arrowMap_stringsArrow {m : ℕ} (α : ⦋1⦌ ⟶ ⦋m⦌) {i j : Fin (m + 1)}
    (hi : α.toOrderHom 0 = i) (hj : α.toOrderHom 1 = j) :
    arrowMap ((walkingBimoduleStringsι.{u} n).app (firstIndex n ⦋m⦌))
        (a' := chainX (firstIndex n ⦋m⦌) ⟨i⟩) (b' := chainX (firstIndex n ⦋m⦌) ⟨j⟩) rfl rfl
        (stringsArrow α hi hj) = chainArrow α hi hj :=
  stringsArrowEquiv_arrowMap α hi hj

/-- The value of a class of functors is a composite when it is one after a functor that is injective
on classes of arrows. -/
theorem evalAt_eq_arrowComp_of_injective {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (f : X ⟶ Y)
    {a b c : X.Obj} {a' b' c' : Y.Obj} (ha : objMap f a = a') (hb : objMap f b = b')
    (hc : objMap f c = c') (hf : Function.Injective (arrowMap f ha hc)) (x : A.Obj)
    {κ : SSet.π₀ (coherentNat A (X.homSpace a c))} {κ' : SSet.π₀ (coherentNat A (Y.homSpace a' c'))}
    (hκ : SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq f ha hc)) κ = κ')
    {p : ArrowClass X a b} {q : ArrowClass X b c} {p' : ArrowClass Y a' b'}
    {q' : ArrowClass Y b' c'} (hp : arrowMap f ha hb p = p') (hq : arrowMap f hb hc q = q')
    (h : SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) κ' = arrowComp hY p' q') :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) κ = arrowComp hX p q := by
  refine hf ?_
  rw [arrowMap_arrowComp hX hY f ha hb hc, hp, hq, ← h, ← hκ, mapπ₀_evalAt_postcomp]
  rfl

/-- The condensation in the strings starts at the composite of the two short edges. -/
theorem stringsCondensation_X (n : ℕ) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (condensationShapeX n))
        (stringsCondensation.{u} n) =
      arrowComp (isCompleteNFoldSegal_walkingBimoduleStrings _).1
        (stringsArrow (SimplexCategory.δ (2 : Fin 3)) (i := 0) (j := 1) rfl rfl)
        (stringsArrow (SimplexCategory.δ (0 : Fin 3)) (i := 1) (j := 2) rfl rfl) :=
  evalAt_eq_arrowComp_of_injective _ (isNFoldSegal_walkingChains _)
    ((walkingBimoduleStringsι.{u} n).app (firstIndex n ⦋2⦌)) (a' := chainX (firstIndex n ⦋2⦌) ⟨0⟩)
    (b' := chainX (firstIndex n ⦋2⦌) ⟨1⟩) (c' := chainX (firstIndex n ⦋2⦌) ⟨2⟩) rfl rfl rfl
    (stringsArrowEquiv (firstIndex n ⦋2⦌) ⟨0⟩ ⟨2⟩).injective _ (postcomp_stringsCondensation n)
    (arrowMap_stringsArrow (SimplexCategory.δ (2 : Fin 3)) (i := 0) (j := 1) rfl rfl)
    (arrowMap_stringsArrow (SimplexCategory.δ (0 : Fin 3)) (i := 1) (j := 2) rfl rfl)
    (tensorCondensation_X n)

/-- The condensation in the strings ends at the long edge. -/
theorem stringsCondensation_Y (n : ℕ) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (condensationShapeY n))
        (stringsCondensation.{u} n) =
      stringsArrow (SimplexCategory.δ (1 : Fin 3)) (i := 0) (j := 2) rfl rfl := by
  refine (stringsArrowEquiv (firstIndex n ⦋2⦌) ⟨0⟩ ⟨2⟩).injective ?_
  refine Eq.trans ?_ (arrowMap_stringsArrow (SimplexCategory.δ (1 : Fin 3)) rfl rfl).symm
  refine (mapπ₀_evalAt_postcomp _ _ _).symm.trans ?_
  exact (congrArg _ (postcomp_stringsCondensation n)).trans (tensorCondensation_Y n)

variable {C : NUpleSimplicialSpace.{u} (n + 1)}

/-- A string carries the arrow of an edge to the arrow that underlies the bimodule of the edge. -/
theorem arrowMap_stringsArrow_edge {m : ℕ}
    (F : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋m⦌) ⟶ C) (α : ⦋1⦌ ⟶ ⦋m⦌)
    {i j : Fin (m + 1)} (hi : α.toOrderHom 0 = i) (hj : α.toOrderHom 1 = j)
    {b : walkingBimodules.{u} n ⟶ C}
    (hb : (walkingBimoduleStrings.{u} n).map (firstHom n α) ≫ F = b) {x y : C.Obj}
    (hx : objMap F (stringsObj (firstIndex n ⦋m⦌) ⟨i⟩) = x)
    (hy : objMap F (stringsObj (firstIndex n ⦋m⦌) ⟨j⟩) = y)
    (hx' : objMap b (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) = x)
    (hy' : objMap b (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) = y) :
    arrowMap F hx hy (stringsArrow α hi hj) = arrowMap b hx' hy' (bimoduleArrow n) := by
  subst hb
  exact (arrowMap_comp ((walkingBimoduleStrings.{u} n).map (firstHom n α)) F
    (objMap_stringsObj α 0 hi) (objMap_stringsObj α 1 hj) hx hy hx' hy' (bimoduleArrow n)).symm

/-- The values of the condensation in a string. -/
theorem evalAt_stringsCondensation (hC : IsCompleteNFoldSegal C)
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
    (h₂' : objMap b (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) = x₂)
    (hF₀ : objMap F (stringsObj _ ⟨0⟩) = x₀) (hF₂ : objMap F (stringsObj _ ⟨2⟩) = x₂) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (condensationShapeX n))
        (SSet.mapπ₀ (coherentNat.postcomp _ (homSpaceMapOfEq F hF₀ hF₂)) (stringsCondensation n)) =
      arrowComp hC.1 (arrowMap b₁ h₀ h₁ (bimoduleArrow n)) (arrowMap b₂ h₁' h₂ (bimoduleArrow n)) ∧
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (condensationShapeY n))
        (SSet.mapπ₀ (coherentNat.postcomp _ (homSpaceMapOfEq F hF₀ hF₂)) (stringsCondensation n)) =
      arrowMap b h₀' h₂' (bimoduleArrow n) := by
  have hF₁ : objMap F (stringsObj (firstIndex n ⦋2⦌) ⟨1⟩) = x₁ := by
    rw [← h₁, ← hb₁]
    exact congrArg (objMap F) (objMap_stringsObj (SimplexCategory.δ (2 : Fin 3)) 1 rfl).symm
  rw [mapπ₀_evalAt_postcomp, mapπ₀_evalAt_postcomp, stringsCondensation_X, stringsCondensation_Y]
  refine ⟨?_, ?_⟩
  · refine (arrowMap_arrowComp _ hC.1 F hF₀ hF₁ hF₂ _ _).trans (congrArg₂ (arrowComp hC.1) ?_ ?_)
    · exact arrowMap_stringsArrow_edge F _ rfl rfl hb₁ hF₀ hF₁ h₀ h₁
    · exact arrowMap_stringsArrow_edge F _ rfl rfl hb₂ hF₁ hF₂ h₁' h₂
  · exact arrowMap_stringsArrow_edge F _ rfl rfl hb hF₀ hF₂ h₀' h₂'

end HigherFusion.Condensation
