import Canon.Lemmas.HigherFusion.Condensation.Proofs.BimoduleArrow

/-!
# The objects among the strings of bimodules are the condensation monads

At a multi-index whose first entry is a point the walking string of bimodules is the walking
condensation monad, so the objects of the category of condensation monads and bimodules in `C` are
the condensation monads in `C`.

## Main results

* `HigherFusion.Condensation.exists_iso_walkingBimoduleStrings`: the string is the walking monad.
* `HigherFusion.Condensation.nonempty_iso_monadsAndBimodules`: the objects are the monads.
* `HigherFusion.Condensation.arrowMap_degenerate_bimoduleArrow`: the unit bimodule of a monad is the
  arrow of the monad.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- An isomorphism restricts to the full subobjects on corresponding components. -/
noncomputable def fullSubIso {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    {S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))} {T : Set (SSet.π₀ (Y.obj (op (zeroIndex n))))}
    (h : ∀ x : X.Obj, SSet.π₀.mk x ∈ S → SSet.π₀.mk (objMap e.hom x) ∈ T)
    (h' : ∀ y : Y.Obj, SSet.π₀.mk y ∈ T → SSet.π₀.mk (objMap e.inv y) ∈ S) :
    fullSub X S ≅ fullSub Y T where
  hom := fullSubMap e.hom h
  inv := fullSubMap e.inv h'
  hom_inv_id := by
    ext K L x
    exact Subtype.ext (congrArg (fun t => (t.app K).app L x.1) e.hom_inv_id)
  inv_hom_id := by
    ext K L x
    exact Subtype.ext (congrArg (fun t => (t.app K).app L x.1) e.inv_hom_id)

variable {k : Fin (n + 1) → SimplexCategory}

/-- When the first entry of `k` is a point there is one object `X_j`. -/
theorem subsingleton_vertexPoints_obj (hk : k 0 = ⦋0⦌) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) : Subsingleton ((((vertexPoints.{u} n).obj k).obj K).obj L) := by
  have : Subsingleton (Fin ((k 0).len + 1)) := by
    rw [hk]
    exact inferInstanceAs (Subsingleton (Fin 1))
  exact inferInstanceAs (Subsingleton (ULift.{u} (Fin ((k 0).len + 1))))

/-- When the first entry of `k` is a point, every simplex of the representable has constant first
entry. -/
theorem isIso_vertexFacesι (hk : k 0 = ⦋0⦌) : IsIso ((vertexFacesι.{u} n).app k) := by
  have h : firstConstantPresheaf.{u} k = ⊤ := by
    ext m f
    refine iff_of_true (fun i => ?_) trivial
    have : Subsingleton (Fin ((k 0).len + 1)) := by
      rw [hk]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _
  have : IsIso (firstConstantPresheaf.{u} k).ι := (Subfunctor.eq_top_iff_isIso _).1 h
  exact inferInstanceAs (IsIso (Functor.whiskerRight (firstConstantPresheaf.{u} k).ι _))

/-- When the first entry of `k` is a point, the walking chain is presented by one condensation. -/
theorem isIso_copy (hk : k 0 = ⦋0⦌) (j : ((vertexPoints.{u} n).obj k).Obj) :
    IsIso (lift (𝟙 (condensationPresentation.{u} (n + 1))) (constantAt j _) ≫
      (pushout.inr (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k) := by
  have h := (IsPushout.of_hasPushout (vertexFacesι.{u} n)
    (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k
  have := isIso_vertexFacesι.{u} hk
  have h₁ : IsIso ((pushout.inr (vertexFacesι.{u} n)
      (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k) := by
    rw [← h.inr_isoPushout_inv]
    infer_instance
  have h₂ : IsIso (lift (𝟙 (condensationPresentation.{u} (n + 1)))
      (constantAt j (condensationPresentation.{u} (n + 1)))) := by
    refine ⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_⟩
    ext K L x
    have := subsingleton_vertexPoints_obj.{u} hk K L
    exact Subsingleton.elim _ _
  exact IsIso.comp_isIso' h₂ h₁

/-- **At a point the walking string of bimodules is the walking condensation monad.** When the first
entry of the multi-index `k` is a point, the walking chain is the walking condensation, and the
walking string is its full subcategory on `X`. -/
theorem exists_iso_walkingBimoduleStrings (hk : k 0 = ⦋0⦌)
    (j : ((vertexPoints.{u} n).obj k).Obj) :
    ∃ (E : condensationShape.{u} (n + 1) ≅ (walkingChains.{u} n).obj k)
      (e : walkingCondensationMonad.{u} (n + 1) ≅ (walkingBimoduleStrings.{u} n).obj k),
      condensationShapeUnit (n + 1) ≫ E.hom = chainCondensation k j ∧
        e.hom ≫ (walkingBimoduleStringsι.{u} n).app k =
          walkingCondensationMonadι (n + 1) ≫ E.hom := by
  have hc := isIso_copy.{u} hk j
  let E : condensationShape.{u} (n + 1) ≅ (walkingChains.{u} n).obj k :=
    (freeReplacement (n + 1)).mapIso (@asIso _ _ _ _ _ hc)
  have hE : condensationShapeUnit (n + 1) ≫ E.hom = chainCondensation k j :=
    ((freeReplacementUnit (n + 1)).naturality _).symm.trans (Category.assoc _ _ _)
  have hX : objMap E.hom (condensationShapeX (n + 1)) = chainX k j :=
    (congrArg (objMap · (condensationPresentationX (n + 1))) hE).trans
      (objMap_chainCondensation_X k j)
  have h₁ (x : (condensationShape.{u} (n + 1)).Obj)
      (hx : SSet.π₀.mk x ∈ monadComponent (condensationShapeUnit (n + 1))) :
      SSet.π₀.mk (objMap E.hom x) ∈ walkingChainsComponents k := by
    have h := congrArg (SSet.mapπ₀ (E.hom.app (op (zeroIndex (n + 1)))))
      (Set.mem_singleton_iff.1 hx)
    exact ⟨j, (congrArg SSet.π₀.mk hX).symm.trans h.symm⟩
  have h₂ (y : ((walkingChains.{u} n).obj k).Obj) (hy : SSet.π₀.mk y ∈ walkingChainsComponents k) :
      SSet.π₀.mk (objMap E.inv y) ∈ monadComponent (condensationShapeUnit (n + 1)) := by
    obtain ⟨j', hj'⟩ := hy
    obtain rfl : j' = j := (subsingleton_vertexPoints_obj.{u} hk _ _).elim _ _
    have h := congrArg (SSet.mapπ₀ (E.inv.app (op (zeroIndex (n + 1))))) hj'
    refine Set.mem_singleton_iff.2 (h.symm.trans (congrArg SSet.π₀.mk ?_))
    exact (congrArg (objMap E.inv) hX).symm.trans
      (congrArg (objMap · (condensationShapeX (n + 1))) E.hom_inv_id)
  exact ⟨E, fullSubIso E h₁ h₂, hE, fullSubMap_comp_fullSubι _ h₁⟩

/-- **The objects of the category of monads and bimodules are the condensation monads.** When the
first entry of `k` is a point, the level `k` of the presentation of `Kar(C)` is the space of
condensation monads in `C`. -/
theorem nonempty_iso_monadsAndBimodules (hk : k 0 = ⦋0⦌) (C : NUpleSimplicialSpace.{u} (n + 1)) :
    Nonempty ((monadsAndBimodules C).obj (op k) ≅
      coherentNat (walkingCondensationMonad.{u} (n + 1)) C) := by
  obtain ⟨-, e, -⟩ := exists_iso_walkingBimoduleStrings.{u} hk
    ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  exact ⟨{
    hom := coherentNat.precomp e.hom C
    inv := coherentNat.precomp e.inv C
    hom_inv_id := (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (coherentNat.precomp · C) e.inv_hom_id).trans (coherentNat.precomp_id _ _))
    inv_hom_id := (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (coherentNat.precomp · C) e.hom_inv_id).trans (coherentNat.precomp_id _ _)) }⟩

/-- The map to the zero multi-index followed by a vertex is constant in the first entry. -/
theorem toZero_comp_firstVertex_one {m : ℕ} (i : Fin (m + 1)) :
    toZero (firstIndex n ⦋1⦌) ≫ firstVertex n (a := ⦋m⦌) i =
      firstHom n (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) := by
  funext j
  induction j using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The arrow of the degenerate edge on an object `Y_i` of a walking chain is its identity. -/
theorem chainEdge_const {m : ℕ} (i : Fin (m + 1)) :
    chainEdge (n := n) (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) rfl rfl =
      SSet.π₀.mk (((walkingChains.{u} n).obj (firstIndex n ⦋m⦌)).idHom
        (chainY (firstIndex n ⦋m⦌) ⟨i⟩)) := by
  have hp : (((walkingChains.{u} n).obj (firstIndex n ⦋m⦌)).map (toZero (firstIndex n ⦋1⦌)).op).app
      (op ⦋0⦌) (chainY (firstIndex n ⦋m⦌) ⟨i⟩) =
        chainEdgePoint (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) := by
    refine (congrArg _ (objMap_chainCells (firstVertex n (a := ⦋m⦌) i)).symm).trans ?_
    refine (congrArg (fun t => t.app (op ⦋0⦌) ⟨firstVertex n (a := ⦋m⦌) i⟩)
      (((chainCells.{u} n).app (firstIndex n ⦋m⦌)).naturality
        (toZero (firstIndex n ⦋1⦌)).op)).symm.trans ?_
    exact congrArg (fun w => (((chainCells.{u} n).app (firstIndex n ⦋m⦌)).app
      (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) ⟨w⟩) (toZero_comp_firstVertex_one i)
  have h₀ := map_firstVertex_chainEdgePoint (n := n) (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) 0 rfl
  have h₁ := map_firstVertex_chainEdgePoint (n := n) (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) 1 rfl
  refine (edgeClass_congr hp.symm h₀ h₁ (hp ▸ h₀) (hp ▸ h₁)).trans (congrArg SSet.π₀.mk ?_)
  rw [← objMap_homTo_identity]
  exact congrArg (objMap _) (strictArrow_toZero _ _ _)

/-- **The unit bimodule of a condensation monad is its own arrow.** The degeneracy carries the arrow
`m` that underlies the walking bimodule to the arrow `e = g ∘ f` of the walking monad. -/
theorem arrowMap_degenerate_bimoduleArrow (n : ℕ) :
    stringsArrowEquiv.{u} (firstIndex n ⦋0⦌) ⟨0⟩ ⟨0⟩
        (arrowMap
          ((walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
          (objMap_stringsObj _ 0 rfl) (objMap_stringsObj _ 1 rfl) (bimoduleArrow n)) =
      arrowComp (isNFoldSegal_walkingChains (firstIndex n ⦋0⦌)) (chainProjection _ ⟨0⟩)
        (chainInclusion _ ⟨0⟩) := by
  have h := isNFoldSegal_walkingChains.{u} (firstIndex n ⦋0⦌)
  refine (stringsArrowEquiv_arrowMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) rfl rfl).trans ?_
  exact congrArg (fun p => arrowComp h p (chainInclusion _ ⟨0⟩))
    ((congrArg (arrowComp h (chainProjection _ ⟨0⟩)) (chainEdge_const 0)).trans (arrowComp_id h _))

end HigherFusion.Condensation
