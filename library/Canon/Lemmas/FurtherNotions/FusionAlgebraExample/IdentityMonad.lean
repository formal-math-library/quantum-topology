/-
The identity monad as the algebra of a fusion category.
-/
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.Lemmas.FurtherTheory.FusionLoops.Fus.FusArrow
import Canon.Lemmas.HigherCat.FullyDualizablePart
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.LabelRetract
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.SplitArrow

/-!
# The identity monad as the algebra of a fusion category

* `FurtherNotions.FusionAlgebraExample.exists_composite_of_isFusionAlgebra`: if the identity monad is
  the algebra of a fusion category `Φ`, then a regular module of `Φ` composes with some bimodule
  category to the identity of the category of vector spaces.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion FurtherTheory.FusionLoops

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherNotions.FusionAlgebraExample

/-- The left adjoint followed by the right adjoint, in the walking adjunction. -/
def leftThenRight : FreeAdjunctionCell 2 0 where
  obj i := if i = 1 then 2 else 1
  obj_ne_zero i := by split_ifs <;> decide
  len _ i j _ := if i = j then (if i = 1 then 1 else 0) else 1
  map _ _ _ _ _ _ := OrderHom.id
  len_self r i := by fin_cases i <;> simp
  len_add r i j k h h' := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  map_refl _ _ _ _ _ := rfl
  map_trans _ _ _ _ _ _ _ _ _ := rfl
  map_fst r s h i j k hij hjk x y e := e
  map_snd r s h i j k hij hjk x y e := e
  first_pos r i j h hi := by fin_cases i <;> fin_cases j <;> simp_all
  map_first r s h i j hij x _ hx := hx
  last_pos r i j h hj := by fin_cases i <;> fin_cases j <;> simp_all
  map_last r s h i j hij x _ hx := hx

/-- The generating arrow of the walking monad. -/
def monadLetter : MonadModulesCell 1 0 where
  obj _ := 1
  obj_monotone := monotone_const
  len _ i j _ := j - i
  map _ _ _ _ _ _ := OrderHom.id
  len_add r i j k h h' := by
    have := Fin.le_def.1 h
    have := Fin.le_def.1 h'
    omega
  map_refl _ _ _ _ _ := rfl
  map_trans _ _ _ _ _ _ _ _ _ := rfl
  map_fst r s h i j k hij hjk x y e := e
  map_snd r s h i j k hij hjk x y e := e
  first_pos r i j h hi := absurd hi (by decide)
  map_first r s h i j hij x hi := absurd hi (by decide)
  last_pos r i j h _ hj := absurd hj (by decide)
  map_last r s h i j hij x _ hj := absurd hj (by decide)
  two_le r i j h hi := absurd hi (by decide)
  len_idle r i j h hi := absurd rfl hi

/-- The identity arrow of an object is its degenerate arrow. -/
theorem map_toZero_eq (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    (X.map (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌) x =
      objMap (homSpaceArrow X x x) (X.idHom x) := by
  have h : toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)) =
      (consFunctor 2).map ((SimplexCategory.σ 0, 𝟙 _) :
        (⦋1⦌, zeroIndex 2) ⟶ (⦋0⦌, zeroIndex 2)) ≫ toZero _ :=
    funext fun _ => Subsingleton.elim _ _
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))).symm
  rw [h, op_comp, Functor.map_comp]
  refine Eq.symm ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans ?_)
  exact SSet.yonedaEquiv_const _

/-- The values of the constant diagram at `x` are the degenerate images of `x`. -/
theorem evalAt_constDiagram {n : ℕ} {S X : NUpleSimplicialSpace.{0} n} (x : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (w : (S.obj K) _⦋0⦌) :
    (coherentNat.evalAt K w).app (op ⦋0⦌) (constDiagram S X x) =
      (X.map (toZero K.unop).op).app (op ⦋0⦌) x := by
  refine (coherentNat.evalAt_ofNatTrans _ K w).trans ?_
  change (SSet.stdSimplex.isTerminalObj₀.from (S.obj K) ≫
    SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) x)).app (op ⦋0⦌) w = _
  rw [SSet.comp_const]
  exact (SSet.yonedaEquiv_const _ :)

/-- If the identity monad on an object is the monad of an adjunction in `D`, then a triangle of `D`
has the left adjoint as first edge and a long edge whose image is an identity, up to paths. -/
theorem exists_triangle {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ C}
    {Left : CoherentMap adjunctionShape (D.obj (1 : ℕ)) → Prop} {u : (C.obj (1 : ℕ)).Obj}
    (h : IsMonadOfUnit ι Left (constDiagram monadShape (C.obj (1 : ℕ)) u)) :
    ∃ (a : CoherentMap adjunctionShape (D.obj (1 : ℕ)))
      (t : ((D.obj (1 : ℕ)).zeroSlice _⦋2⦌) _⦋0⦌), Left a ∧
      (SSet.π₀.mk (((D.obj (1 : ℕ)).zeroSlice.δ 2).app (op ⦋0⦌) t) :
        SSet.π₀ ((D.obj (1 : ℕ)).zeroSlice _⦋1⦌)) =
        SSet.π₀.mk (cellValue a (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))
            FreeAdjunctionCell.leftAdjoint) ∧
      (SSet.π₀.mk (objMap ((curryMap (ι.app (1 : ℕ))).app (op ⦋1⦌))
          (((D.obj (1 : ℕ)).zeroSlice.δ 1).app (op ⦋0⦌) t)) :
        SSet.π₀ ((C.obj (1 : ℕ)).zeroSlice _⦋1⦌)) =
        SSet.π₀.mk (objMap (homSpaceArrow (C.obj (1 : ℕ)) u u) ((C.obj (1 : ℕ)).idHom u)) := by
  obtain ⟨a, -, hl, hα⟩ := h
  let t : adjunctionCells.obj (op ((consFunctor 2).obj (⦋2⦌, zeroIndex 2))) := leftThenRight
  let w : (moduleCells {1}).obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) :=
    ⟨monadLetter, fun _ => rfl⟩
  refine ⟨a, cellValue a _ t, hl, ?_, ?_⟩
  · refine Eq.trans (coherentNat.π₀_mk_evalAt_map a _ t).symm ?_
    refine congrArg (fun w => SSet.π₀.mk (cellValue a _ w)) ?_
    refine FreeAdjunctionCell.ext_of_val ?_ ?_ fun r s h i j h' x y e => e
    · funext i
      fin_cases i <;> rfl
    · funext r i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · have e₁ := congrArg (SSet.mapπ₀ ((ι.app (1 : ℕ)).app (op ((consFunctor 2).obj
      (⦋1⦌, zeroIndex 2))))) (coherentNat.π₀_mk_evalAt_map a ((consFunctor 2).map
        ((SimplexCategory.δ 1, 𝟙 _) : ((⦋1⦌, zeroIndex 2) : SimplexCategory ×
          (Fin 2 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 2))).op t)
    have e₂ := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := monadShape)
      (G := C.obj (1 : ℕ)) (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) w)) hα
    refine e₁.symm.trans (Eq.trans (congrArg SSet.π₀.mk ?_) (e₂.symm.trans
      (congrArg SSet.π₀.mk (Eq.trans ?_ (map_toZero_eq (C.obj (1 : ℕ)) u)))))
    · refine Eq.trans ?_ ((congrArg (fun z => z.app (op ⦋0⦌)
        ((coherentNat.precomp monadToAdjunction (D.obj (1 : ℕ))).app (op ⦋0⦌) a))
        (coherentNat.postcomp_evalAt (ι.app (1 : ℕ)) _ w)).trans
          (congrArg (((ι.app (1 : ℕ)).app _).app (op ⦋0⦌)) (congrArg (fun z => z.app (op ⦋0⦌) a)
            (coherentNat.precomp_evalAt monadToAdjunction _ w)))).symm
      refine congrArg (fun v => ((ι.app (1 : ℕ)).app _).app (op ⦋0⦌) (cellValue a _ v)) ?_
      refine FreeAdjunctionCell.ext_of_val ?_ ?_ fun r s h i j h' x y e => e
      · funext i
        fin_cases i <;> rfl
      · funext r i j h
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    · exact evalAt_constDiagram (S := monadShape) u _ w

/-- When `C` has duals, the functor from the model of `Fus` to `C` reflects the isomorphisms of the
homotopy categories. -/
theorem reflectsIsomorphisms_toAmbient {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) (hC : IsFullyDualizableCategory C) :
    (hoCat.map ((E.incl ≫ E.partι).app (1 : ℕ))).ReflectsIsomorphisms := by
  obtain ⟨κ, hκ⟩ := E.isPart.2.2 C (𝟙 C) (IsFullyDualizablePart.isSubcategory_id hC)
  have := E.isPart.2.1.mono
  have hκ' : E.partι ≫ κ = 𝟙 _ := by
    rw [← cancel_mono E.partι, Category.assoc, hκ, Category.comp_id, Category.id_comp]
  have h₁ : hoCat.map (E.partι.app (1 : ℕ)) ⋙ hoCat.map (κ.app (1 : ℕ)) = 𝟭 _ := by
    rw [← hoCat.map_comp, ← NatTrans.comp_app, hκ', NatTrans.id_app, hoCat.map_id]
  have : (hoCat.map (E.partι.app (1 : ℕ)) ⋙ hoCat.map (κ.app (1 : ℕ))).ReflectsIsomorphisms := by
    rw [h₁]
    infer_instance
  have := reflectsIsomorphisms_of_comp (hoCat.map (E.partι.app (1 : ℕ)))
    (hoCat.map (κ.app (1 : ℕ)))
  have := reflectsIsomorphisms_hoCatMap (E.model_complete.2 (1 : ℕ)).1
    (E.isPart.2.1.2.1.2 (1 : ℕ)).1 (E.incl.app (1 : ℕ)) E.fullyFaithful
  rw [NatTrans.comp_app, hoCat.map_comp]
  infer_instance

/-- If the identity monad is the algebra of a fusion category `Φ`, then a regular module of `Φ`
composes with some bimodule category to the identity of the category of vector spaces. -/
theorem exists_composite_of_isFusionAlgebra {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {E : FusEmbedding C} (hC : IsFullyDualizableCategory C) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {u : (C.obj (1 : ℕ)).Obj}
    (h : E.IsFusionAlgebra Φ (constDiagram monadShape (C.obj (1 : ℕ)) u)) :
    ∃ (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ) (N : FinBimodCat ℂ Φ (FinTensorCat.vect ℂ))
      (Q : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)), IsRegularModule M ∧
      Nonempty (FinBimodCat.Composite M N Q) ∧
      Nonempty (Bicategory.Equivalence Q (FinBimodCat.regular (FinTensorCat.vect ℂ))) := by
  obtain ⟨a, t, ⟨M, hM, he⟩, h₁, h₂⟩ := exists_triangle h.2
  have := reflectsIsomorphisms_toAmbient E hC
  have e := (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
    (HigherFusion.isCompleteNFoldSegal_firstArrows E.pres.complete) _ _).1 he
  obtain ⟨N, Q, hc, hQ⟩ := exists_composite_of_isSplitMono E.pres M (isSplitMono_homMk
    ((E.incl ≫ E.partι).app (1 : ℕ)) ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) t u h₂
    (E.pres.one M) (e.symm.trans (congrArg (SSet.mapπ₀ (((E.toFus ≫ fusGamma.ι E.pres).app
      (1 : ℕ)).app (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))))) h₁).symm))
  exact ⟨M, N, Q, hM, hc, hQ⟩

end FurtherNotions.FusionAlgebraExample
