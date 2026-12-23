/-
Invertible values of equivalent symmetric monoidal functors.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.EvaluationArrows
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceFst
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Invertible values of equivalent symmetric monoidal functors

Let `B` be a functor from Segal's category whose underlying value is a complete 2-fold Segal
space.  An equivalence between two symmetric monoidal functors `W` and `Z` to `B` has invertible
components at all objects, so `Z` takes an invertible value at a 1-morphism as soon as `W` does.

## Main statements

* `HigherCat.symmMonoidalFun.exists_invertible_component_of_isEquivalentObj`: the component of
  an equivalence.
* `HigherCat.symmMonoidalFun.isInvertible_evalAt_of_isEquivalentObj`: equivalent functors have
  invertible values at the same 1-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {m : ℕ} (X : NUpleSimplicialSpace.{u} (m + 1)) (x y z : X.Obj)

/-- The cell of multi-index `(2, k)` under a composition witness. -/
noncomputable def compSpaceFst (k : Fin m → SimplexCategory) :
    (X.compSpace x y z).obj (op k) ⟶ X.obj (op ((consFunctor m).obj (⦋2⦌, k))) :=
  hoPullback.fst _ _

/-- The first arrow of a composition witness lies under the face `2`. -/
theorem compFirst_comp_homSpaceFst (k : Fin m → SimplexCategory) :
    (X.compFirst x y z).app (op k) ≫ X.homSpaceFst x y k =
      X.compSpaceFst x y z k ≫ X.map ((consFunctor m).map ((SimplexCategory.δ 2, 𝟙 k) :
        ((⦋1⦌, k) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋2⦌, k))).op := by
  dsimp only [compFirst, hoPullbackFunctor.map, homSpaceFst]
  exact hoPullback.map_fst _ _ _ _ _

/-- The second arrow of a composition witness lies under the face `0`. -/
theorem compSecond_comp_homSpaceFst (k : Fin m → SimplexCategory) :
    (X.compSecond x y z).app (op k) ≫ X.homSpaceFst y z k =
      X.compSpaceFst x y z k ≫ X.map ((consFunctor m).map ((SimplexCategory.δ 0, 𝟙 k) :
        ((⦋1⦌, k) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋2⦌, k))).op := by
  dsimp only [compSecond, hoPullbackFunctor.map, homSpaceFst]
  exact hoPullback.map_fst _ _ _ _ _

/-- The composite arrow of a composition witness lies under the face `1`. -/
theorem compComposite_comp_homSpaceFst (k : Fin m → SimplexCategory) :
    (X.compComposite x y z).app (op k) ≫ X.homSpaceFst x z k =
      X.compSpaceFst x y z k ≫ X.map ((consFunctor m).map ((SimplexCategory.δ 1, 𝟙 k) :
        ((⦋1⦌, k) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋2⦌, k))).op := by
  dsimp only [compComposite, hoPullbackFunctor.map, homSpaceFst]
  exact hoPullback.map_fst _ _ _ _ _

/-- The multi-indices `(a, 0)`. -/
abbrev oneLine : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory) :=
  Prod.sectL SimplexCategory (zeroIndex 1) ⋙ consFunctor 1

/-- The multi-indices `(1, a)`. -/
abbrev twoLine : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory) :=
  Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0 ⋙
    Prod.sectR (⦋1⦌ : SimplexCategory) _ ⋙ consFunctor 1

/-- The morphism between the multi-index `(1, 0)` as an index of the second line and as one of
the first. -/
abbrev twoToOne : twoLine.obj ⦋0⦌ ⟶ oneLine.obj ⦋1⦌ :=
  (consFunctor 1).map ((𝟙 ⦋1⦌, toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :
    ((⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0)) :
      SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 1))

variable (Y : NUpleSimplicialSpace.{u} (1 + 1)) (x y : Y.Obj)

/-- The cell of multi-index `(1, 1)` under an arrow between two arrows. -/
noncomputable def twoCellFst (b b' : (Y.homSpace x y).Obj) :
    ((Y.homSpace x y).homSpace b b').obj (op (zeroIndex 0)) ⟶ Y.obj (op (twoLine.obj ⦋1⦌)) :=
  (Y.homSpace x y).homSpaceFst b b' _ ≫ Y.homSpaceFst x y _

/-- The cell of multi-index `(1, 2)` under a composition witness of two arrows between arrows. -/
noncomputable def twoCompFst (b b' b'' : (Y.homSpace x y).Obj) :
    ((Y.homSpace x y).compSpace b b' b'').obj (op (zeroIndex 0)) ⟶
      Y.obj (op (twoLine.obj ⦋2⦌)) :=
  (Y.homSpace x y).compSpaceFst b b' b'' _ ≫ Y.homSpaceFst x y _

variable {x y} (b b' b'' : (Y.homSpace x y).Obj)

/-- The first arrow of a witness between arrows lies under the face `2`. -/
theorem twoCellFst_compFirst (s : ((Y.homSpace x y).compSpace b b' b'').Obj) :
    (Y.twoCellFst x y b b').app (op ⦋0⦌) (objMap ((Y.homSpace x y).compFirst b b' b'') s) =
      (Y.map (twoLine.map (SimplexCategory.δ 2)).op).app (op ⦋0⦌)
        ((Y.twoCompFst x y b b' b'').app (op ⦋0⦌) s) :=
  (congrArg ((Y.homSpaceFst x y ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌))
    (congrArg (fun φ => φ.app (op ⦋0⦌) s)
      ((Y.homSpace x y).compFirst_comp_homSpaceFst b b' b'' (zeroIndex 0)))).trans
    (Y.homSpaceFst_map x y ((consFunctor 0).map ((SimplexCategory.δ 2, 𝟙 (zeroIndex 0)) :
      ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 0)))
      (((Y.homSpace x y).compSpaceFst b b' b'' _).app (op ⦋0⦌) s))

/-- The second arrow of a witness between arrows lies under the face `0`. -/
theorem twoCellFst_compSecond (s : ((Y.homSpace x y).compSpace b b' b'').Obj) :
    (Y.twoCellFst x y b' b'').app (op ⦋0⦌) (objMap ((Y.homSpace x y).compSecond b b' b'') s) =
      (Y.map (twoLine.map (SimplexCategory.δ 0)).op).app (op ⦋0⦌)
        ((Y.twoCompFst x y b b' b'').app (op ⦋0⦌) s) :=
  (congrArg ((Y.homSpaceFst x y ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌))
    (congrArg (fun φ => φ.app (op ⦋0⦌) s)
      ((Y.homSpace x y).compSecond_comp_homSpaceFst b b' b'' (zeroIndex 0)))).trans
    (Y.homSpaceFst_map x y ((consFunctor 0).map ((SimplexCategory.δ 0, 𝟙 (zeroIndex 0)) :
      ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 0)))
      (((Y.homSpace x y).compSpaceFst b b' b'' _).app (op ⦋0⦌) s))

/-- The composite arrow of a witness between arrows lies under the face `1`. -/
theorem twoCellFst_compComposite (s : ((Y.homSpace x y).compSpace b b' b'').Obj) :
    (Y.twoCellFst x y b b'').app (op ⦋0⦌) (objMap ((Y.homSpace x y).compComposite b b' b'') s) =
      (Y.map (twoLine.map (SimplexCategory.δ 1)).op).app (op ⦋0⦌)
        ((Y.twoCompFst x y b b' b'').app (op ⦋0⦌) s) :=
  (congrArg ((Y.homSpaceFst x y ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌))
    (congrArg (fun φ => φ.app (op ⦋0⦌) s)
      ((Y.homSpace x y).compComposite_comp_homSpaceFst b b' b'' (zeroIndex 0)))).trans
    (Y.homSpaceFst_map x y ((consFunctor 0).map ((SimplexCategory.δ 1, 𝟙 (zeroIndex 0)) :
      ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 0)))
      (((Y.homSpace x y).compSpaceFst b b' b'' _).app (op ⦋0⦌) s))

/-- The cell under the identity of an arrow is its degenerate image. -/
theorem twoCellFst_idHom :
    (Y.twoCellFst x y b b).app (op ⦋0⦌) ((Y.homSpace x y).idHom b) =
      (Y.map (twoLine.map (SimplexCategory.σ 0)).op).app (op ⦋0⦌)
        ((Y.map twoToOne.op).app (op ⦋0⦌) ((Y.homSpaceFst x y (zeroIndex 1)).app (op ⦋0⦌) b)) := by
  exact (congrArg ((Y.homSpaceFst x y _).app (op ⦋0⦌))
      ((Y.homSpace x y).homSpaceFst_idHom b)).trans
    ((Y.homSpaceFst_map x y _ _).trans (congrArg _ (Y.homSpaceFst_map x y _ _)))

/-- The source of the cell under an arrow between arrows is joined to the degenerate image of
the source arrow. -/
theorem π₀_mk_source_twoCellFst
    (w : ((Y.homSpace x y).homSpace b b').Obj) :
    SSet.π₀.mk ((Y.map (twoLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌)
        ((Y.twoCellFst x y b b').app (op ⦋0⦌) w)) =
      SSet.π₀.mk ((Y.map twoToOne.op).app (op ⦋0⦌)
        ((Y.homSpaceFst x y (zeroIndex 1)).app (op ⦋0⦌) b)) := by
  have h := congrArg (SSet.mapπ₀ (Y.homSpaceFst x y _))
    ((Y.homSpace x y).π₀_mk_source_homSpaceFst b b' _ w)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact (congrArg SSet.π₀.mk (Y.homSpaceFst_map x y ((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0)))
      _).symm).trans (h.trans (congrArg SSet.π₀.mk
        (Y.homSpaceFst_map x y (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) b)))

/-- The target of the cell under an arrow between arrows is joined to the degenerate image of
the target arrow. -/
theorem π₀_mk_target_twoCellFst
    (w : ((Y.homSpace x y).homSpace b b').Obj) :
    SSet.π₀.mk ((Y.map (twoLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op).app (op ⦋0⦌)
        ((Y.twoCellFst x y b b').app (op ⦋0⦌) w)) =
      SSet.π₀.mk ((Y.map twoToOne.op).app (op ⦋0⦌)
        ((Y.homSpaceFst x y (zeroIndex 1)).app (op ⦋0⦌) b')) := by
  have h := congrArg (SSet.mapπ₀ (Y.homSpaceFst x y _))
    ((Y.homSpace x y).π₀_mk_target_homSpaceFst b b' _ w)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact (congrArg SSet.π₀.mk (Y.homSpaceFst_map x y ((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0)))
      _).symm).trans (h.trans (congrArg SSet.π₀.mk
        (Y.homSpaceFst_map x y (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) b')))

end NUpleSimplicialSpace

namespace symmMonoidalFun

open NUpleSimplicialSpace

/-- Classes of points of a 0-uple space are equal only if the points lie in one component. -/
theorem π₀_mk_eq_of_quot_eq {Y : NUpleSimplicialSpace.{u} 0} {a b : Y.Obj}
    (h : Quot.mk (IsEquivalentObj Y) a = Quot.mk _ b) :
    SSet.π₀.mk a = SSet.π₀.mk b :=
  congrArg (Quot.lift (fun c : Y.Obj => SSet.π₀.mk c) fun _ _ e => e) h

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}

/-- The restriction of the underlying value along the first line is a Segal space. -/
theorem isSegalSpace_oneLine (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ))) :
    IsSegalSpace (oneLine.op ⋙ B.obj (1 : ℕ)) := by
  have h := hB.1.1 0 (zeroIndex (1 + 1))
  rwa [slice_first_eq_zeroSlice] at h

/-- The restriction of the underlying value along the second line is a complete Segal space. -/
theorem isCompleteSegalSpace_twoLine (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ))) :
    IsCompleteSegalSpace (twoLine.op ⋙ B.obj (1 : ℕ)) := by
  have e : twoLine = sliceFunctor 1 (zeroAfter 1 fun _ => ⦋1⦌) := by
    refine Functor.pi_ext _ _ fun i => ?_
    fin_cases i <;> rfl
  rw [e]
  exact hB.2.2 1 _

/-- A point joined to an image has the value of the image. -/
theorem π₀_mk_evalDegenerate_congr {k k' : (Fin (1 + 1) → SimplexCategory)ᵒᵖ}
    {l : Fin (1 + 1) → SimplexCategory} (q : (A.obj (1 : ℕ)).Obj) (f : k ⟶ k')
    (c : l ⟶ k'.unop) {s : ((symmMonoidalFun A B).obj k') _⦋0⦌}
    {r : ((symmMonoidalFun A B).obj k) _⦋0⦌}
    (h : SSet.π₀.mk s = SSet.π₀.mk (((symmMonoidalFun A B).map f).app (op ⦋0⦌) r)) :
    SSet.π₀.mk ((evalDegenerate B q c).app (op ⦋0⦌) s) =
      SSet.π₀.mk ((evalDegenerate B q (c ≫ f.unop)).app (op ⦋0⦌) r) := by
  have h' := congrArg (SSet.mapπ₀ (evalDegenerate B q c)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  exact h'.trans (congrArg SSet.π₀.mk (evalDegenerate_map B f q c r))

/-- An arrow between two arrows from `W` to `Z` with inverses on both sides has invertible
values at degenerate cells. -/
theorem isInvertible_evalDegenerate_twoCellFst (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    {W Z : (symmMonoidalFun A B).Obj} (q : (A.obj (1 : ℕ)).Obj)
    {a a' : ((symmMonoidalFun A B).homSpace W Z).Obj}
    (w : (((symmMonoidalFun A B).homSpace W Z).homSpace a a').Obj)
    {t : (((symmMonoidalFun A B).homSpace W Z).compSpace a a' a).Obj}
    {t' : (((symmMonoidalFun A B).homSpace W Z).compSpace a' a a').Obj}
    (h₁ : Quot.mk (IsEquivalentObj (((symmMonoidalFun A B).homSpace W Z).homSpace a a'))
      (objMap (((symmMonoidalFun A B).homSpace W Z).compFirst a a' a) t) = Quot.mk _ w)
    (h₃ : Quot.mk (IsEquivalentObj (((symmMonoidalFun A B).homSpace W Z).homSpace a a))
      (objMap (((symmMonoidalFun A B).homSpace W Z).compComposite a a' a) t) =
        Quot.mk _ (((symmMonoidalFun A B).homSpace W Z).idHom a))
    (h₂' : Quot.mk (IsEquivalentObj (((symmMonoidalFun A B).homSpace W Z).homSpace a a'))
      (objMap (((symmMonoidalFun A B).homSpace W Z).compSecond a' a a') t') = Quot.mk _ w)
    (h₃' : Quot.mk (IsEquivalentObj (((symmMonoidalFun A B).homSpace W Z).homSpace a' a'))
      (objMap (((symmMonoidalFun A B).homSpace W Z).compComposite a' a a') t') =
        Quot.mk _ (((symmMonoidalFun A B).homSpace W Z).idHom a')) :
    IsInvertible (twoLine.op ⋙ B.obj (1 : ℕ))
      ((evalDegenerate B q (𝟙 (twoLine.obj ⦋1⦌))).app (op ⦋0⦌)
        (((symmMonoidalFun A B).twoCellFst W Z a a').app (op ⦋0⦌) w)) := by
  have cls : ∀ (b b' : ((symmMonoidalFun A B).homSpace W Z).Obj)
      {r r' : (((symmMonoidalFun A B).homSpace W Z).homSpace b b').Obj},
      Quot.mk (IsEquivalentObj _) r = Quot.mk _ r' →
        SSet.π₀.mk (((symmMonoidalFun A B).twoCellFst W Z b b').app (op ⦋0⦌) r) =
          SSet.π₀.mk (((symmMonoidalFun A B).twoCellFst W Z b b').app (op ⦋0⦌) r') := by
    intro b b' r r' hr
    have := congrArg (SSet.mapπ₀ ((symmMonoidalFun A B).twoCellFst W Z b b'))
      (π₀_mk_eq_of_quot_eq hr)
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  refine isInvertible_evalDegenerate B twoLine (isCompleteSegalSpace_twoLine hB).1 q _
    (((symmMonoidalFun A B).twoCompFst W Z a a' a).app (op ⦋0⦌) t)
    (((symmMonoidalFun A B).twoCompFst W Z a' a a').app (op ⦋0⦌) t') twoToOne twoToOne
    (((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 1)).app (op ⦋0⦌) a)
    (((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 1)).app (op ⦋0⦌) a') ?_ ?_ ?_ ?_
  · have h := (cls a a' h₁).symm
    rw [twoCellFst_compFirst] at h
    exact ((π₀_mk_evalDegenerate_congr q _ (𝟙 _) h).trans (congrArg (fun c => SSet.π₀.mk
      ((evalDegenerate B q c).app (op ⦋0⦌) _)) (Category.id_comp _))).symm
  · have h := (cls a a h₃).symm
    rw [twoCellFst_compComposite, twoCellFst_idHom] at h
    refine (((π₀_mk_evalDegenerate_congr q _ (𝟙 _) h).trans (congrArg (fun c => SSet.π₀.mk
      ((evalDegenerate B q c).app (op ⦋0⦌) _)) (Category.id_comp _))).symm).trans ?_
    refine congrArg SSet.π₀.mk ?_
    exact evalDegenerate_map B _ q _ _
  · have h := (cls a a' h₂').symm
    rw [twoCellFst_compSecond] at h
    exact ((π₀_mk_evalDegenerate_congr q _ (𝟙 _) h).trans (congrArg (fun c => SSet.π₀.mk
      ((evalDegenerate B q c).app (op ⦋0⦌) _)) (Category.id_comp _))).symm
  · have h := (cls a' a' h₃').symm
    rw [twoCellFst_compComposite, twoCellFst_idHom] at h
    refine (((π₀_mk_evalDegenerate_congr q _ (𝟙 _) h).trans (congrArg (fun c => SSet.π₀.mk
      ((evalDegenerate B q c).app (op ⦋0⦌) _)) (Category.id_comp _))).symm).trans ?_
    refine congrArg SSet.π₀.mk ?_
    exact evalDegenerate_map B _ q _ _

/-- Equivalent arrows between two functors have values in one component at degenerate cells. -/
theorem π₀_mk_evalDegenerate_eq_of_isEquivalentObj (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    {W Z : (symmMonoidalFun A B).Obj} (q : (A.obj (1 : ℕ)).Obj)
    {a a' : ((symmMonoidalFun A B).homSpace W Z).Obj}
    (h : IsEquivalentObj ((symmMonoidalFun A B).homSpace W Z) a a') :
    SSet.π₀.mk ((evalDegenerate B q (𝟙 (oneLine.obj ⦋1⦌))).app (op ⦋0⦌)
        (((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 1)).app (op ⦋0⦌) a)) =
      SSet.π₀.mk ((evalDegenerate B q (𝟙 (oneLine.obj ⦋1⦌))).app (op ⦋0⦌)
        (((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 1)).app (op ⦋0⦌) a')) := by
  obtain ⟨u, v, ⟨t, h₁, -, h₃⟩, ⟨t', -, h₂', h₃'⟩⟩ := h
  obtain ⟨w, rfl⟩ := Quot.exists_rep u
  let θ := ((symmMonoidalFun A B).twoCellFst W Z a a').app (op ⦋0⦌) w
  have hends := π₀_mk_edgeSource_eq_edgeTarget (isCompleteSegalSpace_twoLine hB)
    (isInvertible_evalDegenerate_twoCellFst hB q w h₁ h₃ h₂' h₃')
  have hend : ∀ (j : Fin 2) (b : ((symmMonoidalFun A B).homSpace W Z).Obj),
      SSet.π₀.mk (((symmMonoidalFun A B).map
          (twoLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) θ) =
        SSet.π₀.mk (((symmMonoidalFun A B).map twoToOne.op).app (op ⦋0⦌)
          (((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 1)).app (op ⦋0⦌) b)) →
      SSet.π₀.mk (((B.obj (1 : ℕ)).map
          (twoLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌)
            ((evalDegenerate B q (𝟙 (twoLine.obj ⦋1⦌))).app (op ⦋0⦌) θ)) =
        SSet.π₀.mk ((evalDegenerate B q twoToOne).app (op ⦋0⦌)
          (((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 1)).app (op ⦋0⦌) b)) := by
    intro j b hb
    refine (π₀_mk_map_evalDegenerate B _ q (𝟙 _) θ).trans ?_
    have h := π₀_mk_evalDegenerate_congr q _ (𝟙 (twoLine.obj ⦋0⦌)) hb
    rw [evalDegenerate_map, Quiver.Hom.unop_op, Category.id_comp] at h
    rw [Quiver.Hom.unop_op, Category.id_comp] at h
    rwa [Category.comp_id]
  have key := (hend 0 a ((symmMonoidalFun A B).π₀_mk_source_twoCellFst a a' w)).symm.trans
    (hends.trans (hend 1 a' ((symmMonoidalFun A B).π₀_mk_target_twoCellFst a a' w)))
  let g : oneLine.obj ⦋1⦌ ⟶ twoLine.obj ⦋0⦌ :=
    (consFunctor 1).map ((𝟙 ⦋1⦌, fun _ => SimplexCategory.const _ _ 0) :
      ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋1⦌, (consFunctor 0).obj (⦋0⦌, zeroIndex 0)))
  have hg : g ≫ twoToOne = 𝟙 _ := by
    refine ((consFunctor 1).map_comp _ _).symm.trans ?_
    refine Eq.trans (congrArg _ ?_) ((consFunctor 1).map_id _)
    exact Prod.ext (Category.id_comp _) (hom_zeroIndex_ext _ _)
  have key' := congrArg (SSet.mapπ₀ ((B.obj (1 : ℕ)).map g.op)) key
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at key'
  have h := ((π₀_mk_map_evalDegenerate B g q twoToOne _).symm.trans key').trans
    (π₀_mk_map_evalDegenerate B g q twoToOne _)
  exact (congrArg (fun c => SSet.π₀.mk ((evalDegenerate B q c).app (op ⦋0⦌) _)) hg.symm).trans
    (h.trans (congrArg (fun c => SSet.π₀.mk ((evalDegenerate B q c).app (op ⦋0⦌) _)) hg))

/-- An equivalence between two functors has a component, a cell of multi-index `(1, 0)` with
ends joined to the two functors whose values at degenerate cells are invertible. -/
theorem exists_invertible_component_of_isEquivalentObj
    (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ))) {W Z : (symmMonoidalFun A B).Obj}
    (h : IsEquivalentObj (symmMonoidalFun A B) W Z) :
    ∃ η : ((symmMonoidalFun A B).obj (op (oneLine.obj ⦋1⦌))) _⦋0⦌,
      (∀ q : (A.obj (1 : ℕ)).Obj, IsInvertible (oneLine.op ⋙ B.obj (1 : ℕ))
          ((evalDegenerate B q (𝟙 (oneLine.obj ⦋1⦌))).app (op ⦋0⦌) η)) ∧
        SSet.π₀.mk (((symmMonoidalFun A B).map
            (oneLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) η) =
          SSet.π₀.mk (((symmMonoidalFun A B).map (toZero (oneLine.obj ⦋0⦌)).op).app (op ⦋0⦌) W) ∧
        SSet.π₀.mk (((symmMonoidalFun A B).map
            (oneLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op).app (op ⦋0⦌) η) =
          SSet.π₀.mk
            (((symmMonoidalFun A B).map (toZero (oneLine.obj ⦋0⦌)).op).app (op ⦋0⦌) Z) := by
  obtain ⟨u, v, ⟨t, h₁, -, h₃⟩, ⟨t', -, h₂', h₃'⟩⟩ := h
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  refine ⟨((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 1)).app (op ⦋0⦌) a, fun q => ?_,
    (symmMonoidalFun A B).π₀_mk_source_homSpaceFst W Z _ a,
    (symmMonoidalFun A B).π₀_mk_target_homSpaceFst W Z _ a⟩
  have cls : ∀ (x y : (symmMonoidalFun A B).Obj)
      {r r' : ((symmMonoidalFun A B).homSpace x y).Obj},
      Quot.mk (IsEquivalentObj _) r = Quot.mk _ r' →
        SSet.π₀.mk ((evalDegenerate B q (𝟙 (oneLine.obj ⦋1⦌))).app (op ⦋0⦌)
            (((symmMonoidalFun A B).homSpaceFst x y (zeroIndex 1)).app (op ⦋0⦌) r)) =
          SSet.π₀.mk ((evalDegenerate B q (𝟙 (oneLine.obj ⦋1⦌))).app (op ⦋0⦌)
            (((symmMonoidalFun A B).homSpaceFst x y (zeroIndex 1)).app (op ⦋0⦌) r')) :=
    fun x y _ _ hr => congrArg (Quot.lift (fun c => SSet.π₀.mk
      ((evalDegenerate B q (𝟙 (oneLine.obj ⦋1⦌))).app (op ⦋0⦌)
        (((symmMonoidalFun A B).homSpaceFst x y (zeroIndex 1)).app (op ⦋0⦌) c)))
      fun _ _ e => π₀_mk_evalDegenerate_eq_of_isEquivalentObj hB q e) hr
  refine isInvertible_evalDegenerate B oneLine (isSegalSpace_oneLine hB) q _
    (((symmMonoidalFun A B).compSpaceFst W Z W (zeroIndex 1)).app (op ⦋0⦌) t)
    (((symmMonoidalFun A B).compSpaceFst Z W Z (zeroIndex 1)).app (op ⦋0⦌) t')
    (toZero (oneLine.obj ⦋0⦌)) (toZero (oneLine.obj ⦋0⦌)) W Z ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ (cls W Z h₁)
    refine congrArg SSet.π₀.mk ?_
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) t)
      ((symmMonoidalFun A B).compFirst_comp_homSpaceFst W Z W (zeroIndex 1))
    refine Eq.trans ?_ (congrArg ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌)) e).symm
    refine ((evalDegenerate_map B _ q _ _).trans ?_).symm
    exact congrArg (fun c => (evalDegenerate B q c).app (op ⦋0⦌) _) (Category.id_comp _)
  · have e := congrArg (fun φ => φ.app (op ⦋0⦌) t)
      ((symmMonoidalFun A B).compComposite_comp_homSpaceFst W Z W (zeroIndex 1))
    refine Eq.trans ?_ ((cls W W h₃).trans ?_) <;> refine congrArg SSet.π₀.mk ?_
    · refine Eq.trans ?_ (congrArg ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌)) e).symm
      refine ((evalDegenerate_map B _ q _ _).trans ?_).symm
      exact congrArg (fun c => (evalDegenerate B q c).app (op ⦋0⦌) _) (Category.id_comp _)
    · refine (congrArg ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌))
        ((symmMonoidalFun A B).homSpaceFst_idHom W)).trans ?_
      refine ((evalDegenerate_map B _ q _ _).trans (evalDegenerate_map B _ q _ _)).trans ?_
      exact congrArg (fun c => (evalDegenerate B q c).app (op ⦋0⦌) W)
        (congrArg (· ≫ toZero _) (Category.id_comp _))
  · refine Eq.trans ?_ (cls W Z h₂')
    refine congrArg SSet.π₀.mk ?_
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) t')
      ((symmMonoidalFun A B).compSecond_comp_homSpaceFst Z W Z (zeroIndex 1))
    refine Eq.trans ?_ (congrArg ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌)) e).symm
    refine ((evalDegenerate_map B _ q _ _).trans ?_).symm
    exact congrArg (fun c => (evalDegenerate B q c).app (op ⦋0⦌) _) (Category.id_comp _)
  · have e := congrArg (fun φ => φ.app (op ⦋0⦌) t')
      ((symmMonoidalFun A B).compComposite_comp_homSpaceFst Z W Z (zeroIndex 1))
    refine Eq.trans ?_ ((cls Z Z h₃').trans ?_) <;> refine congrArg SSet.π₀.mk ?_
    · refine Eq.trans ?_ (congrArg ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌)) e).symm
      refine ((evalDegenerate_map B _ q _ _).trans ?_).symm
      exact congrArg (fun c => (evalDegenerate B q c).app (op ⦋0⦌) _) (Category.id_comp _)
    · refine (congrArg ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌))
        ((symmMonoidalFun A B).homSpaceFst_idHom Z)).trans ?_
      refine ((evalDegenerate_map B _ q _ _).trans (evalDegenerate_map B _ q _ _)).trans ?_
      exact congrArg (fun c => (evalDegenerate B q c).app (op ⦋0⦌) Z)
        (congrArg (· ≫ toZero _) (Category.id_comp _))

/-- Equivalent functors have invertible values at the same 1-morphisms. -/
theorem isInvertible_evalAt_of_isEquivalentObj (hB : IsCompleteNFoldSegal (B.obj (1 : ℕ)))
    {W Z : (symmMonoidalFun A B).Obj} (h : IsEquivalentObj (symmMonoidalFun A B) W Z)
    (p : ((A.obj (1 : ℕ)).obj (op (oneLine.obj ⦋1⦌))) _⦋0⦌)
    (hp : IsInvertible (oneLine.op ⋙ B.obj (1 : ℕ)) ((evalAt B _ p).app (op ⦋0⦌) W)) :
    IsInvertible (oneLine.op ⋙ B.obj (1 : ℕ)) ((evalAt B _ p).app (op ⦋0⦌) Z) := by
  obtain ⟨η, hη, h₀, h₁⟩ := exists_invertible_component_of_isEquivalentObj hB h
  have hS := isSegalSpace_oneLine hB
  let Y : SimplicialObject SSet.{u} := oneLine.op ⋙ B.obj (1 : ℕ)
  let V (s r : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) : SSet.π₀ (Y _⦋1⦌) :=
    SSet.π₀.mk ((evalCell B (((A.obj (1 : ℕ)).map (oneLine.map s).op).app (op ⦋0⦌) p)
      (oneLine.map r)).app (op ⦋0⦌) η)
  let T (s r : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) : (Y _⦋2⦌) _⦋0⦌ :=
    (evalCell B (((A.obj (1 : ℕ)).map (oneLine.map s).op).app (op ⦋0⦌) p)
      (oneLine.map r)).app (op ⦋0⦌) η
  have face : ∀ (j : Fin 3) (s r : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌)
      (s' r' : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌),
      SimplexCategory.δ j ≫ s = s' → SimplexCategory.δ j ≫ r = r' →
        SSet.π₀.mk ((Y.δ j).app (op ⦋0⦌) (T s r)) = V s' r' := by
    rintro j s r s' r' rfl rfl
    refine (π₀_mk_map_evalCell B (oneLine.map (SimplexCategory.δ j)) _ _ η).trans ?_
    dsimp only [V]
    rw [Functor.map_comp oneLine _ r, Functor.map_comp oneLine _ s, op_comp, Functor.map_comp]
    rfl
  have hV : ∀ {s r : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌} {e : (Y _⦋1⦌) _⦋0⦌},
      SSet.π₀.mk e = V s r → (IsInvertible Y e ↔ IsInvertible Y
        ((evalCell B (((A.obj (1 : ℕ)).map (oneLine.map s).op).app (op ⦋0⦌) p)
          (oneLine.map r)).app (op ⦋0⦌) η)) := fun he =>
    isInvertible_congr_of_π₀_mk_eq hS.1 he
  have hid : ((A.obj (1 : ℕ)).map (oneLine.map (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) p = p := by
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hend : ∀ (j : Fin 2) (b : (symmMonoidalFun A B).Obj),
      SSet.π₀.mk (((symmMonoidalFun A B).map
          (oneLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) η) =
        SSet.π₀.mk (((symmMonoidalFun A B).map (toZero (oneLine.obj ⦋0⦌)).op).app (op ⦋0⦌) b) →
      SSet.π₀.mk ((evalAt B _ p).app (op ⦋0⦌) b) =
        V (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ j) := by
    intro j b hb
    let c := oneLine.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    have e := congrArg (SSet.mapπ₀ (evalCell B p c)) hb
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    refine Eq.trans ?_ (e.symm.trans ?_) <;> refine congrArg SSet.π₀.mk ?_
    · refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) b)
        (map_comp_evalCell B (toZero (oneLine.obj ⦋0⦌)).op p c)).symm
      exact congrArg (fun c' => (evalCell B p c').app (op ⦋0⦌) b) (hom_zeroIndex_ext _ _)
    · refine (congrArg (fun φ => φ.app (op ⦋0⦌) η)
        (map_comp_evalCell B (oneLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op p c)).trans ?_
      rw [hid]
      refine congrArg (fun c' => (evalCell B p c').app (op ⦋0⦌) η) ?_
      exact (oneLine.map_comp _ _).symm
  have hdeg : ∀ j : Fin 2, IsInvertible Y
      ((evalCell B (((A.obj (1 : ℕ)).map
        (oneLine.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) p)
          (oneLine.map (𝟙 ⦋1⦌))).app (op ⦋0⦌) η) := by
    intro j
    let g₀ : zeroIndex (1 + 1) ⟶ oneLine.obj ⦋0⦌ := fun _ => SimplexCategory.const _ _ 0
    let g := g₀ ≫ oneLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    have hg : toZero (oneLine.obj ⦋1⦌) ≫ g =
        oneLine.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j) := by
      have h₀ : toZero (oneLine.obj ⦋0⦌) ≫ g₀ = 𝟙 _ := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;>
          exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
      rw [hom_zeroIndex_ext (toZero (oneLine.obj ⦋1⦌))
        (oneLine.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ toZero (oneLine.obj ⦋0⦌))]
      simp only [g, Category.assoc]
      refine (congrArg (oneLine.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ oneLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) h₀).trans
            (Category.id_comp _)))).trans ?_
      exact (oneLine.map_comp _ _).symm
    have hq : ((A.obj (1 : ℕ)).map (oneLine.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j)).op).app
        (op ⦋0⦌) p = ((A.obj (1 : ℕ)).map (toZero (oneLine.obj ⦋1⦌)).op).app (op ⦋0⦌)
          (((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) p) := by
      rw [← hg, op_comp, Functor.map_comp]
      rfl
    rw [hq, CategoryTheory.Functor.map_id]
    exact hη _
  have hW : IsInvertible Y ((evalCell B
      (((A.obj (1 : ℕ)).map (oneLine.map (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) p)
      (oneLine.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))).app (op ⦋0⦌) η) :=
    (hV (hend 0 W h₀)).1 hp
  have hD := (hV (face 1 _ _ _ _
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))).1
    (isInvertible_δ_one_of_triangle hS (T (SimplexCategory.σ 1) (SimplexCategory.σ 0))
      ((hV (face 2 _ _ _ _ (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))).2 hW)
      ((hV (face 0 _ _ _ _ (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))).2
        (hdeg 1)))
  refine (hV (hend 1 Z h₁)).2 ((hV (face 0 (SimplexCategory.σ 0) (SimplexCategory.σ 1) _ _
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))).1
    (isInvertible_δ_zero_of_triangle hS _
      ((hV (face 2 _ _ _ _ (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))).2
        (hdeg 0))
      ((hV (face 1 _ _ _ _ (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))).2 hD)))

end symmMonoidalFun

end HigherCat
