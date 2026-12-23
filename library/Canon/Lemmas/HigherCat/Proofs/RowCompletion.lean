/-
Completion in the first direction and the underlying n-fold Segal space.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Rows
import Canon.Lemmas.HigherCat.FirstRow
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct
import Canon.Lemmas.HigherFusion.Condensation.UnderlyingSegalComplete

/-!
# Completion in the first direction and the underlying n-fold Segal space

Let `X` be an n-uple Segal space that is complete in the later directions, and complete each of its
rows, the Segal spaces in the first direction, for itself.  The result is not assumed to satisfy the
Segal conditions of the later directions.  But the n-fold Segal space underlying it is complete, and
the map from the one underlying `X` is a completion.  So one may complete the rows first and take
the underlying n-fold Segal space then, or the other way round.

## Main results

* `HigherCat.isCompletion_underlyingSegal_map_of_rows`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open AdditionalLemmas.Completion HigherCat.NUpleSimplicialSpace

namespace HigherCat

variable {n : ℕ}

/-- Fold Segal spaces have functorial completions. -/
theorem exists_functor_forall_isCompletion (n : ℕ) :
    ∃ (L : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1)) (η : 𝟭 _ ⟶ L),
      ∀ X, IsNFoldSegal X → IsCompletion (η.app X) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} (n + 1)
  exact ⟨L, η, fun X hX =>
    have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (Bridge.canon_isNFoldSegalSpace hX fun k => hX.1.kanComplex_obj 0 k.unop) (hL _).1 (hL _).2
    ⟨hX, Bridge.isCompleteNFoldSegal_of_canon h.isComplete, isDwyerKanEquivalence_of_universal h⟩⟩

/-- A map of Segal objects to one with a complete first row is a completion if it is fully faithful
in every row, meets every path component of objects, and starts at a fold Segal space whose arrows
form a complete one. -/
theorem isCompletion_of_isFullyFaithful_of_isSegalSpace {X Y : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    {φ : X ⟶ Y} (hX : IsNFoldSegal X) (h₁ : IsCompleteNFoldSegal (X.curry.obj (op ⦋1⦌)))
    (hY : ∀ κ : Fin (n + 1) → SimplexCategory, IsSegalSpace (Y.curry ⋙ (evaluation _ _).obj (op κ)))
    (hr : IsCompleteSegalSpace (Y.curry ⋙ (evaluation _ _).obj (op (zeroIndex (n + 1)))))
    (h₀ : IsEssentiallyConstant (Y.curry.obj (op ⦋0⦌)))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight (curryMap φ) ((evaluation _ _).obj κ)))
    (hs : Function.Surjective
      (SSet.mapπ₀ (((curryMap φ).app (op ⦋0⦌)).app (op (zeroIndex (n + 1)))))) :
    IsCompletion φ := by
  obtain ⟨L, η, hη⟩ := exists_functor_forall_isCompletion.{u} n
  have kX := hX.kanComplex_level
  have kY : ∀ a K, SSet.KanComplex ((Y.curry.obj a).obj K) := fun a K => by
    induction a using Opposite.rec with
    | _ a =>
      induction a using SimplexCategory.rec with
      | _ m => exact (hY K.unop).1 m
  have hX₀ := hX.isEssentiallyConstant_curry_zero
  have hs' : ∀ K, Function.Surjective (SSet.mapπ₀ (((curryMap φ).app (op ⦋0⦌)).app K)) := by
    intro K c
    obtain ⟨b, rfl⟩ := (h₀ K.unop).bijective_mapπ₀.2 c
    obtain ⟨a, rfl⟩ := hs b
    refine ⟨SSet.mapπ₀ ((X.curry.obj (op ⦋0⦌)).map (toZero K.unop).op) a, ?_⟩
    have e := ((curryMap φ).app (op ⦋0⦌)).naturality (toZero K.unop).op
    exact ((SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (fun f => SSet.mapπ₀ f a) e)).trans
      (SSet.mapπ₀_comp_apply _ _ _)
  have c₀ := h₀.isCompleteNFoldSegal (kY _)
  have cX₀ := hX₀.isCompleteNFoldSegal fun _ => kX _
  have c₁ : IsCompleteNFoldSegal (Y.curry.obj (op ⦋1⦌)) :=
    isCompleteNFoldSegal_of_cover (p := (curryMap φ).app (op ⦋1⦌)) (q := ends X.curry)
      (r := ends Y.curry) (s := (curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌))
      (fun K => h K) (fun K => surjective_mapπ₀_tensorHom (hs' K) (hs' K)) (kY _) hη h₁
      (cX₀.tensor cX₀) (c₀.tensor c₀)
  have c : ∀ a : SimplexCategory, IsCompleteNFoldSegal (Y.curry.obj (op a)) := fun a => by
    induction a using SimplexCategory.rec with
    | _ m => exact isCompleteNFoldSegal_obj_of_isSegalSpace hY c₀ c₁ m
  have cY : IsCompleteNFoldSegal Y :=
    isCompleteNFoldSegal_of_curry (isNFoldSegal_of_curry hY (fun a => (c a).1) h₀) c hr
  have kY := cY.1.kanComplex_level
  have := kanComplex_stdSimplex_zero.{u}
  refine ⟨hX, cY, isDwyerKanEquivalence_of_surjective kY hs fun x x' => ?_⟩
  have e : lift (X.objPoint x) (X.objPoint x') ≫
      ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint (objMap φ x)) (Y.objPoint (objMap φ x')) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kanComplex_homSpace_obj kX x x')
    (kanComplex_homSpace_obj kY _ _) fun K => (h K).isWeakEquivalence_hoPullback_map (I := Δ[0])
      (kX _) (kX _) (kY _) (kY _) (NatTrans.congr_app e K)

/-- The underlying n-fold Segal spaces of the columns keep maps that are fully faithful in every
row. -/
theorem isFullyFaithful_whiskerRight_underlyingSegal
    {V V' : SimplicialObject (NUpleSimplicialSpace.{u} n)} {ρ : V ⟶ V'}
    (kV : ∀ a K, SSet.KanComplex ((V.obj a).obj K))
    (kV' : ∀ a K, SSet.KanComplex ((V'.obj a).obj K))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight ρ ((evaluation _ _).obj κ)))
    (κ : (Fin n → SimplexCategory)ᵒᵖ) :
    IsFullyFaithful (Functor.whiskerRight (Functor.whiskerRight ρ (underlyingSegal n))
      ((evaluation _ _).obj κ)) := by
  let U := underlyingSegal.{u} n
  let β : ∀ A : NUpleSimplicialSpace.{u} n,
      (U.obj (A ⊗ A)).obj κ ⟶ (U.obj A).obj κ ⊗ (U.obj A).obj κ := fun A =>
    lift ((U.map (fst A A)).app κ) ((U.map (snd A A)).app κ)
  have hβ : ∀ A, IsWeakEquivalence (β A) := fun A =>
    have := isIso_lift_underlyingSegal_map_fst_snd_app n A A κ
    isWeakEquivalence_of_isIso _
  have kT : ∀ W : SimplicialObject (NUpleSimplicialSpace.{u} n),
      (∀ a K, SSet.KanComplex ((W.obj a).obj K)) →
        ∀ K, SSet.KanComplex ((W.obj (op ⦋0⦌) ⊗ W.obj (op ⦋0⦌)).obj K) := fun W kW K =>
    have := kW (op ⦋0⦌) K
    kanComplex_tensor _ _
  have key := Bridge.preservesHomotopyCartesian_underlyingSegal n (ends_comp ρ).symm (kV _) (kV' _)
    (kT V kV) (kT V' kV') (fun K => h K) κ
  have e : ∀ {A B C : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) (g : B ⟶ C),
      (U.map f).app κ ≫ (U.map g).app κ = (U.map (f ≫ g)).app κ := fun f g => by
    rw [U.map_comp, NatTrans.comp_app]
  have he : ∀ W : SimplicialObject (NUpleSimplicialSpace.{u} n),
      (U.map (ends W)).app κ ≫ β _ = ends ((W ⋙ U) ⋙ (evaluation _ _).obj κ) := fun W => by
    ext : 1
    · simp only [β, Category.assoc, lift_fst, e]
      rfl
    · simp only [β, Category.assoc, lift_snd, e]
      rfl
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (hβ _) (hβ _) (by simp) ?_ ?_ ?_ key.w ?_).1 key
  · rw [he, Category.id_comp]
  · rw [he, Category.id_comp]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
      rw [e, tensorHom_fst, Category.assoc]
      refine Eq.trans ?_ (congrArg (β _ ≫ ·) (tensorHom_fst _ _).symm)
      rw [← e]
      exact (congrArg (· ≫ _) (lift_fst _ _).symm).trans (Category.assoc _ _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
      rw [e, tensorHom_snd, Category.assoc]
      refine Eq.trans ?_ (congrArg (β _ ≫ ·) (tensorHom_snd _ _).symm)
      rw [← e]
      exact (congrArg (· ≫ _) (lift_snd _ _).symm).trans (Category.assoc _ _ _)
  · exact (ends_comp (Functor.whiskerRight (Functor.whiskerRight ρ U)
      ((evaluation _ _).obj κ))).symm

/-- Joining the indices keeps maps that are fully faithful in a row. -/
theorem isFullyFaithful_curryMap_joinFirst_map
    {T T' : SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : T ⟶ T')
    {κ : (Fin n → SimplexCategory)ᵒᵖ}
    (h : IsFullyFaithful (Functor.whiskerRight τ ((evaluation _ _).obj κ))) : IsFullyFaithful
      (Functor.whiskerRight (curryMap ((joinFirst n).map τ)) ((evaluation _ _).obj κ)) := by
  have he : ∀ W : SimplicialObject (NUpleSimplicialSpace.{u} n), IsFullyFaithful
      (Functor.whiskerRight (joinSplitIso W).hom ((evaluation _ _).obj κ)) := fun W =>
    isFullyFaithful_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_of_isIso _)
  refine (he T').comp_iff.1 (Eq.mpr (congrArg IsFullyFaithful ?_) (h.comp_iff.2 (he T)))
  exact NatTrans.ext (funext fun a => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Let `S` be a simplicial object with a fold Segal space underlying it whose arrows form a
complete one, and `S'` one with complete Segal spaces as rows.  A map from `S` to `S'` that is fully
faithful in every row and meets every path component of objects gives a completion of the underlying
fold Segal spaces. -/
theorem isCompletion_joinFirst_map_restrictObjects_map
    {S S' : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))} {σ : S ⟶ S'}
    (kS : ∀ a K, SSet.KanComplex ((S.obj a).obj K))
    (hS' : ∀ κ : Fin (n + 1) → SimplexCategory,
      IsCompleteSegalSpace (S' ⋙ (evaluation _ _).obj (op κ)))
    (hσ : ∀ κ, IsFullyFaithful (Functor.whiskerRight σ ((evaluation _ _).obj κ)))
    (hs : Function.Surjective (SSet.mapπ₀ ((σ.app (op ⦋0⦌)).app (op (zeroIndex (n + 1))))))
    (hX : IsNFoldSegal ((joinFirst (n + 1)).obj
      ((restrictObjects (n + 1)).obj S ⋙ underlyingSegal (n + 1))))
    (h₁ : IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj
      (((restrictObjects (n + 1)).obj S).obj (op ⦋1⦌)))) :
    IsCompletion ((joinFirst (n + 1)).map
      (Functor.whiskerRight ((restrictObjects (n + 1)).map σ) (underlyingSegal (n + 1)))) := by
  let U := underlyingSegal.{u} (n + 1)
  let R := restrictObjects.{u} (n + 1)
  have kS' : ∀ a K, SSet.KanComplex ((S'.obj a).obj K) := fun a K => by
    induction a using Opposite.rec with
    | _ a =>
      induction a using SimplexCategory.rec with
      | _ m => exact (hS' K.unop).1.1 m
  have kR := kanComplex_restrictObjects_obj_obj S kS
  have kR' := kanComplex_restrictObjects_obj_obj S' kS'
  let e : ∀ T : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)),
    ((joinFirst (n + 1)).obj T).curry ≅ T := joinSplitIso
  have hff : ∀ κ, IsFullyFaithful (Functor.whiskerRight (Functor.whiskerRight (R.map σ) U)
      ((evaluation _ _).obj κ)) :=
    isFullyFaithful_whiskerRight_underlyingSegal kR kR' fun κ =>
      isFullyFaithful_restrictObjects_map kS kS' (hσ κ)
  have hε : ∀ T : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)),
      (∀ a K, SSet.KanComplex ((T.obj a).obj K)) → ∀ a, IsWeakEquivalence
        (((underlyingSegalCounit (n + 1)).app ((R.obj T).obj a)).app (op (zeroIndex (n + 1)))) :=
    fun T kT a => isWeakEquivalence_underlyingSegalCounit_app_zeroIndex _ _
      (kanComplex_restrictObjects_obj_obj T kT a)
  have hι : ∀ T : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)),
      (∀ a K, SSet.KanComplex ((T.obj a).obj K)) → ∀ a, IsWeakEquivalence
        ((((restrictObjectsι _).app T).app a).app (op (zeroIndex (n + 1)))) := fun T kT a => by
    refine isWeakEquivalence_restrictObjectsι_app_app_app T kT _ _ ?_
    rw [toZero_zeroIndex]
    exact isWeakEquivalence_of_isIso _
  refine isCompletion_of_isFullyFaithful_of_isSegalSpace hX
    (h₁.of_iso ((e (R.obj S ⋙ U)).symm.app (op ⦋1⦌))) (fun κ => ?_) ?_ ?_ (fun κ => ?_) ?_
  · exact (isSegalSpace_comp_underlyingSegal_comp_evaluation (n + 1) (R.obj S') (fun κ =>
      isSegalSpace_restrictObjects_comp_evaluation S' κ (kS' _ _) (hS' κ).1) κ).of_iso
        (Functor.isoWhiskerRight (e (R.obj S' ⋙ U)).symm _)
  · refine IsCompleteSegalSpace.of_iso (Functor.isoWhiskerRight (e (R.obj S' ⋙ U)).symm _) ?_
    refine (isCompleteSegalSpace_iff_of_levelwise (Functor.whiskerRight
      (Functor.whiskerLeft (R.obj S') (underlyingSegalCounit (n + 1)) ≫ (restrictObjectsι _).app S')
        ((evaluation _ _).obj (op (zeroIndex (n + 1)))))
      (fun m => kanComplex_underlyingSegal_obj _ _ (kR' _) _) (fun m => kS' _ _) fun m => ?_).2
        (hS' (zeroIndex (n + 1)))
    exact (hε S' kS' (op ⦋m⦌)).comp (hι S' kS' (op ⦋m⦌))
  · exact (isEssentiallyConstant_underlyingSegal (n + 1) _ (kR' _)
      (isEssentiallyConstant_restrictObjects_obj_zero S')).of_iso
        ((e (R.obj S' ⋙ U)).symm.app (op ⦋0⦌))
  · exact isFullyFaithful_curryMap_joinFirst_map _ (hff κ)
  · exact surjective_mapπ₀_of_comp_eq (NatTrans.congr_app
      ((underlyingSegalCounit (n + 1)).naturality ((R.map σ).app (op ⦋0⦌))) (op (zeroIndex _)))
        (hε S' kS' (op ⦋0⦌)).bijective_mapπ₀.1 (hε S kS (op ⦋0⦌)).bijective_mapπ₀.2
          (surjective_mapπ₀_restrictObjects_map kS kS' hs _)

/-- A completion of a row is fully faithful and meets every path component of objects. -/
theorem IsCompletion.of_firstRow {X X' : NUpleSimplicialSpace.{u} (n + 1)} {c : X ⟶ X'}
    {κ : Fin n → SimplexCategory} (h : IsCompletion ((firstRow κ).map c)) :
    IsCompleteSegalSpace (X'.curry ⋙ (evaluation _ _).obj (op κ)) ∧
      IsFullyFaithful (Functor.whiskerRight (curryMap c) ((evaluation _ _).obj (op κ))) ∧
        Function.Surjective (SSet.mapπ₀ (((curryMap c).app (op ⦋0⦌)).app (op κ))) := by
  let g := (firstRow κ).map c
  have kX : ∀ a, SSet.KanComplex (((firstRow κ).obj X).obj a) := fun a =>
    h.1.1.kanComplex_obj 0 a.unop
  have kX' : ∀ a, SSet.KanComplex (((firstRow κ).obj X').obj a) := fun a => h.2.1.2.1 a.unop
  have hX' : IsCompleteSegalSpace (((firstRow κ).obj X').curry ⋙
      (evaluation _ _).obj (op (zeroIndex 0))) := isCompleteSegalSpace_zeroSlice h.2.1
  refine ⟨hX', ?_, fun q => ?_⟩
  · refine (isFullyFaithful_iff_forall_mapSpace (φ := Functor.whiskerRight (curryMap g)
      ((evaluation _ _).obj (op (zeroIndex 0)))) (kX _) (kX _) (kX' _) (kX' _)).2 fun a b => ?_
    obtain ⟨x, rfl⟩ := objZero_surjective ((firstRow κ).obj X) a
    obtain ⟨y, rfl⟩ := objZero_surjective ((firstRow κ).obj X) b
    exact isWeakEquivalence_mapSpace_map_of_homSpaceMap g x y (h.2.2.2 x y)
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
    obtain ⟨y, rfl⟩ := objZero_surjective ((firstRow κ).obj X') a
    obtain ⟨x, hx⟩ := h.2.2.1 y
    refine ⟨SSet.π₀.mk (((firstRow κ).obj X).objZero x), ?_⟩
    have e := (isEquivalentObj_iff_of_isCompleteNFoldSegal h.2.1 _ _).1 hx
    exact (SSet.mapπ₀_mk _ _).trans (Eq.trans (congrArg SSet.π₀.mk (objZero_objMap g x).symm)
      ((π₀_mk_objZero_eq_iff _ _ _).2 e))

/-- **Completion of the rows.**  Let `X` be an n-uple Segal space that satisfies the completeness
condition in the later directions.  A map from `X` that completes each of its rows, the Segal spaces
in the first direction, gives a completion of the underlying n-fold Segal spaces. -/
theorem isCompletion_underlyingSegal_map_of_rows {X X' : NUpleSimplicialSpace.{u} (n + 2)}
    {c : X ⟶ X'} (hX : IsNUpleSegal X) (hX₁ : ∀ i : Fin (n + 1), SatisfiesCSS X i.succ)
    (hc : ∀ κ : Fin (n + 1) → SimplexCategory, IsCompletion ((firstRow κ).map c)) :
    IsCompletion ((underlyingSegal (n + 2)).map c) := by
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.kanComplex_obj 0 K.unop
  let S := (splitFirst (n + 1)).obj X
  have kS : ∀ a K, SSet.KanComplex ((S.obj a).obj K) := fun a K =>
    kX (op ((consFunctor (n + 1)).obj (a.unop, K.unop)))
  have hU := isNFoldSegal_underlyingSegal (n + 2) X kX hX
  have hcol : ∀ (a : SimplexCategory) (i : Fin (n + 1)) (κ : Fin (n + 1) → SimplexCategory),
      IsSegalSpace ((S.obj (op a)).slice i κ) := fun a i κ => by
    have h := hX i.succ ((consAt (n + 1) a).obj κ)
    rw [← NUpleSimplicialSpace.slice_curry_obj] at h
    exact h
  have h₁ := HigherFusion.Condensation.isCompleteNFoldSegal_underlyingSegal (n + 1)
    (((restrictObjects (n + 1)).obj S).obj (op ⦋1⦌)) (kanComplex_restrictObjects_obj_obj S kS _)
    (fun i κ => isSegalSpace_slice_restrictObjects_obj S _ i κ (kS _ _) (hcol _ _ _) (hcol _ _ _))
    fun i κ => isCompleteSegalSpace_slice_restrictObjects_obj S _ i _ (kS _ _)
      (HigherFusion.Condensation.satisfiesCSS_splitFirst_obj X i (hX₁ i) _ κ)
      (HigherFusion.Condensation.satisfiesCSS_splitFirst_obj X i (hX₁ i) _ κ)
  have key := isCompletion_joinFirst_map_restrictObjects_map (σ := (splitFirst (n + 1)).map c) kS
    (fun κ => (hc κ).of_firstRow.1) (fun κ => (hc κ.unop).of_firstRow.2.1)
    (hc _).of_firstRow.2.2
  rw [underlyingSegal_succ_succ] at hU ⊢
  exact key hU h₁

end HigherCat
