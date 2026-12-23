/- Left-tensored infinity-categories over `LM^⊗` are left tensored over `N(Δᵒᵖ)` -/
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.InertFunctors
import Canon.Lemmas.FurtherTheory.LeftTensored.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Transport
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.Tensored
import Canon.Lemmas.InfinityCat.LMOperad
import Canon.Lemmas.InfinityCat.ModuleCategory.LeftTensored
import Canon.Lemmas.InfinityCat.OptionProduct
import Canon.Lemmas.Supplements.LeftActions.Equivalence

/-!
# Left-tensored infinity-categories over `LM^⊗` and over `N(Δᵒᵖ)`

Let `q : O ⟶ LM^⊗` be an infinity-category left tensored over a monoidal one.  Its inert arrows over
the maps `([n], 0) ⟶ ([n], 1)` form the simplicial set `M^⊛`.  With the map that sends an arrow to
its target it is left tensored over the monoidal infinity-category of `q`, in the model over
`N(Δᵒᵖ)` (Lurie, *Higher algebra*, Section 4.2.2).

## Main results

* `InfinityCat.LMLinear.isDeltaMonoidal_algebraProj`
* `InfinityCat.LMLinear.isLeftTensored_toAlgebraPart`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open FurtherTheory FurtherTheory.WeakEnrichment
open ComplementaryLemmas.TensorFunctor (isEquivalence_pi_lift_of_inert)
open InfinityCat.coCartesianArrowsOver (edgeAt)

noncomputable section

namespace InfinityCat.LMLinear

/-- The sources of the arrows of the family. -/
theorem forgetArrows_arrowEnd_zero : forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 0 =
    baseIso.{u}.inv ≫ lcutNerve.{u} := by
  rw [forgetArrows, Category.assoc, curry_arrowEnd]
  congr 1
  ext n x
  exact ULift.ext _ _ (Functor.hext (fun _ => rfl) fun a b f => heq_of_eq (Category.comp_id _))

/-- The value of the sources at a morphism. -/
theorem arrowEnd_zero_app_mk₁ {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) :
    (forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 0).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      lmEdge (lcut.map (AssociativeCut.toSimplexOp.map f)) := by
  rw [forgetArrows_arrowEnd_zero]
  exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The value of the targets at a morphism. -/
theorem arrowEnd_one_app_mk₁ {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) :
    (forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 1).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      lmEdge ((SimplexCategory.cutFunctor ⋙ Ass.toLM).map (AssociativeCut.toSimplexOp.map f)) := by
  rw [forgetArrows_arrowEnd_one]
  exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The projection of an edge of `LM^⊗` to pointed finite sets. -/
theorem lmProj_app_lmEdge {x y : LM} (f : x ⟶ y) : lmProj.{u}.app (op ⦋1⦌) (lmEdge f) =
    ULift.up (ComposableArrows.mk₁ ((LM.toAss ⋙ Ass.toFinPointed).map f)) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The cut between two neighbours. -/
theorem cutMap_mkOfSucc {n : ℕ} (j : Fin n) :
    SimplexCategory.cutMap (SimplexCategory.mkOfSucc j).toOrderHom =
      fun k => if k = j then some 0 else none := by
  funext k
  refine Option.ext fun d => ?_
  obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine (AssociativeCut.cutMap_eq_some_iff _ k 0).trans ?_
  change j.castSucc ≤ k.castSucc ∧ k.succ ≤ j.succ ↔ _
  rw [Fin.castSucc_le_castSucc_iff, Fin.succ_le_succ_iff, and_comm, ← le_antisymm_iff]
  split_ifs with h <;> simp [h]

/-- The edge of the family at `[n]` forgets the module entry. -/
theorem ihomEdge_forgetArrows (n : ℕ) :
    ihomEdge (forgetArrows.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) =
      lmEdge (LCut.gammaApp n) := by
  refine (ihomEdge_app (curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u})) _).trans ?_
  rw [MonoidalClosed.uncurry_curry, SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
  refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm))
  refine Eq.trans (show _ = lcutGammaFunctor.map (X := (op ⦋n⦌, 0)) (Y := (op ⦋n⦌, 1))
    (𝟙 _, homOfLE (by decide : (0 : Fin 2) ≤ 1)) from rfl) ?_
  simp only [lcutGammaFunctor, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id]
  rfl

/-- The last vertex, with a further vertex added, is the last cell. -/
theorem rightCone_map_last (n : ℕ) :
    LCut.rightCone.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) =
      SimplexCategory.mkOfSucc (Fin.last n) := by
  ext i : 3
  match i with
  | 0 => rfl
  | 1 => rfl

/-- The targets of the family carry a cell to the projection to its entry. -/
theorem lmProj_arrowEnd_one_cellEdge (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I) :
    lmProj.app _ ((forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 1).app _ (NDelta.cellEdge I c).edge) =
      finStarEdge (FinPointed.proj (I 0).len (c 0)) := by
  refine (congrArg (lmProj.app (op ⦋1⦌)) (arrowEnd_one_app_mk₁ (DeltaN.cellHom.{u} I c).op)).trans
    ((lmProj_app_lmEdge _).trans ?_)
  exact congrArg (fun g : Fin (I 0).len → Option (Fin 1) => finStarEdge (FinPointed.ofPartial g))
    (cutMap_mkOfSucc (c 0))

/-- The sources of the family carry the last vertex to the projection to the module entry. -/
theorem lmProj_arrowEnd_zero_lastVertexEdge (n : ℕ) :
    lmProj.app _ ((forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 0).app _
      (NDelta.lastVertexEdge n).edge) = finStarEdge (FinPointed.proj (n + 1) (Fin.last n)) := by
  refine (congrArg (lmProj.app (op ⦋1⦌)) (arrowEnd_zero_app_mk₁ _)).trans
    ((lmProj_app_lmEdge _).trans ?_)
  refine (congrArg (fun g : ⦋1⦌ ⟶ ⦋n + 1⦌ => finStarEdge
    (FinPointed.ofPartial (SimplexCategory.cutMap g.toOrderHom))) (rightCone_map_last n)).trans ?_
  exact congrArg (fun g : Fin (n + 1) → Option (Fin 1) => finStarEdge (FinPointed.ofPartial g))
    (cutMap_mkOfSucc (Fin.last n))

/-- An edge of `LM^⊗` over the projection to a point is inert. -/
theorem isInertOver_of_proj {n : ℕ} {i : Fin n} {e : lmNerve.{u} _⦋1⦌}
    (h : lmProj.app _ e = finStarEdge (FinPointed.proj n i)) : IsInertOver lmProj e := by
  have hi : FinPointed.inert (lmProj.{u}.app _ e).down.hom := by
    rw [h]
    exact FinPointed.inert_proj n i
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨hi, isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) f
    (LM.isCoCartesian_of_inert f hi)⟩

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}

/-- The functors of the cells of `[n]` are jointly an equivalence. -/
theorem isEquivalence_cells (h : IsOMonoidal lmProj q) {n : ℕ}
    {F : ∀ _ : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌,
      (fibre q ((forgetArrows ≫ arrowEnd lmNerve.{u} 1).app _ (NDelta.pt fun _ => ⦋n⦌)) :
        SSet.{u}) ⟶ fibre q ((forgetArrows ≫ arrowEnd lmNerve.{u} 1).app _ (NDelta.corolla 1))}
    (hF : ∀ c, IsAssociatedFunctor q
      ((NDelta.cellEdge _ c).map (forgetArrows ≫ arrowEnd lmNerve.{u} 1)) (F c)) :
    IsEquivalence (Pi.lift F) :=
  isEquivalence_pi_lift_of_inert h (Equiv.funUnique (Fin 1) (Fin n))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (fun c => (NDelta.cellEdge _ c).map (forgetArrows ≫ arrowEnd lmNerve.{u} 1))
    (fun c => ⟨isInertOver_of_proj (lmProj_arrowEnd_one_cellEdge _ c),
      lmProj_arrowEnd_one_cellEdge _ c⟩) hF

/-- The entry of a cell, as one of the family with the module. -/
theorem gammaApp_comp_map {n : ℕ} (j : Fin n) (c : (⟨n, fun _ => .a⟩ : LM) ⟶ LM.ofColor .a)
    (hc : (LM.toAss ⋙ Ass.toFinPointed).map c = FinPointed.proj n j) :
    (LM.toAss ⋙ Ass.toFinPointed).map (LCut.gammaApp n ≫ c) =
      FinPointed.proj (n + 1) j.castSucc := by
  have key (k : Fin (n + 1)) : ((LCut.thetaFun n k).bind fun i =>
      if i = j then some (0 : Fin 1) else none) = if k = j.castSucc then some 0 else none := by
    unfold LCut.thetaFun
    split_ifs with h₁ h₂ h₂
    · simp [Fin.ext_iff, h₂]
    · simp_all [Fin.ext_iff]
    · exact absurd (h₂ ▸ j.isLt) h₁
    · rfl
  rw [Functor.map_comp, hc]
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  cases o with
  | none => rfl
  | some k => exact key k

/-- **The monoidal infinity-category of `q`**, in the model over `N(Δᵒᵖ)`. -/
theorem isDeltaMonoidal_algebraProj (hq : SSet.IsLeftTensored q) :
    IsDeltaMonoidal 1 (algebraProj q) := by
  have h := isLeftTensored_iff_isOMonoidal.1 hq
  have hc := ComplementaryLemmas.TensorFunctor.isCoCartesianFibration h
  refine ⟨hc.of_isPullback (isPullback_algebraPart q), fun I => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, I = fun _ => ⦋n⦌ :=
    ⟨(I 0).len, funext fun k => by rw [Subsingleton.elim k 0]⟩
  choose F hF using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    ((NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) c).map (forgetArrows ≫ arrowEnd lmNerve.{u} 1))
  exact exists_isAssociatedFunctor_of_isPullback (isPullback_algebraPart q) (NDelta.cellEdge _)
    F hF (isEquivalence_cells h hF)

/-- The long edge from `([n], 0)` to an entry of the algebra. -/
def entryEdge {n : ℕ} (j : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌) :
    Edge ((forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 0).app _ (NDelta.pt fun _ => ⦋n⦌))
      ((forgetArrows.{u} ≫ arrowEnd lmNerve.{u} 1).app _ (NDelta.corolla 1)) :=
  Edge.mk (lmEdge (LCut.gammaApp n ≫ (SimplexCategory.cutFunctor ⋙ Ass.toLM).map
    (AssociativeCut.toSimplexOp.map (DeltaN.cellHom.{u} _ j).op)))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- It is the composite of the edges that forget the module entry and keep one of the others. -/
theorem exists_simplex_entryEdge {n : ℕ} (j : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌) :
    ∃ s : lmNerve.{u} _⦋2⦌,
      lmNerve.{u}.δ 2 s = (edgeAt forgetArrows (NDelta.pt fun _ => ⦋n⦌)).edge ∧
      lmNerve.{u}.δ 0 s =
        ((NDelta.cellEdge _ j).map (forgetArrows ≫ arrowEnd lmNerve.{u} 1)).edge ∧
      lmNerve.{u}.δ 1 s = (entryEdge j).edge :=
  ⟨ULift.up (ComposableArrows.mk₂ (LCut.gammaApp n)
      ((SimplexCategory.cutFunctor ⋙ Ass.toLM).map
        (AssociativeCut.toSimplexOp.map (DeltaN.cellHom.{u} _ j).op))),
    (congrArg ULift.up (nerve.δ₂_mk₂_eq _ _)).trans (ihomEdge_forgetArrows n).symm,
    (congrArg ULift.up (nerve.δ₀_mk₂_eq _ _)).trans (arrowEnd_one_app_mk₁ _).symm,
    congrArg ULift.up (nerve.δ₁_mk₂_eq _ _)⟩

/-- It lies over the projection to its entry. -/
theorem lmProj_entryEdge {n : ℕ} (j : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌) :
    lmProj.app _ (entryEdge.{u} j).edge =
      finStarEdge (FinPointed.proj (n + 1) (j 0).castSucc) :=
  (lmProj_app_lmEdge _).trans (congrArg finStarEdge (gammaApp_comp_map (j 0) _
    (congrArg (fun g : Fin n → Option (Fin 1) => FinPointed.ofPartial g) (cutMap_mkOfSucc (j 0)))))

/-- **The Segal condition of the module**: the functors that forget the module entry and keep it
alone are jointly an equivalence. -/
theorem isEquivalence_lift (h : IsOMonoidal lmProj q) {n : ℕ}
    {G : (fibre q ((forgetArrows ≫ arrowEnd lmNerve.{u} 0).app _ (NDelta.pt fun _ => ⦋n⦌)) :
      SSet.{u}) ⟶ fibre q ((forgetArrows ≫ arrowEnd lmNerve.{u} 1).app _ (NDelta.pt fun _ => ⦋n⦌))}
    {H : (fibre q ((forgetArrows ≫ arrowEnd lmNerve.{u} 0).app _ (NDelta.pt fun _ => ⦋n⦌)) :
      SSet.{u}) ⟶ fibre q ((forgetArrows ≫ arrowEnd lmNerve.{u} 0).app _ (NDelta.pt fun _ => ⦋0⦌))}
    (hG : IsAssociatedFunctor q (edgeAt forgetArrows (NDelta.pt fun _ => ⦋n⦌)) G)
    (hH : IsAssociatedFunctor q
      ((NDelta.lastVertexEdge n).map (forgetArrows ≫ arrowEnd lmNerve.{u} 0)) H) :
    IsEquivalence (lift G H) := by
  have hc := ComplementaryLemmas.TensorFunctor.isCoCartesianFibration h
  choose K hK using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    ((NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) c).map (forgetArrows ≫ arrowEnd lmNerve.{u} 1))
  choose L hL using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (entryEdge.{u} (n := n) c)
  -- the family at `[n]` has the entries of the algebra and that of the module
  let y : Option (DeltaN.Cell fun _ : Fin 1 => ⦋n⦌) → lmNerve.{u} _⦋0⦌ := fun o => match o with
    | none => (forgetArrows ≫ arrowEnd lmNerve.{u} 0).app _ (NDelta.pt fun _ => ⦋0⦌)
    | some _ => (forgetArrows ≫ arrowEnd lmNerve.{u} 1).app _ (NDelta.corolla 1)
  let e : ∀ o, Edge ((forgetArrows ≫ arrowEnd lmNerve.{u} 0).app _ (NDelta.pt fun _ => ⦋n⦌))
      (y o) := fun o => match o with
    | none => (NDelta.lastVertexEdge n).map (forgetArrows ≫ arrowEnd lmNerve.{u} 0)
    | some j => entryEdge j
  let F : ∀ o, (fibre q ((forgetArrows ≫ arrowEnd lmNerve.{u} 0).app _ (NDelta.pt fun _ => ⦋n⦌)) :
      SSet.{u}) ⟶ fibre q (y o) := fun o => match o with
    | none => H
    | some j => L j
  have hE := isEquivalence_lift_of_option F (isEquivalence_pi_lift_of_inert h
    ((Equiv.optionCongr (Equiv.funUnique (Fin 1) (Fin n))).trans finSuccEquivLast.symm)
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) e (fun o => ?_) fun o => ?_)
  · have := hc.1
    refine (LanglandsTheory.isEquivalence_tensorHom (isEquivalence_cells h hK)
      (isEquivalence_of_isIso (𝟙 _))).of_comp_right (hE.of_areNaturallyEquivalent ?_)
    rw [lift_map, Category.comp_id]
    have hpi : ∀ {X Y : SSet.{u}} {Z : (DeltaN.Cell fun _ : Fin 1 => ⦋n⦌) → SSet.{u}} (g : X ⟶ Y)
        (f : ∀ j, Y ⟶ Z j), (Pi.lift fun j => g ≫ f j) = g ≫ Pi.lift f :=
      fun g f => Pi.hom_ext _ _ fun j => by simp
    refine AreNaturallyEquivalent.lift_left ((congrArg (AreNaturallyEquivalent _) (hpi _ _)).mp
      (AreNaturallyEquivalent.pi_lift fun j => ?_)) _
    obtain ⟨s, h₂, h₀, h₁⟩ := exists_simplex_entryEdge.{u} j
    exact (hG.areNaturallyEquivalent_triangle hc s h₂ h₀ h₁ (hK j) (hL j)).symm
  · cases o with
    | none =>
      have h := lmProj_arrowEnd_zero_lastVertexEdge.{u} n
      exact ⟨isInertOver_of_proj h, h⟩
    | some j =>
      refine ⟨isInertOver_of_proj (lmProj_entryEdge j), (lmProj_entryEdge j).trans ?_⟩
      exact congrArg (fun i => finStarEdge (FinPointed.proj (n + 1) i))
        (finSuccEquivLast_symm_some _).symm
  · cases o with
    | none => exact hH
    | some j => exact hL j

/-- **The inert arrows of a left-tensored infinity-category over `LM^⊗` are left tensored over the
monoidal infinity-category**, in the model over `N(Δᵒᵖ)`. -/
theorem isLeftTensored_toAlgebraPart (hq : SSet.IsLeftTensored q) :
    IsLeftTensored (algebraProj q) (toAlgebraPart q) := by
  have h := isLeftTensored_iff_isOMonoidal.1 hq
  have hc := ComplementaryLemmas.TensorFunctor.isCoCartesianFibration h
  have h₂ : (arrowsIso q).inv ≫ toAlgebraPart q = target :=
    (Iso.inv_comp_eq _).2 (arrowsIso_target q).symm
  have sq : IsPullback (arrowsIso q).inv target (toAlgebraPart q) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨h₂.trans (Category.comp_id _).symm⟩
  have h₁ : IsLeftTensored (algebraProj q) target := by
    have := (isIsofibration_toAlgebraPart hc).2.1
    have : Quasicategory (NDelta.{u} 1) := by
      first
        | exact quasicategory_nDelta_one.{u}
        | exact FurtherTheory.LeftTensored.quasicategory_nDelta_one.{u}
        | exact Supplements.LeftActions.quasicategory_nDelta_one.{u}
        | (unfold NDelta; infer_instance)
    refine ⟨isDeltaMonoidal_algebraProj hq, (isIsofibration_toAlgebraPart hc).of_isPullback sq,
      ?_, fun e he => ?_, fun n => ?_⟩
    · rw [target_proj]
      exact coCartesianArrowsOver.isCoCartesianFibration_proj hc
    · rw [target_proj] at he
      refine IsCoCartesianEdge.of_isPullback (isPullback_algebraPart q) ?_
      have h₀ : IsCoCartesianEdge q
          ((coCartesianArrowsOver.start q forgetArrows).app (op ⦋1⦌) e) :=
        (coCartesianArrowsOver.isCoCartesianEdge_proj_iff hc e).1 he
      have h₃ := coCartesianArrowsOver.isCoCartesianEdge_finish hc h₀
      rw [← target_fst] at h₃
      exact h₃
    · have e : target ≫ algebraProj q = _ := target_proj
      obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
        (edgeAt forgetArrows (NDelta.pt fun _ => ⦋n⦌))
      obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
        ((NDelta.lastVertexEdge n).map (forgetArrows ≫ arrowEnd lmNerve.{u} 0))
      obtain ⟨F, hF, hFE⟩ := coCartesianArrowsOver.exists_isEquivalence_lift_finishAt hc
        (NDelta.lastVertexEdge n) hG hH (isEquivalence_lift h hG hH)
      let Φ := fibreIsoOfIsPullback (isPullback_algebraPart q) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
      have h' := hFE.iso_comp_iso (Iso.refl _) (Φ.symm ⊗ᵢ Iso.refl _)
      rw [tensorIso_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, lift_map,
        Category.comp_id, Iso.symm_hom] at h'
      rw [(?_ : _ ≫ Φ.inv = fibreMap target e (NDelta.pt fun _ : Fin 1 => ⦋n⦌))] at h'
      · clear hFE
        revert e F
        rw [← target_proj]
        exact fun _ F hF h' => ⟨F, hF, h'⟩
      · refine (Iso.comp_inv_eq Φ).2 ((cancel_mono (Subcomplex.ι _)).1 ?_)
        have hι : Φ.hom ≫ Subcomplex.ι _ =
            Subcomplex.ι (fibre (algebraProj q) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) ≫
              pullback.fst q (deltaOpArrowEnd 1 ≫ lcutGammaNerve) := by
          first
            | exact rfl
            | exact Subcomplex.lift_ι _ (by
                rintro _ _ ⟨x, rfl⟩
                exact Subtype.property (Φ.hom.app _ x))
            | (ext k x; rfl)
        rw [Category.assoc, hι, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, target_fst]
        exact Subcomplex.lift_ι _ _
  have := h₁.isCoCartesianFibration.1
  have := (isCoCartesianFibration_toAlgebraPart hc).1
  have := h₁.isDeltaMonoidal.isCoCartesianFibration.1
  refine Supplements.LeftActions.isLeftTensored_of_isEquivalenceOver h₁
    (CatTransfer.isEquivalenceOver_refl _) (m := (arrowsIso q).inv)
    ⟨by rw [← Category.assoc, h₂], (arrowsIso q).hom, ?_, ?_, ?_⟩ ?_
    (isIsofibration_toAlgebraPart hc)
  · rw [← h₂, Category.assoc, Iso.hom_inv_id_assoc]
  · rw [Iso.inv_hom_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · rw [Iso.hom_inv_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · rw [h₂, Category.comp_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

end InfinityCat.LMLinear
