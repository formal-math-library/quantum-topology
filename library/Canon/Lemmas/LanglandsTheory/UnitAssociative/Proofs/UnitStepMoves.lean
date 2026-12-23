import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.BracketingOperations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepSelection
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleFirstPairs
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleStepMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitLineValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpectatorTensor

/-!
# The first moves of bracketings at a point whose steps are one point

For the image of the trivial representations the move at an output with one input is a tensor
product on homology.  At a point of steps over a field algebra, each of whose steps is one point,
so is the move at an output with two inputs, by a lift along the forgotten steps, as soon as the
move of two steps is one wherever both steps are that point.  So the first moves of bracketings at
the point are tensor products on homology.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.forall_isHomologyTensor_move_of_uniqueInputs`: one input;
* `LanglandsTheory.UnitAssociative.forall_isHomologyTensor_move_pair`: two inputs;
* `LanglandsTheory.UnitAssociative.forall_isHomologyTensor_firstMove_steps`: the first moves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Koszul
  ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.FactorisationOperad (toFinPtd)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

section Operations

variable {p q : ℕ} (f : Fin (p + 1) →o Fin (q + 1)) (hf : Function.Surjective f)

/-- The convolution of the steps over each output, then of the outputs. -/
abbrev groupedSteps : ComposableArrows FactorisationOperad.{u + 1} 2 :=
  ComposableArrows.mk₂ (stepsMap f hf) (stepsMap (all (q + 1)) (surjective_all q))

/-- Its whole has the operation of all the steps at once. -/
theorem toOperation_groupedSteps :
    (SubOperation.toOperation (groupedSteps.{u} f hf)).obj (partAtLevel toFinPtd _ (i := 0)
      (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)) = Translations.stepsOperation.{u} p :=
  congrArg (fun h => (⟨steps.{u + 1} (p + 1), steps 1, h, (0 : Fin 1)⟩ :
      FactorisationOperation.{u + 1}))
    (stepsMap_comp f hf (all (q + 1)) (surjective_all q))

/-- The restriction to an output lies over the map to the part there. -/
theorem mk₁_toJoinedPart (b₀ : Fin (q + 1))
    (hkeep : positionMap toFinPtd ((groupedSteps.{u} f hf).map
      (homOfLE (Fin.le_last (1 : Fin 3)))) b₀ = some (0 : Fin 1)) :
    ComposableArrows.mk₁ ((SubOperation.toOperation (groupedSteps.{u} f hf)).map
        (dropLast hkeep (Fin.zero_le 1))) =
      ComposableArrows.mk₁ (toJoinedPart.{u} f hf b₀) := by
  refine ComposableArrows.ext₁ (toOperation_groupedSteps f hf) rfl (Operation.Hom.ext ?_ ?_)
  · change _ = (eqToHom (toOperation_groupedSteps.{u} f hf)).pre ≫ 𝟙 _ ≫ 𝟙 _
    rw [(operation_eqToHom _).1, Category.comp_id]
    exact ((groupedSteps.{u} f hf).map_id 0).trans (Category.id_comp _).symm
  · change _ = (𝟙 _ ≫ stepsMap (all (q + 1)) (surjective_all q)) ≫
      (eqToHom (toOperation_groupedSteps.{u} f hf)).post
    rw [(operation_eqToHom _).2, Category.id_comp]
    exact (Category.comp_id _).symm

variable (b₀ : Fin (q + 1)) {m : ℕ} (ι : Fin (m + 1) →o Fin (p + 1)) (hι : StrictMono ι)
  (hfι : ∀ a, f a = b₀ ↔ ∃ c, ι c = a)

/-- The lift along the forgotten steps lies over the part at the kept output. -/
theorem mk₁_dropLast_spectatorSteps :
    ComposableArrows.mk₁ ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).map
        (dropLast (positionMap_spectatorSteps f hf b₀) (Fin.zero_le 1))) =
      ComposableArrows.mk₁ (spectatorPart.{u} f hf b₀) :=
  congrArg ComposableArrows.mk₁
    (Operation.Hom.ext ((spectatorSteps.{u} f hf b₀).map_id (0 : Fin 3)) rfl)

include hfι in
/-- The restriction to the steps over the output lies over the selection. -/
theorem mk₁_dropFirst_selectedSteps :
    ComposableArrows.mk₁ ((SubOperation.toOperation (selectedSteps.{u} ι hι)).map
        (dropFirst (π := toFinPtd) (σ := selectedSteps ι hι) (0 : Fin 1) (le_refl (1 : Fin 3)))) =
      ComposableArrows.mk₁ (toSelected.{u} f hf b₀ ι hι hfι) := by
  have hobj : (SubOperation.toOperation (selectedSteps.{u} ι hι)).obj (partAtLevel toFinPtd
      (selectedSteps.{u} ι hι) (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)) =
        keptOperation.{u} f hf b₀ :=
    (congrArg (fun h => (⟨steps.{u + 1} (p + 1), steps 1, h, (0 : Fin 1)⟩ :
      FactorisationOperation.{u + 1}))
      (stepsMap_comp_selectSteps f hf b₀ ι hι hfι)).symm
  refine ComposableArrows.ext₁ hobj rfl (Operation.Hom.ext ?_ ?_)
  · change _ = (eqToHom hobj).pre ≫ selectSteps ι hι.injective ≫ 𝟙 _
    rw [(operation_eqToHom _).1, Category.comp_id]
    exact (Category.id_comp _).symm
  · change _ = (𝟙 _ ≫ 𝟙 _) ≫ (eqToHom hobj).post
    rw [(operation_eqToHom _).2, Category.id_comp]
    exact ((selectedSteps.{u} ι hι).map_id 2).trans (Category.id_comp _).symm

end Operations

section Space

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

/-- The move of two steps is a tensor product on homology at the points over the algebra whose
two steps are one chain. -/
def PairMovesTensor (R : (DGAlgebra k) _⦋0⦌) (P : RootedChainPoint.{u, u + 1} k H X) : Prop :=
  ∀ (c : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation
      pairSteps).obj (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl
        (Fin.zero_le _) (0 : Fin 1))))
    (C : RootedChainPoint.{u, u + 1} k H X), chainsOf c = ComposableArrows.mk₀ C →
    algebrasOf c = R → (∀ b : Fin 2, IsStep b C P) →
    ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
      (0 : Fin 1) c hc).map (sectionAt F hF pairSteps))) i

/-- The end of an edge over a constant algebra has that algebra. -/
theorem algebrasOf_tgt {v w : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    (e : SSet.Edge v w) {R : (DGAlgebra k) _⦋0⦌}
    (he : algebrasOf e.edge = (DGAlgebra k).σ 0 R) : algebrasOf w = R := by
  rw [← e.tgt_eq]
  exact (SSet.δ_naturality_apply _ 0 e.edge).trans
    ((congrArg ((DGAlgebra k).δ 0) he).trans (SSet.δ_comp_σ_self_apply 0 _))

end Space

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  (hH : HopfAlgebra.IsReductive k H)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hH in
/-- **At an output with one input the move is a tensor product on homology.** -/
theorem forall_isHomologyTensor_move_of_uniqueInputs
    (σ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (r : Fin (toFinPtd.obj (σ.obj 1)).card)
    (h : ∃! x, positionMap toFinPtd (σ.map (homOfLE (Fin.zero_le 1))) x = some r)
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation σ).obj (partAtLevel toFinPtd σ (i := 0) (l := 0) (j := 1) le_rfl
        (Fin.zero_le _) r))) :
    ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a
      ha).map (sectionAt (unitImage S) (unitImage_proj hS) σ))) i := by
  have hs := isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS) σ
  obtain ⟨x, hx, hu⟩ := h
  intro i
  obtain ⟨d, rfl⟩ := (leafPosition hs _).surjective i
  have hfirst : Subsingleton (Fin (partAtLevel toFinPtd σ (i := 0) (l := 0) (j := 1) le_rfl
      (Fin.zero_le _) r).leaves.card) :=
    Fin.subsingleton_iff_le_one.2 (Finset.card_le_one.2 fun y hy z hz =>
      (hu y (SubOperation.mem_leaves.1 hy)).trans (hu z (SubOperation.mem_leaves.1 hz)).symm)
  have hlast : Subsingleton (Fin (partAtLevel toFinPtd σ (i := 0) (l := (1 : Fin 2))
      (j := (1 : Fin 2)) (Fin.zero_le _) le_rfl r).leaves.card) :=
    Fin.subsingleton_iff_le_one.2 (Finset.card_le_one.2 fun y hy z hz => by
      have h₁ := SubOperation.mem_leaves.1 hy
      have h₂ := SubOperation.mem_leaves.1 hz
      rw [show σ.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from σ.map_id _,
        congrFun (positionMap_id _ _)] at h₁ h₂
      exact (Option.some_injective _ h₁).trans (Option.some_injective _ h₂).symm)
  let c₀ : Fin (partAtLevel toFinPtd σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
      r).leaves.card := ⟨0, Finset.card_pos.2 ⟨x, SubOperation.mem_leaves.2 hx⟩⟩
  obtain ⟨d', hd'⟩ := exists_leavesMap_move (π := toFinPtd) (σ := σ) (i := 0) (l := 0) (j := 1)
    le_rfl (Fin.zero_le _) (r := r) c₀
  obtain rfl : d' = d := hlast.elim d' d
  have hfib : fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map
      (sectionAt (unitImage S) (unitImage_proj hS) σ))).indexHom (leafPosition hs _ d') =
        {leafPosition hs _ c₀} := by
    rw [fibre_eq_leaves hs (fst_moveEdge ..) d']
    refine (congrArg (Finset.map _) ?_).trans (Finset.map_singleton _ _)
    exact Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hd'⟩, fun y _ => hfirst.elim y c₀⟩
  exact isHomologyTensor_of_bijective_unaryClass _ _ hfib (bijective_unaryClass_of_isQuasiIsoAt _
    hfib (isQuasiIsoAt_moveEdge_of_uniqueInputs hH
      (fun y z hy hz => (hu y hy).trans (hu z hz).symm) hs
      (isUniversalValue_unitImage hH hS σ r) a ha hfib))

include hH in
/-- **The selection of an output moves by tensor products on homology.** -/
theorem lastMovesTensor_spectatorSteps {p q' : ℕ} (f : Fin p →o Fin q')
    (hf : Function.Surjective f) (b₀ : Fin q')
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) :
    LastMovesTensor (unitImage S) (unitImage_proj hS) (σ := spectatorSteps.{u} f hf b₀)
      (0 : Fin 1) a := by
  intro c hc _ _ _
  let τ : ComposableArrows FactorisationOperad.{u + 1} 1 := ComposableArrows.mk₁
    (selectSteps (fun _ : Fin 1 => b₀) (Function.injective_of_subsingleton _))
  have hτ : (spectatorSteps.{u} f hf b₀).whiskerLeft
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor = τ :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hc₁ := hc.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq hτ
    (x := partAtLevel toFinPtd τ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _)
      (0 : Fin 1)) rfl rfl rfl HEq.rfl))
  refine (forall_isHomologyTensor_move_restrict (unitImage S) (unitImage_proj hS) hτ
    (i := (1 : Fin 3)) (j := 2) rfl rfl (Fin.le_last 1) HEq.rfl c hc hc₁).2 ?_
  exact forall_isHomologyTensor_move_of_uniqueInputs hH hS τ (0 : Fin 1)
    ⟨b₀, (positionMap_selectSteps_eq_some.{u + 1} (fun _ : Fin 1 => b₀)
      (Function.injective_of_subsingleton _) (b := (0 : Fin 1))).2 rfl, fun y hy =>
      ((positionMap_selectSteps_eq_some.{u + 1} (fun _ : Fin 1 => b₀)
        (Function.injective_of_subsingleton _) (b := (0 : Fin 1))).1 hy).symm⟩ c hc₁

variable {p q : ℕ} (f : Fin (p + 1) →o Fin (q + 1)) (hf : Function.Surjective f)

include hH in
/-- **At an output with two inputs of a point whose steps are one chain, the move is a tensor
product on homology**, if that of two steps is one where both steps are that chain. -/
theorem forall_isHomologyTensor_move_pair (b₀ : Fin (q + 1)) (ι : Fin 2 →o Fin (p + 1))
    (hι : StrictMono ι) (hfι : ∀ a, f a = b₀ ↔ ∃ c, ι c = a)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {P : RootedChainPoint.{u, u + 1} k H X}
    (hpair : PairMovesTensor (unitImage S) (unitImage_proj hS) (algebraVertex R) P)
    {Q b : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    {Y : RootedChainPoint.{u, u + 1} k H X} (hQ : chainsOf Q = ComposableArrows.mk₀ Y)
    (hQR : algebrasOf Q = algebraVertex R) (hY : ∀ i, IsStep (p := p) i Y P) (ρ : SSet.Edge Q b)
    (hρ : (spaceOperations k H X).app _ ρ.edge =
      ComposableArrows.mk₁ (toJoinedPart.{u} f hf b₀))
    (hρβ : algebrasOf ρ.edge = (DGAlgebra k).σ 0 (algebrasOf Q))
    (hb : (spaceOperations k H X).app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation
      (ComposableArrows.mk₁ (stepsMap.{u + 1} f hf))).obj (partAtLevel toFinPtd _ (i := 0)
        (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) b₀))) :
    ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) b₀ b
      hb).map (sectionAt (unitImage S) (unitImage_proj hS)
        (ComposableArrows.mk₁ (stepsMap.{u + 1} f hf))))) i := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hW := LanglandsSpectral.leftFibrations_localOperations hL
  have hfirst : (spectatorSteps.{u} f hf b₀).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap.{u + 1} f hf) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hb' := hb.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq hfirst
    (x' := partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) b₀)
    rfl rfl rfl HEq.rfl).symm)
  obtain ⟨a, e, ha, ha', he, heβ⟩ := exists_spectatorLift f hf b₀
    (invertible_runDet_chainPoint (X := X) hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') ι hι hfι b hb'
  have hbR : algebrasOf b = algebraVertex R := (algebrasOf_tgt ρ hρβ).trans hQR
  have haR : algebrasOf a = algebraVertex R := (algebrasOf_tgt e heβ).symm.trans hbR
  have hA : IsField (vertexTuple ((sectionAt (unitImage S) (unitImage_proj hS)
      (spectatorSteps.{u} f hf b₀)).app _ (pointOf (partAtLevel toFinPtd
        (spectatorSteps.{u} f hf b₀) (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _)
        (0 : Fin 1)) a ha).point)).alg.zeroHomology :=
    isField_scalars_section (isCorrespondenceSection_sectionAt _ _ _) hR
      ((congrArg _ (val_pointOf ..)).trans haR)
  refine forall_isHomologyTensor_move_spectator f hf b₀ ι hι hfι (unitImage S) (unitImage_proj hS)
    hW a b ha ha' hb' hb e he heβ hA (firstMoveQuasiIso_selectedSteps hH hS ι hι hW a ha')
    (lastMovesTensor_spectatorSteps hH hS f hf b₀ a) fun c hc ρ' hρ' hρ'β => ?_
  obtain ⟨B, hB, -, -⟩ := exists_chain_of_spacePoint b
  obtain ⟨A, hA', -, -⟩ := exists_chain_of_spacePoint a
  obtain ⟨C, hC, -, -⟩ := exists_chain_of_spacePoint c
  obtain ⟨r, -, hr⟩ := exists_isMapOver_of_spaceEdge hQ hB ρ hρβ (toJoinedPart f hf b₀) hρ
  obtain ⟨l, -, hl⟩ := exists_isMapOver_of_spaceEdge hA' hB e heβ (spectatorPart f hf b₀)
    (he.trans (mk₁_dropLast_spectatorSteps f hf b₀))
  obtain ⟨g, -, hg⟩ := exists_isMapOver_of_spaceEdge hA' hC ρ' hρ'β (toSelected f hf b₀ ι hι hfι)
    (hρ'.trans (mk₁_dropFirst_selectedSteps f hf b₀ ι hι hfι))
  exact hpair c hc C hC ((algebrasOf_tgt ρ' hρ'β).trans haR) fun z =>
    isStep_of_selection (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL)
      (invertible_runDet_chainPoint (X := X) hH)
      (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') f hf b₀ ι hι hfι hr hl hg z (hY _)

include hH in
/-- **The first move of a grouping of steps at a point whose steps are one chain is a tensor
product on homology**, if every output has one input or two and that of two steps is one where
both steps are that chain. -/
theorem forall_isHomologyTensor_firstMove_steps
    (hcases : ∀ b₀, (∀ x y, f x = b₀ → f y = b₀ → x = y) ∨
      ∃ ι : Fin 2 →o Fin (p + 1), StrictMono ι ∧ ∀ a, f a = b₀ ↔ ∃ c, ι c = a)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {P : RootedChainPoint.{u, u + 1} k H X}
    (hpair : PairMovesTensor (unitImage S) (unitImage_proj hS) (algebraVertex R) P)
    {Q : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    {Y : RootedChainPoint.{u, u + 1} k H X} (hQ : chainsOf Q = ComposableArrows.mk₀ Y)
    (hQR : algebrasOf Q = algebraVertex R) (hY : ∀ i, IsStep (p := p) i Y P)
    (ha : (spaceOperations k H X).app _ Q = ComposableArrows.mk₀
      ((SubOperation.toOperation (groupedSteps.{u} f hf)).obj (partAtLevel toFinPtd _ (i := 0)
        (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)))) :
    ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
      (0 : Fin 1) Q ha).map (sectionAt (unitImage S) (unitImage_proj hS)
        (groupedSteps.{u} f hf)))) i := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hW := LanglandsSpectral.leftFibrations_localOperations hL
  refine forall_isHomologyTensor_firstMove (unitImage S) (unitImage_proj hS) hW
    (positionMap_monotone f hf (all (q + 1)) (surjective_all q) 0 1 (Fin.zero_le _)) Q ha
    fun (b₀ : Fin (q + 1)) hkeep b hb ρ hρ hρβ => ?_
  have hfirst : (groupedSteps.{u} f hf).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap.{u + 1} f hf) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hb₁ := hb.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq hfirst
    (x := partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) b₀)
    rfl rfl rfl HEq.rfl))
  refine (forall_isHomologyTensor_move_restrict (unitImage S) (unitImage_proj hS) hfirst
    (i := (0 : Fin 3)) (j := 1) rfl rfl (Fin.zero_le 1) HEq.rfl b hb hb₁).2 ?_
  obtain hone | ⟨ι, hι, hfι⟩ := hcases b₀
  · obtain ⟨x, hx⟩ := hf b₀
    exact forall_isHomologyTensor_move_of_uniqueInputs hH hS
      (ComposableArrows.mk₁ (stepsMap.{u + 1} f hf)) b₀
      ⟨x, congrArg some hx, fun y hy => hone y x (Option.some_injective _ hy) hx⟩ b hb₁
  · exact forall_isHomologyTensor_move_pair hH hS f hf b₀ ι hι hfι hR hpair hQ hQR hY ρ
      (hρ.trans (mk₁_toJoinedPart f hf b₀ hkeep)) hρβ hb₁

end LanglandsTheory.UnitAssociative

end
