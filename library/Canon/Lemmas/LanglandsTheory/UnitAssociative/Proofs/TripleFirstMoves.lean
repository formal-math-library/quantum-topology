import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SpectatorLift
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepBracketings

/-!
# The first moves at a point of three steps

The first operator of the left bracketing convolves the first two steps and keeps the third.  At
the restriction to its first output it is slot injective once the convolution of two steps is so
at the points of these two steps, by moves with spectators; at the restriction to its last output
once the move there is a quasi-isomorphism at single inputs.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.isSlotInjective_of_isQuasiIsoAt`: one input;
* `LanglandsTheory.UnitAssociative.forall_isSlotInjective_move_leftSteps`,
  `LanglandsTheory.UnitAssociative.forall_isSlotInjective_move_leftSteps_space`: the first moves.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

/-- A quasi-isomorphism at a single input is slot injective. -/
theorem isSlotInjective_of_isQuasiIsoAt {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k}
    {G : A ⟶ B} {j : Fin B.index.card} {p : Fin A.index.card}
    (hp : fibre G.indexHom j = {p}) (hG : (G.maps j).IsQuasiIsoAt p)
    (e : Fin A.index.card → ℤ) : IsSlotInjective G j e := fun x h =>
  ⟨p, hp.symm.subset (Finset.mem_singleton_self p), mem_boundaries_of_value hp hG x h⟩

section Move

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}
  (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- The move of an operator at a point is a quasi-isomorphism at each single input. -/
abbrev MoveQuasiIso {σ : ComposableArrows O 1} (r : Fin (π.obj (σ.obj 1)).card) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r))) : Prop :=
  ∀ c j, fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map
      (sectionAt F hF σ))).indexHom j = {c} →
    ((levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map
      (sectionAt F hF σ))).maps j).IsQuasiIsoAt c

end Move

namespace UnitAssociative

open LanglandsStatement LanglandsStatement.FactorisationOperad

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})} {k : Type u} [CommRing k]
  [Algebra ℚ k] {β : W ⟶ DGAlgebra k}
  (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- The convolution of the first two of three steps. -/
abbrev joinFirstSteps : ComposableArrows FactorisationOperad.{u + 1} 1 :=
  ComposableArrows.mk₁ (stepsMap joinFirst surjective_joinFirst)

/-- The selection of the first two of three steps. -/
def firstPair : Fin 2 →o Fin 3 := ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_le_castSucc_iff.2 h⟩

/-- It is strictly monotone. -/
theorem strictMono_firstPair : StrictMono firstPair := fun _ _ h => h

/-- The selection of the first two steps, then their convolution. -/
abbrev firstPairSteps : ComposableArrows FactorisationOperad.{u + 1} 2 :=
  selectedSteps firstPair strictMono_firstPair

/-- The convolution of the first two steps, then the selection of its first output. -/
abbrev firstOutputSteps : ComposableArrows FactorisationOperad.{u + 1} 2 :=
  spectatorSteps joinFirst surjective_joinFirst 0

/-- The first operator of the left bracketing. -/
theorem whiskerLeft_leftSteps_first :
    (leftSteps.{u + 1}).whiskerLeft (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
      joinFirstSteps :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The two forms of the first output have one operation. -/
theorem whiskerLeft_firstOutputSteps :
    (firstOutputSteps.{u}).whiskerLeft
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor = joinFirstSteps :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The first moves at a point of three steps.**  At the restrictions of the point to the
outputs of the first operator of the left bracketing they are slot injective in degree `q`: at the
last output as the move there is a quasi-isomorphism at a single input, at the first one as the
convolution of two steps is slot injective at the restrictions, to these steps, of a lift along
the forgotten step. -/
theorem forall_isSlotInjective_move_leftSteps (hW : SSet.leftFibrations (lift ω β)) (Q : W _⦋0⦌)
    (q : ℤ)
    (hone : ∀ (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀
        ((SubOperation.toOperation joinFirstSteps).obj (partAtLevel toFinPtd _ (i := 0) (l := 0)
          (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (1 : Fin 2)))),
      MoveQuasiIso F hF (σ := joinFirstSteps) (1 : Fin 2) b hb)
    (hsel : ∀ (a : W _⦋0⦌) (ha : ω.app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation firstPairSteps).obj (partAtLevel toFinPtd _ (i := 0) (l := 0)
          (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)))),
      FirstMoveQuasiIso F hF (σ := firstPairSteps) (0 : Fin 1) a ha)
    (hlift : ∀ (b : W _⦋0⦌), ω.app _ b = ComposableArrows.mk₀
        ((SubOperation.toOperation firstOutputSteps).obj (partAtLevel toFinPtd _ (i := 0) (l := 0)
          (j := 1) le_rfl (Fin.zero_le _) (0 : Fin 2))) →
      ∃ (a : W _⦋0⦌) (ρ : SSet.Edge a b),
        ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation firstOutputSteps).obj
          (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
            (0 : Fin 1))) ∧
        ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation firstPairSteps).obj
          (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
            (0 : Fin 1))) ∧
        ω.app _ ρ.edge = ComposableArrows.mk₁ ((SubOperation.toOperation firstOutputSteps).map
          (dropLast (positionMap_spectatorSteps joinFirst surjective_joinFirst 0)
            (Fin.zero_le 1))) ∧
        β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (hpair : ∀ (b₁ : W _⦋0⦌) (ρ₁ : SSet.Edge Q b₁)
        (g : partAtLevel toFinPtd leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
            (0 : Fin 1) ⟶
          partAtLevel toFinPtd leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
            (0 : Fin 2)),
      ω.app _ ρ₁.edge = ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map g) →
      β.app _ ρ₁.edge = (DGAlgebra k).σ 0 (β.app _ Q) → ∀ (a : W _⦋0⦌) (ρ : SSet.Edge a b₁),
      ω.app _ ρ.edge = ComposableArrows.mk₁ ((SubOperation.toOperation firstOutputSteps).map
        (dropLast (positionMap_spectatorSteps joinFirst surjective_joinFirst 0)
          (Fin.zero_le 1))) →
      β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a) →
      ∀ (c : W _⦋0⦌) (hc : ω.app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation
          pairSteps).obj (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl
            (Fin.zero_le _) (0 : Fin 1))))
        (ρ' : SSet.Edge a c),
      ω.app _ ρ'.edge = ComposableArrows.mk₁ ((SubOperation.toOperation firstPairSteps).map
        (dropFirst (0 : Fin 1) (le_refl (1 : Fin 3)))) →
      β.app _ ρ'.edge = (DGAlgebra k).σ 0 (β.app _ a) →
      ∀ z, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map (sectionAt F hF pairSteps))) z fun _ => q)
    (i : Fin 2) (b₁ : W _⦋0⦌)
    (hb₁ : ω.app _ b₁ = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)))
    (g : partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1) ⟶
      partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)
    (ρ₁ : SSet.Edge Q b₁)
    (hρ₁ : ω.app _ ρ₁.edge = ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map g))
    (hρ₁β : β.app _ ρ₁.edge = (DGAlgebra k).σ 0 (β.app _ Q)) (z) :
    IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) i b₁
      hb₁).map (sectionAt F hF leftSteps))) z fun _ => q := by
  revert z
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hj := hb₁.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq
      whiskerLeft_leftSteps_first (x := partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2))
        le_rfl (Fin.zero_le _) (0 : Fin 2)) rfl rfl rfl HEq.rfl))
    refine (forall_isSlotInjective_move_restrict F hF whiskerLeft_leftSteps_first (i := (0 : Fin 3))
      (j := 1) rfl rfl (Fin.zero_le 1) HEq.rfl b₁ hb₁ hj q).2 ?_
    have hf := hj.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq
      whiskerLeft_firstOutputSteps (x' := partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 1) le_rfl
        (Fin.zero_le _) (0 : Fin 2)) rfl rfl rfl HEq.rfl).symm)
    obtain ⟨a, ρ, ha, ha', hρ, hρβ⟩ := hlift b₁ hf
    exact forall_isSlotInjective_move_spectator joinFirst surjective_joinFirst 0 firstPair
      strictMono_firstPair joinFirst_eq_zero_iff F hF hW a b₁ ha ha' hf hj ρ hρ hρβ q (hsel a ha')
      (hpair b₁ ρ₁ g hρ₁ hρ₁β a ρ hρ hρβ)
  · intro z
    have hj := hb₁.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq
      whiskerLeft_leftSteps_first (x := partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2))
        le_rfl (Fin.zero_le _) (1 : Fin 2)) rfl rfl rfl HEq.rfl))
    refine (forall_isSlotInjective_move_restrict F hF whiskerLeft_leftSteps_first (i := (0 : Fin 3))
      (j := 1) rfl rfl (Fin.zero_le 1) HEq.rfl b₁ hb₁ hj q).2 (fun p => ?_) z
    have hs := isCorrespondenceSection_sectionAt F hF joinFirstSteps.{u}
    obtain ⟨d, rfl⟩ := (leafPosition hs _).surjective p
    have hone' : Subsingleton (Fin (partAtLevel toFinPtd joinFirstSteps.{u} (i := 0) (l := 0)
        (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (1 : Fin 2)).leaves.card) := by
      refine Fin.subsingleton_iff_le_one.2 (Finset.card_le_one.2 fun x hx y hy => ?_)
      have key : ∀ x : Fin 3, joinFirst x = 1 → x = 2 := by decide
      exact (key x (Option.some_injective _ (SubOperation.mem_leaves.1 hx))).trans
        (key y (Option.some_injective _ (SubOperation.mem_leaves.1 hy))).symm
    let c₀ : Fin (partAtLevel toFinPtd joinFirstSteps.{u} (i := 0) (l := 0) (j := (1 : Fin 2))
        le_rfl (Fin.zero_le _) (1 : Fin 2)).leaves.card :=
      ⟨0, Finset.card_pos.2 ⟨(2 : Fin 3), SubOperation.mem_leaves.2 rfl⟩⟩
    obtain ⟨d', hd'⟩ := exists_leavesMap_move (π := toFinPtd) (σ := joinFirstSteps.{u}) (i := 0)
      (l := 0) (j := 1) le_rfl (Fin.zero_le _) (r := (1 : Fin 2)) c₀
    have hlast : Subsingleton (Fin (partAtLevel toFinPtd joinFirstSteps.{u} (i := 0)
        (l := (1 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) le_rfl (1 : Fin 2)).leaves.card) :=
      Fin.subsingleton_iff_le_one.2 (Finset.card_le_one.2 fun x hx y hy => by
        have h₁ := SubOperation.mem_leaves.1 hx
        have h₂ := SubOperation.mem_leaves.1 hy
        rw [show joinFirstSteps.{u}.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from
          joinFirstSteps.map_id _, congrFun (positionMap_id _ _)] at h₁ h₂
        exact (Option.some_injective _ h₁).trans (Option.some_injective _ h₂).symm)
    obtain rfl : d' = d := hlast.elim d' d
    have hfib : fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) (1 : Fin 2)
        b₁ hj).map (sectionAt F hF joinFirstSteps.{u}))).indexHom (leafPosition hs _ d') =
        {leafPosition hs _ c₀} := by
      rw [fibre_eq_leaves hs (fst_moveEdge ..) d']
      refine (congrArg (Finset.map _) ?_).trans (Finset.map_singleton _ _)
      exact Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hd'⟩, fun x _ => hone'.elim x c₀⟩
    exact isSlotInjective_of_isQuasiIsoAt hfib (hone b₁ hj _ _ hfib) _

section Space

open AlgebraicGeometry ClassicalLanglands LanglandsStatement.FactorisationOperation
open scoped TensorProduct

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

variable (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

include hinv hpush hmul hcomp in
/-- **The first moves at a point of three steps of the local Hecke spaces**, where the lift along
the forgotten step exists. -/
theorem forall_isSlotInjective_move_leftSteps_space
    (hW : SSet.leftFibrations (lift (spaceOperations k H X) (spaceAlgebras k H X)))
    (Q : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (q : ℤ)
    (hone : ∀ b hb, MoveQuasiIso F hF (σ := joinFirstSteps.{u}) (1 : Fin 2) b hb)
    (hsel : ∀ a ha, FirstMoveQuasiIso F hF (σ := firstPairSteps.{u}) (0 : Fin 1) a ha)
    (hpair : ∀ (b₁ : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
        (ρ₁ : SSet.Edge Q b₁)
        (g : partAtLevel toFinPtd leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
            (0 : Fin 1) ⟶
          partAtLevel toFinPtd leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
            (0 : Fin 2)),
      (spaceOperations k H X).app _ ρ₁.edge =
        ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map g) →
      (spaceAlgebras k H X).app _ ρ₁.edge =
        (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ Q) →
      ∀ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (ρ : SSet.Edge a b₁),
      (spaceOperations k H X).app _ ρ.edge =
        ComposableArrows.mk₁ ((SubOperation.toOperation firstOutputSteps).map
          (dropLast (positionMap_spectatorSteps joinFirst surjective_joinFirst 0)
            (Fin.zero_le 1))) →
      (spaceAlgebras k H X).app _ ρ.edge = (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ a) →
      ∀ (c : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
        (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation
          pairSteps).obj (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl
            (Fin.zero_le _) (0 : Fin 1))))
        (ρ' : SSet.Edge a c),
      (spaceOperations k H X).app _ ρ'.edge =
        ComposableArrows.mk₁ ((SubOperation.toOperation firstPairSteps).map
          (dropFirst (0 : Fin 1) (le_refl (1 : Fin 3)))) →
      (spaceAlgebras k H X).app _ ρ'.edge = (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ a) →
      ∀ z, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map (sectionAt F hF pairSteps))) z fun _ => q)
    (i : Fin 2) (b₁ : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hb₁ : (spaceOperations k H X).app _ b₁ = ComposableArrows.mk₀
      ((SubOperation.toOperation leftSteps).obj
        (partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)))
    (g : partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1) ⟶
      partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)
    (ρ₁ : SSet.Edge Q b₁) (hρ₁ : (spaceOperations k H X).app _ ρ₁.edge =
      ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map g))
    (hρ₁β : (spaceAlgebras k H X).app _ ρ₁.edge =
      (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ Q)) (z) :
    IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) i b₁
      hb₁).map (sectionAt F hF leftSteps))) z fun _ => q :=
  forall_isSlotInjective_move_leftSteps F hF hW Q q hone hsel
    (fun b hb => exists_spectatorLift joinFirst surjective_joinFirst 0 hinv hpush hmul hcomp
      firstPair strictMono_firstPair joinFirst_eq_zero_iff b hb)
    hpair i b₁ hb₁ g ρ₁ hρ₁ hρ₁β z

end Space

end UnitAssociative

end LanglandsTheory

end
