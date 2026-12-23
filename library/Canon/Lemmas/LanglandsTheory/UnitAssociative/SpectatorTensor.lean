import Canon.Lemmas.LanglandsTheory.UnitAssociative.TensorMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnitPoints

/-!
# Tensor products on homology with spectators

If a chain of two operators has the same composite as a selection followed by an operator, the
move of its first operator at an output kept by the second is a tensor product on homology as soon
as the selection moves by quasi-isomorphisms, the operator is one at the restriction, and so is
the second operator of the chain, over a field.  So a convolution of some steps of many is one at
an output as soon as that of these steps alone is.

## Main results

* `LanglandsTheory.forall_isHomologyTensor_lastMove`,
  `LanglandsTheory.forall_isHomologyTensor_firstMove`: moves at a point from those at restrictions;
* `LanglandsTheory.forall_isHomologyTensor_move_of_selection`: the general statement;
* `LanglandsTheory.UnitAssociative.forall_isHomologyTensor_move_spectator`: steps with spectators.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

namespace LanglandsTheory

section Composite

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] [Algebra ℚ k] {β : W ⟶ DGAlgebra k}
  (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)
  {σ σ' : ComposableArrows O 2} {τ : ComposableArrows O 1} {θ : Fin 2 →o Fin 3} (hθ₀ : θ 0 = 0)
  (hθ₁ : θ 1 = 2) (h : σ.whiskerLeft θ.monotone.functor = τ)
  (h' : σ'.whiskerLeft θ.monotone.functor = τ) {r : Fin (π.obj (σ.obj 2)).card}
  {r' : Fin (π.obj (σ'.obj 2)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀)
  (hr' : r' ≍ r₀)

/-- The move of the second operator of a chain at the restriction of a point to its inputs is a
tensor product on homology everywhere. -/
abbrev LastMovesTensor {σ : ComposableArrows O 2} (r : Fin (π.obj (σ.obj 2)).card) (a : W _⦋0⦌) :
    Prop :=
  ∀ (c : W _⦋0⦌) (hc : ω.app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r)))
    (ρ : SSet.Edge a c),
    ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (dropFirst r (le_refl (1 : Fin 3)))) →
    β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a) →
    ∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2) r c
      hc).map (sectionAt F hF σ))) p

/-- **The second move at a point** is a tensor product on homology as that at the restriction. -/
theorem forall_isHomologyTensor_lastMove (hW : SSet.leftFibrations (lift ω β))
    (hm₂ : ∀ a a' c c', a ≤ a' →
      positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) a = some c →
      positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) a' = some c' → c ≤ c')
    (a : W _⦋0⦌) (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (H : LastMovesTensor F hF r a) :
    ∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) r a
      ha).map (sectionAt F hF σ))) p := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  obtain ⟨c, ρ, hc, hρ, hρβ⟩ := exists_restriction hW (dropFirst r (le_refl (1 : Fin 3))) a ha
  intro p
  obtain ⟨d, rfl⟩ := (leafPosition hs _).surjective p
  let d' : Fin (partAtLevel π σ (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r).leaves.card :=
    ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos (card_leaves_last (σ := σ) _).symm⟩
  obtain ⟨d₀, hd₀⟩ := exists_leaves_single (dropFirst r (Fin.le_last (1 : Fin 3))) d'
  obtain rfl : d₀ = d :=
    (Fin.subsingleton_iff_le_one.2 (card_leaves_last (σ := σ) _).le).elim _ _
  exact isHomologyTensor_move hs (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) (le_refl 1)
    (le_refl 2) (dropFirst r (le_refl 1)) (dropFirst r (Fin.le_last 1)) a c ha hc ρ hρ hρβ
    (leavesMap_monotone _ hm₂) (d' := d')
    (Finset.mem_filter.1 (hd₀.symm.subset (Finset.mem_singleton_self _))).2 (H c hc ρ hρ hρβ _)

/-- **The first move at a point** is a tensor product on homology as those of the first operator
at the restrictions to the single positions of the middle level over the output. -/
theorem forall_isHomologyTensor_firstMove (hW : SSet.leftFibrations (lift ω β))
    (hm : ∀ a a' c c', a ≤ a' →
      positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a = some c →
      positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a' = some c' → c ≤ c')
    (a : W _⦋0⦌) (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (H : ∀ r₁ (hkeep : positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r)
      (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
        (partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₁)))
      (ρ : SSet.Edge a b), ω.app _ ρ.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation σ).map (dropLast hkeep (Fin.zero_le 1))) →
      β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a) →
      ∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁ b
        hb).map (sectionAt F hF σ))) p) :
    ∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r a
      ha).map (sectionAt F hF σ))) p := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  intro p
  obtain ⟨d, rfl⟩ := (leafPosition hs _).surjective p
  let r₁ := (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _)
    r).leaves.orderEmbOfFin rfl d
  have hkeep : positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r :=
    SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ rfl d)
  obtain ⟨b, ρ, hb, hρ, hρβ⟩ :=
    exists_restriction hW (dropLast hkeep (Fin.zero_le (1 : Fin 3))) a ha
  have hmem : r₁ ∈ (partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl
      r₁).leaves := by
    rw [SubOperation.mem_leaves, show σ.map (homOfLE (le_refl (1 : Fin 3))) = 𝟙 _ from σ.map_id _,
      positionMap_id]
  obtain ⟨d', hd'⟩ : ∃ d', (partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl
      r₁).leaves.orderEmbOfFin rfl d' = r₁ :=
    ⟨_, congrArg Subtype.val ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨r₁, hmem⟩)⟩
  exact isHomologyTensor_move hs (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) (le_refl 0)
    (le_refl 1) (dropLast hkeep (Fin.zero_le 1)) (dropLast hkeep le_rfl) a b ha hb ρ hρ hρβ
    (leavesMap_monotone _ hm) (d' := d')
    ((leavesMap_eq_some_iff _).2 ((positionMap_levelEq (dropLast hkeep le_rfl) _).trans
      (congrArg some hd'.symm)))
    (H r₁ hkeep b hb ρ hρ hρβ _)

variable (hone : (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _)
    r).leaves.card = 1)
  (hm : ∀ a a' c c', a ≤ a' → positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a = some c →
    positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a' = some c' → c ≤ c')
  (hm' : ∀ a a' c c', a ≤ a' →
    positionMap π (σ'.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a = some c →
    positionMap π (σ'.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a' = some c' → c ≤ c')

include hθ₀ hθ₁ h h' hr hr' hone hm hm' in
/-- **Moves with spectators**: over a field the first move of a chain at an output kept by the
second is a tensor product on homology, if a second chain with the same composite first selects
and both second operators are ones at the restrictions. -/
theorem forall_isHomologyTensor_move_of_selection (hW : SSet.leftFibrations (lift ω β))
    {r₁ : Fin (π.obj (σ.obj 1)).card}
    (hkeep : positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r)
    (hm₂ : ∀ a a' c c', a ≤ a' →
      positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) a = some c →
      positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) a' = some c' → c ≤ c')
    (hm₂' : ∀ a a' c c', a ≤ a' →
      positionMap π (σ'.map (homOfLE (Fin.le_last (1 : Fin 3)))) a = some c →
      positionMap π (σ'.map (homOfLE (Fin.le_last (1 : Fin 3)))) a' = some c' → c ≤ c')
    (a b : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (ha' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r')))
    (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₁)))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (dropLast hkeep (Fin.zero_le 1))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (hA : IsField (vertexTuple ((sectionAt F hF σ).app _ (pointOf (partAtLevel π σ (i := 0)
      (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r) a ha).point)).alg.zeroHomology)
    (hq : FirstMoveQuasiIso F hF r' a ha')
    (H : LastMovesTensor F hF r a) (H' : LastMovesTensor F hF r' a) :
    ∀ p, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁ b
      hb).map (sectionAt F hF σ))) p := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  have hs' := isCorrespondenceSection_sectionAt F hF σ'
  refine forall_isHomologyTensor_move_small hs (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
    (le_refl 0) (le_refl 1) (dropLast hkeep (Fin.zero_le 1)) (dropLast hkeep le_rfl) a b ha hb ρ hρ
    hρβ (leavesMap_monotone _ hm) fun p => ?_
  obtain ⟨T⟩ := nonempty_compStruct_moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 1) r a
    (Fin.le_last 1) (le_refl (2 : Fin 3)) ha
  obtain ⟨T'⟩ := nonempty_compStruct_moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 1) r' a
    (Fin.le_last 1) (le_refl (2 : Fin 3)) ha'
  let xa := partAtLevel π τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₀
  let xc := partAtLevel π τ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl r₀
  have ga : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj xa) :=
    ha.trans (congrArg _ (toOperation_obj_eq h hθ₀.symm hθ₀.symm hθ₁.symm hr))
  obtain ⟨c, rfl⟩ := (leafPosition hs _).surjective p
  obtain ⟨d, hd⟩ := exists_leavesMap_move (Fin.zero_le (1 : Fin 3)) (Fin.le_last 1) (r := r) c
  have hi : fibre (levelEdgeMap ((moveEdge (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) r a ha).map
      (sectionAt F hF σ))).indexHom (leafPosition hs _ d) = {leafPosition hs _ c} := by
    refine (fibre_eq_leaves hs (fst_moveEdge ..) d).trans
      ((congrArg (Finset.map _) ?_).trans (Finset.map_singleton _ _))
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩,
      fun c' _ => (Fin.subsingleton_iff_le_one.2 hone.le).elim c' c⟩
  have hcard : (partAtLevel π σ' (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl r').leaves.card =
      (partAtLevel π σ (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl r).leaves.card :=
    (card_leaves_last _).trans (card_leaves_last _).symm
  refine IsHomologyTensor.of_composites (T.map _) (T'.map _) ?_ ?_ ?_
    (j := leafPosition hs _ d) (j₁ := leafPosition hs' _ (Fin.cast hcard.symm d)) rfl hi
    (fun n => (UnitAssociative.IsTensorMove.of_isHomologyTensor hA
      (forall_isHomologyTensor_lastMove F hF hW hm₂ a ha H)).injective _ _ hi n)
    (bijective_zeroHomologyMap_of_constant ?_)
    (crossing_eq_zero_of_leaves hs (fst_moveEdge ..) (leavesMap_monotone _ hm))
    (crossing_eq_zero_of_leaves hs' (fst_moveEdge ..) (leavesMap_monotone _ hm'))
    (fun d' _ => hq d') (forall_isHomologyTensor_lastMove F hF hW hm₂' a ha' H' _)
  · exact (sectionAt_point_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' (pointOf xa a ga) _
      ((val_pointOf ..).trans (val_pointOf ..).symm)).trans
      (sectionAt_point_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr (pointOf xa a ga) _
        ((val_pointOf ..).trans (val_pointOf ..).symm)).symm
  · exact (sectionAt_point_eq F hF h' hθ₀.symm hθ₁.symm hθ₁.symm hr' (pointOf xc a ga) _
      ((val_pointOf ..).trans (val_pointOf ..).symm)).trans
      (sectionAt_point_eq F hF h hθ₀.symm hθ₁.symm hθ₁.symm hr (pointOf xc a ga) _
        ((val_pointOf ..).trans (val_pointOf ..).symm)).symm
  · exact (sectionAt_edge_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' hθ₀.symm hθ₁.symm hθ₁.symm hr'
      (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ga).edge _ (fst_moveEdge ..)
      (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)).trans
      (sectionAt_edge_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr hθ₀.symm hθ₁.symm hθ₁.symm hr
      (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ga).edge _ (fst_moveEdge ..)
      (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)).symm
  · exact (moduleFamilyToAlgebra_section hs' _).trans
      ((congrArg (β.app (op ⦋1⦌)) (snd_moveEdge ..)).trans ((SSet.σ_naturality_apply β 0 a).trans
        (congrArg ((DGAlgebra k).σ 0) ((congrArg (β.app _) (val_pointOf _ a ha').symm).trans
          (moduleFamilyToAlgebra_section hs' _).symm))))

end Composite

namespace UnitAssociative

open LanglandsStatement LanglandsStatement.FactorisationOperad

variable {p q' m : ℕ} (f : Fin p →o Fin q') (hf : Function.Surjective f) (b₀ : Fin q')
  (ι : Fin (m + 1) →o Fin p) (hι : StrictMono ι) (hfι : ∀ a, f a = b₀ ↔ ∃ c, ι c = a)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})} {k : Type u} [CommRing k]
  [Algebra ℚ k] {β : W ⟶ DGAlgebra k}
  (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

include hι hfι in
/-- **Steps with spectators.**  Over a field the convolution of some steps of many is a tensor
product on homology at a point over their output as soon as the selection of these steps moves by
quasi-isomorphisms, and the selection of the output and the convolution of these steps alone are
tensor products on homology at the restrictions of a point over it. -/
theorem forall_isHomologyTensor_move_spectator (hW : SSet.leftFibrations (lift ω β))
    (a b : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).obj
        (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (ha' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation (selectedSteps.{u} ι hι)).obj
      (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (hb : ω.app _ b = ComposableArrows.mk₀
      ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).obj
        (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) b₀)))
    (hb₁ : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation
      (ComposableArrows.mk₁ (stepsMap.{u + 1} f hf))).obj
        (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) b₀)))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).map
        (dropLast (positionMap_spectatorSteps f hf b₀) (Fin.zero_le 1))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (hA : IsField (vertexTuple ((sectionAt F hF (spectatorSteps.{u} f hf b₀)).app _
      (pointOf (partAtLevel toFinPtd (spectatorSteps.{u} f hf b₀) (i := 0) (l := 1) (j := 2)
        (Fin.zero_le _) (Fin.le_last _) (0 : Fin 1)) a ha).point)).alg.zeroHomology)
    (hq : FirstMoveQuasiIso F hF (σ := selectedSteps.{u} ι hι) (0 : Fin 1) a ha')
    (hout : LastMovesTensor F hF (σ := spectatorSteps.{u} f hf b₀) (0 : Fin 1) a)
    (H : ∀ (c : W _⦋0⦌) (hc : ω.app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation
        (ComposableArrows.mk₁ (stepsMap.{u + 1} (all (m + 1)) (surjective_all m)))).obj
          (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _)
            (0 : Fin 1))))
        (ρ' : SSet.Edge a c),
      ω.app _ ρ'.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation (selectedSteps.{u} ι hι)).map
          (dropFirst (0 : Fin 1) (le_refl (1 : Fin 3)))) →
      β.app _ ρ'.edge = (DGAlgebra k).σ 0 (β.app _ a) →
      ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map (sectionAt F hF
          (ComposableArrows.mk₁ (stepsMap.{u + 1} (all (m + 1)) (surjective_all m)))))) i) :
    ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) b₀ b
      hb₁).map (sectionAt F hF (ComposableArrows.mk₁ (stepsMap.{u + 1} f hf))))) i := by
  have hfirst : (spectatorSteps.{u} f hf b₀).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap.{u + 1} f hf) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hlast : (selectedSteps.{u} ι hι).whiskerLeft
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap.{u + 1} (all (m + 1)) (surjective_all m)) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (forall_isHomologyTensor_move_restrict F hF hfirst rfl rfl (Fin.zero_le 1) HEq.rfl b hb
    hb₁).1 ?_
  refine forall_isHomologyTensor_move_of_selection F hF
    (θ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom) rfl rfl rfl
    (whiskerLeft_spectatorSteps f hf b₀ ι hι hfι).symm (r₀ := (0 : Fin 1)) HEq.rfl HEq.rfl
    ?_ (fun x x' c c' h hc hc' => ?_) (fun x x' c c' h hc hc' => ?_) hW
    (positionMap_spectatorSteps f hf b₀)
    (fun x x' c c' _ _ _ => (Subsingleton.elim (α := Fin 1) c c').le)
    (fun x x' c c' _ _ _ => (Subsingleton.elim (α := Fin 1) c c').le)
    a b ha ha' hb ρ hρ hρβ hA hq hout fun c hc ρ' hρ' hρ'β => ?_
  · rw [Finset.card_eq_one]
    refine ⟨b₀, Finset.ext fun x => ?_⟩
    exact SubOperation.mem_leaves.trans
      ((positionMap_selectSteps_eq_some (a := (x : Fin q')) (b := (0 : Fin 1))
        (fun _ : Fin 1 => b₀) (Function.injective_of_subsingleton _)).trans
        (eq_comm.trans Finset.mem_singleton.symm))
  · obtain rfl := Option.some_injective _ hc
    obtain rfl := Option.some_injective _ hc'
    exact f.monotone h
  · obtain rfl := (positionMap_selectSteps_eq_some ι hι.injective).1 hc
    obtain rfl := (positionMap_selectSteps_eq_some ι hι.injective).1 hc'
    exact hι.le_iff_le.1 h
  · have hc₁ := hc.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq hlast
      (x := partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _)
        (0 : Fin 1)) rfl rfl rfl HEq.rfl))
    exact (forall_isHomologyTensor_move_restrict F hF hlast (i := (1 : Fin 3))
      (j := 2) rfl rfl (Fin.le_last 1) HEq.rfl c hc hc₁).2 (H c hc₁ ρ' hρ' hρ'β)

end UnitAssociative

end LanglandsTheory

end
