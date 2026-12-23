import Canon.Lemmas.SharedLemmasB.RankTwoEdges
import Canon.Lemmas.Links3.Khovanov.IsotopyComposition
import Canon.Lemmas.Links3.Proofs.Khovanov.BandSaddle.Crossing
import Canon.Lemmas.Links3.Proofs.Khovanov.CircleDeath
import Canon.Lemmas.Links3.Proofs.Khovanov.EnhancedState
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves
import Canon.Published3.Khovanov.IsotopyMap

/-!
# Isotopies, saddles and births on the Khovanov chains

Some proofs give the Khovanov chain maps of relabellings, saddles and births of link diagrams by
their matrices on the generators.  For planar diagrams they are the official chain maps of the codes
read from the diagrams, under the identification `Published3.Links.Khovanov.chainsEquiv` of the
chains.  A saddle needs an isotopy before and after it: its two diagrams are read from the two
smoothings of a crossing.

## Main definitions and results

* `Published3.Links.CodeReading.isotopy`, `isotopyBack`: the isotopies between an official code and
  the code that it is read as.
* `Published3.Links.StepMap.relabelChains_agreement`: the chain map of a relabelling.
* `Published3.Links.StepMap.saddleChains_eq_comp`: the chain map of a saddle.
* `Published3.Links.StepMap.birthChains_agreement`: the chain map of a birth.
-/

noncomputable section

open Canon.LinkHomology KhovanovB Diagram Diagram.PD TensorProduct

namespace Published3.Links

open Published3.Khovanov

namespace CodeReading

variable {P : PD} {U : Canon.UnorientedDiagram} (ρ : CodeReading P U) (hU : U.IsPlanar)

/-- A reading of an official code as a planar code is an isotopy to the code read from it. -/
def isotopy : CodeIsotopy P (ofUnoriented U hU) where
  crossing := ρ.crossing
  turn _ := 0
  loop := ρ.loop
  edge_eq c i := by
    rw [add_zero, add_zero]
    exact ρ.edge_eq (c, i)
  isOver_eq c i := by
    rw [add_zero]
    exact (beq_true _).trans (ρ.isOver_eq (c, i)).symm

/-- The isotopy back from the planar code that an official code is read as. -/
def isotopyBack : CodeIsotopy (ofUnoriented U hU) P where
  crossing := ρ.crossing.symm
  turn _ := 0
  loop := ρ.loop.symm
  edge_eq c i := by
    obtain ⟨d, hd⟩ := ρ.slot.surjective (c, i)
    have h1 : (ρ.crossing.symm c, i) = d := by
      rw [← ρ.slot.symm_apply_apply d, hd]
      rfl
    have h2 : (ofUnoriented U hU).edge (c, i) = ρ.slot (P.edge d) :=
      (congrArg U.edge hd.symm).trans (ρ.edge_eq d)
    rw [add_zero, add_zero, h2]
    exact (congrArg P.edge h1).trans (ρ.slot.symm_apply_apply (P.edge d)).symm
  isOver_eq c i := by
    rw [add_zero]
    exact (ρ.isOver_eq (ρ.crossing.symm c, i)).trans (beq_true _).symm

/-- An enhanced state and the enhanced state of the code read from `U` with the same generator have
the same smoothings and labels. -/
theorem labels_of_generatorEquiv_eq {S : EnhancedState P} {T : EnhancedState (ofUnoriented U hU)}
    (h : KhovanovB.generatorEquiv U hU T = ρ.generatorEquiv S) :
    (∀ c, T.state (ρ.crossing c) = S.state c) ∧
      (∀ c i, T.labelAt (.inl (ρ.crossing c, i)) = S.labelAt (.inl (c, i))) ∧
      ∀ l, T.labelAt (.inr (ρ.loop l)) = S.labelAt (.inr l) := by
  refine ⟨fun c => ?_, fun c i => labelEquiv.injective ?_, fun l => labelEquiv.injective ?_⟩
  · have h1 := congrArg (fun g => ρ.crossing c ∈ KhovanovGenerator.state g) h
    rw [Bool.eq_iff_iff, ← ρ.crossing_mem_state_iff]
    refine Iff.trans ?_ (iff_of_eq h1)
    exact (Published3.Links.EnhancedState.mem_trueSet T.state _).symm
  · refine (KhovanovB.label_generatorEquiv U hU T (ρ.crossing c, i)).symm.trans ?_
    rw [h]
    refine Eq.trans ?_ (ρ.label_generatorEquiv S (P.dartCircle S.state (c, i)))
    rw [ρ.circleEquiv_dartCircle]
    rfl
  · refine (label_generatorEquiv_inr U hU T (ρ.loop l)).symm.trans ?_
    rw [h]
    exact ρ.label_generatorEquiv S (P.loopCircle S.state l)

/-- The isotopy of a reading carries an enhanced state to the one with the same generator. -/
theorem carries_isotopy {S : EnhancedState P} {T : EnhancedState (ofUnoriented U hU)}
    (h : KhovanovB.generatorEquiv U hU T = ρ.generatorEquiv S) : (ρ.isotopy hU).Carries S T := by
  obtain ⟨h1, h2, h3⟩ := ρ.labels_of_generatorEquiv_eq hU h
  refine ⟨h1, fun c i => ?_, h3⟩
  refine Eq.trans ?_ (h2 c i)
  exact congrArg (fun j => T.labelAt (.inl (ρ.crossing c, j))) (add_zero i)

/-- The isotopy back from a reading carries an enhanced state to the one with the same generator. -/
theorem carries_isotopyBack {S : EnhancedState P} {T : EnhancedState (ofUnoriented U hU)}
    (h : KhovanovB.generatorEquiv U hU T = ρ.generatorEquiv S) :
    (ρ.isotopyBack hU).Carries T S := by
  obtain ⟨h1, h2, h3⟩ := ρ.labels_of_generatorEquiv_eq hU h
  refine ⟨fun c => ?_, fun c i => ?_, fun l => ?_⟩
  · exact (h1 _).symm.trans (congrArg T.state (ρ.crossing.apply_symm_apply c))
  · refine Eq.trans ?_ ((h2 (ρ.crossing.symm c) i).symm.trans ?_)
    · exact congrArg (fun j => S.labelAt (.inl (ρ.crossing.symm c, j))) (add_zero i)
    · exact congrArg (fun k => T.labelAt (.inl (k, i))) (ρ.crossing.apply_symm_apply c)
  · exact (h3 _).symm.trans (congrArg (fun k => T.labelAt (.inr k)) (ρ.loop.apply_symm_apply l))

/-- The crossings with the second smoothing, renumbered. -/
theorem mem_map_trueSet_iff {n m : ℕ} (π : Fin n ≃ Fin m) (s : Fin n → Bool) (c : Fin n) :
    π c ∈ (trueSet s).map π.toEmbedding ↔ s c = true := by
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, EnhancedState.mem_trueSet]

/-- The number of crossings with the second smoothing does not change under a reading. -/
theorem stateTwist_eq {S : EnhancedState P} {T : EnhancedState (ofUnoriented U hU)}
    (h : KhovanovB.generatorEquiv U hU T = ρ.generatorEquiv S) :
    stateTwist U hU T = (-1) ^ (trueSet S.state).card.choose 2 := by
  have h1 : trueSet (n := U.numCrossings) T.state =
      (trueSet S.state).map ρ.crossing.toEmbedding := by
    refine (congrArg KhovanovGenerator.state h).trans (Finset.ext fun k => ?_)
    obtain ⟨c, rfl⟩ := ρ.crossing.surjective k
    exact (ρ.crossing_mem_state_iff S.state c).trans (mem_map_trueSet_iff ρ.crossing S.state c).symm
  exact congrArg (fun k : ℕ => (-1 : ℤ) ^ k.choose 2)
    ((congrArg Finset.card h1).trans (Finset.card_map _))

end CodeReading

namespace StepMap

/-- The value of the chain map of an isotopy at an enhanced state: the value at the enhanced state
that the isotopy carries to it, up to sign. -/
theorem isotopyMap_apply_of_carries {R : Type*} [CommRing R] {D D' : PD} (φ : CodeIsotopy D D')
    {S : EnhancedState D} {S' : EnhancedState D'} (h : φ.Carries S S') (v : EnhancedState D → R) :
    isotopyMap R φ v S' = v S * CubeRelabel.reorderSign φ.crossing S.state := by
  have h' : isotopyMap R φ v S' = ∑ T, v T *
      if φ.Carries T S' then (CubeRelabel.reorderSign φ.crossing T.state : R) else 0 := rfl
  rw [h', Finset.sum_eq_single S, if_pos h]
  · intro T _ hT
    refine (congrArg (v T * ·) (if_neg fun hc => hT ?_)).trans (mul_zero _)
    exact (EnhancedState.eq_iff_label _ _).2 ⟨funext fun c => (hc.1 c).symm.trans (h.1 c),
      fun d => (hc.2.1 d.1 d.2).symm.trans (h.2.1 d.1 d.2),
      fun l => (hc.2.2 l).symm.trans (h.2.2 l)⟩
  · exact fun hS => (hS (Finset.mem_univ S)).elim

/-- The two counts of the pairs of crossings that a reordering reverses. -/
theorem inversions_eq {n m : ℕ} (π : Fin n ≃ Fin m) (s : Fin n → Bool) :
    CubeRelabel.inversions π s = inversionsOn π (trueSet s) := by
  rw [inversionsOn, ← Finset.sum_product', ← Finset.card_filter, CubeRelabel.inversions]
  refine congrArg _ (Finset.ext fun p => ?_)
  simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  tauto

section Relabelling

variable {D D' : Canon.LinkDiagram} (M : D.Relabelling D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- A relabelling reads the code of the one diagram as the other one. -/
def relabelReading :
    CodeReading (ofUnoriented D.toUnorientedDiagram hD) D'.toUnorientedDiagram where
  crossing := M.crossing
  loop := M.circle
  edge_eq d := (M.edge_eq d).symm
  isOver_eq _ := beq_true _

/-- The generator that a relabelling makes of a generator. -/
theorem slotMatch_generatorEquiv (S : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    M.slotMatch.generatorEquiv (Equiv.refl _) (generatorEquiv _ hD S) =
      (relabelReading M hD).generatorEquiv S := by
  have hs : (M.slotMatch.generatorEquiv (Equiv.refl _) (generatorEquiv _ hD S)).state =
      ((relabelReading M hD).generatorEquiv S).state := by
    rw [SlotMatch.generatorEquiv_state, CodeReading.state_generatorEquiv]
    refine Finset.ext fun c => ?_
    obtain ⟨c, rfl⟩ := M.crossing.surjective c
    refine Iff.trans ?_ ((relabelReading M hD).crossing_mem_state_iff S.state c).symm
    exact CodeReading.mem_map_trueSet_iff M.crossing S.state c
  refine generator_ext hs fun p => ?_
  obtain ⟨p, rfl⟩ : ∃ q, M.point q = p := by
    rw [← slotMatch_point]
    exact M.slotMatch.point.surjective p
  have h := M.slotMatch.generatorEquiv_label (Equiv.refl _) (generatorEquiv _ hD S) p
  rw [slotMatch_point] at h
  refine h.trans ?_
  rcases p with d | l
  · refine (label_generatorEquiv _ hD S d).trans ?_
    exact ((relabelReading M hD).label_generatorEquiv S _).symm.trans
      (congrArg _ ((relabelReading M hD).circleEquiv_dartCircle S.state d))
  · exact (label_generatorEquiv_inr _ hD S l).trans
      ((relabelReading M hD).label_generatorEquiv S _).symm

/-- **An isotopy.** The chain map of a relabelling is the official chain map of an isotopy. -/
theorem relabelChains_agreement (R : Type*) [CommRing R] :
    (Khovanov.chainsEquiv R D hD).arrowCongr (Khovanov.chainsEquiv R D' hD') (relabelChains R M) =
      isotopyMap R ((relabelReading M hD).isotopy hD') := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective w
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  funext T
  obtain ⟨S, hS⟩ := (relabelReading M hD).generatorEquiv.surjective (generatorEquiv _ hD' T)
  rw [isotopyMap_apply_of_carries _ ((relabelReading M hD).carries_isotopy hD' hS.symm),
    Khovanov.chainsEquiv_apply, Khovanov.chainsEquiv_apply, ← hS, ← slotMatch_generatorEquiv,
    relabelChains_eq, LinearEquiv.coe_coe, signedReindex_apply,
    (relabelReading M hD).stateTwist_eq hD' hS.symm, CubeRelabel.reorderSign, inversions_eq,
    stateTwist]
  push_cast
  exact (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)

end Relabelling

/-- The saddle map for `h = t = 0` is that of Khovanov's theory. -/
theorem rankTwoSaddleMap_zero {R : Type*} [CommRing R] (Q : PD) (c : Q.Crossing) :
    rankTwoSaddleMap (0 : R) 0 Q c = saddleMap R Q c := by
  have h : rankTwoEdgeMap (0 : R) 0 Q c = edgeMap R Q c :=
    (Pi.basisFun R (EnhancedState Q)).ext fun x => funext fun y => by
      rw [Pi.basisFun_apply, SharedLemmasB.RankTwoEdges.edgeMap_single_eq_rankTwoEdgeCoeff]
      exact congrFun (Matrix.single_one_vecMul x _) y
  rw [rankTwoSaddleMap, saddleMap, h]

section Saddle

variable {R : Type*} [CommRing R] {Q : PD} {c : Q.Crossing}

/-- The chain map of a saddle keeps the smoothings, so signs of the smoothings can be taken out. -/
theorem saddleMap_mul (ε : (Fin (Q.numCrossings - 1) → Bool) → R)
    (w : EnhancedState (Q.resolve c false) → R) (x : EnhancedState (Q.resolve c true)) :
    saddleMap R Q c (fun y => ε y.state * w y) x = ε x.state * saddleMap R Q c w x := by
  rw [saddleMap_apply, saddleMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : edgeIncidence mulCoeff comulCoeff Q c y.lift x.lift = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero, mul_zero]
  · have hst : (y.state : Fin (Q.numCrossings - 1) → Bool) = x.state := by
      funext j
      have h1 := x.lift_state_skip j
      rw [(edgeIncidence_ne_zero h).2, Function.update_of_ne (PD.skip_ne c j)] at h1
      exact (y.lift_state_skip j).symm.trans h1
    rw [hst, mul_assoc]

variable {D : Canon.LinkDiagram} {b : D.SaddleBand}
  {ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram}
  {ρ₁ : CodeReading (Q.resolve c true) (D.saddle b).toUnorientedDiagram}

/-- **A saddle.** The chain map of a saddle along a band is, up to isotopies, the official chain map
of the saddle at a crossing that the band is. -/
theorem saddleChains_eq_comp (H : IsBandCrossing b c ρ₀ ρ₁) (hD : D.IsPlanar)
    (hD' : (D.saddle b).IsPlanar) :
    (Khovanov.chainsEquiv R D hD).arrowCongr (Khovanov.chainsEquiv R (D.saddle b) hD')
        (saddleChains R 0 0 b) =
      isotopyMap R (ρ₁.isotopy hD') ∘ₗ saddleMap R Q c ∘ₗ isotopyMap R (ρ₀.isotopyBack hD) := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective w
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  funext T
  obtain ⟨S, hS⟩ := ρ₁.generatorEquiv.surjective (generatorEquiv _ hD' T)
  set ε : (Fin (Q.numCrossings - 1) → Bool) → R := fun s =>
    (((-1) ^ (trueSet s).card.choose 2 * CubeRelabel.reorderSign ρ₀.crossing s : ℤ) : R)
  have h0 : isotopyMap R (ρ₀.isotopyBack hD) (Khovanov.chainsEquiv R D hD v) =
      fun y => ε y.state * v (ρ₀.generatorEquiv y) := by
    funext y
    obtain ⟨T₀, hT₀⟩ := (generatorEquiv _ hD).surjective (ρ₀.generatorEquiv y)
    rw [isotopyMap_apply_of_carries _ (ρ₀.carries_isotopyBack hD hT₀), Khovanov.chainsEquiv_apply,
      ρ₀.stateTwist_eq hD hT₀, hT₀]
    have hs : T₀.state = fun k => y.state (ρ₀.crossing.symm k) := funext fun k =>
      (congrArg T₀.state (ρ₀.crossing.apply_symm_apply k)).symm.trans
        ((ρ₀.labels_of_generatorEquiv_eq hD hT₀).1 (ρ₀.crossing.symm k))
    have hr : CubeRelabel.reorderSign (ρ₀.isotopyBack hD).crossing T₀.state =
        CubeRelabel.reorderSign ρ₀.crossing y.state :=
      (congrArg (CubeRelabel.reorderSign ρ₀.crossing.symm) hs).trans
        (CubeRelabel.reorderSign_symm ρ₀.crossing y.state)
    rw [hr]
    push_cast [ε]
    exact mul_right_comm _ _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    isotopyMap_apply_of_carries _ (ρ₁.carries_isotopy hD' hS.symm),
    Khovanov.chainsEquiv_apply, ← hS, H.saddleChains_apply, rankTwoSaddleMap_zero, h0,
    saddleMap_mul ε, ρ₁.stateTwist_eq hD' hS.symm]
  have h1 : (CubeRelabel.reorderSign (ρ₁.isotopy hD').crossing S.state : R) *
      CubeRelabel.reorderSign (ρ₁.isotopy hD').crossing S.state = 1 := by
    rw [← Int.cast_mul, CubeRelabel.reorderSign_mul_self, Int.cast_one]
  have hε : ε S.state = (((-1) ^ (trueSet S.state).card.choose 2 : ℤ) : R) *
      CubeRelabel.reorderSign (ρ₁.isotopy hD').crossing S.state :=
    (congrArg (fun e => (((-1) ^ (trueSet S.state).card.choose 2 *
      CubeRelabel.reorderSign e S.state : ℤ) : R)) (Equiv.ext H.crossing_eq).symm).trans
        (Int.cast_mul _ _)
  rw [hε, mul_right_comm, mul_assoc _ _ (CubeRelabel.reorderSign _ _ : R), h1, mul_one]

end Saddle

section Circle

variable (D : Canon.LinkDiagram) (hD : D.IsPlanar)

/-- The value of the official birth of a circle at an enhanced state: the new circle has the label
`1`. -/
theorem birthMap_apply {R : Type*} [CommRing R] (P : PD) (f : EnhancedState P → R)
    (S : EnhancedState P.addLoop) :
    birthMap R P f S = if S.loopLabel = true then 0 else f S.removeLoop := by
  have h : birthMap R P f = circleTensor R P (f ⊗ₜ[R] 1) := by simp [birthMap]
  rw [h, circleTensor_tmul_one_apply]

/-- **The birth of a circle.** The identification of the chains carries the map of the birth of a
free circle of a planar diagram to the official one. -/
theorem birthChains_agreement (R : Type*) [CommRing R]
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    Khovanov.chainsEquiv R D.addCircle hD (birthChains R D v) =
      birthMap R (ofUnoriented D.toUnorientedDiagram hD) (Khovanov.chainsEquiv R D hD v) := by
  funext S
  refine Eq.trans ?_ (birthMap_apply (ofUnoriented D.toUnorientedDiagram hD) _ S).symm
  rw [Khovanov.chainsEquiv_apply]
  have hlast : (Khovanov.addCircleGenerator D hD S).label (.inr (Fin.last D.numFreeCircles)) =
      labelEquiv (EnhancedState.loopLabel (D := ofUnoriented D.toUnorientedDiagram hD) S) :=
    label_generatorEquiv_inr D.addCircle.toUnorientedDiagram hD S (Fin.last _)
  have h : birthChains R D v (Khovanov.addCircleGenerator D hD S) =
      frobeniusUnit (labelEquiv (EnhancedState.loopLabel
        (D := ofUnoriented D.toUnorientedDiagram hD) S)) *
        v (generatorEquiv _ hD (EnhancedState.removeLoop
          (D := ofUnoriented D.toUnorientedDiagram hD) S)) := by
    simp only [birthChains, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← (generatorEquiv _ hD).sum_comp, Finset.sum_eq_single (EnhancedState.removeLoop
          (D := ofUnoriented D.toUnorientedDiagram hD) S)]
    · rw [if_pos ((Khovanov.agreeOffNewCircle_generatorEquiv_iff D hD _ S).2 rfl), hlast]
    · intro x _ hx
      rw [if_neg fun h => hx ((Khovanov.agreeOffNewCircle_generatorEquiv_iff D hD _ S).1 h).symm,
        zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  refine (congrArg ((stateTwist D.addCircle.toUnorientedDiagram hD S : R) * ·) h).trans ?_
  have hu : ∀ b : Bool, (frobeniusUnit (labelEquiv b) : R) = if b = true then 0 else 1 := by
    intro b
    cases b <;> rfl
  rw [hu]
  split_ifs
  · rw [zero_mul, mul_zero]
  · rw [one_mul]
    rfl

end Circle

end StepMap

end Published3.Links
