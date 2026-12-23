import Canon.Bridge.Proofs.LinkHomology.CodeChains
import Canon.Lemmas.Khovanov.Transverse.RelabelClass
import Canon.Lemmas.Khovanov.Transverse.Renumber
import Canon.Lemmas.Links3.Proofs.Khovanov.EnhancedState

/-!
# Khovanov chains with the crossings in the opposite order

The signs in the Khovanov complex of the proofs count the crossings with the `1`-smoothing after a
given one; the official signs count those before it.  If the crossings of the official code are
listed in the opposite order, the two complexes agree without any change of sign.

## Main definitions

* `Published3.Links.ReversedCode.code`: the official code with the crossings in the opposite order.
* `Published3.Links.ReversedCode.generators`: its enhanced states as generators of the bracket.

## Main results

* `Published3.Links.ReversedCode.differentialCoeff_generators`: the differentials agree.
-/

noncomputable section

namespace Published3.Links.ReversedCode

open Canon.LinkHomology KhovanovB Diagram Diagram.PD

/-- The labels of a relabelled enhanced state at the darts. -/
theorem isoEquiv_label_dartCircle {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (x : EnhancedState D) (d : D.Dart) :
    (EnhancedState.isoEquiv h x).label
        (D'.dartCircle (EnhancedState.isoEquiv h x).state (h.dartEquiv d)) =
      x.label (D.dartCircle x.state d) := by
  have key := EnhancedState.isoEquiv_label h x (D.edgeOf d)
  rwa [PD.circleOf_edgeOf, PD.IsIsoVia.edgeMap_edgeOf, PD.circleOf_edgeOf] at key

variable (E : Canon.UnorientedDiagram) (hE : E.IsPlanar)

/-- The official code of a planar diagram, with the crossings listed in the opposite order. -/
def code : PD := (ofUnoriented E hE).renumber Fin.revPerm

/-- A slot of the diagram as a dart of the reversed code. -/
def dart (x : Fin E.numCrossings × Fin 4) : (code E hE).Dart := (Fin.rev x.1, x.2)

/-- The reversed code is a relabelling of the code. -/
theorem isIsoVia : (ofUnoriented E hE).IsIsoVia (code E hE) Fin.revPerm fun _ => 0 :=
  isIsoVia_renumber _ _

/-- The relabelling sends the slots to their darts. -/
theorem dartEquiv_isIsoVia (x : Fin E.numCrossings × Fin 4) :
    (isIsoVia E hE).dartEquiv x = dart E hE x :=
  Prod.ext rfl (add_zero (x.2 : ZMod 4))

/-- The arcs of the reversed code are the edges of the diagram. -/
theorem edge_dart (x : Fin E.numCrossings × Fin 4) :
    (code E hE).edge (dart E hE x) = dart E hE (E.edge x) :=
  (ofUnoriented E hE).edge_renumber Fin.revPerm x.1 x.2

/-- The over strands of the reversed code are at the odd slots. -/
theorem isOver_dart (x : Fin E.numCrossings × Fin 4) :
    (code E hE).isOver (dart E hE x) = decide ((x.2 : ℕ) % 2 = 1) := by
  refine ((ofUnoriented E hE).isOver_renumber Fin.revPerm x.1 x.2).trans ?_
  have key : ∀ i : Fin 4, (decide ((i : ZMod 4) = 1 ∨ (i : ZMod 4) = 3) == true) =
      decide ((i : ℕ) % 2 = 1) := by decide
  exact key x.2

/-- The directions of an oriented diagram, on the reversed code. -/
def directions (D : Canon.LinkDiagram) (hD : D.IsPlanar) :
    (code D.toUnorientedDiagram hD).Orientation :=
  (ofUnoriented D.toUnorientedDiagram hD).renumberOrientation Fin.revPerm (ofLinkOrientation D hD)

/-- The negative crossings of an oriented diagram, on the reversed code. -/
theorem sign_directions_eq_neg_one_iff (D : Canon.LinkDiagram) (hD : D.IsPlanar)
    (c : Fin D.numCrossings) :
    (code D.toUnorientedDiagram hD).sign (directions D hD) (Fin.rev c) = -1 ↔
      D.isPositive c = false :=
  (iff_of_eq (congrArg (· = -1) ((ofUnoriented D.toUnorientedDiagram hD).sign_renumber
    Fin.revPerm (ofLinkOrientation D hD) c))).trans (sign_ofLinkOrientation_eq_neg_one_iff D hD c)

/-- The enhanced states of the reversed code are the generators of the bracket. -/
def generators : EnhancedState (code E hE) ≃ KhovanovGenerator E :=
  (EnhancedState.isoEquiv (isIsoVia E hE)).symm.trans (generatorEquiv E hE)

variable {E hE}

/-- The `1`-smoothed crossings of a generator. -/
theorem mem_state_generators (T : EnhancedState (code E hE)) (c : Fin E.numCrossings) :
    c ∈ (generators E hE T).state ↔ T.state (Fin.rev c) = true := by
  obtain ⟨x, rfl⟩ := (EnhancedState.isoEquiv (isIsoVia E hE)).surjective T
  rw [generators, Equiv.trans_apply, Equiv.symm_apply_apply, state_generatorEquiv]
  refine (EnhancedState.mem_trueSet x.state c).trans (iff_of_eq ?_)
  exact congrArg (fun d => x.state d = true) (Fin.rev_rev c).symm

/-- The height of a generator is that of the enhanced state. -/
theorem bracketHeight_generators (T : EnhancedState (code E hE)) :
    (generators E hE T).bracketHeight = T.height := by
  obtain ⟨x, rfl⟩ := (EnhancedState.isoEquiv (isIsoVia E hE)).surjective T
  rw [generators, Equiv.trans_apply, Equiv.symm_apply_apply,
    (EnhancedState.height_qDegree_isoEquiv (isIsoVia E hE) x).1]
  rfl

/-- The label of a generator at a slot. -/
theorem label_generators (T : EnhancedState (code E hE)) (x : Fin E.numCrossings × Fin 4) :
    (generators E hE T).label (markedCircle (.inl x) (generators E hE T).state) =
      labelEquiv (T.label ((code E hE).dartCircle T.state (dart E hE x))) := by
  obtain ⟨S, rfl⟩ := (EnhancedState.isoEquiv (isIsoVia E hE)).surjective T
  rw [generators, Equiv.trans_apply, Equiv.symm_apply_apply, ← dartEquiv_isIsoVia]
  exact (label_generatorEquiv E hE S x).trans
    (congrArg labelEquiv (isoEquiv_label_dartCircle (isIsoVia E hE) S x).symm)

/-- The label of a generator at a free circle. -/
theorem label_generators_inr (T : EnhancedState (code E hE)) (l : Fin E.numFreeCircles) :
    (generators E hE T).label (markedCircle (.inr l) (generators E hE T).state) =
      labelEquiv (T.label ((code E hE).loopCircle T.state l)) := by
  obtain ⟨x, rfl⟩ := (EnhancedState.isoEquiv (isIsoVia E hE)).surjective T
  rw [generators, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine (label_generatorEquiv_inr E hE x l).trans (congrArg labelEquiv ?_)
  exact (EnhancedState.isoEquiv_label (isIsoVia E hE) x (.inr l)).symm

/-- Two slots are on one circle of a generator exactly when the darts are on one circle. -/
theorem dartCircle_eq_iff (T : EnhancedState (code E hE)) (x y : Fin E.numCrossings × Fin 4) :
    (code E hE).dartCircle T.state (dart E hE x) = (code E hE).dartCircle T.state (dart E hE y) ↔
      markedCircle (.inl x) (generators E hE T).state =
        markedCircle (.inl y) (generators E hE T).state := by
  obtain ⟨S, rfl⟩ := (EnhancedState.isoEquiv (isIsoVia E hE)).surjective T
  rw [generators, Equiv.trans_apply, Equiv.symm_apply_apply, ← dartEquiv_isIsoVia,
    ← dartEquiv_isIsoVia]
  exact ((isIsoVia E hE).dartCircle_dartEquiv_eq_iff S.state x y).trans
    (dartCircle_ofUnoriented_eq_iff E hE S.state x y)

/-- All pairs of crossings are in the opposite order in the reversed code. -/
theorem inversions_revPerm {n : ℕ} (s : Fin n → Bool) :
    CubeRelabel.inversions Fin.revPerm s = (trueSet s).card.choose 2 := by
  obtain ⟨B, rfl⟩ : ∃ B : Finset (Fin n), s = fun c => decide (c ∈ B) :=
    ⟨trueSet s, trueSet_injective (trueSet_decide_mem _).symm⟩
  rw [trueSet_decide_mem]
  induction B using Finset.induction with
  | empty =>
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h => by simp at h)
  | insert c B hc ih =>
    have hu : (fun d => decide (d ∈ insert c B)) =
        Function.update (fun d => decide (d ∈ B)) c true := by
      funext d
      rcases eq_or_ne d c with rfl | hd
      · simp
      · simp [hd]
    rw [hu, CubeRelabel.inversions_update _ _ _ (by simpa using hc), ih,
      Finset.card_insert_of_notMem hc, Nat.choose_succ_succ, Nat.choose_one_right, add_assoc,
      add_comm B.card, ← Finset.card_union_of_disjoint]
    · refine congrArg (_ + Finset.card ·) (Finset.ext fun k => ?_)
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev, decide_eq_true_eq, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.elim (·.2.1) (·.2.1), fun h => ?_⟩
      rcases lt_trichotomy k c with hk | rfl | hk
      exacts [Or.inl ⟨hk, h, hk⟩, absurd h hc, Or.inr ⟨hk, h, hk⟩]
    · exact Finset.disjoint_filter.2 fun k _ h h' => lt_asymm h.1 h'.1

/-- **The two differentials agree.** -/
theorem differentialCoeff_generators (S T : EnhancedState (code E hE)) :
    KhovanovGenerator.differentialCoeff (0 : ℤ) 0 (generators E hE S) (generators E hE T) =
      differentialCoeff (code E hE) T S := by
  obtain ⟨x, rfl⟩ := (EnhancedState.isoEquiv (isIsoVia E hE)).surjective S
  obtain ⟨y, rfl⟩ := (EnhancedState.isoEquiv (isIsoVia E hE)).surjective T
  rw [generators, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  have hs : ∀ z : EnhancedState (ofUnoriented E hE),
      CubeRelabel.reorderSign Fin.revPerm z.state = stateTwist E hE z := fun z =>
    congrArg ((-1 : ℤ) ^ ·) (inversions_revPerm z.state)
  have hinc : incidence (code E hE) (EnhancedState.isoEquiv (isIsoVia E hE) x)
      (EnhancedState.isoEquiv (isIsoVia E hE) y) =
      stateTwist E hE x * stateTwist E hE y * incidence (ofUnoriented E hE) x y := by
    rw [incidence_eq_planarCube ((isIsoVia E hE).isPlanar_iff.1 (ofUnoriented E hE).isPlanar),
      incidence_eq_planarCube (ofUnoriented E hE).isPlanar, ← hs, ← hs]
    simp only [EnhancedState.isoEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact PlanarCube.incidence_isoEquiv (isIsoVia E hE) (ofUnoriented E hE).isPlanar _ _
  have hσ : stateTwist E hE y * stateTwist E hE y = 1 := by
    rw [stateTwist, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have key := differentialCoeff_generatorEquiv E hE x y
  show _ = incidence (code E hE) _ _
  rw [hinc]
  linear_combination stateTwist E hE y * key -
    KhovanovGenerator.differentialCoeff (0 : ℤ) 0 (generatorEquiv E hE x)
      (generatorEquiv E hE y) * hσ

/-- The two differentials agree over every ring. -/
theorem cast_differentialCoeff_generators (R : Type*) [CommRing R]
    (S T : EnhancedState (code E hE)) :
    KhovanovGenerator.differentialCoeff (0 : R) 0 (generators E hE S) (generators E hE T) =
      (differentialCoeff (code E hE) T S : R) := by
  have hm : ∀ p q r, ((frobeniusMul (0 : ℤ) 0 p q r : ℤ) : R) = frobeniusMul (0 : R) 0 p q r :=
    fun p q r => by cases p <;> cases q <;> cases r <;> simp [frobeniusMul]
  have hc : ∀ p q r, ((frobeniusComul (0 : ℤ) 0 p q r : ℤ) : R) = frobeniusComul (0 : R) 0 p q r :=
    fun p q r => by cases p <;> cases q <;> cases r <;> simp [frobeniusComul]
  rw [← differentialCoeff_generators, KhovanovGenerator.differentialCoeff,
    KhovanovGenerator.differentialCoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [KhovanovGenerator.edgeCoeff]
  split_ifs <;> simp [hm, hc]

end Published3.Links.ReversedCode
