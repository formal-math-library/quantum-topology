import Canon.Lemmas.Links3.Proofs.Khovanov.BigonMap
import Canon.Lemmas.Links3.Proofs.Khovanov.IsotopyMap

/-!
# The diagram with the bigon undone

A second Reidemeister move from `D` to `D'` gives a bigon in the official code of `D'`.  When its
two crossings are smoothed so that the bigon disappears, the code that is left is the official code
of `D` up to a relabelling, and this isotopy carries the enhanced states to the generators of `D`
with which the proofs identify them.

## Main definitions

* `Published3.Links.BigonIsotopy.isotopy`: the isotopy.

## Main results

* `Published3.Links.BigonIsotopy.carries`: what the isotopy does to the enhanced states.
-/

noncomputable section

namespace Published3.Links.BigonIsotopy

open Canon.LinkHomology KhovanovB Diagram Diagram.PD ReversedCode BigonMap
open Canon (generatedSetoid)

/-- The two ends of an arc of a smoothed code are joined by arcs of the code and the smoothing. -/
theorem rel_edge_resolve {P : PD} {c : P.Crossing} {b : Bool} {r : Setoid P.Dart}
    (he : ∀ d, r d (P.edge d)) (hs : ∀ i, r (c, i) (P.smooth (fun _ => b) (c, i)))
    (x : (P.resolve c b).Dart) :
    r (P.resolveDart c b x) (P.resolveDart c b ((P.resolve c b).edge x)) := by
  have hx : P.resolveDart c b ((P.resolve c b).edge x) =
      P.resolveEdge c b (P.resolveDart c b x) :=
    Prod.ext (PD.skip_unskip _ _ (P.resolveEdge_fst_ne c b _ (skip_ne c x.1))) rfl
  have hs' : ∀ d : P.Dart, d.1 = c → r d (P.smooth (fun _ => b) d) := by
    rintro ⟨_, i⟩ rfl
    exact hs i
  rw [hx, resolveEdge]
  split_ifs with h1 h2 h3
  · exact hs' _ h1
  · exact he _
  · exact r.trans (r.trans (he _) (hs' _ (not_not.1 h2))) (he _)
  · exact r.trans (r.trans (r.trans (r.trans (he _) (hs' _ (not_not.1 h2))) (he _))
      (hs' _ (not_not.1 h3))) (he _)

variable {D D' : Canon.LinkDiagram} (M : ReidemeisterTwoData D D') (hD' : D'.IsPlanar)

/-- The smoothings of the code are those of the diagram. -/
theorem smooth_dart {B : Finset (Fin D'.numCrossings)} {b : Bool}
    {x : Fin D'.numCrossings × Fin 4} (hx : x.1 ∈ B ↔ b = true) :
    (big hD').smooth (fun _ => b) (dart _ hD' x) = dart _ hD' (D'.smoothPartner B x) := by
  have key : ∀ (b : Bool) (i : Fin 4), (if decide ((i : ℕ) % 2 = 1) = b then i + 1 else i - 1) =
      if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) i else ![1, 0, 3, 2] i := by decide
  have h := isOver_dart D'.toUnorientedDiagram hD' x
  unfold PD.smooth
  rw [h, Canon.UnorientedDiagram.smoothPartner]
  simp only [hx]
  refine Eq.trans ?_ (congrArg (fun i : Fin 4 => dart _ hD' (x.1, i)) (key b x.2))
  split_ifs <;> rfl

/-- The crossings of the code with the bigon undone are those of the smaller diagram, in the
opposite order. -/
def crossing : (small M hD').Crossing ≃ Fin D.numCrossings :=
  (finCongr (by
    have hn := M.numCrossings_eq
    show D'.numCrossings - 1 - 1 = _
    omega)).trans Fin.revPerm

/-- A crossing of the code with the bigon undone, as a crossing of the larger diagram. -/
theorem skip_skip (k : (small M hD').Crossing) :
    PD.skip (dartB M hD').1 (PD.skip (crossingA' M hD') k) =
      Fin.rev (M.old (crossing M hD' k)) := by
  have h0 : ((crossingA' M hD' : Fin _) : ℕ) = 0 := (isBigon M hD').val_resolve
  have hk : (k : ℕ) < D'.numCrossings - 1 - 1 := k.isLt
  have hn := M.numCrossings_eq
  refine Fin.ext ((PD.skip_val _ _).trans ?_)
  rw [val_dartB, if_neg (Nat.not_lt_zero _)]
  refine (congrArg (· + 1) (PD.skip_val _ _)).trans ?_
  rw [h0, if_neg (Nat.not_lt_zero _)]
  show (k : ℕ) + 1 + 1 = D'.numCrossings - (D.numCrossings - (k + 1) + 1)
  omega

/-- A dart of the code with the bigon undone, as a slot of the larger diagram. -/
theorem resolveDart_resolveDart (x : (small M hD').Dart) :
    PD.resolveDart _ (dartB M hD').1 true (PD.resolveDart _ (crossingA' M hD') false x) =
      dart _ hD' (M.old (crossing M hD' x.1), x.2) :=
  Prod.ext (skip_skip M hD' x.1) rfl

/-- The arcs of the code with the bigon undone are the edges of the smaller diagram. -/
theorem edge_eq (x : (small M hD').Dart) : D.edge (crossing M hD' x.1, x.2) =
    (crossing M hD' ((small M hD').edge x).1, ((small M hD').edge x).2) := by
  -- their ends are joined in the larger diagram by a run through the two crossings of the move
  let σ : (big hD').Dart → Fin D'.numCrossings × Fin 4 := fun d => (Fin.rev d.1, d.2)
  have hσ : ∀ x, σ (dart _ hD' x) = x := fun x => Prod.ext (Fin.rev_rev x.1) rfl
  let r : Setoid (big hD').Dart := (generatedSetoid D'.edge M.runStep).comap σ
  have hr : ∀ x y, r (dart _ hD' x) (dart _ hD' y) ↔ generatedSetoid D'.edge M.runStep x y :=
    fun x y => by
      show generatedSetoid D'.edge M.runStep (σ _) (σ _) ↔ _
      rw [hσ, hσ]
  have he : ∀ d, r d ((big hD').edge d) := fun d => by
    obtain ⟨x, rfl⟩ : ∃ x, dart _ hD' x = d := ⟨σ d, Prod.ext (Fin.rev_rev d.1) rfl⟩
    rw [edge_dart]
    exact (hr _ _).2 (.rel _ _ (Or.inl rfl))
  have hs : ∀ (b : Bool) (c : Fin D'.numCrossings) (i : Fin 4),
      c ∈ ({M.crossingA, M.crossingB} : Finset _) →
      (c ∈ ({M.crossingB} : Finset _) ↔ b = true) →
      r (dart _ hD' (c, i)) ((big hD').smooth (fun _ => b) (dart _ hD' (c, i))) :=
    fun b c i hc hb => by
      rw [smooth_dart hD' hb]
      exact (hr _ _).2 (.rel _ _ (Or.inr (if_pos hc)))
  have hab := M.crossingA_ne_crossingB
  have h1 := rel_edge_resolve (c := (dartB M hD').1) he
    fun i => hs true M.crossingB i (by simp) (by simp)
  have h2 : ∀ i, r (PD.resolveDart _ (dartB M hD').1 true (crossingA' M hD', i))
      (PD.resolveDart _ (dartB M hD').1 true
        (PD.smooth _ (fun _ => false) (crossingA' M hD', i))) := fun i => by
    have h : r (PD.skip (dartB M hD').1 (crossingA' M hD'), i) ((big hD').smooth (fun _ => false)
        (PD.skip (dartB M hD').1 (crossingA' M hD'), i)) := by
      rw [skip_crossingA']
      exact hs false M.crossingA i (by simp) (by simp [hab])
    exact (congrArg (r _) (apply_ite (PD.resolveDart _ (dartB M hD').1 true) _ _ _)).mpr h
  have h := rel_edge_resolve (r := r.comap (PD.resolveDart _ (dartB M hD').1 true)) h1 h2 x
  have h' : generatedSetoid D'.edge M.runStep (Prod.map M.old id (crossing M hD' x.1, x.2))
      (Prod.map M.old id
        (crossing M hD' ((small M hD').edge x).1, ((small M hD').edge x).2)) :=
    (hr _ _).1 ((congrArg₂ r (resolveDart_resolveDart M hD' x)
      (resolveDart_resolveDart M hD' _)).mp h)
  have H := M.isStopAt_runStep (B := {M.crossingB}) (by simp [hab]) (Finset.mem_singleton_self _)
  refine (H.existsUnique_exit M.isErasure.map_injective D'.edge_edge D'.edge_ne
    (D'.smoothPartner_involutive _) (fun z => D'.smoothPartner_ne _ z) _).unique
      ⟨D.edge_ne _, M.runRel_edge _⟩ ⟨fun e => (small M hD').edge_ne x ?_, h'⟩
  exact Prod.ext ((crossing M hD').injective (congrArg Prod.fst e :))
    (congrArg Prod.snd e :)

variable {M hD'}

/-- The smoothings. -/
theorem mem_state (S : EnhancedState (small M hD')) (k : (small M hD').Crossing) :
    crossing M hD' k ∈ (smallGenerators M hD' S).state ↔ S.state k = true := by
  rw [← M.old_mem_liftState, ← (isIdentified S).state_eq, mem_state_generators]
  exact iff_of_eq (congrArg (· = true) ((congrArg S.lift.lift.state (skip_skip M hD' k)).symm.trans
    ((S.lift.lift_state_skip _).trans (S.lift_state_skip k))))

/-- The labels at the darts. -/
theorem label_dart (S : EnhancedState (small M hD')) (x : (small M hD').Dart) :
    (smallGenerators M hD' S).label (markedCircle (.inl (crossing M hD' x.1, x.2))
        (smallGenerators M hD' S).state) =
      labelEquiv (S.label ((small M hD').dartCircle S.state x)) := by
  have h1 := S.isResolveLift_lift.2 ((small M hD').edgeOf x)
  have h2 := S.lift.isResolveLift_lift.2
    (PD.edgeOf _ (PD.resolveDart _ (crossingA' M hD') false x))
  rw [PD.circleOf_resolveArc_edgeOf _ _ S.lift_state_self] at h1
  rw [PD.circleOf_resolveArc_edgeOf _ _ S.lift.lift_state_self, resolveDart_resolveDart] at h2
  refine ((isIdentified S).label_eq _).symm.trans ((label_generators S.lift.lift _).trans ?_)
  exact congrArg labelEquiv (h2.trans h1)

/-- Every arc of the code with the bigon undone lies on the circles through a point of the smaller
diagram. -/
theorem exists_label (z : (small M hD').Edge) : ∃ p : MarkedPoint D.toUnorientedDiagram,
    ∀ S : EnhancedState (small M hD'),
      (smallGenerators M hD' S).label (markedCircle p (smallGenerators M hD' S).state) =
        labelEquiv (S.label ((small M hD').circleOf S.state z)) := by
  have hq : ∀ y : (big hD').Edge, ∃ q : MarkedPoint D'.toUnorientedDiagram,
      ∀ T : EnhancedState (big hD'),
        (generators _ hD' T).label (markedCircle q (generators _ hD' T).state) =
          labelEquiv (T.label ((big hD').circleOf T.state y)) := fun y => by
    induction y using (big hD').edge_cases with
    | dart d =>
      obtain ⟨x, rfl⟩ : ∃ x, dart _ hD' x = d :=
        ⟨(Fin.rev d.1, d.2), Prod.ext (Fin.rev_rev d.1) rfl⟩
      exact ⟨.inl x, fun T => label_generators T x⟩
    | loop l => exact ⟨.inr l, fun T => label_generators_inr T l⟩
  obtain ⟨q, hq⟩ := hq (PD.resolveArc _ (dartB M hD').1 true
    (PD.resolveArc _ (crossingA' M hD') false z))
  obtain ⟨p, hp⟩ := M.exists_identify q
  refine ⟨p, fun S => ?_⟩
  have h := isIdentified S
  rw [← h.label_eq, ← hp _ (h.state_eq ▸ M.crossingA_not_mem_liftState _)
    (h.state_eq ▸ M.crossingB_mem_liftState _), hq, S.lift.isResolveLift_lift.2,
    S.isResolveLift_lift.2]

/-- A component without crossings of the code with the bigon undone is a free circle of the smaller
diagram. -/
theorem exists_loop (l : Fin (small M hD').loops) : ∃ i : Fin D.numFreeCircles,
    ∀ S : EnhancedState (small M hD'),
      (smallGenerators M hD' S).label (markedCircle (.inr i) (smallGenerators M hD' S).state) =
        labelEquiv (S.label ((small M hD').loopCircle S.state l)) := by
  obtain ⟨⟨c, j⟩ | i, hp⟩ := exists_label (M := M) (hD' := hD') (.inr l)
  · -- a circle through a crossing has the label of the component in some enhanced state only
    obtain ⟨k, rfl⟩ := (crossing M hD').surjective c
    let S : EnhancedState (small M hD') :=
      ⟨fun _ => false, fun C => decide (C = (small M hD').loopCircle _ l)⟩
    have h := labelEquiv.injective ((label_dart S (k, j)).symm.trans (hp S))
    exact (PD.dartCircle_ne_loopCircle (small M hD') S.state (k, j) l
      ((decide_eq_decide.1 h).2 rfl)).elim
  · exact ⟨i, hp⟩

variable (M hD') in
/-- The components without crossings of the code with the bigon undone are the free circles of the
smaller diagram. -/
def loop : Fin (small M hD').loops ≃ Fin D.numFreeCircles :=
  Equiv.ofBijective (fun l => (exists_loop l).choose) (by
    have hl := fun l : Fin (small M hD').loops => (exists_loop l).choose_spec
    constructor
    · intro l l' hll
      let S : EnhancedState (small M hD') :=
        ⟨fun _ => false, fun C => decide (C = (small M hD').loopCircle _ l)⟩
      have h := labelEquiv.injective ((hl l S).symm.trans
        ((congrArg (fun i => (smallGenerators M hD' S).label (markedCircle (.inr i) _)) hll).trans
          (hl l' S)))
      exact (Sum.inr.inj ((decide_eq_decide.1 h).1 rfl)).symm
    · intro i
      by_contra hi
      -- otherwise the label of this free circle is not read by the enhanced states
      have hS : ∀ ℓ, ∃ S : EnhancedState (small M hD'), smallGenerators M hD' S =
          ⟨∅, Function.update (fun _ => .one) (markedCircle (.inr i) ∅) ℓ⟩ := fun ℓ =>
        (smallGenerators M hD').surjective _
      choose S hS using hS
      have hs : ∀ ℓ k, (S ℓ).state k = false := fun ℓ k => by
        have h := mem_state (S ℓ) k
        rw [hS] at h
        exact Bool.eq_false_iff.2 fun hk => Finset.notMem_empty _ (h.2 hk)
      have hone : ∀ ℓ p, p ≠ .inr i → (smallGenerators M hD' (S ℓ)).label
          (markedCircle p (smallGenerators M hD' (S ℓ)).state) = .one := fun ℓ p hp => by
        rw [hS]
        exact Function.update_of_ne (β := fun _ => KhovanovLabel)
          (fun h => hp ((markedCircle_inr_eq_iff ∅).1 h.symm)) ℓ fun _ => .one
      have hd : ∀ ℓ x, labelEquiv ((S ℓ).label ((small M hD').dartCircle (S ℓ).state x)) = .one :=
        fun ℓ x => (label_dart (S ℓ) x).symm.trans (hone ℓ _ Sum.inl_ne_inr)
      have hloop : ∀ ℓ l,
          labelEquiv ((S ℓ).label ((small M hD').loopCircle (S ℓ).state l)) = .one :=
        fun ℓ l => (hl l (S ℓ)).symm.trans (hone ℓ _ fun e => hi ⟨l, Sum.inr.inj e⟩)
      have h : S .one = S .x := (EnhancedState.eq_iff_label _ _).2
        ⟨funext fun k => (hs _ k).trans (hs _ k).symm,
          fun x => labelEquiv.injective ((hd _ x).trans (hd _ x).symm),
          fun l => labelEquiv.injective ((hloop _ l).trans (hloop _ l).symm)⟩
      have h' := (hS .one).symm.trans ((congrArg _ h).trans (hS .x))
      have h'' := congrArg (fun g => g.label (markedCircle (.inr i) g.state)) h'
      simp at h'')

variable (M hD') in
/-- **The isotopy** from the code with the bigon undone to the official code of the smaller
diagram. -/
def isotopy (hD : D.IsPlanar) :
    Published3.Khovanov.CodeIsotopy (small M hD') (ofUnoriented D.toUnorientedDiagram hD) where
  crossing := crossing M hD'
  turn _ := 0
  loop := loop M hD'
  edge_eq c i := by
    rw [add_zero, add_zero]
    exact edge_eq M hD' (c, i)
  isOver_eq c i := by
    rw [add_zero]
    rfl

/-- The isotopy carries the enhanced states to the generators with which the move identifies
them. -/
theorem carries (hD : D.IsPlanar) {S : EnhancedState (small M hD')}
    {T : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)}
    (h : generatorEquiv _ hD T = smallGenerators M hD' S) : (isotopy M hD' hD).Carries S T := by
  refine ⟨fun c => ?_, fun c i => labelEquiv.injective ?_, fun l => labelEquiv.injective ?_⟩
  · have hc := mem_state S c
    rw [← h] at hc
    exact Bool.eq_iff_iff.2 ((EnhancedState.mem_trueSet T.state (crossing M hD' c)).symm.trans hc)
  · have hc := label_dart S (c, i)
    rw [← h] at hc
    refine Eq.trans ?_ ((label_generatorEquiv _ hD T _).symm.trans hc)
    exact congrArg (fun j => labelEquiv (T.labelAt (.inl (crossing M hD' c, j)))) (add_zero i)
  · have hc := (exists_loop l).choose_spec S
    rw [← h] at hc
    exact (label_generatorEquiv_inr _ hD T _).symm.trans hc

end Published3.Links.BigonIsotopy
