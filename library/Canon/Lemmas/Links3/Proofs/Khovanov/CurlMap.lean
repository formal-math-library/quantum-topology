import Canon.Lemmas.Khovanov.Kink
import Canon.Lemmas.Links3.Proofs.Diagram.Smoothing
import Canon.Lemmas.Links3.Proofs.Khovanov.DiagramComplex
import Canon.Lemmas.Links3.Proofs.Khovanov.EnhancedState
import Canon.Other.Proofs.Lemmas.Knot.KinkSmoothing
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Curl
import Canon.Published3.Khovanov.CurlMap

/-!
# Khovanov's chain map of the first Reidemeister move

The proofs give the chain map of a first Reidemeister move by a relation `w = ρ₁ v` between the
chains of the two diagrams.  For a positive curl the official map `Published3.Khovanov.curlMap`
leads from the chains of the `1`-smoothing of the curl, which is the diagram without it, to the
chains of the diagram with it.  The relation of the proofs is its graph.

## Main results

* `Published3.Links.CurlMap.smooth_crossing`, `resolve_crossing`: the smoothings of a curl.
* `Published3.Links.CurlMap.isSplitOff_iff`: labelling a circle that a crossing splits off.
* `Published3.Links.CurlMap.corresponds_iff`: the map of a positive curl.
-/

namespace Published3.Links.CurlMap

open Canon.LinkHomology Diagram Diagram.PD KhovanovB
open EnhancedState (mem_trueSet)
open Canon (LinkDiagram UnorientedDiagram)
open Canon.UnorientedDiagram.IsSplitKink (curlLabel curlLabel_eq_none curlLabel_eq_some
  restrictsTo_iff_labels)

/-- Unoriented codes are equal when their numbers and edges are. -/
theorem unorientedDiagram_ext {A B : UnorientedDiagram} (hn : A.numCrossings = B.numCrossings)
    (hf : A.numFreeCircles = B.numFreeCircles)
    (he : ∀ x, Prod.map (Fin.cast hn) id (A.edge x) = B.edge (Prod.map (Fin.cast hn) id x)) :
    A = B := by
  obtain ⟨n, f, e, h1, h2⟩ := A
  obtain ⟨n', f', e', h1', h2'⟩ := B
  dsimp only at hn hf
  subst hn hf
  obtain rfl : e = e' := Equiv.ext fun x => by simpa using he x
  rfl

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')

include M in
/-- The curl is numbered last, so smoothing it keeps the numbers of the other crossings. -/
theorem numCrossings_sub_one : D'.numCrossings - 1 = D.numCrossings := by
  rw [← M.numCrossings_eq, Nat.add_sub_cancel]

/-- A crossing other than the curl, as a crossing of the diagram without it. -/
theorem old_skipEquiv (i : {i : Fin D'.numCrossings // i ≠ M.crossing}) :
    M.old (Fin.cast (numCrossings_sub_one M) (Canon.skipEquiv M.crossing i)) = i.1 := by
  have h1 : (i.1 : ℕ) < D.numCrossings := by
    have := i.1.isLt
    have h2 : (i.1 : ℕ) ≠ D.numCrossings := fun h => i.2 (Fin.ext h)
    have := M.numCrossings_eq
    omega
  exact Fin.ext (if_pos h1)

/-- The smoothing of the curl gives the diagram without it, with one more circle if it cuts off the
loop. -/
theorem smooth_crossing (b : Bool) :
    D'.toUnorientedDiagram.smooth M.crossing b =
      if b = decide ((M.s : ℕ) % 2 = 0) then D.toUnorientedDiagram
      else D.toUnorientedDiagram.addCircle := by
  have hedge : ∀ x : Fin (D'.numCrossings - 1) × Fin 4,
      Prod.map (Fin.cast (numCrossings_sub_one M)) id
          ((D'.toUnorientedDiagram.smooth M.crossing b).edge x) =
        D.edge (Prod.map (Fin.cast (numCrossings_sub_one M)) id x) := fun x => by
    have hmap : ∀ w : {z : Fin D'.numCrossings × Fin 4 // z.1 ≠ M.crossing},
        Prod.map M.old id (Prod.map (Fin.cast (numCrossings_sub_one M)) id
          (D'.slotsAway M.crossing w)) = w.1 := fun w =>
      Prod.ext (old_skipEquiv M ⟨w.1.1, w.2⟩) rfl
    obtain ⟨w, rfl⟩ := (D'.slotsAway M.crossing).surjective x
    refine M.isErasure.map_injective ?_
    refine Eq.trans ?_ (M.isKink.map_edge_eq_bypass M.isErasure b _).symm
    refine ((congrArg (fun z => Prod.map M.old id (Prod.map (Fin.cast (numCrossings_sub_one M)) id
      (D'.slotsAway M.crossing (D'.bypassPerm M.crossing b z))))
        ((D'.slotsAway M.crossing).symm_apply_apply w)).trans (hmap _)).trans ?_
    exact congrArg (D'.bypass M.crossing b) (hmap w).symm
  have hiso := M.isKink.smooth_isIso M.isErasure b
  split_ifs with hb
  · rw [if_pos hb] at hiso
    exact unorientedDiagram_ext (numCrossings_sub_one M) hiso.1 hedge
  · rw [if_neg hb] at hiso
    exact unorientedDiagram_ext (numCrossings_sub_one M) hiso.1 hedge

include M in
/-- A planar diagram with a curl is planar without it. -/
theorem isPlanar_of_curl (hD' : D'.IsPlanar) : D.IsPlanar := by
  have h := CodeSmoothing.isPlanar_smooth _ hD' M.crossing (decide ((M.s : ℕ) % 2 = 0))
  rwa [smooth_crossing, if_pos rfl] at h

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- For a positive curl the `1`-smoothing of the official code is the diagram without the curl. -/
theorem resolve_crossing (hs : (M.s : ℕ) % 2 = 0) :
    (ofUnoriented D'.toUnorientedDiagram hD').resolve M.crossing true =
      ofUnoriented D.toUnorientedDiagram hD := by
  rw [← CodeSmoothing.ofUnoriented_smooth]
  have h := smooth_crossing M true
  rw [if_pos (decide_eq_true hs).symm] at h
  congr

section Cast

variable {E F : PD} (h : E = F) (S : EnhancedState E)

/-- The value of the state at a crossing does not change. -/
theorem cast_state_apply (c : E.Crossing) (c' : F.Crossing) (hc : c.1 = c'.1) :
    (S.cast h).state c' = S.state c := by
  subst h
  obtain rfl := Fin.ext hc
  rfl

/-- The label at a dart does not change. -/
theorem cast_label_dart (d : E.Dart) (d' : F.Dart) (h1 : d.1.1 = d'.1.1) (h2 : d.2 = d'.2) :
    (S.cast h).label (F.dartCircle (S.cast h).state d') = S.label (E.dartCircle S.state d) := by
  subst h
  obtain rfl : d = d' := Prod.ext (Fin.ext h1) h2
  rfl

end Cast

/-- An enhanced state with the `1`-smoothing of a positive curl restricts to the diagram without the
curl in the same way as its generator. -/
theorem restrictsTo_restrict (hs : (M.s : ℕ) % 2 = 0)
    {S : KhovanovB.EnhancedState (ofUnoriented D'.toUnorientedDiagram hD')}
    (hS : S.state M.crossing = true) :
    KhovanovGenerator.RestrictsTo M.old M.crossing M.s (generatorEquiv _ hD' S)
      (generatorEquiv _ hD ((S.restrict M.crossing true).cast (resolve_crossing M hD hD' hs))) := by
  have hn := numCrossings_sub_one M
  have hskip : ∀ c : Fin D.numCrossings, skip M.crossing (Fin.cast hn.symm c) = M.old c := fun c =>
    Fin.ext ((skip_val _ _).trans (if_pos c.isLt))
  refine ⟨fun c => ?_, fun x => ?_, fun i => ?_⟩
  · refine (mem_trueSet _ c).trans (Iff.trans ?_ (mem_trueSet S.state (M.old c)).symm)
    refine Eq.congr_left ((cast_state_apply (resolve_crossing M hD hD' hs) _ (Fin.cast hn.symm c) c
      rfl).trans (congrArg S.state (hskip c)))
  · refine (label_generatorEquiv _ hD _ x).trans (Eq.trans ?_ (label_generatorEquiv _ hD' S _).symm)
    refine congrArg labelEquiv ((cast_label_dart (resolve_crossing M hD hD' hs) _
      (Fin.cast hn.symm x.1, x.2) x rfl rfl).trans (congrArg S.label
        ((resolveCircle_dartCircle hS _).trans (congrArg _ (Prod.ext (hskip x.1) rfl))))) 
  · have hl : ((ofUnoriented D'.toUnorientedDiagram hD').resolve M.crossing true).loops =
        D.numFreeCircles := congrArg PD.loops (resolve_crossing M hD hD' hs)
    refine (label_generatorEquiv_inr _ hD _ i).trans ((congrArg labelEquiv
      (EnhancedState.cast_label_loopCircle (resolve_crossing M hD hD' hs) _ (Fin.cast hl.symm i) i
        rfl)).trans ?_)
    split_ifs with hi
    · exact (congrArg (fun C => labelEquiv (S.label C))
        (resolveCircle_loopCircle_of_lt S.state (Fin.cast hl.symm i) hi)).trans
          (label_generatorEquiv_inr _ hD' S _).symm
    · have harc : ∀ r : Fin 4, r = 0 ∨ r = 2 →
          labelEquiv (S.label ((ofUnoriented D'.toUnorientedDiagram hD').dartCircle S.state
            (M.crossing, r))) = (generatorEquiv _ hD' S).label
              (D'.circleThrough (generatorEquiv _ hD' S).state (M.crossing, M.s + 2)) := by
        intro r hr
        refine (label_generatorEquiv _ hD' S (M.crossing, r)).symm.trans
          (congrArg (generatorEquiv _ hD' S).label ?_)
        have h1 := (M.isSplitKink hs).loop_eq_arc (B' := (generatorEquiv _ hD' S).state)
          ((mem_trueSet _ _).2 hS)
        rcases (by decide : ∀ s r : Fin 4, (s : ℕ) % 2 = 0 → r = 0 ∨ r = 2 → r = s ∨ r = s + 2)
          M.s r hs hr with rfl | rfl
        exacts [h1, rfl]
      rcases resolveCircle_loopCircle_of_not_lt S.state (Fin.cast hl.symm i) hi with h | h
      · exact (congrArg (fun C => labelEquiv (S.label C)) h).trans (harc 0 (.inl rfl))
      · exact (congrArg (fun C => labelEquiv (S.label C)) h).trans (harc 2 (.inr rfl))

/-- The sign between the two complexes at a generator. -/
theorem stateTwist_symm {E : UnorientedDiagram} (hE : E.IsPlanar) (g : KhovanovGenerator E) :
    stateTwist E hE ((generatorEquiv E hE).symm g) = (-1) ^ g.state.card.choose 2 := by
  have h := congrArg KhovanovGenerator.state ((generatorEquiv E hE).apply_symm_apply g)
  exact congrArg (fun B : Finset (Fin E.numCrossings) => (-1 : ℤ) ^ B.card.choose 2) h

variable (R : Type*) [CommRing R]

/-- The chains of the diagram without a positive curl as chains of the official `1`-smoothing of the
curl, which is the same diagram by `resolve_crossing`. -/
noncomputable def resolvedChains (hs : (M.s : ℕ) % 2 = 0) (v : Chains R D) :
    KhovanovB.EnhancedState
      ((ofUnoriented D'.toUnorientedDiagram hD').resolve M.crossing true) → R :=
  fun T => Khovanov.chainsEquiv R D hD v (T.cast (resolve_crossing M hD hD' hs))

/-- The chains of the diagram without the curl inside those of the diagram with it, by
coordinates. -/
theorem resolveIncl_apply (hs : (M.s : ℕ) % 2 = 0) (v : Chains R D)
    (g : KhovanovGenerator D.toUnorientedDiagram) (o : Option KhovanovLabel) :
    resolveIncl R _ M.crossing true (resolvedChains M hD hD' R hs v)
        ((generatorEquiv _ hD').symm ((M.isSplitKink hs).lift g o)) =
      if o = none then (-1) ^ g.state.card.choose 2 * v g else 0 := by
  obtain ⟨S, hS⟩ := (generatorEquiv _ hD').surjective ((M.isSplitKink hs).lift g o)
  rw [← hS, Equiv.symm_apply_apply]
  have hmem : S.state M.crossing = true ↔ o = none := by
    rw [← (M.isSplitKink hs).mem_state_lift_iff g o, ← hS]
    exact (mem_trueSet _ _).symm
  by_cases ho : o = none
  · have hres := restrictsTo_restrict M hD hD' hs (hmem.2 ho)
    rw [hS] at hres
    have hg := ((M.isSplitKink hs).exists_unique_restrictsTo _).unique hres
      ((M.isSplitKink hs).lift_spec g o).2
    refine (if_pos (hmem.2 ho)).trans (Eq.trans ?_ (if_pos ho).symm)
    refine (Khovanov.chainsEquiv_apply R D hD v _).trans ?_
    rw [hg, ← Equiv.symm_apply_apply (generatorEquiv D.toUnorientedDiagram hD)
      (EnhancedState.cast _ _), hg, stateTwist_symm]
    simp
  · exact (if_neg (mt hmem.1 ho)).trans (if_neg ho).symm

/-- Changing one crossing from the `1`-smoothing to the `0`-smoothing, by sets of crossings. -/
theorem eq_update_false_iff {n : ℕ} (s t : Fin n → Bool) (a : Fin n) :
    (t a = true ∧ s = Function.update t a false) ↔
      trueSet t ∩ {a} = {a} ∧ trueSet s ∩ {a} = ∅ ∧ trueSet s \ {a} = trueSet t \ {a} := by
  rw [Finset.inter_eq_right, Finset.singleton_subset_iff, ← Finset.disjoint_iff_inter_eq_empty,
    Finset.disjoint_singleton_right, funext_iff, Finset.ext_iff]
  simp only [mem_trueSet, Finset.mem_sdiff, Finset.mem_singleton]
  refine and_congr_right fun _ => ⟨fun h => ⟨by simp [h a], fun c => ?_⟩, fun h c => ?_⟩
  · by_cases hc : c = a <;> simp [hc, h c]
  · by_cases hc : c = a
    · subst hc
      simpa using h.1
    · rw [Function.update_of_ne hc]
      exact Bool.eq_iff_iff.2 (by simpa [hc] using h.2 c)

/-- **A circle split off.** Where the two arcs of the `0`-smoothing of a crossing lie on different
circles, the official condition is that of the proofs. -/
theorem isSplitOff_iff {E : UnorientedDiagram} (hE : E.IsPlanar) (a : Fin E.numCrossings)
    (s : Fin 4) (ℓ : Bool) (t u : KhovanovGenerator E) (hne : a ∉ u.state →
      E.circleThrough u.state (a, s) ≠ E.circleThrough u.state (a, s + 2)) :
    IsSplitOff (ofUnoriented E hE) a (a, s) ℓ ((generatorEquiv E hE).symm t)
        ((generatorEquiv E hE).symm u) ↔
      t.state ∩ {a} = {a} ∧ u.state ∩ {a} = ∅ ∧ u.state \ {a} = t.state \ {a} ∧
        u.label (markedCircle (.inl (a, s)) u.state) = labelEquiv ℓ ∧
        ∀ q, markedCircle q u.state ≠ markedCircle (.inl (a, s)) u.state →
          u.label (markedCircle q u.state) = t.label (markedCircle q t.state) := by
  obtain ⟨T, rfl⟩ := (generatorEquiv E hE).surjective t
  obtain ⟨S, rfl⟩ := (generatorEquiv E hE).surjective u
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hstate := eq_update_false_iff S.state T.state a
  have hcirc := dartCircle_ofUnoriented_eq_iff E hE S.state
  have hlab : ∀ (U : KhovanovB.EnhancedState (ofUnoriented E hE)) (x : Fin E.numCrossings × Fin 4),
      (generatorEquiv E hE U).label (markedCircle (.inl x) (generatorEquiv E hE U).state) =
        labelEquiv (U.label ((ofUnoriented E hE).dartCircle U.state x)) :=
    fun U x => label_generatorEquiv E hE U x
  have hloop : ∀ (U : KhovanovB.EnhancedState (ofUnoriented E hE)) (i : Fin E.numFreeCircles),
      (generatorEquiv E hE U).label (markedCircle (.inr i) (generatorEquiv E hE U).state) =
        labelEquiv (U.label ((ofUnoriented E hE).loopCircle U.state i)) :=
    fun U i => label_generatorEquiv_inr E hE U i
  constructor
  · rintro ⟨h1, h2, -, h3, h4, h5⟩
    obtain ⟨k1, k2, k3⟩ := hstate.1 ⟨h1, h2⟩
    refine ⟨k1, k2, k3, (hlab S _).trans (congrArg labelEquiv h3), ?_⟩
    rintro (x | i) hq
    · exact (hlab S x).trans ((congrArg labelEquiv (h4 x fun e => hq ((hcirc _ _).1 e))).trans
        (hlab T x).symm)
    · exact (hloop S i).trans ((congrArg labelEquiv (h5 i)).trans (hloop T i).symm)
  · rintro ⟨k1, k2, k3, k4, k5⟩
    obtain ⟨h1, h2⟩ := hstate.2 ⟨k1, k2, k3⟩
    have ha : a ∉ (generatorEquiv E hE S).state := Finset.disjoint_singleton_right.1
      (Finset.disjoint_iff_inter_eq_empty.2 k2)
    refine ⟨h1, h2, ⟨(a, s), rfl, rfl, fun e => hne ha ((hcirc _ _).1 e).symm⟩,
      labelEquiv.injective ((hlab S _).symm.trans k4), fun x hx => labelEquiv.injective ?_,
      fun i => labelEquiv.injective ?_⟩
    · exact (hlab S x).symm.trans ((k5 (.inl x) fun e => hx ((hcirc _ _).2 e)).trans (hlab T x))
    · exact (hloop S i).symm.trans ((k5 (.inr i) Sum.inr_ne_inl).trans (hloop T i))

/-- The `0`-smoothing of the curl does not change the number of `1`-smoothings. -/
theorem card_state_lift (hs : (M.s : ℕ) % 2 = 0) (g : KhovanovGenerator D.toUnorientedDiagram)
    (o : Option KhovanovLabel) :
    ((M.isSplitKink hs).lift g o).state.card = g.state.card + if o = none then 1 else 0 := by
  have h := (M.isSplitKink hs).bracketHeight_lift g o
  simp only [KhovanovGenerator.bracketHeight] at h
  split_ifs at h ⊢ <;> omega

/-- The value of `y ⊗ ℓ` at an enhanced state with at most one preimage. -/
theorem splitOff_apply {P : PD} {c : P.Crossing} {w : P.Dart} {ℓ : Bool} {S T : EnhancedState P}
    {p : Prop} [Decidable p] (h : ∀ U, IsSplitOff P c w ℓ U S ↔ p ∧ U = T)
    (f : EnhancedState P → R) : splitOff R P c w ℓ f S = if p then f T else 0 := by
  change ∑ U, f U * (if IsSplitOff P c w ℓ U S then (1 : R) else 0) = _
  simp only [h, mul_ite, mul_one, mul_zero]
  by_cases hp : p <;> simp [hp]

/-- **The chain `v ⊗ ℓ`.** Labelling the small circle of a positive curl is the official map. -/
theorem chainsEquiv_kinkTensor (hs : (M.s : ℕ) % 2 = 0) (ℓ : Bool)
    (v : Chains R D) :
    Khovanov.chainsEquiv R D' hD' (kinkTensor R M.old M.crossing M.s (labelEquiv ℓ) v) =
      splitOff R _ M.crossing (M.crossing, M.s) ℓ
        (resolveIncl R _ M.crossing true (resolvedChains M hD hD' R hs v)) := by
  set h := M.isSplitKink hs
  funext S
  obtain ⟨g', rfl⟩ := (generatorEquiv _ hD').symm.surjective S
  obtain ⟨g, o, rfl⟩ := h.lift_cases g'
  have hsplit : ∀ T, IsSplitOff (ofUnoriented D'.toUnorientedDiagram hD') M.crossing
      (M.crossing, M.s) ℓ T ((generatorEquiv _ hD').symm (h.lift g o)) ↔
        o = some (labelEquiv ℓ) ∧ T = (generatorEquiv _ hD').symm (h.lift g none) := fun T => by
    obtain ⟨t, rfl⟩ := (generatorEquiv _ hD').symm.surjective T
    obtain ⟨g₂, o₂, rfl⟩ := h.lift_cases t
    refine (isSplitOff_iff hD' _ _ _ _ _ fun ha => h.small_ne_arc (h.lift_spec g o).2.1 ha).trans ?_
    rw [(generatorEquiv _ hD').symm.injective.eq_iff]
    constructor
    · intro hc
      obtain rfl : o₂ = none := (h.mem_state_lift_iff g₂ o₂).1
        (Finset.singleton_subset_iff.1 (Finset.inter_eq_right.1 hc.1))
      obtain ⟨ho, rfl⟩ := (h.adjoinCondition_iff g g₂ o _).1 hc
      exact ⟨ho, rfl⟩
    · rintro ⟨ho, hg⟩
      rw [hg]
      exact (h.adjoinCondition_iff g g o _).2 ⟨ho, rfl⟩
  rw [Khovanov.chainsEquiv_apply, Equiv.apply_symm_apply, h.kinkTensor_apply, stateTwist_symm]
  refine Eq.trans ?_ (splitOff_apply R hsplit _).symm
  rw [resolveIncl_apply, if_pos rfl, card_state_lift M hs g o]
  by_cases ho : o = some (labelEquiv ℓ) <;> simp [ho]

/-- **Multiplication by `x` at a marked point** of the proofs is the official map at its arc. -/
theorem chainsEquiv_pointDot {E : LinkDiagram} (hE : E.IsPlanar)
    (p : MarkedPoint E.toUnorientedDiagram) (v : Chains R E) :
    Khovanov.chainsEquiv R E hE (pointDot R E p v) =
      basepointMap R _ (pointEdge E hE p) (Khovanov.chainsEquiv R E hE v) := by
  funext x
  rw [Khovanov.chainsEquiv_apply, pointDot_generatorEquiv, basepointMap_apply, mul_ite, mul_zero]
  rfl

/-- Multiplication by `x` at a marked point commutes with the differential. -/
theorem khovanovDifferential_pointDot {E : LinkDiagram} (hE : E.IsPlanar)
    (p : MarkedPoint E.toUnorientedDiagram) (v : Chains R E) :
    khovanovDifferential R E (pointDot R E p v) = pointDot R E p (khovanovDifferential R E v) := by
  refine (Khovanov.chainsEquiv R E hE).injective ?_
  rw [Khovanov.khovanovDifferential_agreement, chainsEquiv_pointDot, chainsEquiv_pointDot,
    Khovanov.khovanovDifferential_agreement, differential_basepointMap]

/-- **Multiplication by `x` on the small circle** takes `v ⊗ 1` to `v ⊗ x`. -/
theorem pointDot_kinkTensor (hs : (M.s : ℕ) % 2 = 0)
    (v : Chains R D) :
    pointDot R D' (.inl (M.crossing, M.s)) (kinkTensor R M.old M.crossing M.s .one v) =
      kinkTensor R M.old M.crossing M.s .x v := by
  classical
  set h := M.isSplitKink hs
  funext g'
  obtain ⟨g, o, hg'⟩ := h.lift_cases g'
  obtain ⟨ho, hr⟩ := h.lift_spec g o
  rw [hg'] at ho hr
  set g'' : KhovanovGenerator D'.toUnorientedDiagram := ⟨g'.state, Function.update g'.label
    (markedCircle (.inl (M.crossing, M.s)) g'.state) .one⟩ with hg''
  have hv : pointDot R D' (.inl (M.crossing, M.s)) (kinkTensor R M.old M.crossing M.s .one v) g' =
      if g'.label (markedCircle (.inl (M.crossing, M.s)) g'.state) = .x then
        kinkTensor R M.old M.crossing M.s .one v g'' else 0 :=
    pointDot_apply R D' _ _ g'.state g'.label
  obtain ⟨g₂, o₂, hg₂⟩ := h.lift_cases g''
  obtain ⟨ho₂, hr₂⟩ := h.lift_spec g₂ o₂
  rw [hg₂] at ho₂ hr₂
  rw [hv, ← hg₂, h.kinkTensor_apply, ← hg', h.kinkTensor_apply, hg', ← ho, ← ho₂]
  by_cases ha : M.crossing ∈ g'.state
  · have h₁ : curlLabel M.crossing M.s g'' = none := curlLabel_eq_none.2 ha
    simp [h₁, curlLabel_eq_none.2 ha]
  have hne : ∀ p, markedCircle (mapPoint M.old (kinkPoint M.crossing M.s) p) g'.state ≠
      markedCircle (.inl (M.crossing, M.s)) g'.state := by
    rintro (x | i)
    · exact (h.small_ne_map hr.1 ha x).symm
    · simp only [mapPoint, Sum.elim_inr, kinkPoint]
      split_ifs
      · exact Sum.inr_ne_inl
      · exact (h.small_ne_arc hr.1 ha).symm
  have hB : ∀ c, c ∈ g.state ↔ M.old c ∈ g''.state := hr.1
  have hg : g₂ = g := (h.exists_unique_restrictsTo g'').unique hr₂
    ((restrictsTo_iff_labels hB).2 fun p =>
      (Function.update_of_ne (hne p) _ _).trans
        ((restrictsTo_iff_labels hr.1).1 hr p))
  have h₁ : curlLabel M.crossing M.s g'' = some .one :=
    curlLabel_eq_some.2 ⟨ha, Function.update_self ..⟩
  rw [h₁, hg, if_pos rfl, curlLabel_eq_some.2 ⟨ha, rfl⟩]
  exact if_congr Option.some_inj.symm rfl rfl

/-- Merging the small circle labelled `x` into the diagram without the curl is multiplication by `x`
at the curl, and merging it with the label `1` is the identity. -/
theorem resolveIncl_mergeX (hs : (M.s : ℕ) % 2 = 0)
    (v : Chains R D) :
    resolveIncl R _ M.crossing true
        (resolvedChains M hD hD' R hs ((M.isSplitKink hs).mergeX (0 : R) 0 v)) =
      basepointMap R _ ((ofUnoriented D'.toUnorientedDiagram hD').edgeOf (M.crossing, M.s))
        (resolveIncl R _ M.crossing true (resolvedChains M hD hD' R hs v)) := by
  set h := M.isSplitKink hs
  funext T
  obtain ⟨g', hg'⟩ := (generatorEquiv _ hD').symm.surjective T
  obtain ⟨g, o, rfl⟩ := h.lift_cases g'
  have hT : generatorEquiv _ hD' T = h.lift g o := by rw [← hg', Equiv.apply_symm_apply]
  let C := (ofUnoriented D'.toUnorientedDiagram hD').circleOf T.state
    ((ofUnoriented D'.toUnorientedDiagram hD').edgeOf (M.crossing, M.s))
  let T' : KhovanovB.EnhancedState (ofUnoriented D'.toUnorientedDiagram hD') :=
    ⟨T.state, Function.update T.label C false⟩
  obtain ⟨g₂, o₂, hg₂⟩ := h.lift_cases (generatorEquiv _ hD' T')
  have hstate : (h.lift g₂ o₂).state = (h.lift g o).state := by
    rw [hg₂, ← hT]
    rfl
  have ho : o₂ = none ↔ o = none := by
    rw [← h.mem_state_lift_iff g₂, ← h.mem_state_lift_iff g, hstate]
  have hT' : T' = (generatorEquiv _ hD').symm (h.lift g₂ o₂) := by rw [hg₂, Equiv.symm_apply_apply]
  refine (congrArg _ hg'.symm).trans ((resolveIncl_apply M hD hD' R hs _ g o).trans ?_)
  refine Eq.trans ?_ (basepointMap_apply R _ _ _ T).symm
  refine Eq.trans ?_ (congrArg (fun r : R => if T.label C = true then r else 0)
    ((congrArg _ hT').trans (resolveIncl_apply M hD hD' R hs v g₂ o₂))).symm
  by_cases hn : o = none
  swap
  · rw [if_neg hn, if_neg (mt ho.1 hn), ite_self]
  rw [if_pos hn, if_pos (ho.2 hn)]
  have hcard : g₂.state.card = g.state.card := by
    have h1 := card_state_lift M hs g₂ o₂
    have h2 := card_state_lift M hs g o
    rw [if_pos hn] at h2
    rw [if_pos (ho.2 hn)] at h1
    have h3 := congrArg Finset.card hstate
    omega
  have hm : h.mergeX (0 : R) 0 v g = if T.label C = true then v g₂ else 0 := by
    have h1 : h.mergeX (0 : R) 0 v g =
        khovanovDifferential R D' (kinkTensor R M.old M.crossing M.s .x v) (h.lift g none) := rfl
    have h2 : khovanovDifferential R D' (kinkTensor R M.old M.crossing M.s .one v)
        (generatorEquiv _ hD' T') = v g₂ := by
      rw [← hg₂, ho.2 hn]
      refine (congrFun (h.coord_none_differential (hh := 0) (t := 0)
        (kinkTensor R M.old M.crossing M.s .one v)) g₂).trans ?_
      simp [h.coord_kinkTensor]
    rw [h1, ← pointDot_kinkTensor M R hs, khovanovDifferential_pointDot R hD', ← hn, ← hT,
      pointDot_generatorEquiv]
    exact congrArg (fun r : R => if T.label C = true then r else 0) h2
  rw [hm, hcard, mul_ite, mul_zero]

/-- The loop of a curl, on the official code. -/
theorem edge_curl : (ofUnoriented D'.toUnorientedDiagram hD').edge (M.crossing, M.s) =
    (ofUnoriented D'.toUnorientedDiagram hD').rot (M.crossing, M.s) :=
  M.isKink

/-- The slot at which the loop of a positive curl starts is on the under strand. -/
theorem isOver_curl (hs : (M.s : ℕ) % 2 = 0) :
    (ofUnoriented D'.toUnorientedDiagram hD').isOver (M.crossing, M.s) = false :=
  (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 0 → (decide (s = 1 ∨ s = 3) == true) = false) M.s hs

/-- **Khovanov's map of the first Reidemeister move.** For a positive curl the relation `w = ρ₁ v`
of the proofs holds exactly when `w` is the image of `v` under the official map. -/
theorem corresponds_iff (hs : (M.s : ℕ) % 2 = 0)
    (v : Chains R D) (w : Chains R D') :
    M.Corresponds R v w ↔ Khovanov.chainsEquiv R D' hD' w =
      Published3.Khovanov.curlMap R (edge_curl M hD') (isOver_curl M hD' hs)
        (resolvedChains M hD hD' R hs v) := by
  rw [M.corresponds_iff hs, ← (Khovanov.chainsEquiv R D' hD').injective.eq_iff]
  refine Eq.congr_right ((map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ ?_))
  · exact chainsEquiv_kinkTensor M hD hD' R hs true v
  · refine (chainsEquiv_kinkTensor M hD hD' R hs false _).trans ?_
    exact congrArg _ (resolveIncl_mergeX M hD hD' R hs v)

end Published3.Links.CurlMap
