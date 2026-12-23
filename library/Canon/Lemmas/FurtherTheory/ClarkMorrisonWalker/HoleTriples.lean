/-
Caps and births at the small circle of a third move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.JoinState
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.OuterSaddles
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractStates
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TripleRetract

/-!
# Caps and births at the small circle of a third move

On a side of a third move the state with the small circle splits into the two parallel states next
to it in height: the circle is split off by the edge before it and merged by the edge after it.  A
disc that closes the circle is a cap back to the first, and one that opens it a birth back from the
second.

## Main results

* `FurtherTheory.isCylinders_saddle_comp`, `FurtherTheory.isCylinders_comp_saddle`: the discs with
  a saddle.
* `FurtherTheory.exists_triples`: the caps and births, in any surroundings.
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum
  Triangle

namespace FurtherTheory

/-- What vanishes after one half of a splitting comes from the other. -/
theorem comp_inv_comp_of_splitting {C : Type*} [Category C] [Preadditive C] {A W Y Z : C}
    {p p₁ : Y ⟶ Z} {q q₁ : Z ⟶ Y} (e : p ≫ q₁ + p₁ ≫ q = 𝟙 Y) {s : A ⟶ Y} (hs : IsIso (s ≫ p))
    {v : Y ⟶ W} (hv : q ≫ v = 0) : (p ≫ inv (s ≫ p)) ≫ s ≫ v = v := by
  have h : v = p ≫ q₁ ≫ v := by
    conv_lhs => rw [← Category.id_comp v, ← e, Preadditive.add_comp, Category.assoc, Category.assoc,
      hv, Limits.comp_zero, add_zero]
  generalize q₁ ≫ v = w at h
  subst h
  rw [Category.assoc, ← Category.assoc s, IsIso.inv_hom_id_assoc]

section Hole

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}

variable {w : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {k : Fin L.numCrossings} {u : Fin L.numCrossings × ZMod 4} {U : DisorientedSmoothing}

/-- The circle of the inner arcs closed after a saddle at a crossing of the hole gives cylinders. -/
theorem isCylinders_saddle_comp (hw : IsInnerCircle L (holeState L T w)) (hu : IsInnerDart L u)
    {P : DisorientedSurface
      ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing _ w) U}
    (hP : P.ClosesBelow (holeCycle D T J ν hJ w u))
    (hk : v ((holeCrossing L T).symm (inl k)) = false)
    (hvw : update v ((holeCrossing L T).symm (inl k)) true = w) :
    (((D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface _ v w).comp P).IsCylinders := by
  obtain ⟨x, hx, hx'⟩ := exists_cycleAt_smooth_ne hw k (s := v)
    (hk.trans (congrArg (! ·) ((congrFun hvw _).symm.trans (update_self _ _ _))).symm) hu
  obtain ⟨hc, hχ⟩ := connects_saddleSurface (o := (D.composite (withActive L T) J ν hJ).toCode.2)
    hk hvw
  exact hP.isCylinders_comp hc (fun _ => rfl) hχ hx' (by
    rw [← hx]; exact (upperComp_saddleSurface_smooth x).symm)

/-- The circle of the inner arcs opened before a saddle at a crossing of the hole gives
cylinders. -/
theorem isCylinders_comp_saddle (hv : IsInnerCircle L (holeState L T v)) (hu : IsInnerDart L u)
    {Q : DisorientedSurface U
      ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing _ v)}
    (hQ : Q.ClosesAbove (holeCycle D T J ν hJ v u))
    (hk : v ((holeCrossing L T).symm (inl k)) = false)
    (hvw : update v ((holeCrossing L T).symm (inl k)) true = w) :
    (Q.comp ((D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface _ v w)).IsCylinders := by
  obtain ⟨x, hx, hx'⟩ := exists_cycleAt_smooth_ne hv k (s := w)
    (((congrFun hvw _).symm.trans (update_self _ _ _)).trans (congrArg (! ·) hk).symm) hu
  obtain ⟨hc, hχ⟩ := connects_saddleSurface (o := (D.composite (withActive L T) J ν hJ).toCode.2)
    hk hvw
  exact hQ.isCylinders_comp hc (fun _ => rfl) hχ hx' (by
    rw [← hx]; exact (lowerComp_saddleSurface_smooth x).symm)

/-- **Three states of a hole in a row**, the middle one with a circle of inner arcs. -/
structure IsCircleTriple (L : OrientedTangleDiagram s₀) (s : Fin 3 → L.State) : Prop where
  injective : Function.Injective s
  circle : IsInnerCircle L (s 1)
  lower : ∃ k, s 1 k = true ∧ s 0 = update (s 1) k false
  upper : ∃ k, s 1 k = false ∧ s 2 = update (s 1) k true
  edge (i j : Fin 3) : (∃ k, s i k = false ∧ s j = update (s i) k true) → j.val = i.val + 1

variable {s : Fin 3 → L.State} (hs : IsCircleTriple L s) (hu : IsInnerDart L u)

/-- The states of a triple in all states outside. -/
abbrev tripleJoin (s : Fin 3 → L.State) (x : Fin 3 × ((Σ j, Fin (T j).numCrossings) → Bool)) :
    Fin (∑ j, (withActive L T j).numCrossings) → Bool :=
  joinState L T (s x.1) x.2

/-- A state is in no triple if its part in the hole is not. -/
theorem tripleJoin_ne_iff {s : Fin 3 → L.State}
    {v : Fin (∑ j, (withActive L T j).numCrossings) → Bool} :
    (∀ z, tripleJoin s z ≠ v) ↔ ∀ i, s i ≠ holeState L T v :=
  ⟨fun h i e => h (i, outsideState L T v) ((congrArg (joinState L T · _) e).trans
    (joinState_parts v)), fun h z e => h z.1 (holeState_joinState.symm.trans (congrArg _ e))⟩

include hs in
theorem IsCircleTriple.isInnerCircle (o) :
    IsInnerCircle L (holeState L T (tripleJoin (T := T) s (1, o))) := by
  rw [holeState_joinState]
  exact hs.circle

/-- An edge in the hole, in any state outside. -/
theorem exists_edge_joinState {v w : L.State} (h : ∃ k, v k = false ∧ w = update v k true) (o) :
    ∃ k, joinState L T v o ((holeCrossing L T).symm (inl k)) = false ∧
      update (joinState L T v o) ((holeCrossing L T).symm (inl k)) true = joinState L T w o :=
  let ⟨k, hk, hk'⟩ := h
  ⟨k, (congrFun holeState_joinState k).trans hk,
    (update_joinState_inl k true).trans (congrArg (joinState L T · o) hk'.symm)⟩

include hs in
/-- The edges of a triple. -/
theorem IsCircleTriple.exists_edge (o) :
    (∃ k, tripleJoin (T := T) s (0, o) ((holeCrossing L T).symm (inl k)) = false ∧
      update (tripleJoin s (0, o)) ((holeCrossing L T).symm (inl k)) true = tripleJoin s (1, o)) ∧
    ∃ k, tripleJoin (T := T) s (1, o) ((holeCrossing L T).symm (inl k)) = false ∧
      update (tripleJoin s (1, o)) ((holeCrossing L T).symm (inl k)) true = tripleJoin s (2, o) :=
  let ⟨k, hk, hk'⟩ := hs.lower
  ⟨exists_edge_joinState ⟨k, by rw [hk', update_self], by
    rw [hk', update_idem, update_eq_self_iff.2 hk.symm]⟩ o, exists_edge_joinState hs.upper o⟩

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The caps and births of a triple are discs at the circle of the inner arcs, with an isomorphism
after or before them. -/
structure HasDiscs
    (t : Triples (statesDiff R ω (D.composite (withActive L T) J ν hJ)) (tripleJoin s))
    (u : Fin L.numCrossings × ZMod 4) : Prop where
  /-- The circle is that of an inner arc. -/
  inner : IsInnerDart L u
  /-- A cap closes the circle. -/
  cap (o) : ∃ (U : DisorientedSmoothing) (P : DisorientedSurface _ U)
    (k : DisCob.of U ⟶ stateObject R ω (D.composite (withActive L T) J ν hJ) (tripleJoin s (0, o))),
      PairCancel.HasPotential U ∧ P.ClosesBelow (holeCycle D T J ν hJ (tripleJoin s (1, o)) u) ∧
        t.cap o = DisCob.ofSurface P ≫ k
  /-- A birth opens the circle. -/
  birth (o) : ∃ (U : DisorientedSmoothing) (Q : DisorientedSurface U _)
    (k : stateObject R ω (D.composite (withActive L T) J ν hJ) (tripleJoin s (2, o)) ⟶ DisCob.of U),
      PairCancel.HasPotential U ∧ Q.ClosesAbove (holeCycle D T J ν hJ (tripleJoin s (1, o)) u) ∧
        t.birth o = k ≫ DisCob.ofSurface Q

/-- A birth before a disc on the circle vanishes. -/
theorem HasDiscs.birth_comp {t : Triples (statesDiff R ω (D.composite (withActive L T) J ν hJ))
      (tripleJoin s)} (ht : HasDiscs t u) {o} {V : DisorientedSmoothing}
    (hV : PairCancel.HasPotential V) {Y : DisorientedSurface _ V}
    (hY : Y.HasDiscAt (inl (holeCycle D T J ν hJ (tripleJoin s (1, o)) u))) :
    t.birth o ≫ DisCob.ofSurface Y = 0 := by
  obtain ⟨U, Q, k, hU, hQ, e⟩ := ht.birth o
  have := (hQ.disc.hasNullBubble hY).ofSurface_eq_zero (R := R) (ω := ω) hU hV
  rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at this
  rw [e, Category.assoc, this, Limits.comp_zero]

/-- A cap after a disc on the circle vanishes. -/
theorem HasDiscs.comp_cap {t : Triples (statesDiff R ω (D.composite (withActive L T) J ν hJ))
      (tripleJoin s)} (ht : HasDiscs t u) {o} {V : DisorientedSmoothing}
    (hV : PairCancel.HasPotential V) {Y : DisorientedSurface V _}
    (hY : Y.HasDiscAt (inr (holeCycle D T J ν hJ (tripleJoin s (1, o)) u))) :
    DisCob.ofSurface Y ≫ t.cap o = 0 := by
  obtain ⟨U, P, k, hU, hP, e⟩ := ht.cap o
  have := (hY.hasNullBubble hP.disc).ofSurface_eq_zero (R := R) (ω := ω) hV hU
  rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at this
  rw [e, ← Category.assoc, this, Limits.zero_comp]

include hs hu in
variable (R ω) in
/-- **There are caps and births at a circle of inner arcs**, whatever is outside. -/
theorem exists_triples : ∃ t : Triples (statesDiff R ω (D.composite (withActive L T) J ν hJ))
    (tripleJoin s), HasDiscs t u := by
  let X := D.composite (withActive L T) J ν hJ
  let q := tripleJoin (T := T) s
  have potential := fun v => exists_markPotential X.toCode.1 X.toCode.2 v
  have closing := fun o => CircleSplit.exists_closing (potential (q (1, o)))
    (holeCycle D T J ν hJ (q (1, o)) u) R ω
  choose U P Q p₁ q₁ hU hP hQ e using closing
  have iso₁ : ∀ o, IsIso (statesDiff R ω X (q (0, o)) (q (1, o)) ≫ DisCob.ofSurface (P o)) :=
    fun o => by
      obtain ⟨k, hk, hk'⟩ := (hs.exists_edge o).1
      refine isIso_edgeMap_comp hk hk' ?_
      rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
      exact (isCylinders_saddle_comp (hs.isInnerCircle o) hu (hP o) hk hk').isIso (potential _)
        (hU o)
  have iso₂ : ∀ o, IsIso (DisCob.ofSurface (Q o) ≫ statesDiff R ω X (q (1, o)) (q (2, o))) :=
    fun o => by
      obtain ⟨k, hk, hk'⟩ := (hs.exists_edge o).2
      refine isIso_comp_edgeMap hk hk' ?_
      rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
      exact (isCylinders_comp_saddle (hs.isInnerCircle o) hu (hQ o) hk hk').isIso (hU o)
        (potential _)
  have null : ∀ o o' (f : stateObject R ω X (q (1, o)) ⟶ stateObject R ω X (q (1, o'))),
      DisCob.ofSurface (Q o) ≫ f ≫ DisCob.ofSurface (P o') = 0 →
        (inv (DisCob.ofSurface (Q o) ≫ statesDiff R ω X (q (1, o)) (q (2, o))) ≫
          DisCob.ofSurface (Q o)) ≫ f ≫ DisCob.ofSurface (P o') ≫
            inv (statesDiff R ω X (q (0, o')) (q (1, o')) ≫ DisCob.ofSurface (P o')) = 0 :=
    fun o o' f h => by
      rw [Category.assoc, reassoc_of% h, Limits.zero_comp, Limits.comp_zero]
  refine ⟨{
    cap := fun o => DisCob.ofSurface (P o) ≫
      inv (statesDiff R ω X (q (0, o)) (q (1, o)) ≫ DisCob.ofSurface (P o))
    birth := fun o => inv (DisCob.ofSurface (Q o) ≫ statesDiff R ω X (q (1, o)) (q (2, o))) ≫
      DisCob.ofSurface (Q o)
    edge_cap := fun o => by rw [← Category.assoc, IsIso.hom_inv_id]
    birth_edge := fun o => by rw [Category.assoc, IsIso.inv_hom_id]
    birth_cap := fun o => ?_
    birth_edge_cap := fun o o' => ?_
    cap_edge_comp := fun o Z v hv => ?_
    injective := fun x y h => ?_
    edge_eq_zero := fun x y h h' => ?_ }, ⟨hu, fun o => ?_, fun o => ?_⟩⟩
  · refine Eq.trans ?_ (null o o (𝟙 _) ?_)
    · rw [Category.id_comp]
    · rw [Category.id_comp, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
      exact ((hQ o).disc.hasNullBubble (hP o).disc).ofSurface_eq_zero (hU o) (hU o)
  · refine null o o' _ ?_
    by_cases hc : ∃ c, q (1, o) c = false ∧ q (1, o') = update (q (1, o)) c true
    · obtain ⟨c, hc, ht⟩ := hc
      have h := ((hQ o).disc.comp_annulus (hasAnnulusAt_saddleSurface (hs.isInnerCircle o)
        (hs.isInnerCircle o') hc ht.symm hu)).hasNullBubble (hP o').disc
      have := h.ofSurface_eq_zero (R := R) (ω := ω) (hU o) (hU o')
      rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
        ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), Category.assoc] at this
      rw [show statesDiff R ω X (q (1, o)) (q (1, o')) = _ from edgeMap_edge hc ht,
        Linear.smul_comp, Linear.comp_smul, this, smul_zero]
    · rw [show statesDiff R ω X (q (1, o)) (q (1, o')) = 0 from edgeMap_eq_zero hc,
        Limits.zero_comp, Limits.comp_zero]
  · have hq : DisCob.ofSurface (Q o) ≫ v = 0 := by
      rwa [Category.assoc, Preadditive.IsIso.comp_left_eq_zero] at hv
    exact comp_inv_comp_of_splitting (e o) (iso₁ o) hq
  · obtain ⟨h₁, h₂⟩ := joinState_injective h
    exact Prod.ext (hs.injective h₁) h₂
  · exact statesDiff_joinState_eq_zero (fun e => h' ⟨e.1, hs.edge _ _ e.2⟩)
      fun e => h (hs.injective e.1)
  · exact ⟨U o, P o, _, hU o, hP o, rfl⟩
  · exact ⟨U o, Q o, _, hU o, hQ o, rfl⟩

end Hole

end FurtherTheory
