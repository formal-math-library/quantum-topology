import Canon.Bridge.Proofs.BarNatan.BigonData
import Canon.Bridge.Proofs.BarNatan.KinkData
import Canon.Bridge.Proofs.BarNatan.RelabelStep
import Canon.Bridge.Proofs.BarNatan.TriangleStep
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.BarNatan.BigonCut
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.SubtangleRecord
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedMoveCodes
import Canon.Lemmas.Links3.Proofs.Khovanov.FreeFace

/-!
# Reidemeister moves of codes are moves of records

A record of an oriented link diagram lists its regions as well as its crossings and arcs, and the
official steps of movies act inside a small disk of a record. For planar codes nothing is lost: a
kink or a bigon of a code is a small tangle of a record of the diagram, once its face has been
cleared, and the record without that tangle has the code without the kink or bigon.

## Main definitions and results

* `Published3.Links.MovieSteps.IsRecordStep`: codes of records that a step joins;
* `Published3.Links.MovieSteps.exists_subtangle`: small tangles of a record, found in its code;
* `Published3.Links.MovieSteps.isRecordStep_of_isReidemeisterOne`,
  `Published3.Links.MovieSteps.isRecordStep_of_isReidemeisterTwo`: the first and second moves.
-/

open BarNatan ArcDiagram OrientedTangleDiagram
open Canon (LinkDiagram UnorientedDiagram)

namespace Published3.Links.MovieSteps

/-! ### Erasures -/

section Erasure

variable {D D' E E' : LinkDiagram} {A : Finset (Fin D.numCrossings)}
  {e : Fin E.numCrossings → Fin D.numCrossings} {e' : Fin E'.numCrossings → Fin D.numCrossings}

/-- A renumbering is an isomorphism of codes. -/
theorem isIso_of_relabelling (M : D.Relabelling D') : D.IsIso D' :=
  ⟨by simpa using Fintype.card_congr M.circle, M.crossing, M.isPositive_eq, M.edge_eq⟩

/-- Renumbering a code carries erasures along. -/
theorem isErasure_relabelling (M : D.Relabelling D')
    (h : D.IsErasure A E.toUnorientedDiagram e) :
    D'.IsErasure (A.map M.crossing.toEmbedding) E.toUnorientedDiagram (M.crossing ∘ e) := by
  obtain ⟨⟨n, l, f, h₁, h₂⟩, p, h₃⟩ := D'
  obtain ⟨σ, π, hp, he⟩ := M
  obtain rfl : D.numFreeCircles = l := by simpa using Fintype.card_congr π
  have hf : (D.renumber σ).edge = f := Equiv.ext fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, Prod.map σ id y = x :=
      ⟨(σ.symm x.1, x.2), Prod.ext (σ.apply_symm_apply _) rfl⟩
    exact (LinkDiagram.renumber_edge σ y).trans (he y)
  have key : ∀ (g : Equiv.Perm (Fin n × Fin 4)) (hg : g = f) (h₁' h₂'),
      (⟨n, D.numFreeCircles, g, h₁', h₂'⟩ : UnorientedDiagram).IsErasure (A.map σ.toEmbedding)
        E.toUnorientedDiagram (σ ∘ e) →
      (⟨n, D.numFreeCircles, f, h₁, h₂⟩ : UnorientedDiagram).IsErasure (A.map σ.toEmbedding)
        E.toUnorientedDiagram (σ ∘ e) := by
    rintro _ rfl _ _ h
    exact h
  exact key _ hf _ _ (LinkDiagram.isErasure_renumber σ h)

/-- Erasing the same crossings twice gives the same code, signs included. -/
theorem isIso_of_isErasure (h : D.IsErasure A E.toUnorientedDiagram e)
    (h' : D.IsErasure A E'.toUnorientedDiagram e')
    (hp : ∀ c, E.isPositive c = D.isPositive (e c))
    (hp' : ∀ c, E'.isPositive c = D.isPositive (e' c)) : E.IsIso E' := by
  have hr : Set.range e = Set.range e' :=
    Set.ext fun c => (h.mem_range c).trans (h'.mem_range c).symm
  let φ : Fin E.numCrossings ≃ Fin E'.numCrossings :=
    ((Equiv.ofInjective e h.injective).trans (Equiv.setCongr hr)).trans
      (Equiv.ofInjective e' h'.injective).symm
  have hφ : ∀ c, e' (φ c) = e c := fun c => by
    simp [φ, Equiv.apply_ofInjective_symm h'.injective]
  have key : ∀ y : Fin E.numCrossings × Fin 4,
      Prod.map e' id (Prod.map φ id y) = Prod.map e id y := fun y => Prod.ext (hφ y.1) rfl
  refine ⟨(h.isIso h').1, φ, fun c => ?_, fun x => (h'.edge_eq (fun hh => E.edge_ne x ?_) ?_).symm⟩
  · rw [hp, hp', hφ]
  · have h1 := congrArg (Prod.map e' id) hh
    rw [key, key] at h1
    exact h.map_injective h1
  · rw [key, key]
    exact h.rel x

end Erasure

/-! ### Moves in the hole of a cut -/

/-- Up to renumbering, `D` and `D'` are the codes of the two records of a step of the kind `κ`. -/
def IsRecordStep (κ : Knot.MoveKind) (D D' : LinkDiagram) : Prop :=
  ∃ (X Y : OrientedTangleDiagram []) (σ : MovieStep X Y),
    D.IsIso X.linkCode ∧ D'.IsIso Y.linkCode ∧ σ.toKnot.kind = κ

/-- The numbering of the codes is immaterial. -/
theorem IsRecordStep.congr {κ : Knot.MoveKind} {D D' E E' : LinkDiagram} (h : IsRecordStep κ E E')
    (hD : D.IsIso E) (hD' : D'.IsIso E') : IsRecordStep κ D D' := by
  obtain ⟨X, Y, σ, hX, hY, hk⟩ := h
  exact ⟨X, Y, σ, hD.trans hX, hD'.trans hY, hk⟩

/-- The crossings of the composite in the hole are those of the tangle. -/
theorem sigmaCrossing_symm_fst_eq_zero_iff {s₀ : List Bool} {L : OrientedTangleDiagram s₀}
    {U : OrientedTangleDiagram []} (S : Subtangle U L) (c : Fin U.numCrossings) :
    (S.sigmaCrossing.symm c).1 = 0 ↔ c ∈ Set.range S.crossing := by
  obtain ⟨⟨i, k⟩, rfl⟩ := S.sigmaCrossing.surjective c
  rw [Equiv.symm_apply_apply]
  cases i using Fin.cases with
  | zero => exact ⟨fun _ => ⟨k, rfl⟩, fun _ => rfl⟩
  | succ j => exact ⟨fun h => absurd h (Fin.succ_ne_zero j), fun h => absurd h (S.restCrossing j).2⟩

/-- If the crossings of a tangle in a record are erased, its strands running straight through, the
two codes are those of a step in the hole that the tangle leaves, and of its inverse. -/
theorem isRecordStep_of_isErasure {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀}
    (h : HoleRetraction L L') (hL' : L'.IsCutShape) (ls : LocalStep L' L) (ls' : LocalStep L L')
    (hk : ls.kind = .reidemeister) (hk' : ls'.kind = .reidemeister)
    {U : OrientedTangleDiagram []} (S : Subtangle U L') {E : LinkDiagram}
    {A : Finset (Fin U.linkCode.numCrossings)}
    {e : Fin E.numCrossings → Fin U.linkCode.numCrossings}
    (hA : ∀ c, c ∈ A ↔ c ∈ Set.range S.crossing)
    (he : U.linkCode.IsErasure A E.toUnorientedDiagram e)
    (hp : ∀ c, E.isPositive c = U.linkCode.isPositive (e c)) :
    IsRecordStep .reidemeister U.linkCode E ∧ IsRecordStep .reidemeister E U.linkCode := by
  let D := S.code hL'
  let T := S.restPieces
  obtain ⟨m, J, hJ⟩ := D.exists_isRegionGluing (withActive L T)
  let ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T) :=
    (Fintype.equivFin _).symm
  let M : (S.record hL').linkCode.Relabelling U.linkCode :=
    OrientedTangleDiagram.IsRelabelling.relabelling (S.isRelabelling_record hL')
  have h₁ := isErasure_relabelling M (D.isErasure_hole h T J ν hJ (S.fillRegion hL')
    (S.fillOrder hL') (S.isRegionGluing_fillRegion hL'))
  have hS : (D.crossingsIn (withActive L' T) (S.fillRegion hL') (S.fillOrder hL')
      (S.isRegionGluing_fillRegion hL') {0}).map M.crossing.toEmbedding = A := by
    refine Finset.ext fun c => Finset.mem_map_equiv.trans (Iff.trans ?_ (hA c).symm)
    refine Iff.trans ?_ (sigmaCrossing_symm_fst_eq_zero_iff S c)
    refine (Finset.mem_filter_univ _).trans (Finset.mem_singleton.trans ?_)
    exact iff_of_eq (congrArg (fun y => Sigma.fst y = 0) (Equiv.symm_apply_apply _ _))
  have hM : U.linkCode.IsIso (S.record hL').linkCode := (isIso_of_relabelling M).symm
  have hE := isIso_of_isErasure he (hS ▸ h₁) hp fun c =>
    ((M.isPositive_eq _).trans (D.isPositive_crossIncl h T J ν hJ _ _ _ c)).symm
  exact ⟨⟨_, _, MovieStep.act D ls T (S.fillRegion hL') (S.fillOrder hL')
      (S.isRegionGluing_fillRegion hL') J ν hJ, hM, hE, hk⟩,
    ⟨_, _, MovieStep.act D ls' T J ν hJ (S.fillRegion hL') (S.fillOrder hL')
      (S.isRegionGluing_fillRegion hL'), hE, hM, hk'⟩⟩

/-! ### First moves -/

/-- A curl can be cut out of a diagram. -/
theorem isCutShape_kink (b a : Bool) : (kink b a).IsCutShape where
  loops_eq := rfl
  length_pos := Nat.succ_pos _
  pair_end := by
    show ∀ q : Fin 2, ∃ y, (TangleDiagram.kink b).arcs.pair (Sum.inl q) = Sum.inr y
    revert b
    decide +kernel
  numPieces_eq := by
    show (TangleDiagram.kink b).arcs.numPieces = 1
    revert b
    decide +kernel
  regions_eq := rfl
  region_end_injective := by
    show Function.Injective fun q : Fin 2 => (TangleDiagram.kink b).region (Sum.inl q)
    revert b
    decide +kernel
  region_inner_unique := by
    show ∀ y y' : (_ : Fin 1) × Fin 4,
      (∀ q : Fin 2, (TangleDiagram.kink b).region (Sum.inl q) ≠
        (TangleDiagram.kink b).region (Sum.inr y)) →
      (∀ q : Fin 2, (TangleDiagram.kink b).region (Sum.inl q) ≠
        (TangleDiagram.kink b).region (Sum.inr y')) →
      (TangleDiagram.kink b).region (Sum.inr y) = (TangleDiagram.kink b).region (Sum.inr y')
    revert b
    decide +kernel

variable (U : OrientedTangleDiagram []) (x : Fin U.numCrossings × Fin 4)

/-- The number of the dart at a slot of the code of a record. -/
def slotPos : Fin 4 := (U.toPD.slotDart U.toOrientation x).2

/-- The marked point at a slot of the code of a record. -/
def slotEnd : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 := Sum.inr ⟨x.1, slotPos U x⟩

theorem slotPos_add (c : Fin U.numCrossings) (p q : Fin 4) :
    slotPos U (c, p + q) = p + slotPos U (c, q) :=
  (by decide : ∀ u p q : Fin 4, u + (p + q) = p + (u + q)) _ _ _

theorem pair_slotEnd : U.arcs.pair (slotEnd U x) = slotEnd U (U.linkCode.edge x) :=
  (inr_dartOf _).symm.trans (congrArg (fun d : U.toPD.Dart =>
    (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0))
    (U.toPD.slotDart_toLinkDiagram_edge U.toOrientation x).symm)

theorem rotPerm_slotEnd : rotPerm (Fin U.numCrossings) (fun _ => 4) 0 (slotEnd U x) =
    slotEnd U (x.1, x.2 + 1) := by
  show (Sum.inr ⟨x.1, finRotate 4 (slotPos U x)⟩ :
    ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) = Sum.inr ⟨x.1, slotPos U (x.1, x.2 + 1)⟩
  rw [add_comm x.2, slotPos_add, finRotate_apply, add_comm]

/-- A tangle is in a record if its darts are slots of the code. -/
theorem exists_subtangle {s₀ : List Bool} {L : OrientedTangleDiagram s₀} (hL : L.IsCutShape)
    {f : Fin L.numCrossings → Fin U.numCrossings} (hf : Function.Injective f)
    {k : Fin L.numCrossings → Fin 4}
    (hedge : ∀ y y', L.arcs.pair (Sum.inr y) = Sum.inr y' →
      U.linkCode.edge (f y.1, y.2 + k y.1) = (f y'.1, y'.2 + k y'.1))
    (hover : ∀ c, L.oddOver c = decide (k c = 0 ∨ k c = 2))
    (hstart : ∀ y, L.start (Sum.inr y) = U.linkCode.isOutgoing (f y.1, y.2 + k y.1))
    {y₀ : Σ _ : Fin L.numCrossings, Fin 4}
    (hy₀ : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y₀)) :
    ∃ S : Subtangle (freeFace U (slotEnd U (f y₀.1, y₀.2 + k y₀.1))) L,
      S.crossing = f ∧ ∀ y, S.dart y = slotEnd U (f y.1, y.2 + k y.1) := by
  have hdart : ∀ y : Σ _ : Fin L.numCrossings, Fin 4,
      subtangleDart (U := U) f (fun c => slotPos U (f c, k c)) y =
        slotEnd U (f y.1, y.2 + k y.1) := fun y =>
    congrArg (fun i : Fin 4 => (Sum.inr ⟨f y.1, i⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0))
      (slotPos_add U (f y.1) y.2 (k y.1)).symm
  refine ⟨⟨f, fun c => slotPos U (f c, k c), hf, fun y y' h => ?_, fun c => ?_, fun y => ?_, y₀,
    hy₀, fun x hx h => ?_, ?_, fun l => ?_⟩, rfl, hdart⟩
  · exact (congrArg U.arcs.pair (hdart y)).trans ((pair_slotEnd U _).trans
      ((congrArg (slotEnd U) (hedge y y' h)).trans (hdart y').symm))
  · have h : (decide (slotPos U (f c, k c) = 1 ∨ slotPos U (f c, k c) = 3) == U.oddOver (f c)) =
        decide (k c = 1 ∨ k c = 3) := U.toPD.isOver_slotDart U.toOrientation (f c, k c)
    rw [hover]
    exact (by decide : ∀ (q u : Fin 4) (b : Bool), (decide (u = 1 ∨ u = 3) == b) =
      decide (q = 1 ∨ q = 3) → b = (decide (q = 0 ∨ q = 2) != decide (u = 1 ∨ u = 3))) _ _ _ h
  · exact (congrArg U.start (hdart y)).trans
      ((U.toPD.out_slotDart U.toOrientation _).trans (hstart y).symm)
  · have hcyc := sameCycle_of_region_freeFace_eq U _ (h.trans (congrArg _ (hdart y₀)))
    classical
    obtain ⟨n, -, -, rfl⟩ := hcyc.exists_pow_eq
    have key : ∀ n : ℕ, ∃ y, (Subtangle.diagramStep U ^ n) (slotEnd U (f y₀.1, y₀.2 + k y₀.1)) =
        slotEnd U (f y.1, y.2 + k y.1) ∧ L.region (Sum.inr y) = L.region (Sum.inr y₀) := by
      intro n
      induction n with
      | zero => exact ⟨y₀, rfl, rfl⟩
      | succ n ih =>
        obtain ⟨y, hy, hr⟩ := ih
        obtain ⟨y', hp, -, hr'⟩ := Subtangle.exists_inner_step hL fun q => hr ▸ hy₀ q
        refine ⟨_, ?_, hr'.trans hr⟩
        rw [pow_succ', Equiv.Perm.mul_apply, hy]
        refine (congrArg _ ((pair_slotEnd U _).trans (congrArg (slotEnd U) (hedge y y' hp)))).trans
          ((rotPerm_slotEnd U _).trans (congrArg (fun i => slotEnd U (f y'.1, i)) ?_))
        rw [finRotate_apply]
        exact add_right_comm _ _ _
    obtain ⟨y, hy, hr⟩ := key n
    obtain ⟨y', hp, -⟩ := Subtangle.exists_inner_step hL fun q => hr ▸ hy₀ q
    exact hx y y' hp (hy.trans (hdart y).symm)
  · exact fun h => base_freeFace_ne U _ (h.trans (congrArg _ (hdart y₀)))
  · exact (congrArg (freeFace U _).region (hdart y₀)) ▸ region_freeFace_notMem_sides U _ l

variable {D D' : LinkDiagram}

/-- Every planar code is the code of a record. -/
theorem exists_record (hD : D.IsPlanar) : ∃ U : OrientedTangleDiagram [], D.IsIso U.linkCode := by
  obtain ⟨U, hU⟩ := exists_toCode_eq (Diagram.PD.ofUnoriented D.toUnorientedDiagram hD)
    (Diagram.PD.ofLinkOrientation D hD)
  have h : U.linkCode = (Diagram.PD.ofUnoriented D.toUnorientedDiagram hD).toLinkDiagram
      (Diagram.PD.ofLinkOrientation D hD) :=
    congrArg (fun X : Σ P : Diagram.PD, P.Orientation => X.1.toLinkDiagram X.2) hU
  exact ⟨U, h ▸ (D.isIso_toLinkDiagram_ofUnoriented hD).symm⟩

/-- The arc inside a curl. -/
theorem pair_kink (b a : Bool) {y y' : Σ _ : Fin (kink b a).numCrossings, Fin 4}
    (h : (kink b a).arcs.pair (Sum.inr y) = Sum.inr y') :
    y.2 = 1 ∧ y'.2 = 2 ∨ y.2 = 2 ∧ y'.2 = 1 := by
  obtain ⟨i, p⟩ := y
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  fin_cases p <;> cases h
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

/-- The directions at the crossing of a curl. -/
theorem start_kink (b a : Bool) (y : Σ _ : Fin (kink b a).numCrossings, Fin 4) :
    (kink b a).start (Sum.inr y) = ![!a, !a, a, a] y.2 := by
  obtain ⟨i, p⟩ := y
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  fin_cases p <;> rfl

/-- A curl of a planar code can be taken out in a record. -/
theorem isRecordStep_of_isReidemeisterOne (hD : D.IsPlanar) (h : D.IsReidemeisterOne D') :
    IsRecordStep .reidemeister D D' ∧ IsRecordStep .reidemeister D' D := by
  obtain ⟨U, hU⟩ := exists_record hD
  obtain ⟨c, s, e, hk, he, hp⟩ :=
    OrientedMoveCodes.isReidemeisterOne_congr hU (LinkDiagram.isIso_refl _) h
  have hs : (1 : Fin 4) + (s - 1) = s ∧ (2 : Fin 4) + (s - 1) = s + 1 :=
    (by decide : ∀ s : Fin 4, (1 : Fin 4) + (s - 1) = s ∧ (2 : Fin 4) + (s - 1) = s + 1) s
  obtain ⟨a, ha⟩ : ∃ a, U.linkCode.isOutgoing (c, s + 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, decide (s - 1 = 0 ∨ s - 1 = 2) = b := ⟨_, rfl⟩
  obtain ⟨S, hS, -⟩ := exists_subtangle U (L := kink b a) (isCutShape_kink b a) (f := fun _ => c)
    (k := fun _ => s - 1) (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    (fun y y' hy => by
      rcases pair_kink b a hy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h', hs.1, hs.2]
      · exact hk
      · exact hk ▸ U.linkCode.edge_edge _)
    (fun _ => hb.symm)
    (fun y => by
      have h₁ := U.linkCode.isOutgoing_edge (c, s)
      rw [show U.linkCode.edge (c, s) = (c, s + 1) from hk, ha] at h₁
      rw [start_kink]
      exact (by decide : ∀ (g : Fin 4 → Bool) (s : Fin 4) (a : Bool), (∀ u, g (u + 2) = !g u) →
        g (s + 1) = a → a = !g s → ∀ p, ![!a, !a, a, a] p = g (p + (s - 1)))
        (fun u => U.linkCode.isOutgoing (c, u)) s a
        (fun u => U.linkCode.isOutgoing_opposite (c, u)) ha h₁ y.2)
    (y₀ := ⟨(0 : Fin 1), 2⟩) (by
      show ∀ q : Fin 2, (TangleDiagram.kink b).region (Sum.inl q) ≠
        (TangleDiagram.kink b).region (Sum.inr ⟨(0 : Fin 1), 2⟩)
      clear hb
      revert b
      decide +kernel)
  have key := isRecordStep_of_isErasure (kinkRetraction b a) (isCutShape_kink b a) (.r1 b a)
    (.r1Inv b a) rfl rfl S (A := {c}) (fun c' => by
      rw [hS]
      exact Finset.mem_singleton.trans
        ⟨fun h => ⟨(0 : Fin 1), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩) he hp
  exact ⟨key.1.congr hU (LinkDiagram.isIso_refl _), key.2.congr (LinkDiagram.isIso_refl _) hU⟩

/-! ### Second moves -/

/-- The arcs inside a bigon. -/
theorem pair_bigon : ∀ {y y' : Σ _ : Fin 2, Fin 4}, @Eq (ArcEnd (Fin 2) (fun _ => 4) 4)
    (TangleDiagram.bigon.arcs.pair (Sum.inr y)) (Sum.inr y') →
    (y = ⟨0, 2⟩ ∧ y' = ⟨1, 1⟩ ∨ y = ⟨1, 1⟩ ∧ y' = ⟨0, 2⟩) ∨
      y = ⟨0, 3⟩ ∧ y' = ⟨1, 0⟩ ∨ y = ⟨1, 0⟩ ∧ y' = ⟨0, 3⟩ := by
  rintro ⟨i, p⟩ y' h
  change Fin 2 at i
  fin_cases i <;> fin_cases p <;> cases h
  exacts [.inl (.inl ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩),
    .inl (.inr ⟨rfl, rfl⟩)]

/-- The directions at the crossings of a bigon. -/
theorem start_bigon (a c : Bool) (i : Fin 2) (p : Fin 4) :
    (bigon a c).start (Sum.inr ⟨i, p⟩) = ![![!a, !c, a, c], ![!c, !a, c, a]] i p := by
  fin_cases i <;> fin_cases p <;> rfl

/-- A bigon of a planar code can be taken out in a record. -/
theorem isRecordStep_of_isReidemeisterTwo (hD : D.IsPlanar) (h : D.IsReidemeisterTwo D') :
    IsRecordStep .reidemeister D D' ∧ IsRecordStep .reidemeister D' D := by
  obtain ⟨U, hU⟩ := exists_record hD
  obtain ⟨c, d, s, t, e, ⟨hcd, h₁, h₂, hst⟩, he, hp⟩ :=
    OrientedMoveCodes.isReidemeisterTwo_congr hU (LinkDiagram.isIso_refl _) h
  -- the side at the slot `s` may be taken to lie below
  wlog hs : (s : ℕ) % 2 = 0 generalizing c d s t
  · have key : ∀ s t : Fin 4, (s : ℕ) % 2 = (t : ℕ) % 2 → ¬(s : ℕ) % 2 = 0 →
        ((t + 1 : Fin 4) : ℕ) % 2 = ((s + 3 : Fin 4) : ℕ) % 2 ∧ ((t + 1 : Fin 4) : ℕ) % 2 = 0 ∧
          t + 1 + 3 = t ∧ s + 3 + 1 = s := by decide
    obtain ⟨k₁, k₂, k₃, k₄⟩ := key s t hst hs
    refine this d c (t + 1) (s + 3) hcd.symm ?_ ?_ k₁ (Finset.pair_comm c d ▸ he) k₂
    · exact h₂ ▸ U.linkCode.edge_edge _
    · rw [k₃, k₄]
      exact h₁ ▸ U.linkCode.edge_edge _
  have key : ∀ s t : Fin 4, (s : ℕ) % 2 = (t : ℕ) % 2 → (s : ℕ) % 2 = 0 →
      (2 : Fin 4) + (s + 1) = s + 3 ∧ (3 : Fin 4) + (s + 1) = s ∧ (0 : Fin 4) + t = t ∧
        (1 : Fin 4) + t = t + 1 ∧ decide (s + 1 = 0 ∨ s + 1 = 2) = false ∧
        decide (t = 0 ∨ t = 2) = true := by decide
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := key s t hst hs
  obtain ⟨a, ha⟩ : ∃ a, U.linkCode.isOutgoing (c, s + 3) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, U.linkCode.isOutgoing (c, s) = b := ⟨_, rfl⟩
  obtain ⟨S, hS, -⟩ := exists_subtangle U (L := bigon a b) (isCutShape_bigon a b)
    (f := (![c, d] : Fin 2 → Fin U.numCrossings)) (k := (![s + 1, t] : Fin 2 → Fin 4))
    (fun i j h => by
      change Fin 2 at i j
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd h hcd, absurd h.symm hcd, rfl])
    (fun y y' hy => by
      rcases pair_bigon hy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show U.linkCode.edge (c, 2 + (s + 1)) = (d, 1 + t)
        rw [k₁, k₄]
        exact h₂
      · show U.linkCode.edge (d, 1 + t) = (c, 2 + (s + 1))
        rw [k₁, k₄]
        exact h₂ ▸ U.linkCode.edge_edge _
      · show U.linkCode.edge (c, 3 + (s + 1)) = (d, 0 + t)
        rw [k₂, k₃]
        exact h₁
      · show U.linkCode.edge (d, 0 + t) = (c, 3 + (s + 1))
        rw [k₂, k₃]
        exact h₁ ▸ U.linkCode.edge_edge _)
    (fun i => by
      change Fin 2 at i
      fin_cases i
      exacts [k₅.symm, k₆.symm])
    (fun y => by
      obtain ⟨i, p⟩ := y
      change Fin 2 at i
      have o₁ := U.linkCode.isOutgoing_edge (c, s)
      have o₂ := U.linkCode.isOutgoing_edge (c, s + 3)
      rw [h₁, hb] at o₁
      rw [h₂, ha] at o₂
      refine (start_bigon a b i p).trans ?_
      fin_cases i
      · exact (by decide : ∀ (g : Fin 4 → Bool) (s : Fin 4) (a b : Bool),
          (∀ u, g (u + 2) = !g u) → g (s + 3) = a → g s = b →
            ∀ p, ![!a, !b, a, b] p = g (p + (s + 1)))
          (fun u => U.linkCode.isOutgoing (c, u)) s a b
          (fun u => U.linkCode.isOutgoing_opposite (c, u)) ha hb p
      · exact (by decide : ∀ (g : Fin 4 → Bool) (t : Fin 4) (a b : Bool),
          (∀ u, g (u + 2) = !g u) → g (t + 1) = !a → g t = !b →
            ∀ p, ![!b, !a, b, a] p = g (p + t))
          (fun u => U.linkCode.isOutgoing (d, u)) t a b
          (fun u => U.linkCode.isOutgoing_opposite (d, u)) o₂ o₁ p)
    (y₀ := ⟨(0 : Fin 2), 3⟩) (by
      show ∀ q : Fin 4, TangleDiagram.bigon.region (Sum.inl q) ≠
        TangleDiagram.bigon.region (Sum.inr ⟨(0 : Fin 2), 3⟩)
      decide +kernel)
  have key := isRecordStep_of_isErasure (bigonRetraction a b) (isCutShape_bigon a b) (.r2 a b)
    (.r2Inv a b) rfl rfl S (A := {c, d}) (fun c' => by
      rw [hS]
      refine Finset.mem_insert.trans ((or_congr_right Finset.mem_singleton).trans
        ⟨fun h => h.elim (fun h => ⟨(0 : Fin 2), h.symm⟩) fun h => ⟨(1 : Fin 2), h.symm⟩,
          fun ⟨i, hi⟩ => ?_⟩)
      change Fin 2 at i
      fin_cases i
      exacts [.inl hi.symm, .inr hi.symm]) he hp
  exact ⟨key.1.congr hU (LinkDiagram.isIso_refl _), key.2.congr (LinkDiagram.isIso_refl _) hU⟩

end Published3.Links.MovieSteps
