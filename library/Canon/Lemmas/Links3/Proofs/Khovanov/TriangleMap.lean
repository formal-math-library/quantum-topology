import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.DiagramComplex
import Canon.Lemmas.Links3.Proofs.Khovanov.EnhancedState
import Canon.Lemmas.StatementNotions.TriangleIdentification
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleMove
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps
import Canon.Published3.Khovanov.TriangleMap

/-!
# The isomorphism of the third Reidemeister move

In the proof that Khovanov homology is invariant under the third move an isomorphism `ρ₃` goes from
the chains `x + β x + y` of one diagram to such chains of the other one.  Some proofs use it as a
relation `Corresponds` between the chains of two codes that differ by a move in standard position
(`Canon.LinkHomology.ReidemeisterThreeData`).  For planar codes this relation is the graph of the
official isomorphism `Published3.Khovanov.triangleMap`, read through the identification
`Published3.Links.Khovanov.chainsEquiv` of the Khovanov complexes.

## Main results

* `Published3.Links.TriangleMap.exists_isTriangle`: the move in standard position is an official
  move in Khovanov's configuration.
* `Published3.Links.TriangleMap.exists_corresponds_iff`: the relation is the graph of the official
  isomorphism.
-/

namespace Published3.Links.TriangleMap

open Diagram Diagram.PD Canon.LinkHomology KhovanovB
open Canon (LinkDiagram UnorientedDiagram)

/-- A first smoothing more is one crossing less in the set. -/
theorem trueSet_update_false {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    trueSet (Function.update s c false) = (trueSet s).erase c := by
  ext d
  rcases eq_or_ne d c with rfl | hd <;> simp [trueSet, *]

/-! ### The small circle

`SmallCircleTriangle` describes a small circle at three crossings in the generators of a code;
the official map that splits it off is `KhovanovB.splitOff`. -/

section SmallCircle

variable {E : UnorientedDiagram} {hE : E.IsPlanar} (T : SmallCircleTriangle E)

/-- The label of a generator at a point is that of its enhanced state. -/
theorem label_markedCircle (x : EnhancedState (ofUnoriented E hE)) (p : MarkedPoint E) :
    (generatorEquiv E hE x).label (markedCircle p (generatorEquiv E hE x).state) =
      labelEquiv (x.labelAt p) := by
  rcases p with d | l
  exacts [label_generatorEquiv E hE x d, label_generatorEquiv_inr E hE x l]

/-- An enhanced state has the `1`-smoothing at the crossings where its generator has it. -/
theorem state_eq_decide {x : EnhancedState (ofUnoriented E hE)} {S F : Finset (Fin E.numCrossings)}
    (h : (generatorEquiv E hE x).state ∩ S = F) {c : Fin E.numCrossings} (hc : c ∈ S) :
    x.state c = decide (c ∈ F) :=
  Bool.eq_iff_iff.2 ((EnhancedState.mem_trueSet _ _).symm.trans
    ((ReidemeisterThreeData.mem_of_inter_eq h hc).trans decide_eq_true_iff.symm))

/-- The labels at two points agree on the generators if they agree on the enhanced states. -/
theorem label_markedCircle_eq_iff {E' : UnorientedDiagram} {hE' : E'.IsPlanar}
    {x : EnhancedState (ofUnoriented E hE)} {y : EnhancedState (ofUnoriented E' hE')}
    (p : MarkedPoint E) (q : MarkedPoint E') :
    (generatorEquiv E' hE' y).label (markedCircle q (generatorEquiv E' hE' y).state) =
      (generatorEquiv E hE x).label (markedCircle p (generatorEquiv E hE x).state) ↔
    y.labelAt q = x.labelAt p :=
  (Eq.congr (label_markedCircle y q) (label_markedCircle x p)).trans labelEquiv.injective.eq_iff

/-- A state is another one with the `0`-smoothing at `q` in place of the `1`-smoothing exactly when
it has the smoothings `1`, `0`, `0` at the three crossings and the same ones elsewhere. -/
theorem eq_erase_iff {B B' : Finset (Fin E.numCrossings)} (hB : B ∩ T.crossings = {T.p, T.q}) :
    B' = B.erase T.q ↔ B' ∩ T.crossings = {T.p} ∧ B' \ T.crossings = B \ T.crossings := by
  have h : B.erase T.q ∩ T.crossings = {T.p} ∧ B.erase T.q \ T.crossings = B \ T.crossings := by
    refine ⟨?_, ?_⟩
    · rw [Finset.erase_inter, hB, Finset.pair_comm, Finset.erase_insert]
      exact fun e => T.p_ne_q (Finset.mem_singleton.1 e).symm
    · ext c
      simp only [Finset.mem_sdiff, Finset.mem_erase, and_assoc, and_iff_right_iff_imp]
      rintro h rfl
      exact h.2 (by simp [SmallCircleTriangle.crossings])
  exact ⟨fun e => e ▸ h, fun e => eq_of_inter_sdiff e.1 e.2 h.1 h.2⟩

/-- **Splitting off the small circle**, with the label `1`, is the same for generators and for
enhanced states. -/
theorem isSplitOff_iff {w : Fin E.numCrossings × Fin 4} (hw : T.inner (.inl w))
    {x y : EnhancedState (ofUnoriented E hE)}
    (hx : (generatorEquiv E hE x).state ∩ T.crossings = {T.p, T.q}) :
    IsSplitOff (ofUnoriented E hE) T.q w false x y ↔
      (generatorEquiv E hE y).state ∩ T.crossings = {T.p} ∧
      (generatorEquiv E hE y).state \ T.crossings = (generatorEquiv E hE x).state \ T.crossings ∧
      (generatorEquiv E hE y).label (markedCircle T.small (generatorEquiv E hE y).state) = .one ∧
      ∀ q, markedCircle q (generatorEquiv E hE y).state ≠
          markedCircle T.small (generatorEquiv E hE y).state →
        (generatorEquiv E hE y).label (markedCircle q (generatorEquiv E hE y).state) =
          (generatorEquiv E hE x).label (markedCircle q (generatorEquiv E hE x).state) := by
  obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff _).2.2.2.1.1 ((T.inter_crossings_eq _).2.2.2.1.2 hx)
  have hst : y.state = Function.update x.state T.q false ↔
      (generatorEquiv E hE y).state = (generatorEquiv E hE x).state.erase T.q :=
    trueSet_injective.eq_iff.symm.trans (Eq.congr_right (trueSet_update_false _ _))
  rw [← and_assoc, ← eq_erase_iff T hx, ← hst]
  unfold IsSplitOff
  rw [and_iff_right ((EnhancedState.mem_trueSet x.state T.q).1 hq)]
  refine and_congr_right fun hs => ?_
  have hsm := T.markedCircle_small (generatorEquiv E hE y).state
    (by rw [hst.1 hs]; exact Finset.mem_erase.2 ⟨T.p_ne_q, hp⟩)
    (by rw [hst.1 hs]; exact Finset.notMem_erase _ _)
    (by rw [hst.1 hs]; exact fun h => hr (Finset.mem_of_mem_erase h))
  have hdc : ∀ d : Fin E.numCrossings × Fin 4,
      (ofUnoriented E hE).dartCircle y.state d = (ofUnoriented E hE).dartCircle y.state w ↔
        T.inner (.inl d) := fun d => (dartCircle_ofUnoriented_eq_iff E hE y.state d w).trans
    ((Eq.congr_right ((hsm (.inl w)).2 hw)).trans (hsm (.inl d)))
  refine (and_iff_right ?_).trans (and_congr ?_ ⟨?_, fun h => ⟨fun d hd => ?_, fun l => ?_⟩⟩)
  · have hc := T.corner T.q (.inr (.inl rfl))
    by_cases h0 : T.inner (.inl (T.q, 0))
    · exact ⟨(T.q, 0), rfl, (hdc _).2 h0, fun e => hc.1 h0 ((hdc (T.q, 2)).1 e)⟩
    · exact ⟨(T.q, 2), rfl, (hdc _).2 (not_not.1 (mt hc.2 h0)), fun e => h0 ((hdc (T.q, 0)).1 e)⟩
  · rw [← (hsm (.inl w)).2 hw]
    refine Iff.trans ?_ (Eq.congr_left (label_generatorEquiv E hE y w)).symm
    generalize y.label _ = b
    revert b
    decide
  · rintro ⟨hd, hl⟩ (d | l) h
    · exact (label_markedCircle_eq_iff (.inl d) (.inl d)).2
        (hd d fun e => h ((hsm _).2 ((hdc d).1 e)))
    · exact (label_markedCircle_eq_iff (.inr l) (.inr l)).2 (hl l)
  · exact (label_markedCircle_eq_iff (.inl d) (.inl d)).1
      (h _ fun e => hd ((hdc d).2 ((hsm _).1 e)))
  · exact (label_markedCircle_eq_iff (.inr l) (.inr l)).1 (h _ fun e =>
      markedCircle_inr_ne_inl _ _ _ (e.trans ((hsm (.inl w)).2 hw).symm))

end SmallCircle

/-! ### The map `β` -/

section Chains

variable {R : Type*} [CommRing R] (D : LinkDiagram) (hD : D.IsPlanar)
  (T : SmallCircleTriangle D.toUnorientedDiagram)

/-- The coefficients of the official map `β`. -/
theorem edgeCap_apply (P : PD) (a b : P.Crossing) (w : P.Dart) (v : EnhancedState P → R)
    (y : EnhancedState P) : Khovanov.edgeCap R P a b w v y =
      ∑ z, ∑ x, v x * (edgeIncidence mulCoeff comulCoeff P b x z : R) *
        if IsSplitOff P a w false z y then 1 else 0 :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _

/-- A generator goes to its enhanced state, up to sign. -/
theorem chainsEquiv_single (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    Khovanov.chainsEquiv R D hD (Pi.single (generatorEquiv D.toUnorientedDiagram hD x) 1) =
      (stateTwist D.toUnorientedDiagram hD x : R) • Pi.single x 1 := by
  funext y
  rw [Khovanov.chainsEquiv_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : y = x
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (Equiv.injective _ e), mul_zero,
      mul_zero]

/-- **The map `β`.**  On the chains with the smoothings `0`, `1`, `0` at `p`, `q` and the last
crossing, the edge at `p` followed by the small circle with the label `1` is the official map. -/
theorem chainsEquiv_adjoinCircle {w : Fin D.numCrossings × Fin 4} (hw : T.inner (.inl w))
    {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ resolutionPart R D.toUnorientedDiagram T.crossings {T.q}) :
    Khovanov.chainsEquiv R D hD (adjoinCircle R D.toUnorientedDiagram T.crossings {T.p, T.q} {T.p}
        T.small .one (crossingDifferential R D.toUnorientedDiagram T.p v)) =
      Khovanov.edgeCap R (ofUnoriented D.toUnorientedDiagram hD) T.q T.p w
        (Khovanov.chainsEquiv R D hD v) := by
  funext y
  refine Eq.trans ?_ (edgeCap_apply (ofUnoriented D.toUnorientedDiagram hD) T.q T.p w _ y).symm
  rw [Khovanov.chainsEquiv_apply]
  simp only [adjoinCircle, crossingDifferential, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  rw [← Equiv.sum_comp (generatorEquiv D.toUnorientedDiagram hD), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Equiv.sum_comp (generatorEquiv D.toUnorientedDiagram hD), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Khovanov.chainsEquiv_apply]
  set g := generatorEquiv D.toUnorientedDiagram hD
  by_cases hx : (g x).state ∩ T.crossings = {T.q}
  swap
  · rw [hv _ hx]
    simp only [mul_zero, zero_mul]
  have hiff : (T.p ∉ (g x).state ∧ (g z).state = insert T.p (g x).state) ↔
      x.state T.p = false ∧ z.state = Function.update x.state T.p true :=
    and_congr ((EnhancedState.mem_trueSet x.state T.p).not.trans (Bool.not_eq_true _).to_iff)
      ((Eq.congr_right (trueSet_update x.state T.p).symm).trans trueSet_injective.eq_iff)
  by_cases h : x.state T.p = false ∧ z.state = Function.update x.state T.p true
  · rw [if_pos (hiff.2 h)]
    have hz : (g z).state ∩ T.crossings = {T.p, T.q} := by
      rw [(hiff.2 h).2, Finset.insert_inter_of_mem (by simp [SmallCircleTriangle.crossings]), hx]
    by_cases hs : IsSplitOff (ofUnoriented D.toUnorientedDiagram hD) T.q w false z y
    · obtain ⟨h1, h2, h3, h4⟩ := (isSplitOff_iff T hw hz).1 hs
      have hq : T.q ∈ (g z).state :=
        Finset.mem_of_mem_inter_left (s₂ := T.crossings) (hz ▸ by simp)
      have hcard : (g y).state.card = (g x).state.card := by
        rw [(eq_erase_iff T hz).2 ⟨h1, h2⟩, Finset.card_erase_of_mem hq, (hiff.2 h).2,
          Finset.card_insert_of_notMem (hiff.2 h).1, Nat.add_sub_cancel]
      have htw : stateTwist D.toUnorientedDiagram hD y = stateTwist D.toUnorientedDiagram hD x :=
        congrArg (fun n : ℕ => (-1 : ℤ) ^ n.choose 2) hcard
      rw [if_pos hs, if_pos ⟨hz, h1, h2, h3, h4⟩, htw, ← cast_edgeCoeff,
        edgeCoeff_generatorEquiv D.toUnorientedDiagram hD h.1 h.2]
      ring
    · rw [if_neg hs, if_neg fun h => hs ((isSplitOff_iff T hw hz).2 h.2), zero_mul, mul_zero,
        mul_zero]
  · rw [if_neg (hiff.not.2 h), not_imp_comm.1 edgeIncidence_ne_zero h]
    simp only [Int.cast_zero, zero_mul, mul_zero]

end Chains

/-! ### The move -/

/-- The upper strands of a planar code lie on its odd slots. -/
theorem isOver_ofUnoriented {E : UnorientedDiagram} (hE : E.IsPlanar)
    (u : Fin E.numCrossings × Fin 4) :
    (ofUnoriented E hE).isOver u = decide ((u.2 : ℕ) % 2 = 1) := by
  have key : ∀ s : Fin 4, (decide (s = 1 ∨ s = 3) == true) = decide ((s : ℕ) % 2 = 1) := by decide
  exact key u.2

/-- The exchange of passages at a triangle is the same permutation for the two kinds of codes. -/
theorem triangleSlide_eq {E : UnorientedDiagram} (hE : E.IsPlanar) {a b c : Fin E.numCrossings}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (s t u : Fin 4) :
    E.triangleSlide a b c s t u =
      (ofUnoriented E hE).trianglePerm (a, (s + 3 : Fin 4)) (b, t) (c, u) := by
  have hm : ∀ x, (ofUnoriented E hE).slotAt (fun _ => 0) x = x :=
    fun x => Prod.ext rfl (zero_add _)
  have hs : ∀ s : Fin 4, s + 3 + 1 = s := by decide
  refine Equiv.ext fun x => ?_
  have h := UnorientedMoves.slotAt_triangleSlide (P := ofUnoriented E hE) (fun _ => 0) hab hbc hac
    (s + 3) t u x
  rw [hm, hm, hm, hm] at h
  exact (congrArg (fun s => E.triangleSlide a b c s t u x) (hs s).symm).trans
    (h.trans (congrArg _ (hm x)))

section Move

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') (hD : D.IsPlanar)
  (hD' : D'.IsPlanar)

/-- The crossings of `D` as crossings of `D'`: those of the sliding strand are exchanged. -/
def crossingEquiv : (ofUnoriented D.toUnorientedDiagram hD).Crossing ≃
    (ofUnoriented D'.toUnorientedDiagram hD').Crossing :=
  (Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)

/-- The move is an official one at three corners of the triangle, in order, if the first one lies
on the over strand at `b` and the other two on the under strands at `a` and `c`. -/
theorem isTriangle_of_corners {x y z : Fin D.numCrossings × Fin 4} (hx : x.1 = M.crossingB)
    (hyz : y.1 = M.crossingA ∧ z.1 = M.crossingC ∨ y.1 = M.crossingC ∧ z.1 = M.crossingA)
    (h1 : D.edge (x.1, x.2 + 1) = y) (h2 : D.edge (y.1, y.2 + 1) = z)
    (h3 : D.edge (z.1, z.2 + 1) = x) (hxo : (x.2 : ℕ) % 2 = 1) (hyo : (y.2 : ℕ) % 2 ≠ 1)
    (hzo : (z.2 : ℕ) % 2 ≠ 1)
    (hp : M.slidePerm = (ofUnoriented D.toUnorientedDiagram hD).trianglePerm z x y) :
    Khovanov.IsTriangle (ofUnoriented D.toUnorientedDiagram hD)
      (ofUnoriented D'.toUnorientedDiagram hD') M.crossingA M.crossingB M.crossingC x y z
      (crossingEquiv M hD hD') (fun _ => 0) M.slideEquiv := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have ho := isOver_ofUnoriented (E := D.toUnorientedDiagram) hD
  have ho' : ∀ c (i : Fin 4), (ofUnoriented D'.toUnorientedDiagram hD').isOver
      (c, (i + 0 : Fin 4)) = decide ((i : ℕ) % 2 = 1) := fun c i => by
    rw [add_zero]; exact isOver_ofUnoriented hD' (c, i)
  have hval : ∀ k : Fin D.numCrossings, (Equiv.swap M.crossingA M.crossingB k : ℕ) =
      if k = M.crossingA then (M.crossingB : ℕ) else if k = M.crossingB then M.crossingA else k :=
    fun k => by rw [Equiv.swap_apply_def]; split_ifs <;> rfl
  have hne : x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1 := by
    rcases hyz with ⟨hy, hz⟩ | ⟨hy, hz⟩ <;> rw [hx, hy, hz]
    exacts [⟨hab.symm, hac, hbc⟩, ⟨hbc, hac.symm, hab.symm⟩]
  have hp' := hp.trans (GlFoam.DrawnDiagram.trianglePerm_rotate _ hne.2.2.symm hne.1
    hne.2.1.symm).symm
  have hox := (ho x).trans (decide_eq_true hxo)
  have hoy := (ho y).trans (decide_eq_false hyo)
  refine ⟨⟨hne.1, hne.2.1, hne.2.2, h1, h2, h3,
      fun h => Bool.false_ne_true (hoy.symm.trans (h.1.symm.trans hox)),
      fun u => (ho' _ u.2).trans (ho u).symm,
      fun u => by rw [← hp']; exact Prod.ext rfl (add_zero (M.slidePerm u).2).symm,
      M.edge_slideEquiv, M.numFreeCircles_eq.symm⟩, hx, hyz, hox, hoy,
    (ho z).trans (decide_eq_false hzo), Nat.sub_add_cancel M.three_le, ?_, ?_, hval⟩
  · have := M.val_corner 1
    have := M.three_le
    show (M.corner 1 : ℕ) + 2 = D.numCrossings
    simp only [Fin.val_one] at *
    omega
  · have := M.val_corner 2
    have := M.three_le
    show (M.corner 2 : ℕ) + 1 = D.numCrossings
    simp only [Fin.val_two] at *
    omega

/-- **The move is an official one in Khovanov's configuration.**  Its first corner is the end at `b`
of a side of the triangle on the upper strand.  It lies on the small circle of `D`, the opposite
dart on that of `D'`, and every side of the triangle ends at a corner. -/
theorem exists_isTriangle : ∃ x y z : Fin D.numCrossings × Fin 4,
    Khovanov.IsTriangle (ofUnoriented D.toUnorientedDiagram hD)
      (ofUnoriented D'.toUnorientedDiagram hD') M.crossingA M.crossingB M.crossingC x y z
      (crossingEquiv M hD hD') (fun _ => 0) M.slideEquiv ∧
    x = (M.crossingB, if (M.s : ℕ) % 2 = 1 then M.t else M.t + 3) ∧
    M.IsSidePoint (.inl x) ∧ M.IsSlidSidePoint (.inl (M.samePlace M.crossingA, x.2 + 2)) ∧
    ∀ l, Triangle.side l ≠ l → M.localSlot l ∈ ({x, y, z} : Finset _) ∨
      M.localSlot (Triangle.side l) ∈ ({x, y, z} : Finset _) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hslid : ∀ r i, (M.localSlot (1, r)).2 = i → Triangle.side (Triangle.slide (1, r)) ≠
      Triangle.slide (1, r) → M.IsSlidSidePoint (.inl (M.samePlace M.crossingA, i)) := by
    rintro r _ rfl h
    exact ⟨_, h, by rw [M.slidPoint_inl, M.slideEquiv_slide]; rfl⟩
  obtain ⟨e00, e01, e02, -, e10, e11, e12, e13, e20, e21, -, -⟩ := M.localSlot_eq
  have hab' := M.edge_ab
  have hbc' := M.edge_bc
  have hca' := M.edge_ca
  have h3 : ∀ s : Fin 4, ((s : ℕ) % 2 = 1 → ((s - 1 : Fin 4) : ℕ) % 2 ≠ 1) ∧ s - 1 = s + 3 ∧
      ((s : ℕ) % 2 ≠ 1 → ((s + 3 : Fin 4) : ℕ) % 2 = 1) ∧ s + 3 + 1 = s ∧ s - 3 = s + 1 ∧
      s - 3 = s + 3 + 2 := by decide
  have back : ∀ {u v}, D.edge u = v → D.edge v = u := fun h => by rw [← h, D.edge_edge]
  have ht := M.t_parity
  have hu := M.u_parity
  by_cases hs : (M.s : ℕ) % 2 = 1
  · rw [show cornerTurn M.s = 1 from if_pos hs] at *
    refine ⟨_, _, _, isTriangle_of_corners M hD hD' (x := M.localSlot (1, 1))
      (y := M.localSlot (2, 0)) (z := M.localSlot (0, 0)) rfl (.inr ⟨rfl, rfl⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ⟨(1, 1), by decide, rfl⟩, hslid 3 _ ?_ (by decide), ?_⟩
    · rw [e11, e20]; exact hbc'
    · rw [e20, e00]; exact hca'
    · rw [e00, e11, sub_add_cancel]; exact hab'
    · rw [e11]; exact ht.trans hs
    · rw [e20]; exact fun h => hu (h.trans hs.symm)
    · rw [e00]; exact (h3 M.s).1 hs
    · rw [e00, e11, e20, (h3 M.s).2.1]
      exact (if_pos hs).trans (triangleSlide_eq hD hab hbc hac M.s M.t M.u)
    · rw [e11, if_pos hs]
    · rw [e13, e11]
    · simp only [Finset.mem_insert, Finset.mem_singleton, M.localSlot_injective.eq_iff]
      decide
  · rw [show cornerTurn M.s = 3 from if_neg hs] at *
    refine ⟨_, _, _, isTriangle_of_corners M hD hD' (x := M.localSlot (1, 2))
      (y := M.localSlot (0, 1)) (z := M.localSlot (2, 1)) rfl (.inl ⟨rfl, rfl⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ⟨(1, 2), by decide, rfl⟩, hslid 0 _ ?_ (by decide), ?_⟩
    · rw [e12, e01, (h3 M.t).2.2.2.1]; exact back hab'
    · rw [e01, e21, ← (h3 M.s).2.2.2.2.1]; exact back hca'
    · rw [e21, e12, (h3 M.u).2.2.2.1]; exact back hbc'
    · rw [e12]; exact (h3 M.t).2.2.1 fun h => hs (ht.symm.trans h)
    · rw [e01]; exact hs
    · rw [e21, ← (h3 M.u).2.1]; exact (h3 M.u).1 (by omega)
    · rw [e12, e01, e21]
      exact (if_neg hs).trans (triangleSlide_eq hD hbc.symm hab.symm hac.symm M.u (M.t + 3) M.s)
    · rw [e12, if_neg hs]
    · rw [e12, e10]; exact (h3 M.t).2.2.2.2.2
    · simp only [Finset.mem_insert, Finset.mem_singleton, M.localSlot_injective.eq_iff]
      decide

section Transfer

variable {M hD hD'} {x y z : Fin D.numCrossings × Fin 4}
  (h : Khovanov.IsTriangle (ofUnoriented D.toUnorientedDiagram hD)
    (ofUnoriented D'.toUnorientedDiagram hD') M.crossingA M.crossingB M.crossingC x y z
    (crossingEquiv M hD hD') (fun _ => 0) M.slideEquiv)
  (hside : ∀ l, Triangle.side l ≠ l → M.localSlot l ∈ ({x, y, z} : Finset _) ∨
    M.localSlot (Triangle.side l) ∈ ({x, y, z} : Finset _))
  {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4} (hψ : ∀ l, Triangle.side l = l → ψ l = l)

include hside hψ in
/-- Off the sides of the triangle the points go as in the slide. -/
theorem slidPoint_localPoint {u : Fin D.numCrossings × Fin 4} (hu : u ∉ ({x, y, z} : Finset _))
    (hu' : D.edge u ∉ ({x, y, z} : Finset _)) :
    (M.slidPoint ∘ M.localPoint ψ) (.inl u) = .inl (M.slideEquiv u) := by
  have hu₀ : extendLocal M.localSlot ψ u = u := by
    by_cases hl : ∃ l, M.localSlot l = u
    · obtain ⟨l, rfl⟩ := hl
      rw [extendLocal_apply M.localSlot_injective, hψ l (by_contra fun hl =>
        (hside l hl).elim hu fun h' => hu' (M.side_localSlot l hl ▸ h'))]
    · exact extendLocal_of_not ψ fun l hl' => hl ⟨l, hl'⟩
  exact (M.slidPoint_inl _).trans (congrArg (Sum.inl ∘ M.slideEquiv) hu₀)

variable (R : Type*) [CommRing R] {S F : Finset (Fin D.numCrossings)}
  {S' F' : Finset (Fin D'.numCrossings)}

include hside hψ in
/-- If a transfer identifies two generators, then the isotopy carries the enhanced state of the one
to that of the other, provided that the smoothings at the triangle are right. -/
theorem isCarriedTo_of_transferred {X : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)}
    {X' : EnhancedState (ofUnoriented D'.toUnorientedDiagram hD')}
    (hS : S ⊆ {M.crossingA, M.crossingB, M.crossingC})
    (hE : IsPartEquiv S F S' F' M.samePlace (M.slidPoint ∘ M.localPoint ψ))
    (hX : IsPartEquiv.Transferred S F S' F' M.samePlace (M.slidPoint ∘ M.localPoint ψ)
      (generatorEquiv _ hD X) (generatorEquiv _ hD' X'))
    (hst : X.state M.crossingC = true ∧ X'.state (M.samePlace M.crossingC) = true ∧
        X'.state (M.samePlace M.crossingA) = X.state M.crossingA ∧
        X'.state (M.samePlace M.crossingB) = X.state M.crossingB ∨
      X.state M.crossingA = true ∧ X.state M.crossingB = false ∧ X.state M.crossingC = false ∧
        X'.state (M.samePlace M.crossingA) = false ∧ X'.state (M.samePlace M.crossingB) = true ∧
        X'.state (M.samePlace M.crossingC) = false) :
    StatementNotions.IsCarriedTo (D := ofUnoriented D.toUnorientedDiagram hD)
      (D' := ofUnoriented D'.toUnorientedDiagram hD') M.crossingA M.crossingB M.crossingC
      (M.samePlace M.crossingA) (M.samePlace M.crossingB) (M.samePlace M.crossingC) x y z
      (crossingEquiv M hD hD') M.slideEquiv X X' := by
  refine ⟨hst, fun k hk => ?_, fun u hu hu' => ?_, fun l l' hl => ?_⟩
  · have hk' := M.not_mem_triple.1 hk
    have hsw : crossingEquiv M hD hD' k = M.samePlace k := congrArg M.samePlace
      (Equiv.swap_apply_of_ne_of_ne (hk' 0).symm (hk' 1).symm)
    rw [hsw]
    exact Bool.eq_iff_iff.2 ((EnhancedState.mem_trueSet _ _).symm.trans
      ((hX.mem_iff hE fun h => hk (hS h)).trans (EnhancedState.mem_trueSet _ _)))
  · exact (label_markedCircle_eq_iff (.inl u) _).1
      (slidPoint_localPoint hside hψ hu hu' ▸ hX.label_eq (.inl u))
  · obtain rfl : l' = Fin.cast M.numFreeCircles_eq l := Fin.ext hl
    exact (label_markedCircle_eq_iff (.inr l) _).1 (hX.label_eq (.inr l))

/-- A transfer that identifies only generators whose enhanced states the isotopy carries to each
other is the official identification of chains. -/
theorem chainsEquiv_transferChains {φ : MarkedPoint D.toUnorientedDiagram → _}
    (hE : IsPartEquiv S F S' F' M.samePlace φ)
    (hcar : ∀ X X', IsPartEquiv.Transferred S F S' F' M.samePlace φ
        (generatorEquiv D.toUnorientedDiagram hD X) (generatorEquiv D'.toUnorientedDiagram hD' X') →
      StatementNotions.IsCarriedTo (D := ofUnoriented D.toUnorientedDiagram hD)
        (D' := ofUnoriented D'.toUnorientedDiagram hD') M.crossingA M.crossingB M.crossingC
        (M.samePlace M.crossingA) (M.samePlace M.crossingB) (M.samePlace M.crossingC) x y z
        (crossingEquiv M hD hD') M.slideEquiv X X')
    {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ resolutionPart R D.toUnorientedDiagram S F) :
    Khovanov.chainsEquiv R D' hD' (transferChains R S F S' F' M.samePlace φ v) =
      StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z
        rfl rfl rfl h.isOmega3At (Khovanov.chainsEquiv R D hD v) := by
  refine eqOn_supportedChains (T := (Khovanov.chainsEquiv R D' hD').toLinearMap ∘ₗ
    transferChains R S F S' F' M.samePlace φ)
    (T' := StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y
      h.isOver_z rfl rfl rfl h.isOmega3At ∘ₗ (Khovanov.chainsEquiv R D hD).toLinearMap)
    (fun g hg => ?_) hv
  obtain ⟨g', hg', hT⟩ := hE.exists_transferred (R := R) g hg
  obtain ⟨X, rfl⟩ := (generatorEquiv D.toUnorientedDiagram hD).surjective g
  obtain ⟨X', rfl⟩ := (generatorEquiv D'.toUnorientedDiagram hD').surjective g'
  have htw : stateTwist D'.toUnorientedDiagram hD' X' = stateTwist D.toUnorientedDiagram hD X :=
    congrArg (fun n : ℕ => (-1 : ℤ) ^ n.choose 2) (hg'.card_eq hE)
  have hcar' := hcar X X' hg'
  rw [← show crossingEquiv M hD hD' M.crossingB = M.samePlace M.crossingA from
      congrArg M.samePlace (Equiv.swap_apply_right _ _),
    ← show crossingEquiv M hD hD' M.crossingA = M.samePlace M.crossingB from
      congrArg M.samePlace (Equiv.swap_apply_left _ _),
    ← show crossingEquiv M hD hD' M.crossingC = M.samePlace M.crossingC from
      congrArg M.samePlace (Equiv.swap_apply_of_ne_of_ne M.crossing_ne.2.1.symm
        M.crossing_ne.2.2.symm)] at hcar'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, chainsEquiv_single, map_smul, htw]
  rw [StatementNotions.triangleIdentification_single_eq _ _ _ _ _ _ _ _ _ _ hcar']

include hside in
/-- The identification of the chains over the smoothings `1`, `0`, `0` is the official one. -/
theorem chainsEquiv_bigonTransfer {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ M.part R {M.crossingA}) :
    Khovanov.chainsEquiv R D' hD' (M.bigonTransfer R v) =
      StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z
        rfl rfl rfl h.isOmega3At (Khovanov.chainsEquiv R D hD v) := by
  refine chainsEquiv_transferChains h R M.isPartEquiv_bigon (fun X X' hX => ?_) hv
  have hE := M.isPartEquiv_bigon
  rw [M.bigonPoint_eq] at hE hX
  refine isCarriedTo_of_transferred hside (by decide) subset_rfl hE hX (.inr ?_)
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hi := M.samePlace_injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [state_eq_decide hX.inter_eq (c := M.crossingA) (by simp)]; simp
  · rw [state_eq_decide hX.inter_eq (c := M.crossingB) (by simp)]; simp [hab.symm]
  · rw [state_eq_decide hX.inter_eq (c := M.crossingC) (by simp)]; simp [hac.symm]
  · rw [state_eq_decide hX.inter_eq' (c := M.samePlace M.crossingA) (by simp)]
    simp [hi.eq_iff, hab]
  · rw [state_eq_decide hX.inter_eq' (c := M.samePlace M.crossingB) (by simp)]; simp
  · rw [state_eq_decide hX.inter_eq' (c := M.samePlace M.crossingC) (by simp)]
    simp [hi.eq_iff, hbc.symm]

include hside in
/-- The identification of the chains over the `1`-smoothing of `c` is the official one. -/
theorem chainsEquiv_isotopyTransfer {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC}) :
    Khovanov.chainsEquiv R D' hD' (M.isotopyTransfer R v) =
      StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y h.isOver_z
        rfl rfl rfl h.isOmega3At (Khovanov.chainsEquiv R D hD v) := by
  refine chainsEquiv_transferChains h R M.isPartEquiv_isotopy (fun X X' hX => ?_) hv
  have hE := M.isPartEquiv_isotopy
  rw [M.isotopyPoint_eq] at hE hX
  refine isCarriedTo_of_transferred hside (by decide) (by simp) hE hX (.inl ?_)
  obtain ⟨-, hac, hbc⟩ := M.crossing_ne
  have hmem : ∀ k, k ∉ ({M.crossingC} : Finset _) → X'.state (M.samePlace k) = X.state k :=
    fun k hk => Bool.eq_iff_iff.2 ((EnhancedState.mem_trueSet _ _).symm.trans
      ((hX.mem_iff hE hk).trans (EnhancedState.mem_trueSet _ _)))
  refine ⟨?_, ?_, hmem _ (by simpa using hac), hmem _ (by simpa using hbc)⟩
  · rw [state_eq_decide hX.inter_eq (c := M.crossingC) (by simp)]; simp
  · rw [state_eq_decide hX.inter_eq' (c := M.samePlace M.crossingC) (by simp)]; simp

end Transfer

/-! ### The isomorphism -/

/-- The official map `β` leads to enhanced states with the `0`-smoothings at `a` and `c`. -/
theorem edgeCap_apply_eq_zero {R : Type*} [CommRing R] {P : PD} {a b c : P.Crossing} {x : P.Dart}
    (hca : c ≠ a) (hcb : c ≠ b) {v : EnhancedState P → R} (hv : ∀ S, v S ≠ 0 → S.state c = false)
    {S : EnhancedState P} (hS : S.state a = true ∨ S.state c = true) :
    Khovanov.edgeCap R P a b x v S = 0 := by
  rw [edgeCap_apply]
  refine Finset.sum_eq_zero fun Z _ => Finset.sum_eq_zero fun X _ => ?_
  by_contra hne
  have h1 : v X ≠ 0 := fun h => hne (by rw [h, zero_mul, zero_mul])
  have h2 := edgeIncidence_ne_zero fun h => hne (by rw [h, Int.cast_zero, mul_zero, zero_mul])
  have h3 : IsSplitOff P a x false Z S := by_contra fun h => hne (by rw [if_neg h, mul_zero])
  rcases hS with hS | hS
  · rw [h3.2.1, Function.update_self] at hS
    exact Bool.false_ne_true hS
  · rw [h3.2.1, Function.update_of_ne hca, h2.2, Function.update_of_ne hcb, hv X h1] at hS
    exact Bool.false_ne_true hS

/-- The coefficients of a part of a chain. -/
theorem partOver_apply {R : Type*} [CommRing R] {P : PD} (Q : P.State → Prop) [DecidablePred Q]
    (v : EnhancedState P → R) (S : EnhancedState P) :
    Khovanov.partOver R P Q v S = if Q S.state then v S else 0 := by
  rw [Khovanov.partOver, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The parts of the chain `v + β v + w` are `v` and `w`. -/
theorem partOver_eq {R : Type*} [CommRing R] {P : PD} {a b c : P.Crossing} {x : P.Dart}
    (hca : c ≠ a) (hcb : c ≠ b) {v w : EnhancedState P → R}
    (hv : ∀ S, v S ≠ 0 → S.state a = true ∧ S.state b = false ∧ S.state c = false)
    (hw : ∀ S, w S ≠ 0 → S.state c = true) :
    Khovanov.partOver R P (fun s => s a = true ∧ s b = false ∧ s c = false)
        (v + Khovanov.edgeCap R P a b x v + w) = v ∧
      Khovanov.partOver R P (fun s => s c = true) (v + Khovanov.edgeCap R P a b x v + w) = w := by
  have hβ := fun S => edgeCap_apply_eq_zero (x := x) hca hcb (fun S h => (hv S h).2.2) (S := S)
  constructor <;> funext S <;> rw [partOver_apply] <;> split_ifs with hS
  · rw [Pi.add_apply, Pi.add_apply, hβ S (.inl hS.1), not_imp_comm.1 (hw S) (by simp [hS.2.2]),
      add_zero, add_zero]
  · exact (not_imp_comm.1 (hv S) hS).symm
  · rw [Pi.add_apply, Pi.add_apply, hβ S (.inr hS), not_imp_comm.1 (hv S) (by simp [hS]),
      add_zero, zero_add]
  · exact (not_imp_comm.1 (hw S) hS).symm

/-- **The graph of the official isomorphism** consists of the pairs of a chain `v₁ + β v₁ + v₂` and
the chain `J v₁ + β' (J v₁) + J v₂`. -/
theorem exists_triangleMap_eq_iff {R : Type*} [CommRing R] {P P' : PD} {a b c : P.Crossing}
    {x y z : P.Dart} {e : P.Crossing ≃ P'.Crossing} {r : P.Crossing → ZMod 4} {Ψ : P.Dart → P'.Dart}
    (h : Khovanov.IsTriangle P P' a b c x y z e r Ψ) {J : (EnhancedState P → R) →ₗ[R] _}
    (hJ : J = StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y
      h.isOver_z rfl rfl rfl h.isOmega3At) {v : EnhancedState P → R} {w : EnhancedState P' → R} :
    (∃ hv, Khovanov.triangleMap R h ⟨v, hv⟩ = w) ↔ ∃ v₁ v₂,
      (∀ S, v₁ S ≠ 0 → S.state a = true ∧ S.state b = false ∧ S.state c = false) ∧
      (∀ S, v₂ S ≠ 0 → S.state c = true) ∧ v = v₁ + Khovanov.edgeCap R P a b x v₁ + v₂ ∧
      w = J v₁ + Khovanov.edgeCap R P' (e a) (e b) (e b, x.2 + 2 + r b) (J v₁) + J v₂ := by
  obtain ⟨-, hac, hbc⟩ := StatementNotions.ne_of_isOmega3At h.fst_x h.fst_y_z h.isOmega3At
  have hsupp : ∀ (Q : P.State → Prop) [DecidablePred Q] (u : EnhancedState P → R) S,
      Khovanov.partOver R P Q u S ≠ 0 → Q S.state := fun Q _ u S hS => by
    by_contra hQ
    exact hS (by rw [partOver_apply, if_neg hQ])
  have hval : ∀ v₁ v₂,
      (∀ S, v₁ S ≠ 0 → S.state a = true ∧ S.state b = false ∧ S.state c = false) →
      (∀ S, v₂ S ≠ 0 → S.state c = true) → ∀ hu,
      Khovanov.triangleMap R h ⟨v₁ + Khovanov.edgeCap R P a b x v₁ + v₂, hu⟩ =
        J v₁ + Khovanov.edgeCap R P' (e a) (e b) (e b, x.2 + 2 + r b) (J v₁) + J v₂ := by
    intro v₁ v₂ h₁ h₂ hu
    obtain ⟨e₁, e₂⟩ := partOver_eq (x := x) hac.symm hbc.symm h₁ h₂
    have key : ∀ u hu, Khovanov.triangleMap R h ⟨u, hu⟩ =
        J (Khovanov.partOver R P (fun s => s a = true ∧ s b = false ∧ s c = false) u) +
          Khovanov.edgeCap R P' (e a) (e b) (e b, x.2 + 2 + r b)
            (J (Khovanov.partOver R P (fun s => s a = true ∧ s b = false ∧ s c = false) u)) +
          J (Khovanov.partOver R P (fun s => s c = true) u) := by
      subst hJ
      exact fun _ _ => rfl
    rw [key, e₁, e₂]
  constructor
  · rintro ⟨⟨u, rfl⟩, rfl⟩
    exact ⟨_, _, hsupp (fun s => s a = true ∧ s b = false ∧ s c = false) u,
      hsupp (fun s => s c = true) u, rfl, hval _ _ (hsupp _ u) (hsupp _ u) _⟩
  · rintro ⟨v₁, v₂, h₁, h₂, rfl, rfl⟩
    obtain ⟨e₁, e₂⟩ := partOver_eq (x := x) hac.symm hbc.symm h₁ h₂
    refine ⟨⟨v₁ + Khovanov.edgeCap R P a b x v₁ + v₂, ?_⟩, hval _ _ h₁ h₂ _⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, e₁, e₂]

/-- A chain lies in a part of the bracket exactly when the official one has only enhanced states
with the smoothings of that part. -/
theorem mem_resolutionPart_iff {R : Type*} [CommRing R] {S F : Finset (Fin D.numCrossings)}
    {v : KhovanovGenerator D.toUnorientedDiagram → R} :
    v ∈ resolutionPart R D.toUnorientedDiagram S F ↔ ∀ X, Khovanov.chainsEquiv R D hD v X ≠ 0 →
      (generatorEquiv D.toUnorientedDiagram hD X).state ∩ S = F := by
  refine (generatorEquiv D.toUnorientedDiagram hD).forall_congr_right.symm.trans
    (forall_congr' fun X => ?_)
  rw [Ne, Khovanov.chainsEquiv_apply_eq_zero_iff]
  exact not_imp_comm

/-- The smoothings `1`, `0`, `0` at the three crossings. -/
theorem inter_eq_bigon_iff (X : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    (generatorEquiv D.toUnorientedDiagram hD X).state ∩
        {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA} ↔
      X.state M.crossingA = true ∧ X.state M.crossingB = false ∧ X.state M.crossingC = false := by
  rw [← (M.block_iff _).2.1, (M.smallCircle.block_eq_iff _).2.2.1]
  have hm := EnhancedState.mem_trueSet X.state
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨(hm _).1 h₂, Bool.eq_false_iff.2 (mt (hm _).2 h₁),
      Bool.eq_false_iff.2 (mt (hm _).2 h₃)⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨mt (hm _).1 (Bool.eq_false_iff.1 h₂), (hm _).2 h₁,
      mt (hm _).1 (Bool.eq_false_iff.1 h₃)⟩⟩

/-- The `1`-smoothing at `c`. -/
theorem inter_eq_isotopy_iff (X : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    (generatorEquiv D.toUnorientedDiagram hD X).state ∩ {M.crossingC} = {M.crossingC} ↔
      X.state M.crossingC = true := by
  rw [← (M.block_iff _).2.2.2, (M.smallCircle.block_eq_iff _).2.2.2.2]
  exact EnhancedState.mem_trueSet X.state _

/-- **The isomorphism `ρ₃` of the third move.**  For a move in standard position between planar
codes the relation between chains is the graph of the official isomorphism of the same move, the
chains being identified with those on the enhanced states of the official codes. -/
theorem exists_corresponds_iff : ∃ (x y z : Fin D.numCrossings × Fin 4)
    (h : Khovanov.IsTriangle (ofUnoriented D.toUnorientedDiagram hD)
      (ofUnoriented D'.toUnorientedDiagram hD') M.crossingA M.crossingB M.crossingC x y z
      (crossingEquiv M hD hD') (fun _ => 0) M.slideEquiv),
    x = (M.crossingB, if (M.s : ℕ) % 2 = 1 then M.t else M.t + 3) ∧
      ∀ (R : Type*) [CommRing R] (v : KhovanovGenerator D.toUnorientedDiagram → R)
      (w : KhovanovGenerator D'.toUnorientedDiagram → R), M.Corresponds R v w ↔
        ∃ hv, Khovanov.triangleMap R h ⟨Khovanov.chainsEquiv R D hD v, hv⟩ =
          Khovanov.chainsEquiv R D' hD' w := by
  obtain ⟨x, y, z, h, hxt, hx, hx', hside⟩ := exists_isTriangle M hD hD'
  refine ⟨x, y, z, h, hxt, fun R _ v w => ?_⟩
  have hβ : ∀ v ∈ M.part R {M.crossingA}, Khovanov.chainsEquiv R D hD (M.correctionMap R v) =
      Khovanov.edgeCap R (ofUnoriented D.toUnorientedDiagram hD) M.crossingA M.crossingB x
        (Khovanov.chainsEquiv R D hD v) := fun v hv => by
    have := chainsEquiv_adjoinCircle (R := R) D hD M.smallCircle hx (v := v)
      (M.smallCircle_crossings ▸ hv)
    rw [M.smallCircle_crossings, Finset.pair_comm M.smallCircle.p] at this
    exact this
  have hβ' : ∀ v ∈ M.part R {M.crossingA},
      Khovanov.chainsEquiv R D' hD' (M.correctionMap' R (M.bigonTransfer R v)) =
        Khovanov.edgeCap R (ofUnoriented D'.toUnorientedDiagram hD') (M.samePlace M.crossingB)
          (M.samePlace M.crossingA) (M.samePlace M.crossingA, (x.2 + 2 : Fin 4))
          (Khovanov.chainsEquiv R D' hD' (M.bigonTransfer R v)) := fun v hv =>
    chainsEquiv_adjoinCircle D' hD' M.slidSmallCircle hx'
      fun g hg => IsPartEquiv.transfer_apply_eq_zero v hg
  have ha : crossingEquiv M hD hD' M.crossingA = M.samePlace M.crossingB :=
    congrArg M.samePlace (Equiv.swap_apply_left _ _)
  have hb : crossingEquiv M hD hD' M.crossingB = M.samePlace M.crossingA :=
    congrArg M.samePlace (Equiv.swap_apply_right _ _)
  obtain ⟨J, hJ⟩ : ∃ J, J = StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x
    h.isOver_y h.isOver_z rfl rfl rfl h.isOmega3At := ⟨_, rfl⟩
  have hval : ∀ v₁ ∈ M.part R {M.crossingA},
      ∀ v₂ ∈ resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC},
      Khovanov.chainsEquiv R D' hD' (M.bigonTransfer R v₁ +
          M.correctionMap' R (M.bigonTransfer R v₁) + M.isotopyTransfer R v₂) =
        J (Khovanov.chainsEquiv R D hD v₁) +
          Khovanov.edgeCap R (ofUnoriented D'.toUnorientedDiagram hD')
            (crossingEquiv M hD hD' M.crossingA) (crossingEquiv M hD hD' M.crossingB)
            (crossingEquiv M hD hD' M.crossingB, (x.2 + 2 + 0 : Fin 4))
            (J (Khovanov.chainsEquiv R D hD v₁)) +
          J (Khovanov.chainsEquiv R D hD v₂) := fun v₁ h₁ v₂ h₂ => by
    rw [map_add, map_add, hβ' v₁ h₁, hJ, ← chainsEquiv_bigonTransfer h hside R h₁,
      ← chainsEquiv_isotopyTransfer h hside R h₂, add_zero, ha, hb]
  refine Iff.trans ?_ (exists_triangleMap_eq_iff h hJ).symm
  constructor
  · rintro ⟨v₁, h₁, v₂, h₂, rfl, rfl⟩
    refine ⟨Khovanov.chainsEquiv R D hD v₁, Khovanov.chainsEquiv R D hD v₂, ?_, ?_, ?_,
      hval v₁ h₁ v₂ h₂⟩
    · exact fun S hS => (inter_eq_bigon_iff M hD S).1 (mem_resolutionPart_iff hD |>.1 h₁ S hS)
    · exact fun S hS => (inter_eq_isotopy_iff M hD S).1 (mem_resolutionPart_iff hD |>.1 h₂ S hS)
    · rw [map_add, map_add, hβ v₁ h₁]
  · rintro ⟨v₁, v₂, h₁, h₂, hv, hw⟩
    obtain ⟨v₁, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective v₁
    obtain ⟨v₂, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective v₂
    have h₁' : v₁ ∈ M.part R {M.crossingA} :=
      (mem_resolutionPart_iff hD).2 fun S hS => (inter_eq_bigon_iff M hD S).2 (h₁ S hS)
    have h₂' : v₂ ∈ resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC} :=
      (mem_resolutionPart_iff hD).2 fun S hS => (inter_eq_isotopy_iff M hD S).2 (h₂ S hS)
    refine ⟨v₁, h₁', v₂, h₂', (Khovanov.chainsEquiv R D hD).injective ?_,
      (Khovanov.chainsEquiv R D' hD').injective (hw.trans (hval v₁ h₁' v₂ h₂').symm)⟩
    rw [map_add, map_add, hβ v₁ h₁', hv]

end Move

end Published3.Links.TriangleMap
