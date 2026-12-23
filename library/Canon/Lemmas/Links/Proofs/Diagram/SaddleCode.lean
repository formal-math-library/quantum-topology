import Canon.Lemmas.Diagram.FigureEightBeside
import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Diagram.SaddleLabels

/-!
# Saddles and smoothings of diagram codes

A saddle changes a planar diagram in one of two ways. Either two arcs are cut and their ends are
joined crosswise (`Diagram.detach`), or one smoothing of a crossing is replaced by the other one.
This file passes from each description to the other.

## Main results

* `Published.Links.SaddleCode.face_or_face`: if two arcs of one component can be cut and joined
  crosswise, then they lie on a common face.
* `Published.Links.SaddleCode.exists_insert`: if two arcs on a common face are cut and joined
  crosswise, then one smoothing of a crossing is replaced by the other one.
* `Published.Links.SaddleCode.exists_eight`: two components without crossings are merged when one
  smoothing of a crossing is replaced by the other one.
* `Published.Links.SaddleCode.exists_edge_eq_detach` and
  `Published.Links.SaddleCode.resolve_edge_eq`: if one smoothing of a crossing is replaced by the
  other one, then two arcs are cut and joined crosswise, or no arc changes.
-/

open Diagram Equiv

namespace Published.Links.SaddleCode

/-- Let two arcs of a component of a planar diagram be cut and joined crosswise, so that the
directions agree and the diagram stays planar. Then the two arcs run along one face. -/
theorem face_or_face (D : PD) (o : D.Orientation) {x y : D.Dart} (hxy : o.out x ≠ o.out y)
    (hc : D.componentOf x = D.componentOf y) (hp : IsPlanarPairing (detach D.edge x y)) :
    (∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y)) ∨
      ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g (D.edge x) = g y := by
  classical
  by_contra! h
  obtain ⟨⟨g₁, h₁, hg₁⟩, g₂, h₂, hg₂⟩ := h
  set φ : Perm D.Dart := D.rotPerm * D.edgePerm with hφ
  -- the directions have a potential
  obtain ⟨g, hg, hgo⟩ := D.isPlanar.exists_flow_potential (fun d => if o.out d then 1 else -1)
    (fun d => by rw [o.out_edge]; cases o.out d <;> rfl) (fun c => by
      have h0 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
      have h1 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
      refine (Fin.sum_univ_four fun i : ZMod 4 => if o.out (c, i) then (1 : ℤ) else -1).trans ?_
      change (if o.out (c, 0) then (1 : ℤ) else -1) + (if o.out (c, 1) then (1 : ℤ) else -1) +
        (if o.out (c, 2) then (1 : ℤ) else -1) + (if o.out (c, 3) then (1 : ℤ) else -1) = 0
      rw [h0, h1]
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl)
  have n₁ : ¬ φ.SameCycle x (D.edge y) := fun h => hg₁ (CombinatorialMapB.eq_of_sameCycle h₁ h)
  have n₂ : ¬ φ.SameCycle (D.edge x) y := fun h => hg₂ (CombinatorialMapB.eq_of_sameCycle h₂ h)
  have hne : ∀ d, g d ≠ g (D.edge d) := fun d h => by
    have h' := hgo d
    rw [h, sub_self] at h'
    split_ifs at h' <;> norm_num at h'
  have key : ∀ G : D.Dart → Prop, (∀ d, G (φ d) = G d) → (G (D.edge x) ↔ G y) →
      (φ * swap (D.edge x) y).SameCycle x (D.edge y) → (G x ↔ G (D.edge y)) := by
    intro G hG h h'
    refine iff_of_eq (CombinatorialMapB.eq_of_sameCycle (fun d => ?_) h')
    rw [Perm.mul_apply, hG, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  have n₃ : ¬ (φ * swap (D.edge x) y).SameCycle x (D.edge y) := by
    intro h
    have hx : φ.SameCycle x y := by
      by_contra h'
      exact n₁ ((key (φ.SameCycle x) (fun d => propext Perm.sameCycle_apply_right)
        (iff_of_false (fun h'' => hne x (CombinatorialMapB.eq_of_sameCycle hg h'')) h') h).1
          (.refl _ _))
    have hy : φ.SameCycle (D.edge y) (D.edge x) := by
      by_contra h'
      exact n₁ ((key (φ.SameCycle (D.edge y)) (fun d => propext Perm.sameCycle_apply_right)
        (iff_of_false h' fun h'' => hne y (CombinatorialMapB.eq_of_sameCycle hg h''.symm)) h).2
          (.refl _ _)).symm
    have h' := (hgo x).trans ((congrArg₂ (· - ·) (CombinatorialMapB.eq_of_sameCycle hg hx)
      (CombinatorialMapB.eq_of_sameCycle hg hy).symm).trans (hgo y).symm)
    revert hxy h'
    cases o.out x <;> cases o.out y <;> norm_num
  -- count faces and pieces
  let D₁ : PD :=
    { D with
      edge := detach D.edge x y
      edge_edge := detach_detach D.edge_edge x y
      edge_ne := detach_ne D.edge_ne x y
      planar := ⟨hp⟩ }
  have hF : D₁.numFaces + 2 = D.numFaces := by
    have h : D₁.rotPerm * D₁.edgePerm = φ * swap (D.edge x) y * swap x (D.edge y) := by
      have h' : swap x (D.edge y) * D.edgePerm = D.edgePerm * swap (D.edge x) y := by
        rw [Equiv.mul_swap_eq_swap_mul]
        exact congrArg (fun z => swap z (D.edge y) * D.edgePerm) (D.edge_edge x).symm
      rw [hφ, mul_assoc, mul_assoc, ← mul_assoc D.edgePerm, ← h']
      rfl
    have h' := LinkPoly.Descent.numCycles_mul_swap_of_not_sameCycle _ n₃
    have h'' := LinkPoly.Descent.numCycles_mul_swap_of_not_sameCycle _ n₂
    change numCycles (D₁.rotPerm * D₁.edgePerm) + 2 = numCycles φ
    rw [h]
    omega
  have hP : D.numPieces ≤ D₁.numPieces := by
    let p : D.Dart → Quotient D.pieceSetoid := fun d => Quotient.mk _ d.1
    have hpe : ∀ d, p (D.edge d) = p d := fun d =>
      Quotient.sound (D.reflTransGen_adj_symm (.single ⟨d.2, rfl⟩))
    have hps : ∀ d, p (swap x (D.edge y) d) = p d := by
      intro d
      have h : p x = p (D.edge y) :=
        (D.eq_of_componentOf_eq p hpe (fun _ => rfl) hc).trans (hpe y).symm
      rw [swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, h]
      · rw [h2, h]
      · rfl
    rw [D.numPieces_eq_card, D₁.numPieces_eq_card]
    refine Nat.card_le_card_of_surjective (Quotient.lift (fun c => (Quotient.mk _ c)) ?_) ?_
    · intro a b h
      induction h with
      | refl => rfl
      | @tail b c _ h ih =>
        obtain ⟨i, rfl⟩ := h
        exact ih.trans ((hps _).trans ((hpe _).trans (hps (b, i)))).symm
    · exact fun q => q.inductionOn fun c => ⟨Quotient.mk _ c, rfl⟩
  have h1 := D.numFaces_eq
  have h2 := D₁.numFaces_eq
  have h3 : D₁.numCrossings = D.numCrossings := rfl
  omega

section Insert

variable (D : PD) {x y : D.Dart} (ov : Bool) (hxy : x ≠ y)
  (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y))

/-- The smoothing of an inserted crossing that does not give back the diagram. -/
theorem insertCrossing_smooth_not :
    let Q := D.insertCrossing x y ov hxy hface
    let c := Fin.last D.numCrossings
    Q.smooth (fun _ => !ov) (c, 0) = (c, 1) ∧ Q.smooth (fun _ => !ov) (c, 1) = (c, 0) ∧
      Q.smooth (fun _ => !ov) (c, 2) = (c, 3) ∧ Q.smooth (fun _ => !ov) (c, 3) = (c, 2) := by
  intro Q c
  have h : ∀ i, Q.isOver (c, i) = (decide (i = 1 ∨ i = 3) == ov) :=
    D.insertCrossing_isOver_last x y ov hxy hface
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold PD.smooth <;> rw [h] <;> cases ov <;> rfl

/-- This smoothing of an inserted crossing cuts the two arcs and joins them crosswise. -/
theorem insertCrossing_resolveEdge_not (d : D.Dart) :
    (D.insertCrossing x y ov hxy hface).resolveEdge (Fin.last D.numCrossings) (!ov) (liftDart d) =
      liftDart (detach D.edge x y d) := by
  obtain ⟨s0, s1, s2, s3⟩ := insertCrossing_smooth_not D ov hxy hface
  have v0 := D.insertCrossing_edge_last_zero x y ov hxy hface
  have v1 := D.insertCrossing_edge_last_one x y ov hxy hface
  have v2 := D.insertCrossing_edge_last_two x y ov hxy hface
  have v3 := D.insertCrossing_edge_last_three x y ov hxy hface
  have vx := D.insertCrossing_edge_left x y ov hxy hface
  have vy := D.insertCrossing_edge_right x y ov hxy hface
  have ne := fun d => liftDart_fst_ne_last (n := D.numCrossings) d
  rw [detach_apply_eq_ite D.edge_edge D.edge_ne hxy]
  unfold PD.resolveEdge
  rw [if_neg (ne d)]
  by_cases h₁ : d = x
  · rw [if_pos h₁, h₁, vx, s0, v1, if_neg (not_not.2 rfl), if_pos (ne y)]
  by_cases h₂ : d = y
  · rw [if_neg h₁, if_pos h₂, h₂, vy, s1, v0, if_neg (not_not.2 rfl), if_pos (ne x)]
  have vd := D.insertCrossing_edge_liftDart x y ov hxy hface h₁ h₂
  rw [if_neg h₁, if_neg h₂]
  by_cases h₃ : D.edge d = x
  · have h : D.edge y ≠ x := fun h => h₂ (by rw [← D.edge_edge d, h₃, ← h, D.edge_edge])
    rw [if_pos h₃] at vd
    rw [if_neg h] at v2
    rw [if_pos h₃, vd, s3, v2, if_neg (not_not.2 rfl), if_pos (ne _)]
  rw [if_neg h₃] at vd ⊢
  by_cases h₄ : D.edge d = y
  · have h : D.edge x ≠ y := fun h => h₁ (by rw [← D.edge_edge d, h₄, ← h, D.edge_edge])
    rw [if_pos h₄] at vd
    rw [if_neg h] at v3
    rw [if_pos h₄, vd, s2, v3, if_neg (not_not.2 rfl), if_pos (ne _)]
  rw [if_neg h₄] at vd ⊢
  rw [vd, if_pos (ne _)]

/-- This smoothing of an inserted crossing closes up a component without crossings exactly when the
crossing was inserted at the two ends of one arc. -/
theorem insertCrossing_resolveLoops_not :
    (D.insertCrossing x y ov hxy hface).resolveLoops (Fin.last D.numCrossings) (!ov) =
      if D.edge x = y then 1 else 0 := by
  obtain ⟨s0, s1, s2, s3⟩ := insertCrossing_smooth_not D ov hxy hface
  have v0 := D.insertCrossing_edge_last_zero x y ov hxy hface
  have v2 := D.insertCrossing_edge_last_two x y ov hxy hface
  unfold PD.resolveLoops
  rw [v0, s0, s2]
  by_cases h : D.edge x = y
  · rw [if_pos (by rw [← h, D.edge_edge])] at v2
    rw [v2, if_neg (liftDart_ne_last _ _), if_pos rfl,
      if_neg fun h' => liftDart_fst_ne_last _ h'.1, if_pos h]
  · rw [if_neg fun h' => h (by rw [← h', D.edge_edge])] at v2
    rw [v2, if_neg (liftDart_ne_last _ _), if_neg (liftDart_ne_last _ _),
      if_neg fun h' => liftDart_fst_ne_last _ h'.1, if_neg h]

end Insert

/-- The diagram `X` with other arcs and `l` components without crossings. -/
abbrev redraw (X : PD) {E : X.Dart → X.Dart} (h₁ : ∀ d, E (E d) = d) (h₂ : ∀ d, E d ≠ d)
    (hp : IsPlanarPairing E) (l : ℕ) : PD :=
  { X with
    edge := E
    edge_edge := h₁
    edge_ne := h₂
    loops := l
    planar := ⟨hp⟩ }

/-- Let two arcs, at the darts `x` and `y`, of a diagram with the arcs `E` lie on a common face.
When they are cut and joined crosswise, one smoothing of a crossing is replaced by the other one. -/
theorem exists_insert (X : PD) {E : X.Dart → X.Dart} (h₁ : ∀ d, E (E d) = d) (h₂ : ∀ d, E d ≠ d)
    (hp : IsPlanarPairing E) {l : ℕ} {x y : X.Dart} (hxy : x ≠ y) (hE : X.edge = detach E x y)
    (hl : X.loops = l + if E x = y then 1 else 0)
    (hface : ∀ g : X.Dart → ℚ, (∀ d, g (X.rot (E d)) = g d) → g x = g (E y)) (b : Bool) :
    ∃ (Q : PD) (c : Q.Crossing) (ε : (Q.resolve c b).Crossing ≃ X.Crossing), Q.loops = l ∧
      (Q.resolve c !b).IsIsoVia X ε (fun _ => 0) ∧
      (Q.resolve c b).IsIsoVia (redraw X h₁ h₂ hp l) ε (fun _ => 0) ∧
      ∀ u : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b u)).1 = c ↔
        (ε u.1, u.2) = x ∨ (ε u.1, u.2) = y ∨ (ε u.1, u.2) = E x ∨ (ε u.1, u.2) = E y := by
  let D := redraw X h₁ h₂ hp l
  refine ⟨D.insertCrossing x y b hxy hface, Fin.last _,
    finCongr (D.insertCrossing_resolve_numCrossings x y b hxy hface), rfl, ⟨?_, ?_, ?_⟩,
    D.insertCrossing_resolve_last x y b hxy hface, ?_⟩
  · exact (congrArg (l + ·) (insertCrossing_resolveLoops_not D b hxy hface)).trans hl.symm
  · intro c i
    apply liftDart_injective
    have h := PD.resolveDart_edge (D.insertCrossing x y b hxy hface) (Fin.last _) (!b) (c, i)
    have h' := insertCrossing_resolveEdge_not D b hxy hface
      (finCongr (D.insertCrossing_resolve_numCrossings x y b hxy hface) c, i)
    rw [← D.insertCrossing_resolveDart_last x y b hxy hface (c, i)] at h'
    have h'' := D.insertCrossing_resolveDart_last x y b hxy hface
      (((D.insertCrossing x y b hxy hface).resolve (Fin.last _) !b).edge (c, i))
    rw [add_zero, add_zero, hE]
    exact (h''.symm.trans (h.trans h')).symm
  · intro c i
    rw [add_zero]
    exact ((D.insertCrossing_isOver_liftDart x y b hxy hface _).symm.trans (congrArg _
      (D.insertCrossing_resolveDart_last x y b hxy hface (c, i)).symm))
  · intro u
    rw [D.insertCrossing_resolveDart_last x y b hxy hface u]
    generalize ((finCongr (D.insertCrossing_resolve_numCrossings x y b hxy hface) u.1, u.2) :
      D.Dart) = d
    by_cases hx : d = x
    · rw [hx, D.insertCrossing_edge_left x y b hxy hface]
      exact iff_of_true rfl (.inl rfl)
    by_cases hy : d = y
    · rw [hy, D.insertCrossing_edge_right x y b hxy hface]
      exact iff_of_true rfl (.inr (.inl rfl))
    have h : ∀ z, d = E z ↔ E d = z :=
      fun z => ⟨fun h => by rw [h, h₁], fun h => by rw [← h, h₁]⟩
    rw [D.insertCrossing_edge_liftDart x y b hxy hface hx hy, h, h]
    split_ifs with hx' hy'
    · exact iff_of_true rfl (.inr (.inr (.inl hx')))
    · exact iff_of_true rfl (.inr (.inr (.inr hy')))
    · refine iff_of_false (liftDart_fst_ne_last _) ?_
      rintro (h | h | h | h)
      exacts [hx h, hy h, hx' h, hy' h]

/-- When two components without crossings are merged into one, one smoothing of a crossing is
replaced by the other one. -/
theorem exists_eight (X : PD) {l l' : ℕ} (hl : X.loops = l + 2) (hl' : l' = l + 1) (b : Bool) :
    ∃ (Q : PD) (c : Q.Crossing) (ε : (Q.resolve c b).Crossing ≃ X.Crossing), Q.loops = l ∧
      (Q.resolve c !b).IsIsoVia X ε (fun _ => 0) ∧
      (Q.resolve c b).IsIsoVia (redraw X X.edge_edge X.edge_ne X.planar.out l') ε
        (fun _ => 0) ∧
      ∀ u : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b u)).1 ≠ c := by
  subst hl'
  let Q : PD :=
    { X.besideEight l with
      isOver := fun d => Fin.cases (motive := fun _ => Bool) (decide (d.2 = 1 ∨ d.2 = 3) == b)
        (fun c => X.isOver (c, d.2)) d.1
      isOver_rot := fun c i => by
        induction c using Fin.cases with
        | zero => exact (by decide : ∀ (b : Bool) (j : ZMod 4),
            (decide (j + 1 = 1 ∨ j + 1 = 3) == b) = !(decide (j = 1 ∨ j = 3) == b)) b i
        | succ c => exact X.isOver_rot c i }
  let c : Q.Crossing := (0 : Fin (X.numCrossings + 1))
  let ε : Fin (X.numCrossings + 1 - 1) ≃ Fin X.numCrossings :=
    finCongr (Nat.add_sub_cancel X.numCrossings 1)
  have hd : ∀ (b' : Bool) (u : (Q.resolve c b').Dart),
      Q.resolveDart c b' u = ((ε u.1).succ, u.2) := fun b' u =>
    Prod.ext (Fin.ext ((PD.skip_val _ _).trans (if_neg (Nat.not_lt_zero _)))) rfl
  have hE : ∀ (b' : Bool) (u : (Q.resolve c b').Dart), Q.edge (Q.resolveDart c b' u) =
      ((X.edge (ε u.1, u.2)).1.succ, (X.edge (ε u.1, u.2)).2) := fun b' u =>
    (congrArg Q.edge (hd b' u)).trans (besideEightEdge_succ X.edge (ε u.1) u.2)
  have hc : ∀ (b' : Bool) (u : (Q.resolve c b').Dart), (Q.edge (Q.resolveDart c b' u)).1 ≠ c :=
    fun b' u => (congrArg Prod.fst (hE b' u)).trans_ne (Fin.succ_ne_zero _)
  have he : ∀ (b' : Bool) (u : (Q.resolve c b').Dart), X.edge (ε u.1, u.2) =
      (ε ((Q.resolve c b').edge u).1, ((Q.resolve c b').edge u).2) := fun b' u => by
    have h := (hE b' u).symm.trans ((Q.resolveEdge_of_ne c b' _ (Q.resolveDart_fst_ne c b' u)
      (hc b' u)).symm.trans ((Q.resolveDart_edge c b' u).symm.trans (hd b' _)))
    exact Prod.ext (Fin.succ_injective _ (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have hs : Q.smooth (fun _ => !b) (c, 0) = (c, 1) ∧ Q.smooth (fun _ => !b) (c, 2) = (c, 3) ∧
      Q.smooth (fun _ => b) (c, 0) = (c, 3) ∧ Q.smooth (fun _ => b) (c, 2) = (c, 1) := by
    have h : ∀ i, Q.isOver (c, i) = (decide (i = 1 ∨ i = 3) == b) := fun i => rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold PD.smooth <;> rw [h] <;> cases b <;> rfl
  refine ⟨Q, c, ε, rfl, ⟨?_, fun x i => ?_, fun x i => ?_⟩, ⟨?_, fun x i => ?_, fun x i => ?_⟩,
    hc b⟩
  · refine Eq.trans (congrArg (l + ·) ?_) hl.symm
    unfold PD.resolveLoops
    rw [hs.1, hs.2.1]
    rfl
  · rw [add_zero, add_zero]
    exact he _ (x, i)
  · rw [add_zero]
    exact (congrArg Q.isOver (hd (!b) (x, i))).symm
  · refine congrArg (l + ·) ?_
    unfold PD.resolveLoops
    rw [hs.2.2.1, hs.2.2.2]
    rfl
  · rw [add_zero, add_zero]
    exact he _ (x, i)
  · rw [add_zero]
    exact (congrArg Q.isOver (hd b (x, i))).symm

section Smoothings

variable {Q : PD} {c : Q.Crossing}

/-- If an arc joins two of the four darts at a crossing, at most two darts of other crossings are
joined to it. -/
theorem eq_of_joined (hc : ∃ i, (Q.edge (c, i)).1 = c) {u v w : Q.Dart} (hu : u.1 ≠ c)
    (hv : v.1 ≠ c) (hw : w.1 ≠ c) (hu' : (Q.edge u).1 = c) (hv' : (Q.edge v).1 = c)
    (hw' : (Q.edge w).1 = c) (huv : u ≠ v) (huw : u ≠ w) : v = w := by
  have key : ∀ k l : ZMod 4, k ≠ l → ∀ i, i ≠ k ∧ i ≠ l → ∀ j, j ≠ k ∧ j ≠ l → i ≠ j →
      ∀ m, m ≠ k ∧ m ≠ l → i ≠ m → j = m := by decide
  obtain ⟨k, hk⟩ := hc
  have h : ∀ z : Q.Dart, z.1 ≠ c → (Q.edge z).1 = c →
      (Q.edge z).2 ≠ k ∧ (Q.edge z).2 ≠ (Q.edge (c, k)).2 := by
    intro z hz hz'
    refine ⟨fun h => hz ?_, fun h => hz ?_⟩
    · rw [← Q.edge_edge z, show Q.edge z = (c, k) from Prod.ext hz' h, hk]
    · rw [← Q.edge_edge z, show Q.edge z = Q.edge (c, k) from Prod.ext (hz'.trans hk.symm) h,
        Q.edge_edge]
  have h' : ∀ z z' : Q.Dart, (Q.edge z).1 = c → (Q.edge z').1 = c → (Q.edge z).2 = (Q.edge z').2 →
      z = z' := fun z z' hz hz' h => by
    rw [← Q.edge_edge z, Prod.ext (hz.trans hz'.symm) h, Q.edge_edge]
  have hkl : k ≠ (Q.edge (c, k)).2 := fun h => Q.edge_ne (c, k) (Prod.ext hk h.symm)
  exact h' v w hv' hw' (key k _ hkl _ (h u hu hu') _ (h v hv hv')
    (fun h => huv (h' u v hu' hv' h)) _ (h w hw hw') fun h => huw (h' u w hu' hw' h))

/-- If an arc joins two of the four darts at a crossing, the two smoothings have the same arcs. -/
theorem resolve_edge_eq (hc : ∃ i, (Q.edge (c, i)).1 = c) (b b' : Bool) :
    (Q.resolve c b).edge = (Q.resolve c b').edge := by
  refine funext fun (u : (Q.resolve c b).Dart) => ?_
  by_cases hu : (Q.edge (Q.resolveDart c b u)).1 = c
  · exact Q.resolveDart_injective c b (eq_of_joined hc (Q.resolveDart_fst_ne c b u)
      (Q.resolveDart_fst_ne c b _) (Q.resolveDart_fst_ne c b' _) hu
      (PD.edge_resolveDart_edge_fst b u hu) (PD.edge_resolveDart_edge_fst b' u hu)
      (fun h => (Q.resolve c b).edge_ne u (Q.resolveDart_injective c b h).symm)
      fun h => (Q.resolve c b').edge_ne u (Q.resolveDart_injective c b' h).symm)
  · exact PD.resolve_edge_eq_of_ne b b' u hu

/-- If no arc joins two of the four darts at a crossing, its two smoothings differ by a pair of arcs
that are cut and joined crosswise. -/
theorem exists_edge_eq_detach (hc : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c) (b : Bool) :
    ∃ u v : (Q.resolve c b).Dart, (Q.resolve c b).edge = detach (Q.resolve c !b).edge u v ∧
      ∀ w : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b w)).1 = c ↔
        w = u ∨ w = v ∨ w = (Q.resolve c !b).edge u ∨ w = (Q.resolve c !b).edge v := by
  let ψ : (Q.resolve c b).Dart → Q.Dart := fun w => Q.edge (Q.resolveDart c b w)
  have hψ : ∀ w w', ψ w = ψ w' → w = w' := fun w w' h =>
    Q.resolveDart_injective c b (Function.LeftInverse.injective Q.edge_edge h)
  have hs : ∀ b' w, (ψ w).1 = c →
      ψ ((Q.resolve c b').edge w) = Q.smooth (fun _ => b') (ψ w) := by
    intro b' w hw
    have h := (Q.resolveDart_edge c b' w).trans (Q.resolveEdge_of_edge c b' _
      (Q.resolveDart_fst_ne c b' w) hw (hc _ ((Q.smooth_fst _ _).trans hw)))
    exact (congrArg Q.edge h).trans (Q.edge_edge _)
  obtain ⟨u, hu⟩ := Q.exists_resolveDart_eq c b (hc (c, 0) rfl)
  obtain ⟨v, hv⟩ := Q.exists_resolveDart_eq c b
    (hc _ (Q.smooth_fst (fun _ => b) (c, 0)))
  have hu' : ψ u = (c, 0) := (congrArg Q.edge hu).trans (Q.edge_edge _)
  have hv' : ψ v = Q.smooth (fun _ => b) (c, 0) := (congrArg Q.edge hv).trans (Q.edge_edge _)
  have hss := Q.smooth_involutive fun _ => b
  have hop : Q.opp (c, 0) = (c, 2) := rfl
  have hX : ∀ w, (ψ w).1 = c →
      ψ ((Q.resolve c !b).edge w) = Q.opp (Q.smooth (fun _ => b) (ψ w)) := fun w hw =>
    (hs _ w hw).trans (LinkPoly.Descent.smooth_not b _)
  have hu₁ : (ψ u).1 = c := congrArg Prod.fst hu'
  have hv₁ : (ψ v).1 = c := (congrArg Prod.fst hv').trans (Q.smooth_fst _ _)
  have hXu := hX u hu₁
  have hXv := hX v hv₁
  rw [hu'] at hXu
  rw [hv', hss, hop] at hXv
  have hT : ∀ w, (ψ w).1 = c ↔
      w = u ∨ w = v ∨ w = (Q.resolve c !b).edge u ∨ w = (Q.resolve c !b).edge v := by
    refine fun w => ⟨fun hw => ?_, ?_⟩
    · obtain h | h | h | h := Q.eq_of_fst_eq c (fun _ => b) hw
      · exact .inl (hψ _ _ (h.trans hu'.symm))
      · exact .inr (.inl (hψ _ _ (h.trans hv'.symm)))
      · exact .inr (.inr (.inr (hψ _ _ (h.trans hXv.symm))))
      · refine .inr (.inr (.inl (hψ _ _ (h.trans (Eq.trans ?_ hXu.symm)))))
        rw [← hop, LinkPoly.Descent.smooth_opp]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [hu₁, hv₁, PD.edge_resolveDart_edge_fst _ _ hu₁, PD.edge_resolveDart_edge_fst _ _ hv₁]
  have hY : (Q.resolve c b).edge u = v :=
    hψ _ _ ((hs b u hu₁).trans ((congrArg _ hu').trans hv'.symm))
  have huv : u ≠ v := hY ▸ ((Q.resolve c b).edge_ne u).symm
  have h₁ := (Q.resolve c !b).edge_edge
  have h₂ := (Q.resolve c !b).edge_ne
  refine ⟨u, v, funext fun (w : (Q.resolve c b).Dart) => ?_, hT⟩
  by_cases hw : (ψ w).1 = c
  · refine hψ _ _ ((hs b w hw).trans ?_)
    obtain rfl | rfl | rfl | rfl := (hT w).1 hw
    · rw [detach_left h₁ h₂ huv, hu', hv']
    · rw [detach_right h₂ huv, hu', hv', hss]
    · rw [detach_partner h₁ h₂ huv, hXu, hXv, LinkPoly.Descent.smooth_opp, hss, hop]
    · rw [detach_comm h₁ h₂ huv, detach_partner h₁ h₂ huv.symm, hXu, hXv, ← hop,
        LinkPoly.Descent.smooth_opp]
  · have h := fun h => hw ((hT w).2 h)
    rw [detach_of_ne h₁ (fun h' => h (.inl h')) (fun h' => h (.inr (.inl h')))
      (fun h' => h (.inr (.inr (.inl h')))) fun h' => h (.inr (.inr (.inr h')))]
    exact PD.resolve_edge_eq_of_ne b (!b) w hw

end Smoothings

end Published.Links.SaddleCode
