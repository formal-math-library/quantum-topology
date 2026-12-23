/-
Codes drawn by polygonal paths as diagrams of polygonal links.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Lemmas.Diagram.Realization.Cycles
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Basic

/-!
# Path drawings

A path drawing of an oriented code has a vertex at each visit of a crossing and runs straight on
there. When these vertices are pushed forward along the strand, the crossings come to lie inside
the edges, and the polygons form a polygonal link with the same shadow, of which the code is the
diagram.

## Main results

* `pushedPoint`: the vertices after the push.
* `isDiagramOfCycles`: the code is the diagram of the pushed polygons.
* `exists_isDiagramOfPolygons`: the polygonal link, with the shadow of the drawing.
-/

noncomputable section

open Canon Canon.LinkDiagram Diagram Set

namespace Published3.Links.PathDrawing

/-- The two forms of the vertical projection agree. -/
theorem polygonShadow_eq_iff {u v : EuclideanSpace ℝ (Fin 3)} :
    polygonShadow u = polygonShadow v ↔ planar u = planar v := by
  constructor
  · intro h
    ext i
    fin_cases i
    · exact ((planar_apply _).1.trans (congrArg Prod.fst h)).trans (planar_apply _).1.symm
    · exact ((planar_apply _).2.trans (congrArg Prod.snd h)).trans (planar_apply _).2.symm
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    exact Prod.ext (((planar_apply _).1.symm.trans h0).trans (planar_apply _).1)
      (((planar_apply _).2.symm.trans h1).trans (planar_apply _).2)

section Push

variable {E : Canon.LinkDiagram} (P : E.PathDrawing)

/-- A place that is no visit has a positive number on its path. -/
theorem eq_atVisit {x : P.Place} (hx : (x.2 : ℕ) = 0) : x = P.atVisit x.1 :=
  Sigma.ext rfl (heq_of_eq (Fin.ext hx))

/-- The place after a visit is no visit. -/
theorem next_ne_zero {x : P.Place} (hx : (x.2 : ℕ) = 0) : ((P.next x).2 : ℕ) ≠ 0 := by
  have h := P.two_le_length x.1
  show ((P.nextFun x).2 : ℕ) ≠ 0
  rw [PathDrawing.nextFun, dif_pos (by omega)]
  exact Nat.succ_ne_zero _

/-- The place before a visit is no visit. -/
theorem pred_ne_zero (w : Fin E.numCrossings × Bool) :
    ((P.next.symm (P.atVisit w)).2 : ℕ) ≠ 0 := fun h =>
  next_ne_zero P h (by rw [Equiv.apply_symm_apply]; rfl)

/-- The vertices of the drawing, those at the crossings pushed half a step forward along the
strand. -/
def pushedPoint (x : P.Place) : EuclideanSpace ℝ (Fin 3) :=
  if (x.2 : ℕ) = 0 then P.point x + (1 / 2 : ℝ) • (P.point x - P.point (P.next.symm x))
  else P.point x

/-- The place and the position on its step at which the pushed polygons pass. -/
def pushedPlace (p : P.Place × ℝ) : P.Place × ℝ :=
  if (p.1.2 : ℕ) = 0 then (p.1, (1 + p.2) / 2)
  else if ((P.next p.1).2 : ℕ) = 0 then
    if p.2 < 2 / 3 then (p.1, 3 / 2 * p.2) else (P.next p.1, 3 / 2 * p.2 - 1)
  else p

/-- The positions stay on their steps. -/
theorem pushedPlace_mem {p : P.Place × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1) :
    (pushedPlace P p).2 ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hp
  unfold pushedPlace
  split_ifs with h2 h3 h4
  · exact ⟨by simp only; linarith, by simp only; linarith⟩
  · exact ⟨by simp only; linarith, by simp only; linarith⟩
  · exact ⟨by simp only; linarith, by simp only; linarith⟩
  · exact ⟨h0, h1⟩

/-- The push does not identify points. -/
theorem pushedPlace_injOn : InjOn (pushedPlace P) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩ h
  obtain ⟨hs0, hs1⟩ : 0 ≤ s ∧ s < 1 := hs
  obtain ⟨ht0, ht1⟩ : 0 ≤ t ∧ t < 1 := ht
  simp only [pushedPlace] at h
  split_ifs at h <;> obtain ⟨e1, e2⟩ := Prod.mk.inj h <;>
    have e3 := congrArg (fun z : P.Place => (z.2 : ℕ)) e1 <;>
    have e4 := congrArg (fun z : P.Place => ((P.next z).2 : ℕ)) e1 <;>
    first
    | (exfalso; omega)
    | (exfalso; linarith)
    | exact Prod.ext e1 (by simp only; linarith)
    | exact Prod.ext (P.next.injective e1) (by simp only; linarith)

/-- The edge that arrives at a visit passes through the vertex of the drawing there. -/
theorem cyclePoint_pred (w : Fin E.numCrossings × Bool) :
    cyclePoint P.next (pushedPoint P) (P.next.symm (P.atVisit w), 2 / 3) =
      P.point (P.atVisit w) := by
  have h0 : ((P.atVisit w).2 : ℕ) = 0 := rfl
  rw [cyclePoint, pushedPoint, if_neg (pred_ne_zero P w), Equiv.apply_symm_apply, pushedPoint,
    if_pos h0, AffineMap.lineMap_apply_module]
  module

/-- Seen from above, the pushed polygons run along the drawing. -/
theorem planar_cyclePoint (p : P.Place × ℝ) :
    planar (cyclePoint P.next (pushedPoint P) p) = planar (P.point (pushedPlace P p).1) +
      (pushedPlace P p).2 • P.step (pushedPlace P p).1 := by
  obtain ⟨x, s⟩ := p
  have hvis : ∀ y : P.Place, (y.2 : ℕ) = 0 →
      planar (P.point y) - planar (P.point (P.next.symm y)) = P.step y := fun y hy => by
    have h := P.step_pred_atVisit y.1
    rw [← eq_atVisit P hy] at h
    rw [← h, PathDrawing.step, Equiv.apply_symm_apply]
  rw [cyclePoint, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
  by_cases h0 : (x.2 : ℕ) = 0
  · rw [pushedPlace, if_pos h0, pushedPoint, if_pos h0, pushedPoint, if_neg (next_ne_zero P h0),
      map_add, map_smul, map_sub, hvis x h0, PathDrawing.step]
    module
  · by_cases h1 : ((P.next x).2 : ℕ) = 0
    · have h2 := hvis _ h1
      rw [Equiv.symm_apply_apply] at h2
      rw [pushedPlace, if_neg h0, if_pos h1, pushedPoint, if_neg h0, pushedPoint, if_pos h1,
        map_add, map_smul, map_sub, Equiv.symm_apply_apply, h2]
      have h4 : planar (P.point (P.next x)) = planar (P.point x) + P.step (P.next x) := by
        rw [← h2, add_sub_cancel]
      split_ifs
      · show (1 - s) • planar (P.point x) + s • (planar (P.point (P.next x)) +
          (1 / 2 : ℝ) • P.step (P.next x)) = planar (P.point x) + (3 / 2 * s) • P.step x
        rw [show P.step x = P.step (P.next x) from h2, h4]
        module
      · show (1 - s) • planar (P.point x) + s • (planar (P.point (P.next x)) +
          (1 / 2 : ℝ) • P.step (P.next x)) =
            planar (P.point (P.next x)) + (3 / 2 * s - 1) • P.step (P.next x)
        rw [h4]
        module
    · rw [pushedPlace, if_neg h0, if_neg h1, pushedPoint, if_neg h0, pushedPoint, if_neg h1,
        PathDrawing.step]
      module

/-- The pushed polygons pass a visit at two thirds of the edge that arrives there. -/
theorem pushedPlace_pred (w : Fin E.numCrossings × Bool) :
    pushedPlace P (P.next.symm (P.atVisit w), 2 / 3) = (P.atVisit w, 0) := by
  have h0 : ((P.next (P.next.symm (P.atVisit w))).2 : ℕ) = 0 := by
    rw [Equiv.apply_symm_apply]
    rfl
  rw [pushedPlace, if_neg (pred_ne_zero P w), if_pos h0, if_neg (lt_irrefl _)]
  exact Prod.ext (Equiv.apply_symm_apply _ _) (by norm_num)

/-- Every point of a step is passed. -/
theorem exists_pushedPlace_eq (x : P.Place) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ p : P.Place × ℝ, p.2 ∈ Ico (0 : ℝ) 1 ∧ pushedPlace P p = (x, t) := by
  obtain ⟨h0, h1⟩ := ht
  by_cases hx : (x.2 : ℕ) = 0
  · rcases lt_or_ge t (1 / 2) with h | h
    · refine ⟨(P.next.symm x, 2 / 3 * (t + 1)), ⟨by simp only; linarith, by simp only; linarith⟩,
        ?_⟩
      have h2 := pred_ne_zero P x.1
      rw [← eq_atVisit P hx] at h2
      have h3 : ((P.next (P.next.symm x)).2 : ℕ) = 0 := by rwa [Equiv.apply_symm_apply]
      rw [pushedPlace, if_neg h2, if_pos h3, if_neg (by simp only; linarith)]
      exact Prod.ext (Equiv.apply_symm_apply _ _) (by simp only; ring)
    · refine ⟨(x, 2 * t - 1), ⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩
      rw [pushedPlace, if_pos hx]
      exact Prod.ext rfl (by simp only; ring)
  · by_cases hn : ((P.next x).2 : ℕ) = 0
    · refine ⟨(x, 2 / 3 * t), ⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩
      rw [pushedPlace, if_neg hx, if_pos hn, if_pos (by simp only; linarith)]
      exact Prod.ext rfl (by simp only; ring)
    · exact ⟨(x, t), ⟨h0, h1⟩, by rw [pushedPlace, if_neg hx, if_neg hn]⟩

/-- Seen from above, the pushed polygons meet only at the crossings. -/
theorem eq_or_of_planar_eq {p q : P.Place × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (h : planar (cyclePoint P.next (pushedPoint P) p) =
      planar (cyclePoint P.next (pushedPoint P) q)) :
    p = q ∨ ∃ w w' : Fin E.numCrossings × Bool, p = (P.next.symm (P.atVisit w), 2 / 3) ∧
      q = (P.next.symm (P.atVisit w'), 2 / 3) ∧ w.1 = w'.1 ∧ w ≠ w' := by
  have hi := fun e => pushedPlace_injOn P (x₁ := p) ⟨mem_univ _, hp⟩ (x₂ := q) ⟨mem_univ _, hq⟩ e
  have hpm := pushedPlace_mem P hp
  have hqm := pushedPlace_mem P hq
  rw [planar_cyclePoint, planar_cyclePoint] at h
  rcases hpm.1.eq_or_lt with h1 | h1
  · rcases hqm.1.eq_or_lt with h2 | h2
    · rw [← h1, ← h2, zero_smul, zero_smul, add_zero, add_zero] at h
      rcases P.shadow_point h with e | ⟨w, w', e1, e2, hc, hne⟩
      · exact .inl (hi (Prod.ext e (h1.symm.trans h2)))
      · refine .inr ⟨w, w', ?_, ?_, hc, hne⟩
        · refine pushedPlace_injOn P ⟨mem_univ _, hp⟩ ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩ ?_
          rw [pushedPlace_pred]
          exact Prod.ext e1 h1.symm
        · refine pushedPlace_injOn P ⟨mem_univ _, hq⟩ ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩ ?_
          rw [pushedPlace_pred]
          exact Prod.ext e2 h2.symm
    · obtain ⟨e1, e2⟩ := P.shadow_step_place ⟨h2, hqm.2⟩ hpm h.symm
      exact .inl (hi (Prod.ext e1.symm e2.symm))
  · obtain ⟨e1, e2⟩ := P.shadow_step_place ⟨h1, hpm.2⟩ hqm h
    exact .inl (hi (Prod.ext e1 e2))

/-- From the place before a visit the drawing runs along the path of the visit. -/
theorem next_pow_pred (w : Fin E.numCrossings × Bool) {q : ℕ} (hq : q < P.length w) :
    (P.next ^ (q + 1)) (P.next.symm (P.atVisit w)) = ⟨w, ⟨q, hq⟩⟩ := by
  induction q with
  | zero => rw [zero_add, pow_one, Equiv.apply_symm_apply]; rfl
  | succ q ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    show P.nextFun _ = _
    rw [PathDrawing.nextFun, dif_pos hq]

/-- After the length of its path a visit is followed by the next one. -/
theorem next_pow_length (w : Fin E.numCrossings × Bool) :
    (P.next ^ P.length w) (P.next.symm (P.atVisit w)) =
      P.next.symm (P.atVisit (E.visitPerm w)) := by
  have h := P.two_le_length w
  obtain ⟨n, hn⟩ : ∃ n, P.length w = n + 1 := ⟨P.length w - 1, by omega⟩
  rw [Equiv.eq_symm_apply]
  conv_lhs => rw [hn]
  rw [next_pow_pred P w (by omega)]
  show P.nextFun _ = _
  rw [PathDrawing.nextFun, dif_neg (by simp only; omega)]

/-- Before that no visit is met. -/
theorem next_pow_ne (w w' : Fin E.numCrossings × Bool) {q : ℕ} (h0 : 0 < q) (hq : q < P.length w) :
    P.next.symm (P.atVisit w') ≠ (P.next ^ q) (P.next.symm (P.atVisit w)) := fun h => by
  have h1 := congrArg (fun z : P.Place => ((P.next z).2 : ℕ)) h
  rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', next_pow_pred P w hq] at h1
  exact h0.ne h1

end Push

section Code

variable {D : PD} {o : D.Orientation}

variable (o) in
/-- The visit on which a dart lies. -/
def dartVisit (d : D.Dart) : Fin (D.toLinkDiagram o).numCrossings × Bool :=
  (d.1, xor (D.isOver d) (D.isPositiveAt o d.1))

/-- The visit of a slot is that of its dart. -/
theorem slotVisit_eq (x : Fin D.numCrossings × Fin 4) :
    (D.toLinkDiagram o).slotVisit x = dartVisit o (D.slotDart o x) := by
  refine Prod.ext rfl ?_
  show xor (decide ((x.2 : ℕ) % 2 = 1)) (D.isPositiveAt o x.1) =
    xor (D.isOver (D.slotDart o x)) (D.isPositiveAt o x.1)
  rw [D.isOver_slotDart]
  congr 1
  have key : ∀ s : Fin 4, decide ((s : ℕ) % 2 = 1) = decide (s = 1 ∨ s = 3) := by decide
  exact key x.2

/-- The arc of a dart that leaves its crossing leads to the next visit. -/
theorem visitPerm_dartVisit {d : D.Dart} (hd : o.out d = true) :
    (D.toLinkDiagram o).visitPerm (dartVisit o d) = dartVisit o (D.edge d) := by
  obtain ⟨x, rfl⟩ := (D.slotDart o).surjective d
  refine (congrArg _ (slotVisit_eq x).symm).trans (((D.toLinkDiagram o).visitPerm_slotVisit
    ((D.out_slotDart o x).symm.trans hd)).trans ((slotVisit_eq _).trans ?_))
  rw [D.slotDart_toLinkDiagram_edge]

/-- The visit of the strand through the darts `0` and `2`. -/
theorem dartVisit_zero (c : D.Crossing) :
    dartVisit o (c, 0) = (c, xor (!D.oddOver c) (D.isPositiveAt o c)) := by
  rw [dartVisit, D.isOver_eq]
  cases D.oddOver c <;> rfl

/-- The visit of the strand through the darts `1` and `3`. -/
theorem dartVisit_one (c : D.Crossing) :
    dartVisit o (c, 1) = (c, xor (D.oddOver c) (D.isPositiveAt o c)) := rfl

end Code

section Diagram

variable {D : PD} {o : D.Orientation} (P : (D.toLinkDiagram o).PathDrawing)

/-- The point of the pushed polygons at which a strand passes its crossing. -/
def passage (d : D.Dart) : P.Place × ℝ :=
  (P.next.symm (P.atVisit (dartVisit o d)), 2 / 3)

/-- The passages of the darts, from those of the darts `0` and `1`. -/
theorem cyclePassage_passage (d : D.Dart) :
    cyclePassage (fun c => passage P (c, 0)) (fun c => passage P (c, 1)) d = passage P d := by
  obtain ⟨c, i⟩ := d
  have h : ∀ j : ZMod 4, D.isOver (c, j) = D.isOver (c, j + 2) := fun j => by
    rw [show j + 2 = j + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have h2 : passage P (c, 0) = passage P (c, 2) := by
    rw [passage, passage, dartVisit, dartVisit, h 0]
    rfl
  have h3 : passage P (c, 1) = passage P (c, 3) := by
    rw [passage, passage, dartVisit, dartVisit, h 1]
    rfl
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact h2
  · exact h3

/-- Different strands at one crossing are different visits. -/
theorem dartVisit_ne (c : D.Crossing) : dartVisit o (c, 0) ≠ dartVisit o (c, 1) := fun h => by
  rw [dartVisit_zero, dartVisit_one] at h
  have h1 := congrArg Prod.snd h
  cases D.oddOver c <;> cases D.isPositiveAt o c <;> simp at h1

/-- The two visits of a crossing are those of its strands. -/
theorem exists_eq_dartVisit {w w' : Fin (D.toLinkDiagram o).numCrossings × Bool}
    (hc : w.1 = w'.1) (hne : w ≠ w') : ∃ c : D.Crossing,
      (w = dartVisit o (c, 0) ∧ w' = dartVisit o (c, 1)) ∨
        (w = dartVisit o (c, 1) ∧ w' = dartVisit o (c, 0)) := by
  obtain ⟨c, a⟩ := w
  obtain ⟨c', b⟩ := w'
  obtain rfl : c = c' := hc
  have hab : a ≠ b := fun e => hne (by rw [e])
  have key : ∀ a b u v : Bool, a ≠ b → (a = xor (!u) v ∧ b = xor u v) ∨
      (a = xor u v ∧ b = xor (!u) v) := by decide
  have h0 := (dartVisit_zero (o := o) c).symm
  rcases key a b (D.oddOver c) (D.isPositiveAt o c) hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨c, .inl ⟨(congrArg (Prod.mk c) h1).trans h0, congrArg (Prod.mk c) h2⟩⟩
  · exact ⟨c, .inr ⟨congrArg (Prod.mk c) h1, (congrArg (Prod.mk c) h2).trans h0⟩⟩

/-- The step of the drawing at a visit, seen from above. -/
theorem step_atVisit {E : Canon.LinkDiagram} (Q : E.PathDrawing)
    (w : Fin E.numCrossings × Bool) :
    Q.step (Q.atVisit w) = planar (Q.vertex w 1) - planar (Q.vertex w 0) := by
  rw [PathDrawing.step, PathDrawing.point_next]
  rfl

/-- The turn of two edges of the pushed polygons at visits. -/
theorem cycleTurn_pred {E : Canon.LinkDiagram} (Q : E.PathDrawing)
    (w w' : Fin E.numCrossings × Bool) :
    cycleTurn Q.next (pushedPoint Q) (Q.next.symm (Q.atVisit w)) (Q.next.symm (Q.atVisit w')) =
      9 / 4 * Link.planeCross (Q.step (Q.atVisit w) 0, Q.step (Q.atVisit w) 1)
        (Q.step (Q.atVisit w') 0, Q.step (Q.atVisit w') 1) := by
  have key : ∀ w, planar (pushedPoint Q (Q.next (Q.next.symm (Q.atVisit w)))) -
      planar (pushedPoint Q (Q.next.symm (Q.atVisit w))) = (3 / 2 : ℝ) • Q.step (Q.atVisit w) := by
    intro w
    have h0 : ((Q.atVisit w).2 : ℕ) = 0 := rfl
    have h1 := Q.step_pred_atVisit w
    rw [Equiv.apply_symm_apply, pushedPoint, if_pos h0, pushedPoint, if_neg (pred_ne_zero Q w),
      map_add, map_smul, map_sub, ← h1, PathDrawing.step, Equiv.apply_symm_apply]
    module
  have c0 : ∀ w, pushedPoint Q (Q.next (Q.next.symm (Q.atVisit w))) 0 -
      pushedPoint Q (Q.next.symm (Q.atVisit w)) 0 = 3 / 2 * Q.step (Q.atVisit w) 0 := fun w => by
    have h := congrFun (congrArg WithLp.ofLp (key w)) 0
    simpa [planar_apply] using h
  have c1 : ∀ w, pushedPoint Q (Q.next (Q.next.symm (Q.atVisit w))) 1 -
      pushedPoint Q (Q.next.symm (Q.atVisit w)) 1 = 3 / 2 * Q.step (Q.atVisit w) 1 := fun w => by
    have h := congrFun (congrArg WithLp.ofLp (key w)) 1
    simpa [planar_apply] using h
  rw [cycleTurn, c0, c0, c1, c1, Link.planeCross]
  ring

/-- The sign of a crossing and the directions of its darts. -/
theorem turn_aux (a₀ a₁ odd : Bool) (S : Bool → ℝ × ℝ)
    (h1 : Link.planeCross (S true) (S false) ≠ 0)
    (h2 : ((a₀ == a₁) != odd) = true ↔ 0 < Link.planeCross (S true) (S false)) :
    0 < (if a₀ = a₁ then 1 else -1) * (9 / 4 * Link.planeCross (S (!odd)) (S odd)) := by
  have h3 : Link.planeCross (S false) (S true) = -Link.planeCross (S true) (S false) := by
    rw [Link.planeCross, Link.planeCross]
    ring
  rcases lt_or_gt_of_ne h1 with h | h
  · have h4 := mt h2.1 (lt_asymm h)
    cases odd <;> cases a₀ <;> cases a₁ <;> simp_all <;> linarith
  · have h4 := h2.2 h
    cases odd <;> cases a₀ <;> cases a₁ <;> simp_all

/-- **The code is the diagram of the pushed polygons.** -/
theorem isDiagramOfCycles : D.IsDiagramOfCycles P.next (pushedPoint P) (fun c => passage P (c, 0))
    (fun c => passage P (c, 1)) o.out where
  injOn := by
    intro p hp q hq h
    rcases eq_or_of_planar_eq P hp.2 hq.2 (congrArg planar h) with e | ⟨w, w', rfl, rfl, hc, hne⟩
    · exact e
    · rw [cyclePoint_pred, cyclePoint_pred] at h
      exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h)
        (P.height_atVisit_ne hc hne)
  edge_injective := by
    have key : ∀ d d' : D.Dart, (passage P d).1 = (passage P d').1 →
        dartVisit o d = dartVisit o d' := fun d d' h =>
      congrArg Sigma.fst (P.next.symm.injective h)
    rintro (c | c) (c' | c') h
    · exact congrArg Sum.inl (congrArg Prod.fst (key _ _ h))
    · have h1 := key _ _ h
      obtain rfl : c = c' := congrArg Prod.fst h1
      exact absurd h1 (dartVisit_ne c)
    · have h1 := key _ _ h
      obtain rfl : c = c' := congrArg Prod.fst h1
      exact absurd h1.symm (dartVisit_ne c)
    · exact congrArg Sum.inr (congrArg Prod.fst (key _ _ h))
  mem_a := fun _ => ⟨by norm_num [passage], by norm_num [passage]⟩
  mem_b := fun _ => ⟨by norm_num [passage], by norm_num [passage]⟩
  shadow_eq := by
    intro c
    rw [passage, passage, cyclePoint_pred, cyclePoint_pred]
    have key : ∀ a b : Bool, planar (P.vertex (c, a) 0) = planar (P.vertex (c, b) 0) := by
      intro a b
      have h := P.shadow_meets c
      cases a <;> cases b
      exacts [rfl, h, h.symm, rfl]
    exact polygonShadow_eq_iff.2 (key (dartVisit o (c, 0)).2 (dartVisit o (c, 1)).2)
  turn_pos := by
    intro c
    obtain ⟨h1, h2⟩ := P.turn c
    simp only [← step_atVisit] at h1 h2
    rw [passage, passage, cycleTurn_pred, dartVisit_zero, dartVisit_one]
    exact turn_aux _ _ _ (fun b => (P.step (P.atVisit (c, xor b (D.isPositiveAt o c))) 0,
      P.step (P.atVisit (c, xor b (D.isPositiveAt o c))) 1)) h1 h2
  over_iff := by
    intro c
    rw [passage, passage, cyclePoint_pred, cyclePoint_pred]
    have h : P.point (P.atVisit (c, xor false (D.isPositiveAt o c))) 2 <
      P.point (P.atVisit (c, xor true (D.isPositiveAt o c))) 2 := P.higher c
    rw [dartVisit_zero, dartVisit_one]
    cases D.oddOver c
    · exact ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => absurd h' (lt_asymm h)⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  eq_passage := by
    intro p hp q hq hne h
    rcases eq_or_of_planar_eq P hp.2 hq.2 (polygonShadow_eq_iff.1 h) with
      e | ⟨w, w', rfl, rfl, hc, hww⟩
    · exact absurd e hne
    · obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_eq_dartVisit hc hww
      · exact ⟨c, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨c, .inr ⟨rfl, rfl⟩⟩
  out_edge := o.out_edge
  out_opp := o.out_opp
  next := by
    intro d hd
    have h := P.two_le_length (dartVisit o d)
    refine ⟨P.length (dartVisit o d), by omega, ?_, fun q h0 hq d' => ?_⟩
    · rw [cyclePassage_passage, cyclePassage_passage, passage, passage, next_pow_length,
        visitPerm_dartVisit hd]
    · rw [cyclePassage_passage, cyclePassage_passage]
      exact next_pow_ne P _ _ h0 hq

/-- The pushed polygons have the shadow of the drawing. -/
theorem exists_cyclePoint_iff {E : Canon.LinkDiagram} (Q : E.PathDrawing)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (∃ p : Q.Place × ℝ, p.2 ∈ Ico (0 : ℝ) 1 ∧ planar (cyclePoint Q.next (pushedPoint Q) p) = v) ↔
      v ∈ planar '' ⋃ i, Canon.Polygon.pointSet (Q.size i) (Q.polygon i) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have ht := pushedPlace_mem Q hp
    rw [planar_cyclePoint, Q.iUnion_pointSet]
    refine ⟨Q.point (pushedPlace Q p).1 + (pushedPlace Q p).2 •
      (Q.point (Q.next (pushedPlace Q p).1) - Q.point (pushedPlace Q p).1), ?_, ?_⟩
    · refine mem_iUnion.2 ⟨(pushedPlace Q p).1.1, mem_iUnion₂.2
        ⟨(pushedPlace Q p).1.2, (pushedPlace Q p).1.2.2, ?_⟩⟩
      rw [segment_eq_image', Q.point_next]
      exact ⟨_, ⟨ht.1, ht.2.le⟩, rfl⟩
    · rw [map_add, map_smul, map_sub]
      rfl
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    obtain ⟨x, t, ht, -, rfl⟩ := Q.exists_step_of_mem_pointSet hi
    obtain ⟨p, hp, e⟩ := exists_pushedPlace_eq Q x ht
    refine ⟨p, hp, ?_⟩
    rw [planar_cyclePoint, e, map_add, map_smul, map_sub]
    rfl

/-- **A code with a path drawing is the diagram of a polygonal link with the same shadow**, when
it has no component without crossings, which a path drawing does not show. -/
theorem exists_isDiagramOfPolygons (hD : D.loops = 0) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v ∧ polygonShadow '' polygonCarrier v =
        polygonShadow '' ⋃ i, Canon.Polygon.pointSet (P.size i) (P.polygon i) := by
  obtain ⟨k, m, φ, hφ⟩ := exists_cycle_enumeration P.next
  have : IsEmpty (Fin D.loops) := by rw [hD]; infer_instance
  refine ⟨k, m, cycleVertices (pushedPoint P) φ,
    (isDiagramOfCycles P).isDiagramOfPolygons_cycleVertices φ hφ isEmptyElim
      (fun i => isEmptyElim i) (fun i => isEmptyElim i) fun x => .inr ?_, ?_⟩
  · obtain ⟨w, i⟩ := x
    have h : P.next.SameCycle (P.next.symm (P.atVisit w)) ⟨w, i⟩ :=
      ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast, next_pow_pred P w i.2]⟩
    obtain ⟨c, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := exists_eq_dartVisit (w := w) (w' := (w.1, !w.2)) rfl
      fun e => by simpa using congrArg Prod.snd e
    · exact ⟨c, .inl (by rw [passage, ← h1]; exact h)⟩
    · exact ⟨c, .inr (by rw [passage, ← h1]; exact h)⟩
  · ext u
    constructor
    · rintro ⟨_, ⟨p, ⟨-, hp⟩, rfl⟩, rfl⟩
      rw [polygonPoint_cycleVertices φ hφ]
      obtain ⟨z, hz, e⟩ := (exists_cyclePoint_iff P _).1 ⟨(φ p.1, p.2), hp, rfl⟩
      exact ⟨z, hz, polygonShadow_eq_iff.2 e⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨p, hp, e⟩ := (exists_cyclePoint_iff P _).2 ⟨z, hz, rfl⟩
      refine ⟨_, ⟨(φ.symm p.1, p.2), ⟨mem_univ _, hp⟩, rfl⟩, ?_⟩
      rw [polygonPoint_cycleVertices φ hφ, Equiv.apply_symm_apply]
      exact polygonShadow_eq_iff.2 e

end Diagram

end Published3.Links.PathDrawing
