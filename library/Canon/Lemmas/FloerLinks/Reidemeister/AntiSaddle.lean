/-
The saddle from the straight strands to the turnbacks of a standard antiparallel bigon.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar

/-!
# The saddle at a standard antiparallel bigon

The pieces of the standard bigon and the segments of its straight strands lie on one frame of
eighteen segments between integer points, and the flows of the webs and of the cycles between
them are given by the flows along these.  So the web without the circle differs from the straight
strands by a step of thickness one round the twelve inner corners.

* `FloerLinks.StandardAntiBigon.frameEdge`, `FloerLinks.StandardAntiBigon.frameFlow`: the
  frame and the flows along it.
* `FloerLinks.StandardAntiBigon.netFlow_circleWeb`: the flows without the circle.
* `FloerLinks.StandardAntiBigon.saddlePoints`,
  `FloerLinks.StandardAntiBigon.isCycleStep_saddle`: the step.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat

set_option maxSynthPendingDepth 3

/-- Between two points of a set a flow along segments only takes those with both ends there. -/
theorem intFlow_eq_of_mem {ι : Type} [Fintype ι] {U : Set (ℝ × ℝ)} {w w' : ι → ℤ}
    {a b : ι → ℤ × ℤ} {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U)
    (h : ∀ i, intPoint (a i) ∈ U → intPoint (b i) ∈ U → w i = w' i) :
    intFlow w a b p q = intFlow w' a b p q :=
  Finset.sum_congr rfl fun i _ => by
    by_cases hi : intPoint (a i) = p ∧ intPoint (b i) = q ∨
        intPoint (a i) = q ∧ intPoint (b i) = p
    · rcases hi with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
        rw [h i (by rw [e₁]; assumption) (by rw [e₂]; assumption)]
    · simp only [not_or] at hi
      simp [hi.1, hi.2]

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc bigonNext strandNext InRound intPoint_mem_disc
  intPoint_mem_interior)

/-- The twelve inner corners of the straight strands: as the thick cycle in the first picture,
anticlockwise in its mirror image. -/
def saddlePoints (l : Bool) : List (ℤ × ℤ) :=
  bif l then [(18, 3), (18, 9), (24, 12), (24, 20), (18, 23), (18, 29), (6, 29), (6, 23), (0, 20),
    (0, 12), (6, 9), (6, 3)]
  else loopPoints false true

instance (l : Bool) : NeZero (saddlePoints l).length :=
  ⟨by cases l <;> decide⟩

/-- The segments on which all the webs inside lie: the two strands, then the four horizontal ones
across. -/
def frameEdge : Fin 18 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((0, 0), (6, 3)), ((6, 3), (6, 9)), ((6, 9), (0, 12)), ((0, 12), (0, 20)), ((0, 20), (6, 23)),
    ((6, 23), (6, 29)), ((6, 29), (0, 32)), ((24, 32), (18, 29)), ((18, 29), (18, 23)),
    ((18, 23), (24, 20)), ((24, 20), (24, 12)), ((24, 12), (18, 9)), ((18, 9), (18, 3)),
    ((18, 3), (24, 0)), ((6, 3), (18, 3)), ((6, 9), (18, 9)), ((6, 23), (18, 23)),
    ((6, 29), (18, 29))]

/-- The flow along the frame with weights `w`. -/
noncomputable abbrev frameFlow (w : Fin 18 → ℤ) (p q : ℝ × ℝ) : ℤ :=
  intFlow w (fun e => (frameEdge e).1) (fun e => (frameEdge e).2) p q

/-- The weights of the straight strands. -/
def strandWeight (l : Bool) : Fin 18 → ℤ :=
  fun e => if (e : ℕ) < 14 then (if l then 1 else -1) else 0

/-- The weights of one turn round a cycle. -/
def cycleWeight (L : List (ℤ × ℤ)) [NeZero L.length] : Fin 18 → ℤ :=
  fun e => intFlowAt (fun _ => 1) L.get (fun j => L.get (j + 1)) (frameEdge e).1 (frameEdge e).2

/-- A segment of the frame is told by its ends. -/
theorem frameEdge_table : ∀ e f : Fin 18,
    ((frameEdge f).1 = (frameEdge e).1 ∧ (frameEdge f).2 = (frameEdge e).2 ↔ f = e) ∧
      ¬((frameEdge f).1 = (frameEdge e).2 ∧ (frameEdge f).2 = (frameEdge e).1) := by
  decide +kernel

/-- The flow at a segment of the frame is its weight. -/
theorem intFlowAt_frame (w : Fin 18 → ℤ) (e : Fin 18) :
    intFlowAt w (fun f => (frameEdge f).1) (fun f => (frameEdge f).2) (frameEdge e).1
      (frameEdge e).2 = w e := by
  simp only [intFlowAt, (frameEdge_table e _).2, (frameEdge_table e _).1, if_false, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Flows along the frame add. -/
theorem frameFlow_add (w w' : Fin 18 → ℤ) (p q : ℝ × ℝ) :
    frameFlow (w + w') p q = frameFlow w p q + frameFlow w' p q := by
  simp only [frameFlow, intFlow, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- A multiple of a flow along the frame. -/
theorem frameFlow_smul (c : ℤ) (w : Fin 18 → ℤ) (p q : ℝ × ℝ) :
    frameFlow (c • w) p q = c * frameFlow w p q := by
  simp only [frameFlow, intFlow, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The frame is in the disc. -/
theorem frameEdge_mem_disc (e : Fin 18) :
    intPoint (frameEdge e).1 ∈ disc ∧ intPoint (frameEdge e).2 ∈ disc := by
  rw [intPoint_mem_disc, intPoint_mem_disc]
  revert e
  decide

/-- Flow along the frame runs inside the disc. -/
theorem frameFlow_outer (w : Fin 18 → ℤ) {p q : ℝ × ℝ} (h : p ∉ disc ∨ q ∉ disc) :
    frameFlow w p q = 0 :=
  Finset.sum_eq_zero fun e _ => by
    obtain ⟨h₁, h₂⟩ := frameEdge_mem_disc e
    have h' : ¬(intPoint (frameEdge e).1 = p ∧ intPoint (frameEdge e).2 = q) ∧
        ¬(intPoint (frameEdge e).1 = q ∧ intPoint (frameEdge e).2 = p) :=
      ⟨fun ⟨a, b⟩ => h.elim (fun k => k (a ▸ h₁)) fun k => k (b ▸ h₂),
        fun ⟨a, b⟩ => h.elim (fun k => k (b ▸ h₂)) fun k => k (a ▸ h₁)⟩
    simp [h'.1, h'.2]

/-- Flow along the frame out of a point runs along a segment of the frame at it. -/
theorem exists_edge_of_frameFlow {w : Fin 18 → ℤ} {x : ℤ × ℤ} {q : ℝ × ℝ}
    (h : frameFlow w (intPoint x) q ≠ 0) : ∃ e, w e ≠ 0 ∧
      (((frameEdge e).1 = x ∧ q = intPoint (frameEdge e).2) ∨
        ((frameEdge e).2 = x ∧ q = intPoint (frameEdge e).1)) := by
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨e, fun h0 => he (by rw [h0, zero_mul]), ?_⟩
  by_contra hno
  simp only [not_or, not_and] at hno
  refine he ?_
  rw [if_neg fun k => hno.1 (intPoint_injective k.1) k.2.symm,
    if_neg fun k => hno.2 (intPoint_injective k.2) k.1.symm, sub_zero, mul_zero]

/-- The sides of a cycle are on the frame. -/
def IsFrameCycle (L : List (ℤ × ℤ)) [NeZero L.length] : Prop :=
  ∀ j : Fin L.length, ∃ e, frameEdge e = (L.get j, L.get (j + 1)) ∨
    frameEdge e = (L.get (j + 1), L.get j)

instance (L : List (ℤ × ℤ)) [NeZero L.length] : Decidable (IsFrameCycle L) := by
  unfold IsFrameCycle
  infer_instance

/-- The cycles run on the frame. -/
theorem cycle_table : ∀ l : Bool,
    IsFrameCycle (loopPoints l true) ∧ IsFrameCycle (loopPoints l false) ∧
      IsFrameCycle (saddlePoints l) := by
  decide +kernel

/-- **Turns round a cycle of the frame.** -/
theorem polygonTurns_eq_frameFlow {L : List (ℤ × ℤ)} [NeZero L.length] (h : IsFrameCycle L)
    (p q : ℝ × ℝ) :
    polygonTurns (fun j => intPoint (L.get j)) p q = frameFlow (cycleWeight L) p q := by
  have e : polygonTurns (fun j => intPoint (L.get j)) p q =
      intFlow (fun _ => 1) L.get (fun j => L.get (j + 1)) p q := by
    simp only [polygonTurns, intFlow, one_mul]
  refine e.trans (intFlow_congr (fun j => ?_) fun f => (intFlowAt_frame (cycleWeight L) f).symm)
  obtain ⟨f, hf⟩ := h j
  have key : intFlowAt (fun _ => 1) L.get (fun j => L.get (j + 1)) (frameEdge f).1 (frameEdge f).2 =
      intFlowAt (cycleWeight L) (fun e => (frameEdge e).1) (fun e => (frameEdge e).2)
        (frameEdge f).1 (frameEdge f).2 := (intFlowAt_frame (cycleWeight L) f).symm
  rcases hf with hf | hf <;> rw [hf] at key
  exacts [key, by rw [intFlowAt_swap, key, ← intFlowAt_swap]]

/-- The segments of the straight strands in the disc are the frame's first fourteen. -/
theorem strands_table : ∀ l : Bool,
    let a : Fin 18 ⊕ Fin 0 × Fin 8 → ℤ × ℤ := fun x => strandPoints l (x.elim id fun y => y.1.elim0)
    let b : Fin 18 ⊕ Fin 0 × Fin 8 → ℤ × ℤ := fun x =>
      strandPoints l (strandNext (x.elim id fun y => y.1.elim0))
    let w : Fin 18 ⊕ Fin 0 × Fin 8 → ℤ := fun x => if InRound (a x) ∧ InRound (b x) then 1 else 0
    (∀ x, intFlowAt w a b (a x) (b x) =
      intFlowAt (strandWeight l) (fun e => (frameEdge e).1) (fun e => (frameEdge e).2)
        (a x) (b x)) ∧
    ∀ e, intFlowAt w a b (frameEdge e).1 (frameEdge e).2 =
      intFlowAt (strandWeight l) (fun e => (frameEdge e).1) (fun e => (frameEdge e).2)
        (frameEdge e).1 (frameEdge e).2 := by
  intro l
  refine intFlowAt_eq_of_sameFlow (isListing_pieces 18 0) (isListing_finRange 18) ?_
  revert l
  decide +kernel

/-- The smoothed bigon has the straight strands and the turns of the saddle and of the circle. -/
theorem smoothed_table : ∀ l : Bool,
    let a : Fin 10 ⊕ Fin 2 × Fin 8 → ℤ × ℤ := fun x => (pieceEnds l false x).1
    let b : Fin 10 ⊕ Fin 2 × Fin 8 → ℤ × ℤ := fun x => (pieceEnds l false x).2
    let w : Fin 10 ⊕ Fin 2 × Fin 8 → ℤ := fun x =>
      if InRound (a x) ∧ InRound (b x) then (pieceWeight ![0, 0] x : ℤ) else 0
    let w' := strandWeight l + cycleWeight (saddlePoints l) + cycleWeight (loopPoints l false)
    (∀ x, intFlowAt w a b (a x) (b x) =
      intFlowAt w' (fun e => (frameEdge e).1) (fun e => (frameEdge e).2) (a x) (b x)) ∧
    ∀ e, intFlowAt w a b (frameEdge e).1 (frameEdge e).2 =
      intFlowAt w' (fun e => (frameEdge e).1) (fun e => (frameEdge e).2)
        (frameEdge e).1 (frameEdge e).2 := by
  intro l
  refine intFlowAt_eq_of_sameFlow (isListing_pieces 10 2) (isListing_finRange 18) ?_
  revert l
  decide +kernel

variable {E E' : DrawnDiagram} {m : ℕ} {l : Bool}

/-- The corners of the cycles are interior. -/
theorem saddlePoints_mem_interior {x : ℤ × ℤ} (hx : x ∈ saddlePoints true) :
    intPoint x ∈ interior disc := by
  refine intPoint_mem_interior ?_
  revert x
  decide

/-- Between two points of the disc the straight strands carry the weights of the strands. -/
theorem netFlow_strands_inner (hs : SameInside (strands l) E disc 0 m) (hf : FitsDisc E disc m)
    (hu : E.IsUncoloured) (r : E.State) {p q : ℝ × ℝ} (hp : p ∈ disc) (hq : q ∈ disc) :
    (E.resolution r).netFlow p q = frameFlow (strandWeight l) p q := by
  rw [netFlow_eq_of_innerSegments (innerSegments_strands hs hf hu r fun c => c.elim0) hp hq,
    netFlow_resolution_intFlow (strands l) (fun c => c.elim0) _ _
      (fun x => (strand_piece l (fun c => c.elim0) x).1)
      (fun x => (strand_piece l (fun c => c.elim0) x).2.1) (fun _ => 1)
      (fun x => by rw [(strand_piece l _ x).2.2, Nat.cast_one]),
    intFlow_eq_of_mem (w' := fun x => if InRound (strandPoints l (x.elim id fun y => y.1.elim0)) ∧
      InRound (strandPoints l (strandNext (x.elim id fun y => y.1.elim0))) then 1 else 0) hp hq
      fun x ha hb => by rw [if_pos ⟨(intPoint_mem_disc _).1 ha, (intPoint_mem_disc _).1 hb⟩]]
  exact intFlow_congr (strands_table l).1 (strands_table l).2

/-- **At a corner the straight strands carry their weights.** -/
theorem netFlow_strands_corner (hs : SameInside (strands l) E disc 0 m) (hf : FitsDisc E disc m)
    (hu : E.IsUncoloured) (r : E.State) {x : ℤ × ℤ} (hx : x ∈ saddlePoints true) (q : ℝ × ℝ) :
    (E.resolution r).netFlow (intPoint x) q = frameFlow (strandWeight l) (intPoint x) q := by
  have hint := saddlePoints_mem_interior hx
  by_cases hq : q ∈ disc
  · exact netFlow_strands_inner hs hf hu r (interior_subset hint) hq
  rw [frameFlow_outer _ (.inr hq)]
  refine PlaneWeb.netFlow_eq_zero fun e => ?_
  constructor <;> rintro ⟨ht, hh⟩ <;> rcases isClearOutside_fits hf r e with ⟨h₁, h₂⟩ | ⟨h₀, -⟩
  · exact hq (hh ▸ h₂)
  · exact (Set.eq_empty_iff_forall_notMem.1 h₀) _ ⟨left_mem_segment ℝ _ _, ht ▸ hint⟩
  · exact hq (ht ▸ h₁)
  · exact (Set.eq_empty_iff_forall_notMem.1 h₀) _ ⟨right_mem_segment ℝ _ _, hh ▸ hint⟩

section Pair

variable (hA : AgreeOutside E E' disc m) (hs : SameInside (strands l) E disc 0 m)
  (hs' : SameInside (bigon l false) E' disc 0 m) (o : Fin E.numCrossings → Fin 2)

include hA in
/-- The turns round a cycle of the bigon. -/
theorem polygonTurns_bigonLoop (thick : Bool) (p q : ℝ × ℝ) :
    polygonTurns (E'.bigonLoop l thick (crossingAt hs' 0) (crossingAt hs' 1)) p q =
      frameFlow (cycleWeight (loopPoints l thick)) p q := by
  have key : ∀ {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (P : Fin n → ℝ × ℝ)
      (P' : Fin n' → ℝ × ℝ), (∀ j, P j = P' (Fin.cast h j)) →
      polygonTurns P p q = polygonTurns P' p q := by
    rintro n n' _ _ rfl P P' h
    rw [show P = P' from funext h]
  refine (key (length_bigonPieces hs' hA.1.convex hA.2.2.1 hA.2.2.2.2.2.2.1 thick) _ _
    (bigonLoop_eq hs' hA.1.convex hA.2.2.1 hA.2.2.2.2.2.2.1 thick)).trans
      (polygonTurns_eq_frameFlow ?_ p q)
  cases thick
  exacts [(cycle_table l).2.1, (cycle_table l).1]

/-- **The web without the circle** has the strands and one turn round the corners. -/
theorem netFlow_circleWeb (p q : ℝ × ℝ) :
    (AntiSquare.circleWeb (straightening hA hs hs') hA.2.2.2.2.1 o).netFlow p q =
      (E.resolution (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)).netFlow
          p q + polygonTurns (fun j => intPoint ((saddlePoints l).get j)) p q := by
  have e := (AntiSquare.isCycleStep_circleWeb (straightening hA hs hs') hA.2.2.2.2.1 o).netFlow_eq
    p q
  rw [polygonTurns_bigonLoop hA hs', Nat.cast_one, one_mul] at e
  rw [polygonTurns_eq_frameFlow (cycle_table l).2.2]
  suffices h : (E'.resolution (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o
        ![0, 0])).netFlow p q =
      (E.resolution (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)).netFlow
          p q + frameFlow (cycleWeight (saddlePoints l)) p q +
        frameFlow (cycleWeight (loopPoints l false)) p q by
    linarith
  by_cases hpq : p ∈ disc ∧ q ∈ disc
  · rw [netFlow_eq_of_innerSegments (innerSegments_bigon hs' hA.2.2.2.2.2.2.1 hA.2.2.2.2.1 _
        ![0, 0] (val_choice_crossingAt hA hs hs' o _)) hpq.1 hpq.2,
      netFlow_resolution_intFlow (bigon l false) _ _ _ (fun x => (piece_ends l false x).1)
        (fun x => (piece_ends l false x).2) (fun x => (pieceWeight ![0, 0] x : ℤ))
        (fun x => by rw [piece_weight]),
      intFlow_eq_of_mem (w' := fun x => if InRound (pieceEnds l false x).1 ∧
        InRound (pieceEnds l false x).2 then (pieceWeight ![0, 0] x : ℤ) else 0) hpq.1 hpq.2
        fun x ha hb => by rw [if_pos ⟨(intPoint_mem_disc _).1 ha, (intPoint_mem_disc _).1 hb⟩],
      netFlow_strands_inner hs hA.2.2.2.2.2.1 hA.2.2.2.1 _ hpq.1 hpq.2, ← frameFlow_add,
      ← frameFlow_add]
    exact intFlow_congr (smoothed_table l).1 (smoothed_table l).2
  · rw [← netFlow_resolution_outer hA (sameOuter_choice hA hs hs' o _) (not_and_or.1 hpq),
      frameFlow_outer _ (not_and_or.1 hpq), frameFlow_outer _ (not_and_or.1 hpq), add_zero,
      add_zero]

include hA hs hs' in
/-- A segment of the straight strands is a piece of the bigon. -/
theorem exists_piece_of_strands : ∀ x, ∃ z, E'.IsValidPiece z ∧
    s(E'.pieceTail z, E'.pieceHead z) =
      s((E.resolution (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)).tail x,
        (E.resolution (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1
          o)).head x) := by
  set Γ := E.resolution (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)
  intro x
  have hk := AntiSquare.isCycleStep_straightChoice (straightening hA hs hs') hA.2.2.2.2.1
    (fun r R => isCycleStep_thick hA hs hs' r R) o
  have e := hk.netFlow_eq (Γ.tail x) (Γ.head x)
  rw [polygonTurns_bigonLoop hA hs', PlaneWeb.netFlow_eq rfl rfl] at e
  set t := frameFlow (cycleWeight (loopPoints l true)) (Γ.tail x) (Γ.head x) with ht
  have hne : (E'.resolution (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o
      ![1, 1])).netFlow (Γ.tail x) (Γ.head x) ≠ 0 := by
    rw [e]
    by_cases hin : Γ.tail x ∈ disc ∧ Γ.head x ∈ disc
    · obtain ⟨y, -, -, hy⟩ : (Γ.tail x, Γ.head x, Γ.thickness x) ∈
          innerSegments disc ((strands l).resolution fun c => c.elim0) :=
        innerSegments_strands hs hA.2.2.2.2.2.1 hA.2.2.2.1 _ (fun c => c.elim0) ▸
          ⟨x, hin.1, hin.2, rfl⟩
      have h1 : Γ.thickness x = 1 :=
        (congrArg (fun s => s.2.2) hy).trans (strand_piece l _ _).2.2
      rw [h1]
      omega
    · have h0 : t = 0 := frameFlow_outer _ (not_and_or.1 hin)
      rw [h0, mul_zero, add_zero]
      exact_mod_cast (Γ.thickness_pos x).ne'
  obtain ⟨⟨i, hi⟩, hq⟩ := ((PlaneWeb.joins_iff _ _ _).2 hne)
  refine ⟨_, E'.isValidPiece_of_present (E'.pieceThickness_pieceAt _ i), ?_⟩
  simp only [PlaneWeb.farEnd] at hq
  split_ifs at hq with h
  · exact Sym2.eq_iff.2 (.inl ⟨h, hq⟩)
  · exact Sym2.eq_iff.2 (.inr ⟨hq, hi.resolve_left h⟩)

/-- The order of three directions from an integer point, computed. -/
def IntTurnsLeft (A B C D : ℤ × ℤ) : Prop :=
  0 < intArea A B C ∧ 0 < intArea A C D ∨ 0 < intArea A C D ∧ 0 < intArea A D B ∨
    0 < intArea A D B ∧ 0 < intArea A B C

instance (A B C D : ℤ × ℤ) : Decidable (IntTurnsLeft A B C D) := by
  unfold IntTurnsLeft
  infer_instance

/-- The computed order is that of the directions. -/
theorem turnsLeft_intPoint {A B C D : ℤ × ℤ} (h : IntTurnsLeft A B C D) :
    TurnsLeft (intPoint B - intPoint A) (intPoint C - intPoint A) (intPoint D - intPoint A) := by
  have e : ∀ B C : ℤ × ℤ,
      det2 (intPoint B - intPoint A) (intPoint C - intPoint A) = (intArea A B C : ℝ) :=
    fun B C => by
    simp [det2, intPoint, intArea]
  simp only [TurnsLeft, e, Int.cast_pos]
  exact h

/-- Beside the two sides only the outer side of a corner of the saddle has flow. -/
theorem corner_table : ∀ (l : Bool) (j : Fin (saddlePoints l).length) (e : Fin 18),
    (saddlePoints l).get j ∈ saddlePoints true ∧
    ((strandWeight l e ≠ 0 ∨ (strandWeight l + cycleWeight (saddlePoints l)) e ≠ 0) →
      ∀ z ∈ (if (frameEdge e).1 = (saddlePoints l).get j then [(frameEdge e).2]
          else if (frameEdge e).2 = (saddlePoints l).get j then [(frameEdge e).1] else []),
        z = (saddlePoints l).get (j + 1) ∨ z = (saddlePoints l).get (j - 1) ∨
          if l then IntTurnsLeft ((saddlePoints l).get j) ((saddlePoints l).get (j + 1))
            ((saddlePoints l).get (j - 1)) z
          else IntTurnsLeft ((saddlePoints l).get j) ((saddlePoints l).get (j - 1))
            ((saddlePoints l).get (j + 1)) z) := by
  decide +kernel

/-- The corners of the saddle differ. -/
theorem saddlePoints_get_injective : ∀ l : Bool, Function.Injective (saddlePoints l).get := by
  intro l
  refine List.nodup_iff_injective_get.1 ?_
  cases l <;> decide

/-- **The saddle.**  The web without the circle is one step round the twelve corners above the
straight strands. -/
theorem isCycleStep_saddle :
    IsCycleStep (E.resolution (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o))
      (AntiSquare.circleWeb (straightening hA hs hs') hA.2.2.2.2.1 o) 1
      (fun j => intPoint ((saddlePoints l).get j)) l := by
  classical
  have hu : E'.IsUncoloured := hA.2.2.2.2.1
  set Γ := E.resolution (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)
  set Γ' := AntiSquare.circleWeb (straightening hA hs hs') hA.2.2.2.2.1 o
  have flow := netFlow_circleWeb hA hs hs' o
  have src : ∀ x, ∃ z, E'.IsValidPiece z ∧ s(E'.pieceTail z, E'.pieceHead z) =
      s(unionTail Γ Γ' x, unionHead Γ Γ' x) := by
    rintro (x | x)
    · exact exists_piece_of_strands hA hs hs' o x
    · exact ⟨_, E'.isValidPiece_of_present (mt (((straightening hA hs hs').bigon.isThinning_circle
        hu (AntiSquare.val_choice (straightening hA hs hs') hu o ![0, 0] 0)
        (AntiSquare.val_choice (straightening hA hs hs') hu o ![0, 0] 1)).vanish _)
          (thickness_supportAt x)), rfl⟩
  refine ⟨one_pos, by cases l <;> simp [saddlePoints, loopPoints],
    intPoint_injective.comp (saddlePoints_get_injective l), fun p q => ?_, fun x y => ?_,
    fun j q h₁ h₂ hq => ?_, fun p => ?_⟩
  · rw [flow, polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
      Nat.cast_one, one_mul]
  · obtain ⟨a, ha, ea⟩ := src x
    obtain ⟨b, hb, eb⟩ := src y
    have pair : ∀ {u v u' v' : ℝ × ℝ}, s(u, v) = s(u', v') →
        segment ℝ u v = segment ℝ u' v' ∧ ({u, v} : Set (ℝ × ℝ)) = {u', v'} := fun h => by
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨rfl, rfl⟩, ⟨segment_symm ℝ _ _, Set.pair_comm _ _⟩]
    rw [← (pair ea).1, ← (pair ea).2, ← (pair eb).1, ← (pair eb).2]
    by_cases hab : a = b
    · exact .inl (by rw [hab])
    · exact .inr (E'.piece_meet_of_isPlain hab ha hb)
  · obtain ⟨hj, -⟩ := corner_table l j 0
    have h0 := netFlow_strands_corner hs hA.2.2.2.2.2.1 hA.2.2.2.1
      (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o) hj q
    have hne : frameFlow (strandWeight l) (intPoint ((saddlePoints l).get j)) q ≠ 0 ∨
        frameFlow (strandWeight l + cycleWeight (saddlePoints l))
          (intPoint ((saddlePoints l).get j)) q ≠ 0 := by
      rcases hq with hq | hq <;> rw [PlaneWeb.joins_iff] at hq
      · exact .inl (h0 ▸ hq)
      · refine .inr ?_
        rwa [flow, polygonTurns_eq_frameFlow (cycle_table l).2.2, h0,
          ← frameFlow_add] at hq
    obtain ⟨e, he, hz⟩ : ∃ e, (strandWeight l e ≠ 0 ∨
        (strandWeight l + cycleWeight (saddlePoints l)) e ≠ 0) ∧
        (((frameEdge e).1 = (saddlePoints l).get j ∧ q = intPoint (frameEdge e).2) ∨
          ((frameEdge e).2 = (saddlePoints l).get j ∧ q = intPoint (frameEdge e).1)) := by
      rcases hne with hne | hne <;> obtain ⟨e, he, hz⟩ := exists_edge_of_frameFlow hne
      exacts [⟨e, .inl he, hz⟩, ⟨e, .inr he, hz⟩]
    obtain ⟨z, hzl, rfl⟩ : ∃ z, z ∈ (if (frameEdge e).1 = (saddlePoints l).get j
        then [(frameEdge e).2] else if (frameEdge e).2 = (saddlePoints l).get j
          then [(frameEdge e).1] else []) ∧ q = intPoint z := by
      rcases hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨_, by rw [if_pos k]; exact List.mem_singleton_self _, rfl⟩
      · refine ⟨_, ?_, rfl⟩
        rw [if_neg fun k' => (frameEdge_table e e).2 ⟨k'.trans k.symm, k.trans k'.symm⟩, if_pos k]
        exact List.mem_singleton_self _
    rcases (corner_table l j e).2 he z hzl with rfl | rfl | ht
    · exact absurd rfl h₁
    · exact absurd rfl h₂
    · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at ht ⊢ <;>
        exact turnsLeft_intPoint ht
  · refine le_trans (Set.ncard_le_ncard ?_ ?_) (E'.ncard_neighbours_le p)
    · rintro q ⟨x, hx⟩
      obtain ⟨z, hz, ez⟩ := src x
      exact ⟨z, hz, Sym2.eq_iff.1 (ez.trans (Sym2.eq_iff.2 hx))⟩
    · refine ((Set.finite_range E'.pieceHead).union (Set.finite_range E'.pieceTail)).subset ?_
      rintro q ⟨z, -, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
      exacts [.inl ⟨z, rfl⟩, .inr ⟨z, rfl⟩]

end Pair

end StandardAntiBigon

end FloerLinks
