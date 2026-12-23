/-
Cycle steps of local walks, decided on a table of crossings and arcs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceCorners

/-!
# Local walks

A walk among some crossings of a drawn diagram is given by the pieces of ladders it uses, in their
order and directions, with the arcs that lead from these crossings to one another: after a piece
that leaves a crossing it runs along the arc to the next one.  Whether it is closed, uses no
piece twice, keeps the thicknesses natural and bounds on one side depends only on these finite
data, and then it gives a web and a cycle step.

* `GlFoam.LocalStep`, `GlFoam.IsLocalWalk`: the finite data and their test.
* `GlFoam.DrawnDiagram.localWalk`, `GlFoam.DrawnDiagram.shiftThickness`: the walk and the new
  thicknesses.
* `GlFoam.DrawnDiagram.shiftThickness_local`: their values at the crossings.
* `GlFoam.DrawnDiagram.isThinning_localWalk`, `GlFoam.DrawnDiagram.isCycleStep_localWalk`: the web
  and the step.
-/

namespace GlFoam

/-- A step of a local walk along a piece of the ladder at a crossing, with or against it. -/
structure LocalStep (ι : Type*) where
  /-- The crossing. -/
  crossing : ι
  /-- The piece of its ladder. -/
  piece : Fin 8
  /-- The step follows the piece. -/
  up : Bool
  deriving DecidableEq

namespace LocalStep

variable {ι : Type*}

/-- The same piece in the other direction. -/
def flip (s : LocalStep ι) : LocalStep ι :=
  ⟨s.crossing, s.piece, !s.up⟩

/-- The segment at whose end a piece leaves its crossing, if it does. -/
def exitSide (k : Fin 8) : Option Bool :=
  if k = 6 then some true else if k = 7 then some false else none

/-- The place where a step starts, a piece that leaves a crossing being taken with the arc after
it, up to the corner where that comes in. -/
def startNode (next : ι × Bool → ι × Bool) (s : LocalStep ι) : ι × Fin 8 :=
  if s.up then (s.crossing, ladderSource s.piece)
  else match exitSide s.piece with
    | some l => ((next (s.crossing, l)).1, if (next (s.crossing, l)).2 then 0 else 1)
    | none => (s.crossing, ladderTarget s.piece)

/-- The three pieces at an inner point of a ladder, turning left. -/
def innerPieces (n : Fin 8) : Fin 3 → Fin 8 :=
  if n = 4 then ![0, 4, 2] else if n = 5 then ![1, 3, 4] else if n = 6 then ![6, 5, 3]
  else ![5, 7, 2]

/-- The flow of a walk along a piece. -/
def flow [DecidableEq ι] (L : List (LocalStep ι)) (i : ι) (k : Fin 8) : ℤ :=
  (if ⟨i, k, true⟩ ∈ L then 1 else 0) - if ⟨i, k, false⟩ ∈ L then 1 else 0

/-- The corner between two steps is clear: at an inner point a third piece is on the outer side
or carries nothing, and at a corner of a crossing both steps have one direction. -/
def IsClearJoint [DecidableEq ι] (next : ι × Bool → ι × Bool) (θ : ι → Fin 8 → ℕ)
    (L : List (LocalStep ι)) (left : Bool) (s s' : LocalStep ι) : Prop :=
  s.flip.startNode next = s'.startNode next ∧
    if 4 ≤ (s'.startNode next).2 then
      ∃ a : Fin 3, innerPieces (s'.startNode next).2 a = (if left then s'.piece else s.piece) ∧
        (innerPieces (s'.startNode next).2 (a + 1) = (if left then s.piece else s'.piece) ∨
          innerPieces (s'.startNode next).2 (a + 2) = (if left then s.piece else s'.piece) ∧
            θ (s'.startNode next).1 (innerPieces (s'.startNode next).2 (a + 1)) = 0 ∧
            flow L (s'.startNode next).1 (innerPieces (s'.startNode next).2 (a + 1)) = 0)
    else s.up = s'.up

instance [DecidableEq ι] (next : ι × Bool → ι × Bool) (θ : ι → Fin 8 → ℕ)
    (L : List (LocalStep ι)) (left : Bool) (s s' : LocalStep ι) :
    Decidable (IsClearJoint next θ L left s s') := by
  unfold IsClearJoint
  infer_instance

end LocalStep

open LocalStep

/-- A closed local walk that uses no piece twice, keeps the thicknesses `θ` natural when `m` units
run round it, and bounds on its left if `left` is true, on its right otherwise. -/
def IsLocalWalk {ι : Type*} [DecidableEq ι] (next : ι × Bool → ι × Bool) (θ : ι → Fin 8 → ℕ)
    (m : ℕ) (left : Bool) (L : List (LocalStep ι)) : Prop :=
  0 < m ∧ (L.map fun s => (s.crossing, s.piece)).Nodup ∧
    L.IsChain (IsClearJoint next θ L left) ∧
    (∀ a ∈ L.getLast?, ∀ b ∈ L.head?, IsClearJoint next θ L left a b) ∧
    ∀ i k, 0 ≤ (θ i k : ℤ) + m * flow L i k

instance {ι : Type*} [DecidableEq ι] [Fintype ι] (next : ι × Bool → ι × Bool) (θ : ι → Fin 8 → ℕ)
    (m : ℕ) (left : Bool) (L : List (LocalStep ι)) :
    Decidable (IsLocalWalk next θ m left L) := by
  unfold IsLocalWalk
  infer_instance

namespace DrawnDiagram

variable (D : DrawnDiagram) {ι : Type*} (c : ι → Fin D.numCrossings)

/-- The plain pieces of the arc after a piece that leaves a crossing. -/
noncomputable def localRun (i : ι) (k : Fin 8) : List D.Piece :=
  match exitSide k with
  | some l => D.plainRun (D.strand (c i, l)) (D.arcLength (c i, l))
  | none => []

/-- The steps along pieces of a local step. -/
noncomputable def localBlock (s : LocalStep ι) : List (D.Piece × Bool) :=
  bif s.up then (.inr (c s.crossing, s.piece), true) :: (D.localRun c s.crossing s.piece).map (·, true)
  else (D.localRun c s.crossing s.piece).reverse.map (·, false) ++
    [(.inr (c s.crossing, s.piece), false)]

/-- The walk along pieces of a local walk. -/
noncomputable def localWalk (L : List (LocalStep ι)) : List (D.Piece × Bool) :=
  L.flatMap (D.localBlock c)

/-- A local walk with a step has steps. -/
instance (s : LocalStep ι) (L : List (LocalStep ι)) : NeZero (D.localWalk c (s :: L)).length :=
  ⟨by
    rw [localWalk, List.flatMap_cons, localBlock]
    cases s.up <;> simp⟩

/-- The thicknesses with `m` units more round a walk. -/
noncomputable def shiftThickness (g : D.Piece → ℕ) (m : ℕ) (w : List (D.Piece × Bool))
    (x : D.Piece) : ℕ :=
  ((g x : ℤ) + m * D.walkFlow w.get x).toNat

variable {D}

/-- Along a point where one piece comes and one goes the thickness stays. -/
theorem IsThinning.eq_of_passed {r : D.State} {g : D.Piece → ℕ} (hg : D.IsThinning r g)
    {x y : D.Piece} (hx : D.IsValidPiece x) (hy : D.IsValidPiece y) {e : Fin D.numEdges}
    (hxe : D.pieceHead x = D.head e) (hye : D.pieceTail y = D.head e) : g x = g y := by
  classical
  have hv : ∀ z, g z ≠ 0 → D.IsValidPiece z := fun z hz =>
    D.isValidPiece_of_present fun h0 => hz (hg.vanish z h0)
  have h := hg.flow (D.head e)
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  rw [Finset.sum_eq_single x (fun z _ hz => ?_) (by simp),
    Finset.sum_eq_single y (fun z _ hz => ?_) (by simp), if_pos hxe, if_pos hye] at h
  · omega
  all_goals
    by_cases h0 : g z = 0
    · simp [h0]
    rw [if_neg, mul_zero]
  · exact fun e' => hz (piece_eq_of_tail_head (hv z h0) hy e' hye)
  · exact fun e' => hz (piece_eq_of_head_head (hv z h0) hx e' hxe)

/-- The plain pieces of an arc carry what leaves its crossing. -/
theorem IsThinning.eq_of_mem_plainRun {r : D.State} {g : D.Piece → ℕ} (hg : D.IsThinning r g)
    {x : Fin D.numCrossings × Bool} {z : D.Piece}
    (hz : z ∈ D.plainRun (D.strand x) (D.arcLength x)) : g z = g (D.exitPiece x) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
  rw [List.mem_range] at hk
  have hval : ∀ {j}, j < D.arcLength x → D.IsValidPiece (.inl (D.succEdge^[j + 1] (D.strand x))) :=
    fun hj f hf => Sum.inl_injective hf ▸ D.isPlain_iterate hj
  clear hz
  induction k with
  | zero =>
    exact (hg.eq_of_passed (fun f hf => (Sum.inr_ne_inl hf).elim) (hval hk) (entryPiece_ends x).2
      (D.tail_succEdge _)).symm
  | succ k ih =>
    rw [← ih (by omega)]
    refine (hg.eq_of_passed (hval (by omega)) (hval hk) rfl ?_).symm
    show D.tail _ = _
    rw [Function.iterate_succ_apply' _ (k + 1), D.tail_succEdge]

variable {c}

/-- The piece of a step that leaves a crossing is its exit. -/
theorem exitPiece_of_exitSide {i : ι} {k : Fin 8} {l : Bool} (h : exitSide k = some l) :
    D.exitPiece (c i, l) = .inr (c i, k) := by
  revert h
  fin_cases k <;> cases l <;> simp [exitSide, exitPiece]

/-- A piece of a run is a plain segment. -/
theorem of_mem_localRun {i : ι} {k : Fin 8} {z : D.Piece} (hz : z ∈ D.localRun c i k) :
    ∃ l, exitSide k = some l ∧ z ∈ D.plainRun (D.strand (c i, l)) (D.arcLength (c i, l)) := by
  unfold localRun at hz
  split at hz
  · exact ⟨_, by assumption, hz⟩
  · simp at hz

/-- A piece of a run lies outside the ladders and can be present. -/
theorem plain_of_mem_localRun {i : ι} {k : Fin 8} {z : D.Piece} (hz : z ∈ D.localRun c i k) :
    ∃ e, z = .inl e ∧ D.IsPlain e := by
  obtain ⟨l, -, hz⟩ := of_mem_localRun hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
  exact ⟨_, rfl, D.isPlain_iterate (List.mem_range.1 hj)⟩

/-- The steps of a local step. -/
theorem mem_localBlock {s : LocalStep ι} {u : D.Piece × Bool} :
    u ∈ D.localBlock c s ↔ u.2 = s.up ∧
      (u.1 = .inr (c s.crossing, s.piece) ∨ u.1 ∈ D.localRun c s.crossing s.piece) := by
  obtain ⟨i, k, b⟩ := s
  obtain ⟨z, b'⟩ := u
  cases b <;> cases b' <;> simp [localBlock, or_comm]

/-- A step read backwards. -/
theorem localBlock_flip (s : LocalStep ι) :
    D.localBlock c s.flip = (D.localBlock c s).reverse.map fun u => (u.1, !u.2) := by
  obtain ⟨i, k, b⟩ := s
  cases b <;>
    simp [localBlock, LocalStep.flip, Function.comp_def, List.map_reverse]

/-- The steps at the pieces of the ladders. -/
theorem inr_mem_localWalk (hc : Function.Injective c) {L : List (LocalStep ι)} (i : ι) (k : Fin 8)
    (b : Bool) : ((.inr (c i, k) : D.Piece), b) ∈ D.localWalk c L ↔ ⟨i, k, b⟩ ∈ L := by
  constructor
  · intro h
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 h
    obtain ⟨hb, h | h⟩ := mem_localBlock.1 hu
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (Sum.inr_injective h)
      obtain ⟨s₁, s₂, s₃⟩ := s
      obtain rfl := hc e₁
      subst hb e₂
      exact hs
    · obtain ⟨e, he, -⟩ := plain_of_mem_localRun h
      exact absurd he Sum.inr_ne_inl
  · exact fun h => List.mem_flatMap.2 ⟨_, h, mem_localBlock.2 ⟨rfl, .inl rfl⟩⟩

/-- No step at another crossing. -/
theorem inr_notMem_localWalk {L : List (LocalStep ι)} {d : Fin D.numCrossings}
    (hd : ∀ i, c i ≠ d) (k : Fin 8) (b : Bool) :
    ((.inr (d, k) : D.Piece), b) ∉ D.localWalk c L := by
  intro h
  obtain ⟨s, -, hu⟩ := List.mem_flatMap.1 h
  obtain ⟨-, h | h⟩ := mem_localBlock.1 hu
  · exact hd _ (Prod.ext_iff.1 (Sum.inr_injective h)).1.symm
  · obtain ⟨e, he, -⟩ := plain_of_mem_localRun h
    exact Sum.inr_ne_inl he

/-- A local step passes a piece once. -/
theorem nodup_localBlock (s : LocalStep ι) : ((D.localBlock c s).map Prod.fst).Nodup := by
  have h : ((.inr (c s.crossing, s.piece) : D.Piece) :: D.localRun c s.crossing s.piece).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
    · obtain ⟨e, he, -⟩ := plain_of_mem_localRun h
      exact Sum.inr_ne_inl he
    · unfold localRun
      split
      exacts [nodup_plainRun _, List.nodup_nil]
  obtain ⟨i, k, b⟩ := s
  cases b
  · simp only [localBlock, cond_false, List.map_append, List.map_map, Function.comp_def,
      List.map_id', List.map_cons, List.map_nil]
    rw [← List.nodup_reverse, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.reverse_reverse]
    exact h
  · simpa [localBlock, Function.comp_def] using h

variable [DecidableEq ι] {next : ι × Bool → ι × Bool} {θ : ι → Fin 8 → ℕ} {m : ℕ} {left : Bool}
  {L : List (LocalStep ι)}

/-- A local walk passes a piece once. -/
theorem nodup_localWalk (hc : Function.Injective c) (h : IsLocalWalk next θ m left L) :
    ((D.localWalk c L).map Prod.fst).Nodup := by
  rw [localWalk, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun s _ => nodup_localBlock s, (List.pairwise_map.1 h.2.1).imp fun {s s'} hne => ?_⟩
  intro z hz hz'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  obtain ⟨u', hu', e⟩ := List.mem_map.1 hz'
  obtain ⟨-, hu | hu⟩ := mem_localBlock.1 hu <;> obtain ⟨-, hu' | hu'⟩ := mem_localBlock.1 hu'
  · have e' := hu.symm.trans (e.symm.trans hu')
    simp only [Sum.inr.injEq, Prod.mk.injEq] at e'
    exact hne (Prod.ext (hc e'.1) e'.2)
  · obtain ⟨f, hf, -⟩ := plain_of_mem_localRun hu'
    exact Sum.inr_ne_inl (hu.symm.trans (e.symm.trans hf))
  · obtain ⟨f, hf, -⟩ := plain_of_mem_localRun hu
    exact Sum.inr_ne_inl (hu'.symm.trans (e.trans hf))
  · obtain ⟨l, hl, hu⟩ := of_mem_localRun hu
    obtain ⟨l', hl', hu'⟩ := of_mem_localRun hu'
    obtain ⟨a, ha, ea⟩ := List.mem_map.1 hu
    obtain ⟨b, hb, eb⟩ := List.mem_map.1 hu'
    have e' := congrArg id ((ea.trans e.symm).trans eb.symm)
    obtain ⟨hx, -⟩ := plain_iterate_inj (List.mem_range.1 ha) (List.mem_range.1 hb)
      (Sum.inl_injective e')
    simp only [Prod.mk.injEq] at hx
    obtain ⟨hi, rfl⟩ := hx
    refine hne (Prod.ext (hc hi) ?_)
    revert hl hl'
    generalize s.piece = k
    generalize s'.piece = k'
    fin_cases k <;> fin_cases k' <;> cases l <;> simp [exitSide]

/-- The flow of a local walk on its ladders. -/
theorem walkFlow_localWalk (hc : Function.Injective c) (h : IsLocalWalk next θ m left L) (i : ι)
    (k : Fin 8) : D.walkFlow (D.localWalk c L).get (.inr (c i, k)) = flow L i k := by
  have hnd := nodup_localWalk (D := D) hc h
  set W := D.localWalk c L with hW
  have hinj : Function.Injective fun j => (W.get j).1 := fun a b e =>
    Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using e))
  have huniq : ∀ b b', ((.inr (c i, k) : D.Piece), b) ∈ W → ((.inr (c i, k) : D.Piece), b') ∈ W →
      b = b' := fun b b' hb hb' => by
    obtain ⟨j, hj⟩ := List.get_of_mem hb
    obtain ⟨j', hj'⟩ := List.get_of_mem hb'
    obtain rfl : j = j' := hinj (show (W.get j).1 = (W.get j').1 by rw [hj, hj'])
    exact congrArg Prod.snd (hj.symm.trans hj')
  have hmem : ∀ b, ((.inr (c i, k) : D.Piece), b) ∈ W ↔ ⟨i, k, b⟩ ∈ L :=
    fun b => inr_mem_localWalk hc i k b
  unfold flow
  by_cases hx : ∃ j, (W.get j).1 = .inr (c i, k)
  · obtain ⟨j, hj⟩ := hx
    rw [← hj, D.walkFlow_apply hinj]
    have hm : ((.inr (c i, k) : D.Piece), (W.get j).2) ∈ W := hj ▸ List.get_mem W j
    generalize (W.get j).2 = b at hm ⊢
    cases b
    · rw [if_neg fun hT => absurd (huniq _ _ hm ((hmem _).2 hT)) (by simp), if_pos ((hmem _).1 hm)]
      rfl
    · rw [if_pos ((hmem _).1 hm), if_neg fun hF => absurd (huniq _ _ hm ((hmem _).2 hF)) (by simp)]
      rfl
  · rw [D.walkFlow_of_notMem fun j e => hx ⟨j, e⟩, if_neg, if_neg, sub_zero] <;> intro hm <;>
      obtain ⟨j, hj⟩ := List.get_of_mem ((hmem _).2 hm) <;> exact hx ⟨j, congrArg Prod.fst hj⟩

variable (hc : Function.Injective c) (h : IsLocalWalk next θ m left L) {r r' : D.State}
  {g : D.Piece → ℕ} (hg : D.IsThinning r g) (hθ : ∀ i k, g (.inr (c i, k)) = θ i k)

include hc h hθ in
/-- The new thicknesses at the crossings of a local walk. -/
theorem shiftThickness_local (i : ι) (k : Fin 8) :
    D.shiftThickness g m (D.localWalk c L) (.inr (c i, k)) =
      ((θ i k : ℤ) + m * flow L i k).toNat := by
  rw [shiftThickness, walkFlow_localWalk hc h, hθ]

omit [DecidableEq ι] in
/-- At the other crossings nothing changes. -/
theorem shiftThickness_of_ne {d : Fin D.numCrossings} (hd : ∀ i, c i ≠ d) (k : Fin 8) :
    D.shiftThickness g m (D.localWalk c L) (.inr (d, k)) = g (.inr (d, k)) := by
  rw [shiftThickness, D.walkFlow_of_notMem fun j e => ?_]
  · simp
  · have hm := List.get_mem (D.localWalk c L) j
    generalize (D.localWalk c L).get j = u at hm e
    obtain ⟨z, b⟩ := u
    subst e
    exact inr_notMem_localWalk hd k b hm

include hc h hg hθ

/-- The new thicknesses are natural. -/
theorem shiftThickness_eq (x : D.Piece) :
    (D.shiftThickness g m (D.localWalk c L) x : ℤ) =
      g x + m * D.walkFlow (D.localWalk c L).get x := by
  refine Int.toNat_of_nonneg ?_
  have hnd := nodup_localWalk (D := D) hc h
  by_cases hx : ∃ j, ((D.localWalk c L).get j).1 = x
  · obtain ⟨j, rfl⟩ := hx
    rw [D.walkFlow_apply fun a b e =>
      Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using e))]
    have hm := List.get_mem (D.localWalk c L) j
    generalize (D.localWalk c L).get j = u at hm ⊢
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hm
    obtain ⟨hb, hu⟩ := mem_localBlock.1 hu
    obtain ⟨z, b⟩ := u
    cases b
    · have hval : g z = θ s.crossing s.piece := by
        rcases hu with rfl | hu
        · exact hθ _ _
        · obtain ⟨l, hl, hu⟩ := of_mem_localRun hu
          rw [hg.eq_of_mem_plainRun hu, exitPiece_of_exitSide hl, hθ]
      have hnn := h.2.2.2.2 s.crossing s.piece
      have hF : (⟨s.crossing, s.piece, false⟩ : LocalStep ι) ∈ L :=
        (show (⟨s.crossing, s.piece, false⟩ : LocalStep ι) = s by cases s; simp_all) ▸ hs
      have hT : (⟨s.crossing, s.piece, true⟩ : LocalStep ι) ∉ L := by
        intro hT
        have := (List.inj_on_of_nodup_map h.2.1) hF hT rfl
        simp at this
      simp only [flow, if_pos hF, if_neg hT] at hnn
      simp only [hval, cond_false]
      linarith
    · simp only [cond_true]
      positivity
  · rw [D.walkFlow_of_notMem fun j e => hx ⟨j, e⟩]
    simp

omit hc h hg hθ

/-- The other end of a piece of a ladder at one of its two ends. -/
def otherEnd (k n : Fin 8) : Fin 8 :=
  if ladderSource k = n then ladderTarget k else ladderSource k

/-- The pieces at an inner point are those listed, in any rotation, and no others. -/
theorem innerPieces_spec : ∀ n : Fin 8, 4 ≤ n → ∀ a : Fin 3,
    s(ladderSource (innerPieces n a), ladderTarget (innerPieces n a)) =
        s(n, otherEnd (innerPieces n a) n) ∧
      ∀ q, ladderSource q = n ∨ ladderTarget q = n →
        q = innerPieces n a ∨ q = innerPieces n (a + 1) ∨ q = innerPieces n (a + 2) := by
  decide

/-- The pieces at an inner point turn left in their listed order. -/
theorem turnsLeft_innerPieces (d : Fin D.numCrossings) {n : Fin 8} (hn : 4 ≤ n) (a : Fin 3) :
    TurnsLeft (D.node d (otherEnd (innerPieces n a) n) - D.node d n)
      (D.node d (otherEnd (innerPieces n (a + 1)) n) - D.node d n)
      (D.node d (otherEnd (innerPieces n (a + 2)) n) - D.node d n) := by
  have h4 := D.turnsLeft_node_four d
  have h5 := D.turnsLeft_node_five d
  have h6 := D.turnsLeft_node_six d
  have h7 := (D.turnsLeft_node_seven d).rotate.rotate
  obtain rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by revert n; decide
  · fin_cases a
    exacts [h4, h4.rotate, h4.rotate.rotate]
  · fin_cases a
    exacts [h5, h5.rotate, h5.rotate.rotate]
  · fin_cases a
    exacts [h6, h6.rotate, h6.rotate.rotate]
  · fin_cases a
    exacts [h7, h7.rotate, h7.rotate.rotate]

/-- Two steps along pieces at an inner point, one after the other as listed, make a clear corner if
the third piece, when it is between them on the inner side, is not in `S`. -/
theorem isClearCorner_inner {S : D.Piece → Prop} {d : Fin D.numCrossings} {n : Fin 8}
    (hn : 4 ≤ n) {k k' : Fin 8} {b b' : Bool}
    (hb : (if b then ladderTarget k else ladderSource k) = n)
    (hb' : (if b' then ladderSource k' else ladderTarget k') = n) (a : Fin 3)
    (ha : innerPieces n a = if left then k' else k)
    (hrest : innerPieces n (a + 1) = (if left then k else k') ∨
      innerPieces n (a + 2) = (if left then k else k') ∧ ¬ S (.inr (d, innerPieces n (a + 1)))) :
    D.IsClearCorner S left (.inr (d, k), b) (.inr (d, k'), b') := by
  have hne : ∀ q : Fin 8, ladderSource q ≠ ladderTarget q := by decide
  have hend : D.stepEnd (.inr (d, k), b) = D.node d n := by
    rw [← hb]
    cases b <;> rfl
  have hstart : D.stepStart (.inr (d, k'), b') = D.node d n := by
    rw [← hb']
    cases b' <;> rfl
  have hfar : D.stepStart (.inr (d, k), b) = D.node d (otherEnd k n) := by
    rw [← hb]
    cases b <;> simp [otherEnd, hne k, stepStart, pieceTail, pieceHead]
  have hfar' : D.stepEnd (.inr (d, k'), b') = D.node d (otherEnd k' n) := by
    rw [← hb']
    cases b' <;> simp [otherEnd, hne k', stepEnd, pieceTail, pieceHead]
  have hcase : ∀ (t : Fin 3), (∀ q, ladderSource q = n ∨ ladderTarget q = n →
      q = k ∨ q = k' ∨ q = innerPieces n t) → (S (.inr (d, innerPieces n t)) →
        if left then TurnsLeft (D.node d (otherEnd k' n) - D.node d n)
          (D.node d (otherEnd k n) - D.node d n)
          (D.node d (otherEnd (innerPieces n t) n) - D.node d n)
        else TurnsLeft (D.node d (otherEnd k n) - D.node d n)
          (D.node d (otherEnd k' n) - D.node d n)
          (D.node d (otherEnd (innerPieces n t) n) - D.node d n)) →
      D.IsClearCorner S left (.inr (d, k), b) (.inr (d, k'), b') := fun t ht hturn =>
    isClearCorner_node hn hend hstart (innerPieces n t) (otherEnd (innerPieces n t) n)
      (innerPieces_spec n hn t).1
      (fun q hq => by
        rcases ht q hq with e | e | e
        exacts [.inl (by rw [e]), .inr (.inl (by rw [e])), .inr (.inr e)])
      (fun hz => by rw [hfar, hfar']; exact hturn hz)
  rcases hrest with hr | ⟨hr, hS⟩
  · refine hcase (a + 2) (fun q hq => ?_) fun _ => ?_
    · rcases (innerPieces_spec n hn a).2 q hq with e | e | e <;> cases left <;>
        simp at ha hr <;> simp [e, ha, hr]
    · have := turnsLeft_innerPieces (D := D) d hn a
      cases left <;> simp at ha hr ⊢ <;> rwa [← ha, ← hr]
  · refine hcase (a + 1) (fun q hq => ?_) fun hz => absurd hz hS
    rcases (innerPieces_spec n hn a).2 q hq with e | e | e <;> cases left <;>
      simp at ha hr <;> simp [e, ha, hr]

omit [DecidableEq ι] in
/-- A piece that leaves a crossing, the run after it and the piece where that comes in. -/
theorem isChain_localRun {S : D.Piece → Prop} (hS : ∀ z, S z → D.IsValidPiece z) (left : Bool)
    {i : ι} {k : Fin 8} {l : Bool} (hl : exitSide k = some l) {b : D.Piece}
    (hb : D.IsValidPiece b) (hbe : D.pieceTail b = D.tail (D.strand (D.arcEnd (c i, l)))) :
    ((.inr (c i, k) : D.Piece) :: (D.localRun c i k ++ [b])).IsChain
      fun a b => D.IsClearCorner S left (a, true) (b, true) := by
  rw [show D.localRun c i k = D.plainRun (D.strand (c i, l)) (D.arcLength (c i, l)) by
    rw [localRun, hl], ← exitPiece_of_exitSide hl]
  exact isChain_plainRun hS hb hbe

omit [DecidableEq ι] in
/-- The steps of one local step follow each other clearly. -/
theorem isChain_localBlock {S : D.Piece → Prop} (hS : ∀ z, S z → D.IsValidPiece z) (left : Bool)
    (s : LocalStep ι) : (D.localBlock c s).IsChain (D.IsClearCorner S left) := by
  obtain ⟨i, k, b⟩ := s
  have hup : ∀ left, ((.inr (c i, k) : D.Piece) :: D.localRun c i k).IsChain
      fun a b => D.IsClearCorner S left (a, true) (b, true) := by
    intro left
    rcases hl : exitSide k with _ | l
    · simp [localRun, hl]
    · have := isChain_localRun (c := c) hS left (i := i) hl (b := D.entryPiece _)
        (fun f hf => (Sum.inr_ne_inl hf).elim) (entryPiece_ends (D.arcEnd (c i, l))).1
      rw [← List.cons_append] at this
      exact this.left_of_append
  cases b
  · have e : D.localBlock c ⟨i, k, false⟩ =
        (((.inr (c i, k) : D.Piece) :: D.localRun c i k).map (·, false)).reverse := by
      simp [localBlock, List.map_reverse]
    rw [e, List.isChain_reverse, List.isChain_map]
    exact (hup (!left)).imp fun a b hab => by simpa using hab.reverse
  · have e : D.localBlock c ⟨i, k, true⟩ =
        ((.inr (c i, k) : D.Piece) :: D.localRun c i k).map (·, true) := by
      simp [localBlock]
    rw [e, List.isChain_map]
    exact hup left

variable (hnext : ∀ s ∈ L, ∀ l, exitSide s.piece = some l →
  D.arcEnd (c s.crossing, l) = Prod.map c id (next (s.crossing, l)))

omit [DecidableEq ι] in
include hnext in
/-- A step out of a crossing and one into the crossing where the arc comes in. -/
theorem isClearCorner_corner {S : D.Piece → Prop} (hS : ∀ z, S z → D.IsValidPiece z) (left : Bool)
    {a q : LocalStep ι} (hmem : a ∈ L ∨ a.flip ∈ L) (haup : a.up = true) (hqup : q.up = true)
    (hnode : a.flip.startNode next = q.startNode next) (hlow : ¬ 4 ≤ (q.startNode next).2)
    {u u' : D.Piece × Bool} (hu : u ∈ (D.localBlock c a).getLast?)
    (hu' : u' ∈ (D.localBlock c q).head?) : D.IsClearCorner S left u u' := by
  obtain ⟨i, k, _⟩ := a
  obtain ⟨i', k', _⟩ := q
  simp only at haup hqup
  subst haup hqup
  obtain rfl : u' = ((.inr (c i', k') : D.Piece), true) := by simpa [localBlock, eq_comm] using hu'
  simp only [LocalStep.flip, startNode, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    at hnode hlow
  rcases hl : exitSide k with _ | l <;> rw [hl] at hnode <;> simp only [Prod.mk.injEq] at hnode
  · exfalso
    obtain ⟨-, hn⟩ := hnode
    rw [← hn] at hlow
    revert hlow hl
    fin_cases k <;> simp [exitSide, ladderTarget]
  have harc : D.arcEnd (c i, l) = Prod.map c id (next (i, l)) := by
    rcases hmem with hm | hm <;> exact hnext _ hm l hl
  have htail : D.pieceTail (.inr (c i', k')) = D.tail (D.strand (D.arcEnd (c i, l))) := by
    obtain ⟨hi, hn⟩ := hnode
    rcases hy : next (i, l) with ⟨j, b⟩
    rw [hy] at hi hn harc
    subst hi
    rw [harc]
    cases b <;> simp at hn <;> simp [pieceTail, ← hn] <;> rfl
  have hch := isChain_localRun (c := c) hS left (i := i) hl (b := .inr (c i', k'))
    (fun f hf => (Sum.inr_ne_inl hf).elim) htail
  rw [← List.cons_append, List.isChain_append] at hch
  have hu0 : u ∈ (((.inr (c i, k) : D.Piece) :: D.localRun c i k).map (·, true)).getLast? := by
    simpa [localBlock] using hu
  rw [List.getLast?_map] at hu0
  obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 hu0
  exact hch.2.2 z hz _ rfl

include hc h hθ hnext

open Classical in
/-- The corners of a local walk are clear. -/
theorem isClearCorner_localWalk
    (hvalid : ∀ z, g z ≠ 0 ∨ D.shiftThickness g m (D.localWalk c L) z ≠ 0 → D.IsValidPiece z)
    [NeZero (D.localWalk c L).length] (j : Fin (D.localWalk c L).length) :
    D.IsClearCorner (fun z => g z ≠ 0 ∨ D.shiftThickness g m (D.localWalk c L) z ≠ 0) left
      ((D.localWalk c L).get j) ((D.localWalk c L).get (j + 1)) := by
  set S := fun z => g z ≠ 0 ∨ D.shiftThickness g m (D.localWalk c L) z ≠ 0 with hS
  have hjoint : ∀ s ∈ L, ∀ s' ∈ L, IsClearJoint next θ L left s s' →
      ∀ u ∈ (D.localBlock c s).getLast?, ∀ u' ∈ (D.localBlock c s').head?,
        D.IsClearCorner S left u u' := by
    intro s hs s' hs' hjt u hu u' hu'
    obtain ⟨hnode, hcond⟩ := hjt
    by_cases hn : 4 ≤ (s'.startNode next).2
    · rw [if_pos hn] at hcond
      -- an inner point: both pieces lie in one ladder
      obtain ⟨i, k, b⟩ := s
      obtain ⟨i', k', b'⟩ := s'
      obtain ⟨rfl, n₁, hn₁, hu₁⟩ : u = ((.inr (c i, k) : D.Piece), b) ∧
          ∃ n, (if b then ladderTarget k else ladderSource k) = n ∧
            LocalStep.startNode next (LocalStep.flip ⟨i, k, b⟩) = (i, n) := by
        cases b
        · refine ⟨?_, _, rfl, by simp [LocalStep.flip, startNode]⟩
          simpa [localBlock, eq_comm] using hu
        · rcases hl : exitSide k with _ | l
          · refine ⟨?_, _, rfl, by simp [LocalStep.flip, startNode, hl]⟩
            simpa [localBlock, localRun, hl, eq_comm] using hu
          · exfalso
            rw [← hnode] at hn
            simp only [LocalStep.flip, startNode, Bool.not_true, Bool.false_eq_true, if_false,
              hl] at hn
            split_ifs at hn <;> exact absurd hn (by decide)
      obtain ⟨rfl, n₂, hn₂, hu₂⟩ : u' = ((.inr (c i', k') : D.Piece), b') ∧
          ∃ n, (if b' then ladderSource k' else ladderTarget k') = n ∧
            LocalStep.startNode next ⟨i', k', b'⟩ = (i', n) := by
        cases b'
        · rcases hl : exitSide k' with _ | l
          · refine ⟨?_, _, rfl, by simp [startNode, hl]⟩
            simpa [localBlock, localRun, hl, eq_comm] using hu'
          · exfalso
            simp only [startNode, Bool.false_eq_true, if_false, hl] at hn
            split_ifs at hn <;> exact absurd hn (by decide)
        · refine ⟨?_, _, rfl, by simp [startNode]⟩
          simpa [localBlock, eq_comm] using hu'
      rw [hu₁, hu₂, Prod.mk.injEq] at hnode
      obtain ⟨rfl, rfl⟩ := hnode
      rw [hu₂] at hn hcond
      simp only at hn hcond
      obtain ⟨a, ha, hrest⟩ := hcond
      refine isClearCorner_inner hn hn₁ hn₂ a ha
        (hrest.imp_right fun ⟨hr, h0, hf⟩ => ⟨hr, ?_⟩)
      rintro (hz | hz)
      · exact hz (by rw [hθ, h0])
      · exact hz (by rw [shiftThickness_local hc h hθ, h0, hf]; simp)
    · rw [if_neg hn] at hcond
      cases hb : s'.up
      · have hq : s.flip.up = true := by simp [LocalStep.flip, hcond.trans hb]
        have ha : s'.flip.up = true := by simp [LocalStep.flip, hb]
        have hu₁ : (u'.1, !u'.2) ∈ (D.localBlock c s'.flip).getLast? := by
          rw [localBlock_flip, List.getLast?_map, List.getLast?_reverse]
          exact Option.mem_map.2 ⟨u', hu', rfl⟩
        have hu₂ : (u.1, !u.2) ∈ (D.localBlock c s.flip).head? := by
          rw [localBlock_flip, List.head?_map, List.head?_reverse]
          exact Option.mem_map.2 ⟨u, hu, rfl⟩
        have := isClearCorner_corner hnext hvalid (!left) (a := s'.flip) (q := s.flip)
          (.inr (by simpa [LocalStep.flip] using hs')) ha hq
          (by simpa [LocalStep.flip] using hnode.symm) (by rw [hnode]; exact hn) hu₁ hu₂
        simpa using this.reverse
      · exact isClearCorner_corner hnext hvalid left (.inl hs) (hcond.trans hb) hb hnode hn hu hu'
  have hne : ∀ s : LocalStep ι, D.localBlock c s ≠ [] := fun s hs => by
    have : ((.inr (c s.crossing, s.piece) : D.Piece), s.up) ∈ D.localBlock c s :=
      mem_localBlock.2 ⟨rfl, .inl rfl⟩
    simp [hs] at this
  have hnil : [] ∉ L.map (D.localBlock c) := fun hm => by
    obtain ⟨s, -, hs⟩ := List.mem_map.1 hm
    exact hne s hs
  refine rel_get_of_isChain ?_ ?_ j
  · rw [localWalk, List.flatMap_def, List.isChain_flatten hnil]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
      exact isChain_localBlock hvalid left s
    · rw [List.isChain_map]
      exact List.IsChain.imp_of_mem_imp (fun s s' hs hs' hjt => hjoint s hs s' hs' hjt) h.2.2.1
  · intro u hu u' hu'
    rcases L.eq_nil_or_concat with rfl | ⟨L₀, b, hL⟩
    · simp [localWalk] at hu
    obtain ⟨a, L₁, hL'⟩ : ∃ a L₁, L = a :: L₁ :=
      List.exists_cons_of_ne_nil (by simp [hL])
    have hlast : b ∈ L.getLast? := by simp [hL]
    have hhead : a ∈ L.head? := by simp [hL']
    refine hjoint b (List.mem_of_mem_getLast? hlast) a (List.mem_of_mem_head? hhead)
      (h.2.2.2.1 b hlast a hhead) u ?_ u' ?_
    · rw [localWalk, hL] at hu
      simpa [List.getLast?_append, List.getLast?_eq_some_getLast (hne b)] using hu
    · rw [localWalk, hL'] at hu'
      simpa [List.head?_append, List.head?_eq_some_head (hne a)] using hu'

variable (hr' : ∀ d, (∀ i, c i ≠ d) → r' d = r d)
  (hloc : ∀ i k, ((θ i k : ℤ) + m * flow L i k).toNat ≠ 0 →
    D.pieceThickness r' (.inr (c i, k)) ≠ 0)

include hg hr' hloc

open Classical in
/-- The new thicknesses draw a web on the pieces of `r'`, which agrees with `r` at the other
crossings and has the pieces that are needed at those of the walk. -/
theorem isThinning_localWalk [NeZero (D.localWalk c L).length] :
    D.IsThinning r' (D.shiftThickness g m (D.localWalk c L)) := by
  have hrun : ∀ e, (∃ j, ((D.localWalk c L).get j).1 = (.inl e : D.Piece)) → D.IsPlain e := by
    rintro e ⟨j, hj⟩
    have hm := List.get_mem (D.localWalk c L) j
    generalize (D.localWalk c L).get j = u at hm hj
    obtain ⟨s, -, hu⟩ := List.mem_flatMap.1 hm
    obtain ⟨-, hu | hu⟩ := mem_localBlock.1 hu
    · exact absurd (hu.symm.trans hj) Sum.inr_ne_inl
    · obtain ⟨f, hf, hp⟩ := plain_of_mem_localRun hu
      exact Sum.inl_injective (hf.symm.trans hj) ▸ hp
  have hkeep : ∀ x, D.pieceThickness r' x = 0 →
      D.shiftThickness g m (D.localWalk c L) x = 0 := by
    intro x hx
    by_contra hne
    rcases x with e | ⟨d, k⟩
    · refine D.colour_pos e |>.ne' ?_
      rw [show D.pieceThickness r' (.inl e) = if D.IsPlain e then D.colour e else 0 from rfl] at hx
      by_cases hw : ∃ j, ((D.localWalk c L).get j).1 = (.inl e : D.Piece)
      · rwa [if_pos (hrun e hw)] at hx
      · have hg0 : g (.inl e) ≠ 0 := fun h0 => hne <| by
          simp [shiftThickness, h0, D.walkFlow_of_notMem fun j e' => hw ⟨j, e'⟩]
        rwa [if_pos (D.isPlain_of_present r fun h0 => hg0 (hg.vanish _ h0))] at hx
    · by_cases hd : ∀ i, c i ≠ d
      · rw [shiftThickness_of_ne hd] at hne
        refine hne (hg.vanish _ ?_)
        rwa [D.pieceThickness_congr (r := r) (r' := r') fun d' k' hk => ?_]
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
        rw [← hk.1, hr' d hd]
      · simp only [not_forall, not_not] at hd
        obtain ⟨i, rfl⟩ := hd
        rw [shiftThickness_local hc h hθ] at hne
        exact hloc i k hne hx
  have hvalid : ∀ x, g x ≠ 0 ∨ D.shiftThickness g m (D.localWalk c L) x ≠ 0 → D.IsValidPiece x :=
    fun x hx => hx.elim (fun h0 => D.isValidPiece_of_present fun e => h0 (hg.vanish x e))
      fun h0 => D.isValidPiece_of_present fun e => h0 (hkeep x e)
  exact D.isThinning_walk hg (fun j => (isClearCorner_localWalk hc h hθ hnext hvalid j).1)
    (shiftThickness_eq hc h hg hθ) hkeep

omit hr' hloc

/-- The step round a local walk. -/
theorem isCycleStep_localWalk [NeZero (D.localWalk c L).length]
    (hg' : D.IsThinning r' (D.shiftThickness g m (D.localWalk c L))) :
    IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') m
      (fun j => D.stepStart ((D.localWalk c L).get j)) left := by
  have hnd := nodup_localWalk (D := D) hc h
  have hinj : Function.Injective fun j => ((D.localWalk c L).get j).1 := fun a b e =>
    Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using e))
  have hflow := shiftThickness_eq hc h hg hθ
  have hvalid : ∀ x, g x ≠ 0 ∨ D.shiftThickness g m (D.localWalk c L) x ≠ 0 → D.IsValidPiece x :=
    fun x hx => hx.elim (fun h0 => D.isValidPiece_of_present fun e => h0 (hg.vanish x e))
      fun h0 => D.isValidPiece_of_present fun e => h0 (hg'.vanish x e)
  refine D.isCycleStep_walk hg hg' (fun _ => id) hvalid h.1 (fun j => ?_) hinj hflow
    (isClearCorner_localWalk hc h hθ hnext hvalid)
  have e := hflow ((D.localWalk c L).get j).1
  rw [D.walkFlow_apply hinj] at e
  have := h.1
  generalize ((D.localWalk c L).get j).1 = x at e ⊢
  generalize ((D.localWalk c L).get j).2 = b at e
  cases b <;> simp only [cond_true, cond_false] at e <;> omega

end DrawnDiagram

end GlFoam
