/-
Writhes, maxima and the normalised integral of a diagram with a ring inserted.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Value

/-!
# The normalised integral of a diagram with a ring inserted

A ring put in keeps the self-writhes and the numbers of maxima of the components, and has itself
self-writhe `0` and one maximum.  So the normalised integral is the graft of that of the diagram
by one series on two circles.

* `Kontsevich.ParenthesizedDiagram.IsRingInsertion.selfWrithe_castSucc`,
  `Kontsevich.ParenthesizedDiagram.IsRingInsertion.selfWrithe_last`: the self-writhes.
* `Kontsevich.ParenthesizedDiagram.IsRingInsertion.numMaxima_castSucc`,
  `Kontsevich.ParenthesizedDiagram.IsRingInsertion.numMaxima_last`: the numbers of maxima.
* `Kontsevich.ParenthesizedDiagram.IsRingInsertion.normalized_eq_graft`: the normalised integral.
-/

open StrandChord
open ChordDiagram (Space)
open Kontsevich.Level.Shape (ringShape ringShapes)

noncomputable section

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ}

/-- The maxima of a component at a level: one for a maximum whose strands it runs through. -/
def maxCount (D : ParenthesizedDiagram k) (c : Fin k) (r : ℕ) : Level.Shape → ℕ
  | .cap _ i => if (r + 1, i) ∈ D.walk c then 1 else 0
  | _ => 0

/-- The self-writhe as a sum over the levels with their numbers. -/
theorem selfWrithe_eq_sum_mapIdx (D : ParenthesizedDiagram k) (c : Fin k) :
    D.selfWrithe c = (D.levels.mapIdx (D.selfSign c)).sum :=
  congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)

/-- The number of maxima as a sum over the levels with their numbers. -/
theorem numMaxima_eq_sum_mapIdx (D : ParenthesizedDiagram k) (c : Fin k) :
    D.numMaxima c = (D.levels.mapIdx (D.maxCount c)).sum := by
  have key : ∀ (l : List (Fin D.levels.length)) (q : Fin D.levels.length → Bool),
      (∀ a, (if q a then 1 else 0) = D.maxCount c (a : ℕ) D.levels[a]) →
      l.countP q = (l.map fun a : Fin D.levels.length =>
        D.maxCount c (a : ℕ) D.levels[a]).sum := by
    intro l q hq
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.countP_cons, List.map_cons, List.sum_cons, ih, ← hq, add_comm]
  rw [numMaxima, key _ _ fun a => ?_]
  · exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
  · generalize D.levels[a] = s
    cases s <;> simp [maxCount]

namespace IsRingInsertion

variable {D : ParenthesizedDiagram k} {D' : ParenthesizedDiagram (k + 1)} {j p : ℕ}
  {t : FreeMagma Unit} (h : D.IsRingInsertion j t p D')
include h

/-- A sum over the levels with a ring put in. -/
theorem sum_mapIdx_levels {M : Type*} [AddCommMonoid M] (f' f : ℕ → Level.Shape → M)
    (hold : ∀ r (hr : r < D.levels.length),
      f' (if r < j then r else r + 6) D.levels[r] = f r D.levels[r]) :
    (D'.levels.mapIdx f').sum = (D.levels.mapIdx f).sum +
      ∑ a : Fin 6, f' (j + (a : ℕ)) (ringShape t p h.site.lt_leaves a) := by
  have hlt := h.site.lt_length
  have hlen : (D.levels.take j).length = j := by rw [List.length_take]; omega
  have h1 : (D.levels.take j).mapIdx f' = (D.levels.take j).mapIdx f := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_mapIdx, List.length_take] at hi
    simp only [List.getElem_mapIdx, List.getElem_take]
    have := hold i (by omega)
    rwa [if_pos (by omega)] at this
  have h2 : (ringShapes t p h.site.lt_leaves).mapIdx (fun i => f' (i + j)) =
      List.ofFn fun a : Fin 6 => f' (j + (a : ℕ)) (ringShape t p h.site.lt_leaves a) :=
    List.ext_getElem (by simp [ringShapes]) fun i _ _ => by
      simp only [ringShapes, List.getElem_mapIdx, List.getElem_ofFn]
      rw [Nat.add_comm i j]
  have h3 : (D.levels.drop j).mapIdx (fun i => f' (i + (j + 6))) =
      (D.levels.drop j).mapIdx fun i => f (i + j) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_mapIdx, List.length_drop] at hi
    simp only [List.getElem_mapIdx, List.getElem_drop]
    have := hold (j + i) (by omega)
    rw [if_neg (by omega)] at this
    rw [show i + (j + 6) = j + i + 6 by omega, show i + j = j + i by omega]
    exact this
  conv_rhs => rw [← List.take_append_drop j D.levels, List.mapIdx_append, List.sum_append, hlen]
  rw [h.levels_eq, insertLevels, List.mapIdx_append, List.mapIdx_append, List.length_append,
    hlen, h.site.length_ringShapes, List.sum_append, List.sum_append, h1, h2, h3, List.sum_ofFn]
  exact add_right_comm _ _ _

/-- A point that replaces a point of a cut is on the component of that point. -/
theorem mem_walk_castSucc_iff {x z : ℕ × ℕ} (hz : z ∈ D.insertPoint j p x) (c : Fin k) :
    z ∈ D'.walk c.castSucc ↔ x ∈ D.walk c := by
  rw [h.walk_eq]
  simp only [insertWalk, Fin.snoc_castSucc, List.mem_flatMap]
  exact ⟨fun ⟨y, hy, hzy⟩ => h.site.eq_of_mem_insertPoint hz hzy ▸ hy,
    fun hc => ⟨x, hc, hz⟩⟩

/-- A point that replaces a point of a cut is not on the ring. -/
theorem not_mem_walk_last {x z : ℕ × ℕ} (hx : x ∈ Level.cutPoints D.dirs D.levels.length)
    (hz : z ∈ D.insertPoint j p x) : z ∉ D'.walk (Fin.last k) := by
  intro hmem
  have hc := (D.componentOf_eq_iff ⟨x, hx⟩ _).1 rfl
  exact Fin.ne_of_lt (Fin.castSucc_lt_last _)
    (D'.eq_of_mem_walk ((h.mem_walk_castSucc_iff hz _).2 hc) hmem)

/-- A point of the ring is on no old component. -/
theorem not_mem_walk_castSucc {z : ℕ × ℕ}
    (hz : z ∈ (Level.Shape.ringPath p).map fun w => (j + 1 + w.1, w.2)) (c : Fin k) :
    z ∉ D'.walk c.castSucc := by
  intro hmem
  refine Fin.ne_of_lt (Fin.castSucc_lt_last c) (D'.eq_of_mem_walk hmem ?_)
  rw [h.walk_eq]
  simpa only [insertWalk, Fin.snoc_last] using hz

/-- An old crossing has the same share in the self-writhes. -/
theorem selfSign_old (c : Fin (k + 1)) {r : ℕ} (hr : r < D.levels.length) :
    D'.selfSign c (if r < j then r else r + 6) D.levels[r] =
      Fin.lastCases 0 (fun c' => D.selfSign c' r D.levels[r]) c := by
  generalize hl : D.levels[r] = l
  cases l with
  | @crossing pos t' i hi =>
    obtain ⟨-, h0, h1⟩ := D.crossing_points (j := ⟨r, hr⟩) hl
    have m : ∀ b, (r, b) ∈ Level.cutPoints D.dirs D.levels.length →
        ((if r < j then r else r + 6), b) ∈ D.insertPoint j p (r, b) := by
      intro b _
      rw [mem_insertPoint]
      by_cases hrj : r = j
      · subst hrj
        exact Or.inr ⟨rfl, 6, by omega, by simp [Level.Shape.passPlace]⟩
      · refine Or.inl ⟨hrj, ?_⟩
        unfold shiftCut
        split_ifs <;> rfl
    have u : ∀ b, D'.isUp ((if r < j then r else r + 6), b) = D.isUp (r, b) := fun b => by
      show (D'.dirs.getD (if r < j then r else r + 6) []).getD b false = _
      rw [h.dirs_eq, show (if r < j then r else r + 6) = (shiftCut j (r, b)).1 by
        unfold shiftCut; split_ifs <;> rfl]
      conv_lhs => arg 2; rw [show b = (shiftCut j (r, b)).2 by unfold shiftCut; split_ifs <;> rfl]
      exact h.site.getD_insertDirs_shiftCut
    refine Fin.lastCases ?_ (fun c => ?_) c
    · simp only [Fin.lastCases_last, selfSign, u]
      rw [if_neg fun e => h.not_mem_walk_last h0 (m i h0) e.1]
    · simp only [Fin.lastCases_castSucc, selfSign, u, h.mem_walk_castSucc_iff (m i h0),
        h.mem_walk_castSucc_iff (m (i + 1) h1)]
  | cap => refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [selfSign]
  | cup => refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [selfSign]
  | move => refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [selfSign]

/-- No crossing of a ring is a self-crossing. -/
theorem selfSign_ring (c : Fin (k + 1)) (a : Fin 6) :
    D'.selfSign c (j + (a : ℕ)) (ringShape t p h.site.lt_leaves a) = 0 := by
  have hnot : ∀ z, z ∈ D'.walk (Fin.last k) →
      z ∈ (Level.Shape.ringPath p).map fun w => (j + 1 + w.1, w.2) := fun z hz => by
    rw [h.walk_eq] at hz
    simpa only [insertWalk, Fin.snoc_last] using hz
  fin_cases a
  · simp [ringShape, selfSign]
  · simp [ringShape, selfSign]
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · simp only [ringShape, selfSign]
      refine if_neg fun e => ?_
      have := mem_map_ringPath.1 (hnot _ e.1)
      simp at this
    · simp only [ringShape, selfSign]
      refine if_neg fun e => h.not_mem_walk_castSucc ?_ c e.2
      rw [mem_map_ringPath]
      simp
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · simp only [ringShape, selfSign]
      refine if_neg fun e => ?_
      have := mem_map_ringPath.1 (hnot _ e.2)
      simp at this
    · simp only [ringShape, selfSign]
      refine if_neg fun e => h.not_mem_walk_castSucc ?_ c e.1
      rw [mem_map_ringPath]
      simp
  · simp [ringShape, selfSign]
  · simp [ringShape, selfSign]

/-- A ring put in keeps the self-writhes. -/
theorem selfWrithe_castSucc (c : Fin k) : D'.selfWrithe c.castSucc = D.selfWrithe c := by
  rw [selfWrithe_eq_sum_mapIdx, selfWrithe_eq_sum_mapIdx,
    h.sum_mapIdx_levels (D'.selfSign c.castSucc) (D.selfSign c)
      fun r hr => (h.selfSign_old _ hr).trans (Fin.lastCases_castSucc _ ..),
    Finset.sum_eq_zero fun a _ => h.selfSign_ring _ a, add_zero]

/-- The ring has self-writhe `0`. -/
theorem selfWrithe_last : D'.selfWrithe (Fin.last k) = 0 := by
  rw [selfWrithe_eq_sum_mapIdx,
    h.sum_mapIdx_levels (D'.selfSign (Fin.last k)) (fun _ _ => 0)
      fun r hr => (h.selfSign_old _ hr).trans (Fin.lastCases_last ..),
    Finset.sum_eq_zero fun a _ => h.selfSign_ring _ a, add_zero]
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp

/-- An old maximum has the same share. -/
theorem maxCount_old (c : Fin (k + 1)) {r : ℕ} (hr : r < D.levels.length) :
    D'.maxCount c (if r < j then r else r + 6) D.levels[r] =
      Fin.lastCases 0 (fun c' => D.maxCount c' r D.levels[r]) c := by
  generalize hl : D.levels[r] = l
  cases l with
  | @cap t' i hi =>
    have h0 : (r + 1, i) ∈ Level.cutPoints D.dirs D.levels.length := by
      refine D.isEnd_bottom_iff.1 ?_
      unfold Diagram.Sliced.IsEnd
      rw [Diagram.Sliced.layer_eq_of_getElem? (s := (Level.Shape.cap t' i (hi := hi)).row)
        (by simp [ParenthesizedDiagram.rows, List.getElem?_eq_getElem hr, hl]),
        Level.Shape.simpleEnds_row.2]
      have := (Level.Shape.width_cap t' i hi).2
      simp only
      omega
    have m : ((if r < j then r else r + 6) + 1, i) ∈ D.insertPoint j p (r + 1, i) := by
      rw [mem_insertPoint]
      by_cases hrj : r + 1 = j
      · exact Or.inr ⟨hrj, 0, by omega,
          by rw [if_pos (by omega)]; simp [hrj, Level.Shape.passPlace]⟩
      · refine Or.inl ⟨hrj, ?_⟩
        unfold shiftCut
        split_ifs <;> simp only [Prod.mk.injEq] <;> simp only at * <;> omega
    refine Fin.lastCases ?_ (fun c => ?_) c
    · simp only [Fin.lastCases_last, maxCount]
      rw [if_neg (h.not_mem_walk_last h0 m)]
    · simp only [Fin.lastCases_castSucc, maxCount, h.mem_walk_castSucc_iff m]
  | crossing => refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [maxCount]
  | cup => refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [maxCount]
  | move => refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [maxCount]

/-- The ring has one maximum, the others none new. -/
theorem sum_maxCount_ring (c : Fin (k + 1)) :
    ∑ a : Fin 6, D'.maxCount c (j + (a : ℕ)) (ringShape t p h.site.lt_leaves a) =
      Fin.lastCases 1 (fun _ => 0) c := by
  have hmem : ((j + 1, p + 1) : ℕ × ℕ) ∈ (Level.Shape.ringPath p).map
      fun w => (j + 1 + w.1, w.2) := mem_map_ringPath.2 (by simp)
  rw [Finset.sum_eq_single (0 : Fin 6)]
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · simp only [Fin.lastCases_last, ringShape, Matrix.cons_val_zero, maxCount]
      refine if_pos ?_
      rw [h.walk_eq]
      simpa only [insertWalk, Fin.snoc_last, Fin.val_zero, Nat.add_zero] using hmem
    · simp only [Fin.lastCases_castSucc, ringShape, Matrix.cons_val_zero, maxCount]
      exact if_neg (h.not_mem_walk_castSucc (by simpa using hmem) c)
  · intro a _ ha
    fin_cases a <;> simp [ringShape, maxCount] at ha ⊢
  · simp

/-- A ring put in keeps the numbers of maxima. -/
theorem numMaxima_castSucc (c : Fin k) : D'.numMaxima c.castSucc = D.numMaxima c := by
  rw [numMaxima_eq_sum_mapIdx, numMaxima_eq_sum_mapIdx,
    h.sum_mapIdx_levels (D'.maxCount c.castSucc) (D.maxCount c)
      fun r hr => (h.maxCount_old _ hr).trans (Fin.lastCases_castSucc _ ..),
    h.sum_maxCount_ring, Fin.lastCases_castSucc, add_zero]

/-- The ring has one maximum. -/
theorem numMaxima_last : D'.numMaxima (Fin.last k) = 1 := by
  rw [numMaxima_eq_sum_mapIdx,
    h.sum_mapIdx_levels (D'.maxCount (Fin.last k)) (fun _ _ => 0)
      fun r hr => (h.maxCount_old _ hr).trans (Fin.lastCases_last ..),
    h.sum_maxCount_ring, Fin.lastCases_last]
  rw [List.sum_eq_zero fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp, zero_add]

/-- The normalised integral is the graft by the integral of the ring round the planar unknot,
normalised along the ring alone. -/
theorem normalized_eq_graft {R : Type*} [CommRing R] [Algebra ℚ R]
    (Φ : CompletedChordAlgebra R (Fin 3)) {i : Fin k} (hi : (j, p) ∈ D.walk i) :
    D'.normalizedCombinatorialIntegral Φ =
      Space.Completed.graft i
        (Space.Completed.connectedSum 1 (Ring.inverse (humpValue Φ))
          (hopfRing.combinatorialIntegral Φ))
        (D.normalizedCombinatorialIntegral Φ) := by
  have key : ∀ (l : List (Fin k)) (G : Space.Completed R 2) (x : Space.Completed R k),
      (l.map Fin.castSucc).foldr (fun c y => Space.Completed.connectedSum c
          (Ring.inverse (humpValue Φ) ^ D'.numMaxima c) y) (Space.Completed.graft i G x) =
        Space.Completed.graft i G (l.foldr (fun c y => Space.Completed.connectedSum c
          (Ring.inverse (humpValue Φ) ^ D.numMaxima c) y) x) := by
    intro l G x
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, h.numMaxima_castSucc,
        Space.Completed.connectedSum_castSucc_graft]
  rw [normalizedCombinatorialIntegral, normalizedCombinatorialIntegral, List.finRange_succ_last,
    List.foldr_append, List.foldr_cons, List.foldr_nil, h.numMaxima_last, pow_one,
    h.combinatorialIntegral_eq Φ hi, Space.Completed.connectedSum_last_graft, key]

end IsRingInsertion

end Kontsevich.ParenthesizedDiagram

end
