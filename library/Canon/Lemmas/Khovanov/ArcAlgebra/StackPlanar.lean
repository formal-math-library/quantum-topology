/-
The arcs of two stacked tangle diagram codes can be drawn in the strip.
-/
import Canon.Khovanov.ArcAlgebra.StackCode
import Canon.Lemmas.Tangle.ClosureCode
import Canon.Lemmas.Tangle.FlowPlanar
import Canon.Lemmas.Tangle.PlanarResolve

/-!
# Stacked tangle diagram codes are planar

The arcs of the code of a diagram `D₂` stacked on a diagram `D₁` are obtained by joining the
middle end points one pair after the other.  An integer flow on the stack extends to flows on the
two codes with opposite values at every middle pair.  Potentials of the two codes, shifted to
agree at one gap between middle end points, agree at all of them, and a potential is kept by
each join.  So every flow on the stack has a face potential, and the stack is planar.

## Main results

* `TangleB.PD.stackEdge_stackEdge`, `TangleB.PD.stackEdge_ne`: the arcs of the stack.
* `TangleB.PD.isPlanar_stackEdge`: the stack can be drawn in the strip.
* `TangleB.PD.out_stackEdge`: compatible orientations of the two codes orient the stack.
-/

namespace TemperleyLiebB

variable {W : Type*} [DecidableEq W]

/-- An integer function on the pairing left by joining pairs of points that changes sign along
every arc extends to one on the original pairing with opposite values at the two points of every
joined pair. -/
theorem exists_flow_foldl_joinStep (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L → ∀ c : W → ℤ,
      (∀ w, (L.foldl joinStep (σ, n)).1 w ≠ w → c ((L.foldl joinStep (σ, n)).1 w) = -c w) →
      ∃ c' : W → ℤ, (∀ w, w ∉ pairPoints L → c' w = c w) ∧
        (∀ w, σ w ≠ w → c' (σ w) = -c' w) ∧ ∀ y ∈ L, c' y.2 = -c' y.1 := by
  induction L with
  | nil =>
    intro σ n D _ _ c hc
    exact ⟨c, fun _ _ => rfl, hc, fun y hy => absurd hy List.not_mem_nil⟩
  | cons y L ih =>
    intro σ n D hP hj c hc
    obtain ⟨h1, h2, h3, h4⟩ := hj
    obtain ⟨hinv, hfix⟩ := hP
    rw [List.foldl_cons] at hc
    obtain ⟨c', hoff, hanti, hpairs⟩ := ih _ _ _ (isPairing_splice ⟨hinv, hfix⟩ h1 h2 h3) h4 c hc
    have hy : σ y.1 ≠ y.1 := fun e => h1 ((hfix _).1 e)
    have hy' : σ y.2 ≠ y.2 := fun e => h2 ((hfix _).1 e)
    have hL : ∀ w ∈ pairPoints L, w ≠ y.1 ∧ w ≠ y.2 := by
      have key : ∀ (L : List (W × W)) (S : Set W), Joinable S L → ∀ w ∈ pairPoints L, w ∉ S := by
        intro L
        induction L with
        | nil => intro S _ w hw; obtain ⟨z, hz, -⟩ := hw; exact absurd hz List.not_mem_nil
        | cons z L ih =>
          intro S hS w hw
          obtain ⟨u, hu, hwu⟩ := hw
          rcases List.mem_cons.1 hu with rfl | hu
          · rcases hwu with rfl | rfl
            · exact hS.1
            · exact hS.2.1
          · exact fun hwS => ih _ hS.2.2.2 w ⟨u, hu, hwu⟩
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hwS))
      intro w hw
      have := key L _ h4 w hw
      simp only [Set.mem_insert_iff, not_or] at this
      exact ⟨this.1, this.2.1⟩
    let d : W → ℤ := fun w =>
      if w = y.1 then (if σ y.1 = y.2 then 0 else -c' (σ y.1))
      else if w = y.2 then (if σ y.1 = y.2 then 0 else -c' (σ y.2))
      else c' w
    have hd : ∀ w, w ≠ y.1 → w ≠ y.2 → d w = c' w := fun w e e' => by simp [d, e, e']
    have hd1 : d y.1 = if σ y.1 = y.2 then 0 else -c' (σ y.1) := if_pos rfl
    have hd2 : d y.2 = if σ y.1 = y.2 then 0 else -c' (σ y.2) := by
      simp [d, Ne.symm h3]
    refine ⟨d, fun w hw => ?_, fun w hw => ?_, fun z hz => ?_⟩
    · have hw1 : w ≠ y.1 := fun e => hw ⟨y, List.mem_cons_self, Or.inl e⟩
      have hw2 : w ≠ y.2 := fun e => hw ⟨y, List.mem_cons_self, Or.inr e⟩
      rw [hd w hw1 hw2]
      exact hoff w fun ⟨z, hz, h⟩ => hw ⟨z, List.mem_cons_of_mem _ hz, h⟩
    · by_cases e12 : σ y.1 = y.2
      · have e21 : σ y.2 = y.1 := by rw [← e12, hinv]
        by_cases hw1 : w = y.1
        · subst hw1
          rw [e12, hd1, hd2, if_pos e12, if_pos e12, neg_zero]
        by_cases hw2 : w = y.2
        · subst hw2
          rw [e21, hd1, hd2, if_pos e12, if_pos e12, neg_zero]
        have n1 : σ w ≠ y.1 := fun e => hw2 (by rw [← hinv w, e, e12])
        have n2 : σ w ≠ y.2 := fun e => hw1 (by rw [← hinv w, e, e21])
        have h' := hanti w (by rw [splice_of_ne hw1 hw2 n1 n2]; exact hw)
        rw [splice_of_ne hw1 hw2 n1 n2] at h'
        rw [hd _ n1 n2, hd _ hw1 hw2, h']
      · have e21 : σ y.2 ≠ y.1 := fun e => e12 (by rw [← e, hinv])
        have hp : d (σ y.1) = c' (σ y.1) := hd _ hy e12
        have hq : d (σ y.2) = c' (σ y.2) := hd _ e21 hy'
        by_cases hw1 : w = y.1
        · subst hw1
          rw [hp, hd1, if_neg e12, neg_neg]
        by_cases hw2 : w = y.2
        · subst hw2
          rw [hq, hd2, if_neg e12, neg_neg]
        by_cases n1 : σ w = y.1
        · rw [n1, hd1, if_neg e12, show σ y.1 = w by rw [← n1, hinv], hd _ hw1 hw2]
        by_cases n2 : σ w = y.2
        · rw [n2, hd2, if_neg e12, show σ y.2 = w by rw [← n2, hinv], hd _ hw1 hw2]
        have h' := hanti w (by rw [splice_of_ne hw1 hw2 n1 n2]; exact hw)
        rw [splice_of_ne hw1 hw2 n1 n2] at h'
        rw [hd _ n1 n2, hd _ hw1 hw2, h']
    · rcases List.mem_cons.1 hz with rfl | hz
      · by_cases e12 : σ z.1 = z.2
        · rw [hd1, hd2, if_pos e12, if_pos e12, neg_zero]
        · have e21 : σ z.2 ≠ z.1 := fun e => e12 (by rw [← e, hinv])
          have hs : splice σ z.1 z.2 (σ z.1) = σ z.2 := by
            simp [splice, hy, e12, hinv]
          have hne : σ z.2 ≠ σ z.1 := fun e => h3 (by rw [← hinv z.1, ← e, hinv])
          have h' := hanti (σ z.1) (by rw [hs]; exact hne)
          rw [hs] at h'
          rw [hd1, hd2, if_neg e12, if_neg e12, h']
      · rw [hd _ (hL _ ⟨z, hz, Or.inl rfl⟩).1 (hL _ ⟨z, hz, Or.inl rfl⟩).2,
          hd _ (hL _ ⟨z, hz, Or.inr rfl⟩).1 (hL _ ⟨z, hz, Or.inr rfl⟩).2]
        exact hpairs z hz

/-- A potential of an integer function for a turn `rot` about the vertices is kept by joining
pairs of points at which it takes the same value as after the turn at the partner. -/
theorem potential_foldl_joinStep (rot : W → W) (G : W → ℚ) (c : W → ℤ) (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L →
      (∀ y ∈ L, G (rot y.1) = G y.2 ∧ G (rot y.2) = G y.1) →
      (∀ w, σ w ≠ w → G (rot (σ w)) = G w ∧ (c w : ℚ) = G w - G (σ w)) →
      ∀ w, (L.foldl joinStep (σ, n)).1 w ≠ w →
        G (rot ((L.foldl joinStep (σ, n)).1 w)) = G w ∧
          (c w : ℚ) = G w - G ((L.foldl joinStep (σ, n)).1 w) := by
  induction L with
  | nil => intro σ n D _ _ _ h w hw; exact h w hw
  | cons y L ih =>
    intro σ n D hP hj hL h
    obtain ⟨h1, h2, h3, h4⟩ := hj
    obtain ⟨hinv, hfix⟩ := hP
    rw [List.foldl_cons]
    refine ih _ _ _ (isPairing_splice ⟨hinv, hfix⟩ h1 h2 h3) h4
      (fun z hz => hL z (List.mem_cons_of_mem _ hz)) fun w hw => ?_
    obtain ⟨ha, hb⟩ := hL y List.mem_cons_self
    have hy : σ y.1 ≠ y.1 := fun e => h1 ((hfix _).1 e)
    have hy' : σ y.2 ≠ y.2 := fun e => h2 ((hfix _).1 e)
    have k1 : G (rot y.1) = G (σ y.1) ∧ G (rot (σ y.1)) = G y.1 := by
      refine ⟨?_, (h y.1 hy).1⟩
      have := (h (σ y.1) (by rw [hinv]; exact Ne.symm hy)).1
      rwa [hinv] at this
    have k2 : G (rot y.2) = G (σ y.2) ∧ G (rot (σ y.2)) = G y.2 := by
      refine ⟨?_, (h y.2 hy').1⟩
      have := (h (σ y.2) (by rw [hinv]; exact Ne.symm hy')).1
      rwa [hinv] at this
    simp only [splice] at hw ⊢
    split_ifs at hw ⊢ with e1 e2 e3
    · exact absurd rfl hw
    · have hwe : σ y.1 = w := by rw [← e2, hinv]
      have hc := (h w (by rw [e2]; rintro rfl; exact e1 (Or.inl rfl))).2
      rw [e2] at hc
      refine ⟨by rw [k2.2, ← ha, k1.1, hwe], ?_⟩
      rw [hc, ← hb, k2.1]
    · have hwe : σ y.2 = w := by rw [← e3, hinv]
      have hc := (h w (by rw [e3]; rintro rfl; exact e1 (Or.inr rfl))).2
      rw [e3] at hc
      refine ⟨by rw [k1.2, ← hb, k2.1, hwe], ?_⟩
      rw [hc, ← ha, k1.1]
    · exact h w hw

end TemperleyLiebB

namespace TangleB

open TemperleyLiebB

namespace RawPD

variable {a b : ℕ} {D : RawPD a b}

/-- The value of a face potential at the gap of the boundary before the place `k`, reading
counterclockwise from the bottom left corner. -/
def gapValue (D : RawPD a b) (g : D.Dart → ℚ) : ℕ → ℚ
  | 0 => if h : 0 < a + b then
      g (D.rotPerm (Sum.inr ((boundaryEquiv a b).symm ⟨0, h⟩))) else 0
  | k + 1 => if h : k < a + b then g (Sum.inr ((boundaryEquiv a b).symm ⟨k, h⟩)) else 0

/-- The value of a face potential at an end point is the value at the gap after it. -/
theorem gapValue_succ (g : D.Dart → ℚ) (p : Fin a ⊕ Fin b) :
    D.gapValue g (boundaryPos p + 1) = g (Sum.inr p) := by
  have h : boundaryPos p < a + b := by
    rw [← val_boundaryEquiv]
    exact (boundaryEquiv a b p).2
  rw [gapValue, dif_pos h]
  congr 2
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (val_boundaryEquiv p).symm

/-- The value at the turn after an end point is the value at the gap before it. -/
theorem gapValue_boundaryPos (g : D.Dart → ℚ) (p : Fin a ⊕ Fin b) :
    D.gapValue g (boundaryPos p) = g (D.rotPerm (Sum.inr p)) := by
  have hlt : boundaryPos p < a + b := by
    rw [← val_boundaryEquiv]
    exact (boundaryEquiv a b p).2
  rcases hk : boundaryPos p with _ | k
  · rw [gapValue, dif_pos (by omega)]
    congr 3
    rw [Equiv.symm_apply_eq]
    exact Fin.ext ((val_boundaryEquiv p).trans hk).symm
  · have e : boundaryEquiv a b p = ⟨k + 1, by omega⟩ :=
      Fin.ext ((val_boundaryEquiv p).trans hk)
    rw [gapValue, dif_pos (show k < a + b by omega), rotPerm_apply_inr, e,
      finRotate_symm_apply_succ k (by omega)]

/-- The last gap is the first one. -/
theorem gapValue_top (g : D.Dart → ℚ) : D.gapValue g (a + b) = D.gapValue g 0 := by
  rcases hn : a + b with _ | m
  · rfl
  · have h0 : 0 < a + b := by omega
    rw [gapValue, gapValue, dif_pos h0, dif_pos (show m < a + b by omega), rotPerm_apply_inr,
      Equiv.apply_symm_apply]
    congr 3
    rw [eq_comm, Equiv.symm_apply_eq]
    have key : ∀ (N : ℕ) (h0 : 0 < N) (hm : m < N), N = m + 1 →
        (⟨0, h0⟩ : Fin N) = finRotate N ⟨m, hm⟩ := by
      rintro N h0 hm rfl
      exact (finRotate_last (n := m)).symm
    exact key (a + b) h0 _ hn

/-- The values at the two sides of an end point differ by the flow. -/
theorem IsFacePotential.gapValue_step {z : D.Dart → ℤ} {g : D.Dart → ℚ}
    (hg : D.IsFacePotential z g) (p : Fin a ⊕ Fin b) :
    D.gapValue g (boundaryPos p + 1) = D.gapValue g (boundaryPos p) + (z (Sum.inr p) : ℚ) := by
  have h1 := hg.1 (D.edge (Sum.inr p))
  rw [D.edge_edge] at h1
  rw [gapValue_succ, gapValue_boundaryPos, h1, hg.2 (Sum.inr p)]
  ring

end RawPD

namespace PD

variable {a b c : ℕ} (D₂ : PD b c) (D₁ : PD a b)

/-- The darts of the two codes that are middle end points. -/
def middlePoints : Set (D₁.Dart ⊕ D₂.Dart) :=
  {w | ∃ j : Fin b, w = Sum.inl (Sum.inr (Sum.inr j)) ∨ w = Sum.inr (Sum.inr (Sum.inl j))}

/-- The pairs of middle end points that are joined. -/
theorem joinable_middle : ∀ (js : List (Fin b)), js.Nodup → ∀ A : Set (D₁.Dart ⊕ D₂.Dart),
    (∀ j ∈ js, Sum.inl (Sum.inr (Sum.inr j)) ∉ A ∧ Sum.inr (Sum.inr (Sum.inl j)) ∉ A) →
    Joinable A (js.map fun j =>
      ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
        (D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart))) := by
  intro js
  induction js with
  | nil => intro _ A _; trivial
  | cons j js ih =>
    intro hjs A hA
    refine ⟨(hA j List.mem_cons_self).1, (hA j List.mem_cons_self).2, Sum.inl_ne_inr,
      ih (List.nodup_cons.1 hjs).2 _ fun i hi => ?_⟩
    have hij : i ≠ j := fun e => (List.nodup_cons.1 hjs).1 (e ▸ hi)
    have hA' := hA i (List.mem_cons_of_mem _ hi)
    simp [Set.mem_insert_iff, hij, hA'.1, hA'.2]

/-- The points of the joined pairs are the middle end points. -/
theorem pairPoints_middle :
    pairPoints ((List.finRange b).map fun j =>
      ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
        (D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart))) = middlePoints D₂ D₁ := by
  ext w
  simp [pairPoints, middlePoints]

/-- Before joining, the arcs of the two codes pair all darts. -/
theorem isPairing_map_edge :
    IsPairing (Sum.map D₁.edge D₂.edge) (∅ : Set (D₁.Dart ⊕ D₂.Dart)) := by
  refine ⟨?_, ?_⟩
  · rintro (w | w) <;> simp [D₁.edge_edge, D₂.edge_edge]
  · rintro (w | w) <;> simp [D₁.edge_ne, D₂.edge_ne]

/-- After joining, the arcs pair the darts that are not middle end points. -/
theorem isPairing_stackJoin : IsPairing (stackJoin D₂ D₁).1 (middlePoints D₂ D₁) := by
  have h := isPairing_foldl_joinStep _ (Sum.map D₁.edge D₂.edge) (D₂.loops + D₁.loops) ∅
    (isPairing_map_edge D₂ D₁)
    (joinable_middle D₂ D₁ _ (List.nodup_finRange b) ∅ fun _ _ => ⟨id, id⟩)
  rwa [Set.empty_union, pairPoints_middle] at h

/-- A dart of the stack is not a middle end point. -/
theorem stackIncl_notMem (x : StackDart D₂ D₁) : stackIncl D₂ D₁ x ∉ middlePoints D₂ D₁ := by
  rcases x with ⟨k, i⟩ | p | p
  · induction k using Fin.addCases <;> simp [stackIncl, middlePoints]
  · simp [stackIncl, middlePoints]
  · simp [stackIncl, middlePoints]

/-- The place of a dart at a crossing of the upper code. -/
theorem stackIncl_castAdd (k : Fin D₂.numCrossings) (i : ZMod 4) :
    stackIncl D₂ D₁ (Sum.inl (Fin.castAdd D₁.numCrossings k, i)) = Sum.inr (Sum.inl (k, i)) := by
  simp [stackIncl]

/-- The place of a dart at a crossing of the lower code. -/
theorem stackIncl_natAdd (k : Fin D₁.numCrossings) (i : ZMod 4) :
    stackIncl D₂ D₁ (Sum.inl (Fin.natAdd D₂.numCrossings k, i)) = Sum.inl (Sum.inl (k, i)) := by
  simp [stackIncl]

/-- A dart of the stack is found back from its place in the two codes. -/
theorem stackProj_stackIncl (d x : StackDart D₂ D₁) :
    stackProj D₂ D₁ d (stackIncl D₂ D₁ x) = x := by
  rcases x with ⟨k, i⟩ | p | p
  · induction k using Fin.addCases <;> simp [stackIncl, stackProj]
  · rfl
  · rfl

/-- A dart of the two codes that is no middle end point is a dart of the stack. -/
theorem stackIncl_stackProj (d : StackDart D₂ D₁) {w : D₁.Dart ⊕ D₂.Dart}
    (hw : w ∉ middlePoints D₂ D₁) : stackIncl D₂ D₁ (stackProj D₂ D₁ d w) = w := by
  rcases w with (x | i | j) | (x | i | j)
  · simp [stackIncl, stackProj]
  · rfl
  · exact absurd ⟨j, Or.inl rfl⟩ hw
  · simp [stackIncl, stackProj]
  · exact absurd ⟨i, Or.inr rfl⟩ hw
  · rfl

/-- The arc at a dart of the stack, in the two codes. -/
theorem stackIncl_stackEdge (x : StackDart D₂ D₁) :
    stackIncl D₂ D₁ (stackEdge D₂ D₁ x) = (stackJoin D₂ D₁).1 (stackIncl D₂ D₁ x) := by
  refine stackIncl_stackProj D₂ D₁ x fun hmem => ?_
  obtain ⟨hinv, hfix⟩ := isPairing_stackJoin D₂ D₁
  have h := (hfix _).2 hmem
  rw [hinv] at h
  exact stackIncl_notMem D₂ D₁ x (h ▸ hmem)

/-- Following an arc of the stack twice leads back. -/
theorem stackEdge_stackEdge (x : StackDart D₂ D₁) :
    stackEdge D₂ D₁ (stackEdge D₂ D₁ x) = x := by
  rw [← stackProj_stackIncl D₂ D₁ x (stackEdge D₂ D₁ (stackEdge D₂ D₁ x)), stackIncl_stackEdge,
    stackIncl_stackEdge, (isPairing_stackJoin D₂ D₁).1, stackProj_stackIncl]

/-- The two ends of an arc of the stack are different. -/
theorem stackEdge_ne (x : StackDart D₂ D₁) : stackEdge D₂ D₁ x ≠ x := by
  intro h
  have h1 := stackIncl_stackEdge D₂ D₁ x
  rw [h] at h1
  exact stackIncl_notMem D₂ D₁ x (((isPairing_stackJoin D₂ D₁).2 _).1 h1.symm)

/-- Compatible orientations of two codes, opposite at the two ends of every middle pair, give
opposite directions at the two ends of every arc of the stack. -/
theorem out_stackEdge (o₂ : D₂.Orientation) (o₁ : D₁.Orientation)
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)))
    (x : StackDart D₂ D₁) :
    Sum.elim o₁.out o₂.out (stackIncl D₂ D₁ (stackEdge D₂ D₁ x)) =
      !Sum.elim o₁.out o₂.out (stackIncl D₂ D₁ x) := by
  rw [stackIncl_stackEdge]
  refine foldl_joinStep_anti (c := Sum.elim o₁.out o₂.out) _ (Sum.map D₁.edge D₂.edge)
    (D₂.loops + D₁.loops) ∅ (isPairing_map_edge D₂ D₁)
    (joinable_middle D₂ D₁ _ (List.nodup_finRange b) ∅ fun _ _ => ⟨id, id⟩) ?_ ?_ _ ?_
  · rintro (w | w) _
    · exact o₁.out_edge w
    · exact o₂.out_edge w
  · intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact h j
  · exact fun e => stackIncl_notMem D₂ D₁ x (((isPairing_stackJoin D₂ D₁).2 _).1 e)

/-- **Stacked diagrams can be drawn in the strip.** -/
theorem isPlanar_stackEdge : IsPlanar (stackEdge D₂ D₁) := by
  let R : RawPD a c := ⟨D₂.numCrossings + D₁.numCrossings, stackEdge D₂ D₁,
    stackEdge_stackEdge D₂ D₁, stackEdge_ne D₂ D₁, stackOddOver D₂ D₁, stackLoops D₂ D₁⟩
  refine R.isPlanar_iff.1 (R.isPlanar_of_forall_isFacePotential fun z hz => ?_)
  have hP := isPairing_stackJoin D₂ D₁
  set L := (List.finRange b).map fun j =>
    ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
      (D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart)) with hL
  have hjoin : Joinable (∅ : Set (D₁.Dart ⊕ D₂.Dart)) L :=
    joinable_middle D₂ D₁ _ (List.nodup_finRange b) ∅ fun _ _ => ⟨id, id⟩
  -- the flow on the two codes
  classical
  obtain ⟨z', hz', hanti, hmid⟩ := exists_flow_foldl_joinStep L (Sum.map D₁.edge D₂.edge)
    (D₂.loops + D₁.loops) ∅ (isPairing_map_edge D₂ D₁) hjoin
    (fun w => if h : w ∈ middlePoints D₂ D₁ then 0 else
      if hx : ∃ x, stackIncl D₂ D₁ x = w then z hx.choose else 0) (by
      intro w hw
      have hwm : w ∉ middlePoints D₂ D₁ := fun e => hw ((hP.2 w).2 e)
      have hwm' : (stackJoin D₂ D₁).1 w ∉ middlePoints D₂ D₁ := fun e => by
        have h := (hP.2 _).2 e
        rw [hP.1] at h
        exact hw h.symm
      change (if h : (stackJoin D₂ D₁).1 w ∈ middlePoints D₂ D₁ then (0 : ℤ) else _) = _
      rw [dif_neg hwm', dif_neg hwm]
      rcases isEmpty_or_nonempty (StackDart D₂ D₁) with hemp | ⟨⟨d⟩⟩
      · rw [dif_neg fun ⟨x, _⟩ => hemp.false x, dif_neg fun ⟨x, _⟩ => hemp.false x, neg_zero]
      · have hx : ∃ x, stackIncl D₂ D₁ x = w := ⟨_, stackIncl_stackProj D₂ D₁ d hwm⟩
        have hy : ∃ x, stackIncl D₂ D₁ x = (stackJoin D₂ D₁).1 w :=
          ⟨_, stackIncl_stackProj D₂ D₁ d hwm'⟩
        rw [dif_pos hx]
        refine (dif_pos hy).trans ?_
        have e : hy.choose = R.edge hx.choose := by
          rw [← stackProj_stackIncl D₂ D₁ d hy.choose, hy.choose_spec,
            ← stackProj_stackIncl D₂ D₁ d (R.edge hx.choose)]
          exact congrArg (stackProj D₂ D₁ d)
            ((congrArg (stackJoin D₂ D₁).1 hx.choose_spec.symm).trans
              (stackIncl_stackEdge D₂ D₁ hx.choose).symm)
        exact (congrArg z e).trans (hz.1 _))
  have hval : ∀ x : R.Dart, z' (stackIncl D₂ D₁ x) = z x := by
    intro x
    rw [hz' _ (by rw [hL, pairPoints_middle]; exact stackIncl_notMem D₂ D₁ x),
      dif_neg (stackIncl_notMem D₂ D₁ x)]
    have hx : ∃ y, stackIncl D₂ D₁ y = stackIncl D₂ D₁ x := ⟨x, rfl⟩
    rw [dif_pos hx]
    congr 1
    rw [← stackProj_stackIncl D₂ D₁ x hx.choose, hx.choose_spec, stackProj_stackIncl]
  have hflow₁ : D₁.toRaw.IsFlow fun d => z' (Sum.inl d) := by
    refine ⟨fun d => hanti (Sum.inl d) fun e => D₁.edge_ne d (Sum.inl_injective e), fun k => ?_⟩
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hz.2 (Fin.natAdd D₂.numCrossings k))
    rw [← hval]
    exact congrArg z' (stackIncl_natAdd D₂ D₁ k i).symm
  have hflow₂ : D₂.toRaw.IsFlow fun d => z' (Sum.inr d) := by
    refine ⟨fun d => hanti (Sum.inr d) fun e => D₂.edge_ne d (Sum.inr_injective e), fun k => ?_⟩
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hz.2 (Fin.castAdd D₁.numCrossings k))
    rw [← hval]
    exact congrArg z' (stackIncl_castAdd D₂ D₁ k i).symm
  obtain ⟨g₁, hg₁⟩ := D₁.isPlanar_toRaw.exists_isFacePotential hflow₁
  obtain ⟨g₂, hg₂⟩ := D₂.isPlanar_toRaw.exists_isFacePotential hflow₂
  set H₁ := D₁.toRaw.gapValue g₁ with hH₁
  set H₂ := D₂.toRaw.gapValue g₂ with hH₂
  set C := H₂ 0 - H₁ 0 with hC
  -- the gaps between middle end points
  have hgap : ∀ j, j ≤ b → H₁ (a + (b - j)) = H₂ j - C := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hC, hH₁, Nat.sub_zero, RawPD.gapValue_top]
      ring
    | succ j ih =>
      intro hj
      have s1 : H₁ (a + (b - 1 - j) + 1) = H₁ (a + (b - 1 - j)) +
          (z' (Sum.inl (Sum.inr (Sum.inr ⟨j, hj⟩))) : ℚ) :=
        hg₁.gapValue_step (Sum.inr ⟨j, hj⟩)
      have s2 : H₂ (j + 1) = H₂ j + (z' (Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩))) : ℚ) :=
        hg₂.gapValue_step (Sum.inl ⟨j, hj⟩)
      have e : (z' (Sum.inr (Sum.inr (Sum.inl ⟨j, hj⟩))) : ℚ) =
          -(z' (Sum.inl (Sum.inr (Sum.inr ⟨j, hj⟩))) : ℚ) := by
        exact_mod_cast hmid _ (List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩)
      rw [show a + (b - 1 - j) + 1 = a + (b - j) by omega, ih (by omega)] at s1
      rw [e] at s2
      rw [show a + (b - (j + 1)) = a + (b - 1 - j) by omega]
      linarith
  let G : D₁.Dart ⊕ D₂.Dart → ℚ := Sum.elim g₁ fun d => g₂ d - C
  let rot : D₁.Dart ⊕ D₂.Dart → D₁.Dart ⊕ D₂.Dart :=
    Sum.map D₁.toRaw.rotPerm D₂.toRaw.rotPerm
  have hjoined := potential_foldl_joinStep rot G z' L (Sum.map D₁.edge D₂.edge)
    (D₂.loops + D₁.loops) ∅ (isPairing_map_edge D₂ D₁) hjoin (fun y hy => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      refine ⟨?_, ?_⟩
      · show g₁ (D₁.toRaw.rotPerm (Sum.inr (Sum.inr j))) = g₂ (Sum.inr (Sum.inl j)) - C
        have h₁ : H₁ (a + (b - 1 - (j : ℕ))) = g₁ (D₁.toRaw.rotPerm (Sum.inr (Sum.inr j))) :=
          RawPD.gapValue_boundaryPos (D := D₁.toRaw) g₁ (Sum.inr j)
        have h₂ : H₂ ((j : ℕ) + 1) = g₂ (Sum.inr (Sum.inl j)) :=
          RawPD.gapValue_succ (D := D₂.toRaw) g₂ (Sum.inl j)
        have k := hgap ((j : ℕ) + 1) j.isLt
        rw [show a + (b - ((j : ℕ) + 1)) = a + (b - 1 - (j : ℕ)) by omega] at k
        exact h₁.symm.trans (k.trans (congrArg (· - C) h₂))
      · show g₂ (D₂.toRaw.rotPerm (Sum.inr (Sum.inl j))) - C = g₁ (Sum.inr (Sum.inr j))
        have h₁ : H₁ (a + (b - 1 - (j : ℕ)) + 1) = g₁ (Sum.inr (Sum.inr j)) :=
          RawPD.gapValue_succ (D := D₁.toRaw) g₁ (Sum.inr j)
        have h₂ : H₂ (j : ℕ) = g₂ (D₂.toRaw.rotPerm (Sum.inr (Sum.inl j))) :=
          RawPD.gapValue_boundaryPos (D := D₂.toRaw) g₂ (Sum.inl j)
        rw [show a + (b - 1 - (j : ℕ)) + 1 = a + (b - (j : ℕ)) by omega,
          hgap (j : ℕ) j.isLt.le] at h₁
        exact (congrArg (· - C) h₂).symm.trans h₁)
    (fun w _ => by
      rcases w with d | d
      · exact ⟨hg₁.1 d, hg₁.2 d⟩
      · refine ⟨congrArg (· - C) (hg₂.1 d), ?_⟩
        show (z' (Sum.inr d) : ℚ) = (g₂ d - C) - (g₂ (D₂.edge d) - C)
        rw [hg₂.2 d]
        show g₂ d - g₂ (D₂.edge d) = _
        ring)
  -- the gaps of the boundary of the stack
  let S : ℕ → ℚ := fun k => if k ≤ a then H₁ k else H₂ (b + (k - a)) - C
  have hSa : H₁ a = H₂ b - C := by simpa using hgap b le_rfl
  have hStop : ∀ k, a ≤ k → S k = H₂ (b + (k - a)) - C := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk'
    · simp [S, hSa]
    · simp [S, Nat.not_le.2 hk']
  have hout : ∀ p : Fin a ⊕ Fin c, G (stackIncl D₂ D₁ (Sum.inr p)) = S (boundaryPos p + 1) ∧
      G (rot (stackIncl D₂ D₁ (Sum.inr p))) = S (boundaryPos p) := by
    rintro (i | j)
    · simp only [boundaryPos, S]
      rw [if_pos (show (i : ℕ) + 1 ≤ a by omega), if_pos (show (i : ℕ) ≤ a by omega)]
      exact ⟨(RawPD.gapValue_succ (D := D₁.toRaw) g₁ (Sum.inl i)).symm,
        (RawPD.gapValue_boundaryPos (D := D₁.toRaw) g₁ (Sum.inl i)).symm⟩
    · simp only [boundaryPos]
      rw [hStop _ (by omega), hStop _ (by omega)]
      have e1 : b + (a + (c - 1 - (j : ℕ)) + 1 - a) = b + (c - 1 - (j : ℕ)) + 1 := by omega
      have e2 : b + (a + (c - 1 - (j : ℕ)) - a) = b + (c - 1 - (j : ℕ)) := by omega
      rw [e1, e2]
      exact ⟨congrArg (· - C) (RawPD.gapValue_succ (D := D₂.toRaw) g₂ (Sum.inr j)).symm,
        congrArg (· - C) (RawPD.gapValue_boundaryPos (D := D₂.toRaw) g₂ (Sum.inr j)).symm⟩
  have hrot : ∀ x : R.Dart, G (stackIncl D₂ D₁ (R.rotPerm x)) =
      G (rot (stackIncl D₂ D₁ x)) := by
    rintro (⟨k, i⟩ | p)
    · induction k using Fin.addCases with
      | left k =>
        exact (congrArg G (stackIncl_castAdd D₂ D₁ k (finRotate 4 i))).trans
          (congrArg (fun w => G (rot w)) (stackIncl_castAdd D₂ D₁ k i)).symm
      | right k =>
        exact (congrArg G (stackIncl_natAdd D₂ D₁ k (finRotate 4 i))).trans
          (congrArg (fun w => G (rot w)) (stackIncl_natAdd D₂ D₁ k i)).symm
    · rw [(hout p).2, RawPD.rotPerm_apply_inr]
      set q := (RawPD.boundaryEquiv a c).symm
        ((finRotate (a + c)).symm (RawPD.boundaryEquiv a c p)) with hq
      rw [(hout q).1]
      rcases hk : boundaryPos p with _ | k
      · have hn : 0 < a + c := by
          have := (RawPD.boundaryEquiv a c p).isLt
          omega
        have hq' : boundaryPos q = a + c - 1 := by
          rw [hq, ← RawPD.val_boundaryEquiv, Equiv.apply_symm_apply]
          have h0 : ((RawPD.boundaryEquiv a c p : Fin (a + c)) : ℕ) = 0 :=
            (RawPD.val_boundaryEquiv p).trans hk
          revert h0
          generalize RawPD.boundaryEquiv a c p = u
          revert hn
          generalize hN : a + c = N at u ⊢
          intro hn h0
          obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
          have hv : (finRotate (M + 1)).symm u = Fin.last M := by
            rw [Equiv.symm_apply_eq, finRotate_last]
            exact Fin.ext h0
          simp [hv]
        rw [hq', show a + c - 1 + 1 = a + c by omega, hStop _ (by omega),
          show b + (a + c - a) = b + c by omega, hH₂, RawPD.gapValue_top, hC]
        simp [S, hH₂]
      · have e : RawPD.boundaryEquiv a c p = ⟨k + 1, hk ▸ (RawPD.val_boundaryEquiv p) ▸
            (RawPD.boundaryEquiv a c p).isLt⟩ :=
          Fin.ext ((RawPD.val_boundaryEquiv p).trans hk)
        have hq' : boundaryPos q = k := by
          rw [hq, ← RawPD.val_boundaryEquiv, Equiv.apply_symm_apply, e,
            finRotate_symm_apply_succ]
        rw [hq']
  refine ⟨fun x => G (stackIncl D₂ D₁ x), fun x => ?_, fun x => ?_⟩
  · have h := (hjoined (stackIncl D₂ D₁ x)
      (fun e => stackIncl_notMem D₂ D₁ x ((hP.2 _).1 e))).1
    show G (stackIncl D₂ D₁ (R.rotPerm (stackEdge D₂ D₁ x))) = G (stackIncl D₂ D₁ x)
    rw [hrot, stackIncl_stackEdge]
    exact h
  · have h := (hjoined (stackIncl D₂ D₁ x)
      (fun e => stackIncl_notMem D₂ D₁ x ((hP.2 _).1 e))).2
    show (z x : ℚ) = G (stackIncl D₂ D₁ x) - G (stackIncl D₂ D₁ (stackEdge D₂ D₁ x))
    rw [stackIncl_stackEdge, ← hval]
    exact h

end PD

end TangleB
