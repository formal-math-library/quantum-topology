/-
The links at the centre of a fan and over a point of a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepFrame

/-!
# Stars away from the middle plane

In a triangulation that follows the right-hand rule the centre of a fan of three or more triangles
has a circle as link, and a point of a bounding plane the star over the segments at it.

* `GlFoam.circleChart`, `GlFoam.circleChart_laws`: the circle of any length.
* `GlFoam.fan_centre_link`, `GlFoam.plane_link`: the two laws at these points.
-/

namespace GlFoam

open Triangulation Fin.NatCast Fin.CommRing

/-- The chart of a circle of `n` arcs. -/
def circleChart (n : ℕ) [NeZero n] : LinkChart (Fin n) (Fin n) where
  node x := if x.2 then x.1 else x.1 + 1
  turn x := if x.2 then (x.1 - 1, false) else (x.1 + 1, true)

variable {n : ℕ} [NeZero n]

/-- A circle of three or more arcs is the link of a regular point, with two regions. -/
theorem circleChart_laws (hn : 3 ≤ n) :
    IsInteriorLink (circleChart n).graph ∧ ChartLaws (circleChart n) ∧
      ∀ x, ((circleChart n).endsWith x).card ≠ 3 := by
  classical
  have hne := fin_succ_ne hn
  have hends : ∀ i b, (circleChart n).endsWith (i, b) =
      {(i, b), (circleChart n).turn (i, b)} := by
    intro i b
    ext ⟨k, c⟩
    cases b <;> cases c <;>
      simp [LinkChart.endsWith, circleChart, eq_sub_iff_add_eq]
  have hcard : ∀ x, ((circleChart n).endsWith x).card = 2 := by
    rintro ⟨i, b⟩
    rw [hends, Finset.card_pair]
    cases b <;> simp [circleChart]
  have hsound : (circleChart n).IsSound := by
    rintro ⟨i, b⟩
    refine ⟨?_, ?_, Or.inr ⟨?_, Or.inl (hcard _)⟩⟩
    · cases b <;> simp [circleChart, LinkChart.opposite, (hne i).1, (hne i).1.symm]
    · rw [hends]
      cases b <;> simp [circleChart, Finset.pair_comm]
    · cases b <;> simp [circleChart]
  have hsurj : Function.Surjective (circleChart n).node := fun i => ⟨(i, true), rfl⟩
  have hadj : ∀ i j, (circleChart n).graph.Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
    intro i j
    rw [LinkChart.graph, SimpleGraph.fromRel_adj]
    simp only [circleChart, if_true, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨-, ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(hne i).1.symm, Or.inl ⟨i, rfl, rfl⟩⟩
      · exact ⟨(hne j).1, Or.inr ⟨j, rfl, rfl⟩⟩
  have hnb : ∀ i, ((circleChart n).graph.neighborSet i).ncard = 2 := by
    intro i
    have he : (circleChart n).graph.neighborSet i = {i + 1, i - 1} := by
      ext j
      simp [SimpleGraph.mem_neighborSet, hadj, eq_sub_iff_add_eq, eq_comm]
    rw [he, Set.ncard_pair]
    intro e
    exact (hne (i - 1)).2 (by rw [sub_add_cancel, e])
  have hbranch : branchPoints (circleChart n).graph = ∅ := by
    ext i
    simp [branchPoints, hnb]
  have hreach : ∀ (e : Set (Sym2 (Fin n))) (i : Fin n),
      (∀ a : Fin n, a ≠ i → s(a, a + 1) ∉ e) → ∀ k : ℕ, k < n →
      ((circleChart n).graph.deleteEdges e).Reachable (i + 1) (i + 1 + (k : Fin n)) := by
    intro e i he k hk
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.deleteEdges_adj, hadj]
      refine ⟨Or.inl (by push_cast; ring), ?_⟩
      rw [show i + 1 + ((k + 1 : ℕ) : Fin n) = i + 1 + (k : Fin n) + 1 by push_cast; ring]
      refine he _ fun heq => ?_
      rw [add_assoc, add_eq_left] at heq
      have hv := congrArg Fin.val heq
      rw [show (1 : Fin n) + (k : Fin n) = ((k + 1 : ℕ) : Fin n) by push_cast; exact add_comm _ _,
        Fin.val_cast_of_lt hk] at hv
      simp at hv
  have hcast : ∀ j i : Fin n, i + 1 + (((j - i - 1 : Fin n)).val : Fin n) = j := by
    intro j i
    rw [Fin.cast_val_eq_self]
    ring
  refine ⟨⟨?_, fun i => Or.inl (hnb i), ?_, Or.inl (by rw [hbranch]; simp), ?_⟩,
    ⟨hsound, hsurj, ?_⟩, fun x => by rw [hcard]; omega⟩
  · refine SimpleGraph.Connected.mk fun a b => ?_
    have key := hreach ∅ a (fun _ _ => id) _ (b - a - 1 : Fin n).isLt
    rw [SimpleGraph.deleteEdges_empty, hcast] at key
    exact (SimpleGraph.Adj.reachable ((hadj a (a + 1)).2 (Or.inl rfl))).trans key
  · intro e he
    induction e with
    | h a b =>
      rw [SimpleGraph.isBridge_iff, not_not]
      have key : ∀ i : Fin n, ((circleChart n).graph.deleteEdges {s(i, i + 1)}).Reachable
          (i + 1) i := by
        intro i
        have h1 := hreach {s(i, i + 1)} i (fun c hc hm => ?_) _ (i - i - 1 : Fin n).isLt
        · rwa [hcast] at h1
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hm) with ⟨e1, -⟩ | ⟨e1, e2⟩
        · exact hc e1
        · exact (hne i).2 (by rw [← e1, e2])
      rcases (hadj a b).1 he with rfl | rfl
      · exact (key a).symm
      · rw [Sym2.eq_swap]
        exact key b
  · rw [hbranch]
    simp
  · have hstep : ∀ i, (circleChart n).next (i, true) = (i + 1, true) ∧
        (circleChart n).next (i, false) = (i - 1, false) := fun i =>
      ⟨by simp [LinkChart.next, LinkChart.opposite, circleChart],
        by simp [LinkChart.next, LinkChart.opposite, circleChart]⟩
    let f : (circleChart n).Region → Bool := Quot.lift (fun x => x.2) fun x y hxy => by
      obtain ⟨i, b⟩ := x
      rw [show y = (circleChart n).next (i, b) from hxy]
      cases b
      · rw [(hstep i).2]
      · rw [(hstep i).1]
    have horbit : ∀ (b : Bool) (k : ℕ) (i : Fin n),
        Quot.mk (circleChart n).Step (i, b) =
          Quot.mk (circleChart n).Step (if b then i + (k : Fin n) else i - (k : Fin n), b) := by
      intro b k i
      induction k with
      | zero => cases b <;> simp
      | succ k ih =>
        rw [ih]
        refine Quot.sound (show _ = (circleChart n).next _ from ?_)
        cases b
        · simp only [Bool.false_eq_true, if_false, (hstep _).2]
          push_cast
          congr 1
          ring
        · simp only [if_true, (hstep _).1]
          push_cast
          congr 1
          ring
    have hf : Function.Bijective f := by
      refine ⟨?_, fun b => ⟨Quot.mk _ (0, b), rfl⟩⟩
      rintro ⟨i, b⟩ ⟨j, c⟩ (rfl : b = c)
      cases b
      · refine (horbit false (i - j : Fin n).val i).trans ?_
        simp [Fin.cast_val_eq_self]
      · refine (horbit true (j - i : Fin n).val i).trans ?_
        simp [Fin.cast_val_eq_self]
    rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_bool]
    simp
    omega

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {next : Fin T × Fin 3 → Fin T × Fin 3}
  {apex : Fin T × Fin 3 → (ℝ × ℝ) × ℝ}

/-- The centre of a fan has a circle as link, with compatible cyclic orders. -/
theorem fan_centre_link (hR : IsOrdered vertex apex next) (hn : 3 ≤ n) {c : (ℝ × ℝ) × ℝ}
    {f : Fin n → (ℝ × ℝ) × ℝ} (hf : Function.Injective f) (hne : ∀ i, f i ≠ c)
    {tri : Fin n → Fin T} (htri : Function.Injective tri)
    (hrange : ∀ i, Set.range (vertex (tri i)) = {c, f i, f (i + 1)})
    (hall : ∀ t, c ∈ Set.range (vertex t) → t ∈ Set.range tri) :
    IsInteriorLink (linkGraph vertex c) ∧ IsCompatibleAt vertex next c := by
  obtain ⟨hint, ⟨hsound, hsurj, hcount⟩, hthree⟩ := circleChart_laws hn
  have hchart : (circleChart n).IsChartAt vertex c f tri :=
    ⟨hsurj, hf, hne, htri, fun i => by rw [hrange]; rfl, hall⟩
  exact ⟨hchart.isInteriorLink hR.vertex_injective hint,
    hchart.isCompatibleAt_of_apex hR hsound hcount (fun _ => c)
      (fun x _ hx => absurd hx (hthree x)) fun x hx => absurd hx (hthree x)⟩

/-- A point of a bounding plane over an end point of its web has a star as link, with compatible
cyclic orders. -/
theorem plane_link_of_ordered (hR : IsOrdered vertex apex next) (Δ : PlaneWeb)
    (fan : Fin Δ.numEdges × Fin 4 → Fin T) (a b : Fin Δ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Δ.tail e ∧ b e = Δ.head e) ∨ (a e = Δ.head e ∧ b e = Δ.tail e))
    {z z' : ℝ} (hz : z ≠ z')
    (hfan : ∀ e j, ∃ r, ∀ k,
      vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (vertex t k).2 = z → t ∈ Set.range fan) {p : ℝ × ℝ}
    (hapex : ∀ s w, edge vertex s = s((p, z), w) → apex s = vertex s.1 (s.2 + 2))
    (hp : Nonempty (Δ.SegmentsAt p)) :
    IsBoundaryLink (linkGraph vertex (p, z)) ∧
      IsCompatibleAt vertex next (p, z) := by
  classical
  obtain ⟨top, side, hstar⟩ := exists_isCollarStar fan a b hab hz hfan hcover p
  have hz2 : (z + z') / 2 ≠ z := fun e => hz (by linarith)
  have key : ∀ (n : ℕ) [NeZero n] (ε : Fin n ≃ Δ.SegmentsAt p),
      Function.Surjective (planeChart n).node →
      (planeChart n).IsChartAt vertex (p, z)
        (fun x => Sum.elim (fun _ => (p, z'))
          (Sum.elim (fun i => (Δ.segmentMiddle (ε i).1, (z + z') / 2))
            fun i => (Δ.farEnd (ε i), z)) x)
        (fun x => if x.2 then top (ε x.1) else side (ε x.1)) := by
    intro n _ ε hsurj
    refine ⟨hsurj, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (u | i | i) (u' | i' | i') he <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at he
      · rfl
      · exact absurd he.2 fun e => hz (by linarith)
      · exact absurd he.2 hz.symm
      · exact absurd he.2 fun e => hz (by linarith)
      · rw [ε.injective (Subtype.ext (Δ.segmentMiddle_injective he.1))]
      · exact absurd he.2 hz2
      · exact absurd he.2 hz
      · exact absurd he.2.symm hz2
      · rw [ε.injective (Δ.farEnd_injective he.1)]
    · rintro (u | i | i) he <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at he
      · exact hz he.2.symm
      · exact hz2 he.2
      · exact Δ.farEnd_ne _ he.1
    · rintro ⟨i, s⟩ ⟨j, t⟩ he
      have hm : ∀ (i j : Fin n) (u w : Δ.SegmentsAt p → Fin T),
          (u = top ∨ u = side) → (w = top ∨ w = side) → u (ε i) = w (ε j) → i = j := by
        intro i j u w hu hw he
        have hmem : (Δ.segmentMiddle (ε i).1, (z + z') / 2) ∈
            Set.range (vertex (w (ε j))) := by
          rw [← he]
          rcases hu with rfl | rfl
          · rw [hstar.range_top]; simp
          · rw [hstar.range_side]; simp
        rcases hw with rfl | rfl
        · rw [hstar.range_top] at hmem
          rcases hmem with e | e | e
          · exact absurd (congrArg Prod.snd e) hz2
          · exact ε.injective (Subtype.ext (Δ.segmentMiddle_injective (congrArg Prod.fst e)))
          · exact absurd (congrArg Prod.snd e) hz2
        · rw [hstar.range_side] at hmem
          rcases hmem with e | e | e
          · exact absurd (congrArg Prod.snd e) hz2
          · exact ε.injective (Subtype.ext (Δ.segmentMiddle_injective (congrArg Prod.fst e)))
          · exact absurd (congrArg Prod.snd e) fun e => hz (by linarith)
      have hts : ∀ i j, top (ε i) ≠ side (ε j) := fun i j e => by
        have hmem : ((p, z') : (ℝ × ℝ) × ℝ) ∈
            Set.range (vertex (top (ε i))) := by
          rw [e, hstar.range_side]; simp
        rw [hstar.range_top] at hmem
        rcases hmem with e | e | e <;> exact absurd (congrArg Prod.snd e) fun e => hz (by linarith)
      cases s <;> cases t <;> simp only [if_true, Bool.false_eq_true, if_false] at he
      · rw [hm i j side side (Or.inr rfl) (Or.inr rfl) he]
      · exact absurd he.symm (hts j i)
      · exact absurd he (hts i j)
      · rw [hm i j top top (Or.inl rfl) (Or.inl rfl) he]
    · rintro ⟨i, _ | _⟩
      · simp [planeChart, hstar.range_side]
      · simp [planeChart, hstar.range_top]
    · intro t ht
      obtain ⟨e, he | he⟩ := hstar.exhaust t ht
      · exact ⟨(ε.symm e, true), by simp [he]⟩
      · exact ⟨(ε.symm e, false), by simp [he]⟩
  obtain ⟨⟨hb2, hs2, hn2, hc2⟩, hb3, hs3, hn3, hc3⟩ := planeChart_laws
  rcases Δ.card_segmentsAt hp with h2 | h3
  · have hchart := key 2 (Fintype.equivFinOfCardEq h2).symm hn2
    have hall : ∀ x, ((planeChart 2).endsWith x).card ≠ 3 := by decide +kernel
    exact ⟨hchart.isBoundaryLink hR.vertex_injective hb2,
      hchart.isCompatibleAt_of_apex hR hs2 hc2 _
        (fun _ t _ _ he hv => (hapex t _ he).trans hv) fun x hx => absurd hx (hall x)⟩
  · obtain ⟨ε, ho⟩ := Δ.exists_numbering h3 (d := z' - z) (sub_ne_zero.2 hz.symm) ((z + z') / 2 - z)
    have hchart := key 3 ε hn3
    refine ⟨hchart.isBoundaryLink hR.vertex_injective hb3,
      hchart.isCompatibleAt_of_apex hR hs3 hc3 _
        (fun _ t _ _ he hv => (hapex t _ he).trans hv) fun x hx => ?_⟩
    have hall : ∀ x, ((planeChart 3).endsWith x).card = 3 → ∃ i, x = ((i, false), false) := by
      decide +kernel
    obtain ⟨i, rfl⟩ := hall x hx
    have h0 : ((0, 0) : ℝ × ℝ) = p - p := by rw [sub_self]; rfl
    simp only [planeChart, LinkChart.opposite, Bool.not_false, Bool.false_eq_true, if_false,
      if_true, Sum.elim_inl, Sum.elim_inr, Prod.mk_sub_mk, ← h0]
    fin_cases i
    · exact ho
    · exact ho.rotate
    · exact ho.rotate.rotate

/-- The same in a triangulation that follows the right-hand rule. -/
theorem plane_link (hR : IsRightHanded vertex next) (Δ : PlaneWeb)
    (fan : Fin Δ.numEdges × Fin 4 → Fin T) (a b : Fin Δ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Δ.tail e ∧ b e = Δ.head e) ∨ (a e = Δ.head e ∧ b e = Δ.tail e))
    {z z' : ℝ} (hz : z ≠ z')
    (hfan : ∀ e j, ∃ r, ∀ k,
      vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (vertex t k).2 = z → t ∈ Set.range fan) {p : ℝ × ℝ}
    (hp : Nonempty (Δ.SegmentsAt p)) :
    IsBoundaryLink (linkGraph vertex (p, z)) ∧
      IsCompatibleAt vertex next (p, z) :=
  plane_link_of_ordered hR Δ fan a b hab hz hfan hcover (fun _ _ _ => rfl) hp

end GlFoam
