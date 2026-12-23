/-
The cyclic order of the vertices of a triangulation of the circle.
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleAngle
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CechFamilies
import Canon.Lemmas.Triangulation.CircleEdge

/-!
# The cyclic order of a triangulated circle

Every triangulation of the circle `ℝ / ℤ` is a polygon: its vertices, in the order of their
angles in `[0, 1)`, are joined by edges to their successors, the open star of such an edge is
the open arc between its two vertices, and there are no other faces of positive dimension.

* `Gauge.exists_strictMono_angles`: the vertices in the order of their angles.
* `Gauge.exists_cyclic_order`: the edges, for each vertex an angle at which the circle is cut
  open over its open star, and the changes of the angles over the edges, which add up to one
  turn.
-/

namespace Gauge

open Manifold IsReidemeisterTorsion AbstractSimplicialComplex

open scoped Manifold ContDiff Topology

section Fin

/-- The successor of `i` in the cyclic order of `Fin N` is `i + 1`, or `0` for the last one. -/
theorem coe_finRotate_eq_or {N : ℕ} (i : Fin N) :
    ((finRotate N i : ℕ) = i + 1 ∧ (i : ℕ) + 1 < N) ∨
      ((finRotate N i : ℕ) = 0 ∧ (i : ℕ) + 1 = N) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := i.2; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    exact Or.inr ⟨rfl, by simp⟩
  · have h' : (i : ℕ) ≠ m := fun e => h (Fin.ext e)
    exact Or.inl ⟨rfl, by have := i.2; omega⟩

/-- The wrap of the cyclic order at `i`: `1` if `i` is the last one, and `0` otherwise. -/
noncomputable def finWrap {N : ℕ} (i : Fin N) : ℝ :=
  if (i : ℕ) + 1 = N then 1 else 0

/-- The wraps add up to `1`. -/
theorem sum_finWrap {N : ℕ} (hN : 0 < N) : ∑ i : Fin N, finWrap i = 1 := by
  have h : ∀ i : Fin N, finWrap i = if i = (⟨N - 1, by omega⟩ : Fin N) then 1 else 0 := fun i => by
    unfold finWrap
    simp only [Fin.ext_iff]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

variable {N : ℕ} {τ : Fin N → ℝ}

/-- For angles in increasing order in `[0, 1)`, the next angle, one turn further at the wrap, is
larger. -/
theorem lt_nextAngle (hmono : StrictMono τ) (hτ : ∀ i, τ i ∈ Set.Ico (0 : ℝ) 1) (i : Fin N) :
    τ i < τ (finRotate N i) + finWrap i := by
  unfold finWrap
  rcases coe_finRotate_eq_or i with ⟨e, h⟩ | ⟨-, h⟩
  · rw [if_neg (by omega), add_zero]
    exact hmono (show (i : ℕ) < _ by omega)
  · rw [if_pos h]
    linarith [(hτ i).2, (hτ (finRotate N i)).1]

/-- If `i < j`, the angle after that of `i` is at most that of `j`. -/
theorem nextAngle_le_of_lt (hmono : StrictMono τ) {i j : Fin N} (hij : i < j) :
    τ (finRotate N i) + finWrap i ≤ τ j := by
  have hij' : (i : ℕ) < j := hij
  have := j.2
  unfold finWrap
  rcases coe_finRotate_eq_or i with ⟨e, h⟩ | ⟨-, h⟩
  · rw [if_neg (by omega), add_zero]
    exact hmono.monotone (show (finRotate N i : ℕ) ≤ _ by omega)
  · omega

/-- Every next angle is at most one turn after the first angle. -/
theorem nextAngle_le_first (hτ : ∀ i, τ i ∈ Set.Ico (0 : ℝ) 1)
    (i : Fin N) (hN : 0 < N) : τ (finRotate N i) + finWrap i ≤ τ ⟨0, hN⟩ + 1 := by
  unfold finWrap
  rcases coe_finRotate_eq_or i with ⟨e, h⟩ | ⟨e, h⟩
  · rw [if_neg (by omega)]
    linarith [(hτ (finRotate N i)).2, (hτ ⟨0, hN⟩).1]
  · rw [if_pos h, show finRotate N i = ⟨0, hN⟩ from Fin.ext e]

/-- With at least two angles, two consecutive steps make at most one turn. -/
theorem nextAngle_next_le (hmono : StrictMono τ) (hτ : ∀ i, τ i ∈ Set.Ico (0 : ℝ) 1)
    (hN : 2 ≤ N) (i : Fin N) :
    τ (finRotate N (finRotate N i)) + finWrap (finRotate N i) + finWrap i ≤ τ i + 1 := by
  unfold finWrap
  rcases coe_finRotate_eq_or i with ⟨e, h⟩ | ⟨e, h⟩ <;>
    rcases coe_finRotate_eq_or (finRotate N i) with ⟨e', h'⟩ | ⟨e', h'⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    linarith [(hτ (finRotate N (finRotate N i))).2, (hτ i).1]
  · rw [if_pos h', if_neg (by omega)]
    have hle : τ (finRotate N (finRotate N i)) ≤ τ i :=
      hmono.monotone (show (_ : ℕ) ≤ (i : ℕ) by omega)
    linarith
  · rw [if_neg (by omega), if_pos h]
    have hle : τ (finRotate N (finRotate N i)) ≤ τ i :=
      hmono.monotone (show (_ : ℕ) ≤ (i : ℕ) by omega)
    linarith
  · omega

/-- No angle lies strictly between an angle and the next one, modulo whole turns. -/
theorem ne_add_intCast_of_mem_arc (hmono : StrictMono τ) (hτ : ∀ i, τ i ∈ Set.Ico (0 : ℝ) 1)
    {i j : Fin N} {θ : ℝ} (hθ : θ ∈ Set.Ioo (τ i) (τ (finRotate N i) + finWrap i)) (n : ℤ) :
    θ ≠ τ j + n := by
  intro h
  have hN : 0 < N := i.pos
  have h1 : τ ⟨0, hN⟩ ≤ τ i := hmono.monotone (Nat.zero_le _ : (0 : ℕ) ≤ i)
  have h2 := nextAngle_le_first hτ i hN
  have h3 : τ ⟨0, hN⟩ ≤ τ j := hmono.monotone (Nat.zero_le _ : (0 : ℕ) ≤ j)
  have a1 : (-1 : ℝ) < n := by linarith [hθ.1, (hτ i).1, (hτ j).2]
  have a2 : (n : ℝ) < 1 := by linarith [hθ.2]
  have a1' : -1 < n := by exact_mod_cast a1
  have a2' : n < 1 := by exact_mod_cast a2
  obtain rfl : n = 0 := by omega
  simp only [Int.cast_zero, add_zero] at h
  subst h
  have hij : i < j := hmono.lt_iff_lt.1 hθ.1
  linarith [hθ.2, nextAngle_le_of_lt hmono hij]

/-- Two arcs between consecutive angles with a common point are the same. -/
theorem arc_eq_of_mem (hmono : StrictMono τ) {i j : Fin N} {θ : ℝ}
    (hi : θ ∈ Set.Ioo (τ i) (τ (finRotate N i) + finWrap i))
    (hj : θ ∈ Set.Ioo (τ j) (τ (finRotate N j) + finWrap j)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · linarith [nextAngle_le_of_lt hmono h, hi.2, hj.1]
  · exact h
  · linarith [nextAngle_le_of_lt hmono h, hj.2, hi.1]

/-- A number of the turn after the first angle that is no angle lies strictly between an angle
and the next one. -/
theorem exists_mem_arc (hmono : StrictMono τ) (hN : 0 < N) {θ : ℝ}
    (h0 : τ ⟨0, hN⟩ < θ) (h1 : θ < τ ⟨0, hN⟩ + 1) (hne : ∀ j, θ ≠ τ j) :
    ∃ i, θ ∈ Set.Ioo (τ i) (τ (finRotate N i) + finWrap i) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => τ j < θ) τ
    ⟨⟨0, hN⟩, by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
  refine ⟨i, hi, ?_⟩
  unfold finWrap
  rcases coe_finRotate_eq_or i with ⟨e, h⟩ | ⟨e, h⟩
  · rw [if_neg (by omega), add_zero]
    by_contra hcon
    have h2 := hmax _ (lt_of_le_of_ne (not_lt.1 hcon) fun h => hne _ h.symm)
    exact absurd h2 (not_le.2 (hmono (show (i : ℕ) < _ by omega)))
  · rw [if_pos h, show finRotate N i = ⟨0, hN⟩ from Fin.ext e]
    exact h1

end Fin

section Circle

variable (T : TriangulationB (FlatTorus 1))

/-- A triangulation of the circle has vertices and edges only. -/
theorem card_le_two_of_mem_faces_flatTorus {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) :
    s.card ≤ 2 :=
  UnitAddCircle.card_le_two_of_mem_faces
    (.ofHomeomorph T.complex (T.toHomeomorph.trans UnitAddCircle.toFlatTorus.symm)) (s := s)
    (mem_faces.1 hs)

/-- The vertices of a triangulation of the circle in the order of their angles. -/
theorem exists_strictMono_angles : 0 < T.numVertices ∧
    ∃ (σ : Equiv.Perm (Fin T.numVertices)) (τ : Fin T.numVertices → ℝ),
      StrictMono τ ∧ (∀ i, τ i ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ i, T.toHomeomorph (T.complex.vertex (σ i)) = FlatTorus.angle (τ i) := by
  obtain ⟨v, -⟩ := exists_mem_openStar_singleton T (FlatTorus.angle 0)
  refine ⟨v.pos, ?_⟩
  set a : Fin T.numVertices → ℝ :=
    fun w => circleLift 0 (T.toHomeomorph (T.complex.vertex w)) with ha
  have hinj : Function.Injective a := by
    intro w w' h
    have h1 : T.complex.vertex w = T.complex.vertex w' := T.toHomeomorph.injective (by
      rw [← angle_circleLift 0 (T.toHomeomorph (T.complex.vertex w)),
        ← angle_circleLift 0 (T.toHomeomorph (T.complex.vertex w'))]
      exact congrArg FlatTorus.angle h)
    by_contra hne
    have h2 := congrArg (fun y : T.complex.stdRealization => y.1 w) h1
    simp only [coe_vertex, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
    exact one_ne_zero h2
  refine ⟨Tuple.sort a, a ∘ Tuple.sort a, ?_, fun i => ?_, fun i => (angle_circleLift 0 _).symm⟩
  · exact (Tuple.monotone_sort a).strictMono_of_injective (hinj.comp (Tuple.sort a).injective)
  · simp only [ha, Function.comp, circleLift, zero_add]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The only vertex in the open star of a vertex is the vertex itself, and no vertex lies in
the open star of an edge. -/
theorem eq_singleton_of_vertex_mem_openStarB {s : Finset (Fin T.numVertices)} (hs : s.Nonempty)
    {w : Fin T.numVertices} (h : T.toHomeomorph (T.complex.vertex w) ∈ openStarB T s) :
    s = {w} := by
  obtain ⟨y, hy, hyw⟩ := h
  obtain rfl := T.toHomeomorph.injective hyw
  refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hs, fun v hv => ?_⟩
  by_contra hne
  exact hy v hv (by rw [coe_vertex, Pi.single_eq_of_ne hne])

/-- A point of the circle that is no vertex lies in the open star of an edge. -/
theorem exists_edge_of_forall_ne {q : FlatTorus 1}
    (hq : ∀ w, q ≠ T.toHomeomorph (T.complex.vertex w)) :
    ∃ s ∈ faces T, s.card = 2 ∧ q ∈ openStarB T s := by
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective q
  obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.1 y.2
  set s := Finset.univ.filter (fun v => y.1 v ≠ 0) with hs
  have hsum : ∑ v ∈ s, y.1 v = 1 := by
    rw [hs, Finset.sum_filter_ne_zero]
    exact hy.1.2
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hmem : T.toHomeomorph y ∈ openStarB T s :=
    ⟨y, fun v hv => by simpa [hs] using hv, rfl⟩
  have hsf := mem_faces_of_mem_openStarB hsne hmem
  have hle := card_le_two_of_mem_faces_flatTorus T hsf
  have h1 : s.card ≠ 1 := by
    intro h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
    refine hq w (congrArg _ (Subtype.ext ?_))
    rw [coe_vertex]
    funext v
    rw [Pi.single_apply]
    split_ifs with hv
    · subst hv
      rw [hw, Finset.sum_singleton] at hsum
      exact hsum
    · by_contra hne
      have : v ∈ s := by simp [hs, hne]
      rw [hw, Finset.mem_singleton] at this
      exact hv this
  exact ⟨s, hsf, by have := hsne.card_pos; omega, hmem⟩

/-- The open stars of two edges of a triangulated circle with a common point are equal. -/
theorem edge_eq_of_mem_openStarB {s s' : Finset (Fin T.numVertices)} (hs : s.card = 2)
    (hs' : s'.card = 2) {q : FlatTorus 1} (hq : q ∈ openStarB T s) (hq' : q ∈ openStarB T s') :
    s = s' := by
  obtain ⟨y, hy, rfl⟩ := hq
  obtain ⟨y', hy', hyy⟩ := hq'
  obtain rfl := T.toHomeomorph.injective hyy
  have hu : T.toHomeomorph y' ∈ openStarB T (s ∪ s') :=
    ⟨y', fun v hv => (Finset.mem_union.1 hv).elim (hy v) (hy' v), rfl⟩
  have hne : (s ∪ s').Nonempty := Finset.card_pos.1 (by
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := s) (s₂ := s'))
    omega)
  have hle := card_le_two_of_mem_faces_flatTorus T (mem_faces_of_mem_openStarB hne hu)
  rw [Finset.eq_of_subset_of_card_le Finset.subset_union_left (hle.trans hs.ge)]
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_right (hle.trans hs'.ge)).symm

/-- A vertex in the closure of the open star of an edge belongs to the edge. -/
theorem mem_of_vertex_mem_closure {s : Finset (Fin T.numVertices)} (hs : s.card = 2)
    {w : Fin T.numVertices}
    (h : T.toHomeomorph (T.complex.vertex w) ∈ closure (openStarB T s)) : w ∈ s := by
  by_contra hw
  have hcl : IsClosed (T.toHomeomorph '' {y : T.complex.stdRealization | y.1 w = 0}) :=
    T.toHomeomorph.isClosed_image.2
      (isClosed_eq ((continuous_apply w).comp continuous_subtype_val) continuous_const)
  have hsub : openStarB T s ⊆ T.toHomeomorph '' {y : T.complex.stdRealization | y.1 w = 0} := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    by_contra hne
    have hu : T.toHomeomorph y ∈ openStarB T (insert w s) :=
      ⟨y, fun v hv => (Finset.mem_insert.1 hv).elim (fun e => e ▸ hne) (hy v), rfl⟩
    have hle := card_le_two_of_mem_faces_flatTorus T
      (mem_faces_of_mem_openStarB (Finset.insert_nonempty w s) hu)
    rw [Finset.card_insert_of_notMem hw, hs] at hle
    omega
  obtain ⟨y, hy, hyw⟩ := closure_minimal hsub hcl h
  obtain rfl := T.toHomeomorph.injective hyw
  change (T.complex.vertex w).1 w = 0 at hy
  rw [coe_vertex, Pi.single_eq_same] at hy
  exact one_ne_zero hy

/-- **A triangulated circle is a polygon.**  For a triangulation of the circle there are at least
two vertices, no face has more than two vertices, and there are an order `σ` of the vertices, a
bijection `ε` onto the edges sending `i` to the edge from the vertex of `i` to that of its
cyclic successor, angles `c i` outside the open stars of the vertices, and numbers `δ i` adding
up to `1` such that over the edge of `i` the angle in `[c (i + 1), c (i + 1) + 1)` is the angle
in `[c i, c i + 1)` minus `δ i`. -/
theorem exists_cyclic_order : 2 ≤ T.numVertices ∧ (∀ s ∈ faces T, s.card ≤ 2) ∧
    ∃ (σ : Equiv.Perm (Fin T.numVertices)) (ε : Fin T.numVertices ≃ Face (faces T) 1)
      (c δ : Fin T.numVertices → ℝ),
      (∀ i, (ε i).1 = {σ i, σ (finRotate _ i)}) ∧
      (∀ i, ∀ x ∈ openStarB T {σ i}, x ≠ FlatTorus.angle (c i)) ∧ ∑ i, δ i = 1 ∧
      ∀ i, ∀ x ∈ openStarB T {σ i, σ (finRotate _ i)},
        circleLift (c (finRotate _ i)) x = circleLift (c i) x - δ i := by
  obtain ⟨hN0, σ, τ, hmono, hτ, hvert⟩ := exists_strictMono_angles T
  let τ' : Fin T.numVertices → ℝ := fun i => τ (finRotate _ i) + finWrap i
  let arc : Fin T.numVertices → Set (FlatTorus 1) :=
    fun i => FlatTorus.angle '' Set.Ioo (τ i) (τ' i)
  let i₀ : Fin T.numVertices := ⟨0, hN0⟩
  -- the vertices are off the arcs, and the arcs cover the other points
  have hnev : ∀ i, ∀ q ∈ arc i, ∀ w, q ≠ T.toHomeomorph (T.complex.vertex w) := by
    rintro i _ ⟨θ, hθ, rfl⟩ w h
    obtain ⟨j, rfl⟩ := σ.surjective w
    obtain ⟨n, hn⟩ := FlatTorus.angle_eq_angle_iff.1 (h.trans (hvert j))
    refine ne_add_intCast_of_mem_arc hmono hτ hθ (-n) (j := j) ?_
    push_cast
    linarith
  have hlift : ∀ {i : Fin T.numVertices} {θ : ℝ}, θ ∈ Set.Ioo (τ i) (τ' i) →
      circleLift (τ i₀) (FlatTorus.angle θ) = θ := by
    intro i θ hθ
    have h1 : τ i₀ ≤ τ i := hmono.monotone (Nat.zero_le _ : (0 : ℕ) ≤ i)
    have h2 : τ' i ≤ τ i₀ + 1 := nextAngle_le_first hτ i hN0
    exact circleLift_angle_eq (by linarith [hθ.1]) (by linarith [hθ.2]) 0 (by simp)
  have hcover : ∀ q, (∀ w, q ≠ T.toHomeomorph (T.complex.vertex w)) → ∃ i,
      circleLift (τ i₀) q ∈ Set.Ioo (τ i) (τ' i) := by
    intro q hq
    have h := circleLift_mem_Ioo (c := τ i₀) (q := q) (by rw [← hvert i₀]; exact hq _)
    refine exists_mem_arc hmono hN0 h.1 h.2 fun j hj => hq (σ j) ?_
    rw [hvert j, ← hj, angle_circleLift]
  have hstar : ∀ {s : Finset (Fin T.numVertices)}, s.card = 2 → ∀ x ∈ openStarB T s, ∀ w,
      x ≠ T.toHomeomorph (T.complex.vertex w) := by
    intro s hs x hx w h
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    rw [eq_singleton_of_vertex_mem_openStarB T hne (h ▸ hx), Finset.card_singleton] at hs
    omega
  -- the open star of an edge lies in one arc
  have hone : ∀ s ∈ faces T, s.card = 2 → ∀ i, ∀ q ∈ openStarB T s, q ∈ arc i →
      openStarB T s ⊆ arc i := by
    intro s hs hs2 i q hq hqi x hx
    obtain ⟨j, hj⟩ := hcover x (hstar hs2 x hx)
    obtain ⟨θ, hθ, rfl⟩ := hqi
    suffices hij : i = j by
      rw [hij]
      exact ⟨_, hj, angle_circleLift _ _⟩
    have hcont : ContinuousOn (circleLift (τ i₀)) (openStarB T s) := fun y hy => by
      have h := (mdifferentiableAt_circleLift_smul (τ i₀) (1 : ℝ) 0
        (by rw [← hvert i₀]; exact hstar hs2 y hy (σ i₀))).1.continuousAt
      simp only [smul_eq_mul, mul_one, add_zero] at h
      exact h.continuousWithinAt
    have hord := ((isPreconnected_openStar T hs).image _ hcont).ordConnected
    have hno : ∀ k : Fin T.numVertices, τ k ∉ circleLift (τ i₀) '' openStarB T s := by
      rintro k ⟨y, hy, hyk⟩
      refine hstar hs2 y hy (σ k) ?_
      rw [hvert k, ← hyk, angle_circleLift]
    have hqθ : θ ∈ circleLift (τ i₀) '' openStarB T s := ⟨_, hq, hlift hθ⟩
    have hxm : circleLift (τ i₀) x ∈ circleLift (τ i₀) '' openStarB T s := ⟨x, hx, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (hord.out hqθ hxm
        ⟨by linarith [hθ.2, nextAngle_le_of_lt hmono h], hj.1.le⟩) (hno j)
    · exact h
    · exact absurd (hord.out hxm hqθ
        ⟨by linarith [hj.2, nextAngle_le_of_lt hmono h], hθ.1.le⟩) (hno i)
  -- every arc is the open star of one edge
  have hex : ∀ i, ∃ s ∈ faces T, s.card = 2 ∧ openStarB T s = arc i := by
    intro i
    have harc : IsPreconnected (arc i) :=
      isPreconnected_Ioo.image _ FlatTorus.continuous_angle.continuousOn
    obtain ⟨q, hq⟩ : (arc i).Nonempty :=
      (Set.nonempty_Ioo.2 (lt_nextAngle hmono hτ i)).image _
    obtain ⟨s, hs, hs2, hqs⟩ := exists_edge_of_forall_ne T (hnev i q hq)
    refine ⟨s, hs, hs2, Set.Subset.antisymm (hone s hs hs2 i q hqs hq) ?_⟩
    refine harc.subset_left_of_subset_union (isOpen_openStar T s)
      (isOpen_biUnion (s := {t : Finset (Fin T.numVertices) | t.card = 2 ∧ t ≠ s})
        (f := openStarB T) fun t _ => isOpen_openStar T t) ?_ (fun x hx => ?_) ⟨q, hq, hqs⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨t, ⟨ht2, hts⟩, hxt⟩ := Set.mem_iUnion₂.1 hx'
      exact hts (edge_eq_of_mem_openStarB T ht2 hs2 hxt hx)
    · obtain ⟨t, -, ht2, hxt⟩ := exists_edge_of_forall_ne T (hnev i x hx)
      by_cases hts : t = s
      · exact Or.inl (hts ▸ hxt)
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨t, ⟨ht2, hts⟩, hxt⟩)
  choose E hEf hE2 hEarc using hex
  have hN2 : 2 ≤ T.numVertices := by
    have h := Finset.card_le_univ (E i₀)
    rw [hE2, Fintype.card_fin] at h
    exact h
  have hrot : ∀ i, finRotate T.numVertices i ≠ i := by
    intro i h
    have hi := coe_finRotate_eq_or i
    rw [h] at hi
    rcases hi with ⟨e, -⟩ | ⟨e, e'⟩ <;> omega
  have hEeq : ∀ i, E i = {σ i, σ (finRotate _ i)} := by
    intro i
    have hlt : τ i < τ' i := lt_nextAngle hmono hτ i
    have hcl : ∀ θ ∈ Set.Icc (τ i) (τ' i), FlatTorus.angle θ ∈ closure (openStarB T (E i)) := by
      intro θ hθ
      rw [hEarc i]
      exact image_closure_subset_closure_image FlatTorus.continuous_angle
        ⟨θ, by rwa [closure_Ioo hlt.ne], rfl⟩
    have h1 : σ i ∈ E i := mem_of_vertex_mem_closure T (hE2 i) (by
      rw [hvert i]
      exact hcl _ ⟨le_rfl, hlt.le⟩)
    have h2 : σ (finRotate _ i) ∈ E i := mem_of_vertex_mem_closure T (hE2 i) (by
      rw [hvert]
      have he : FlatTorus.angle (τ' i) = FlatTorus.angle (τ (finRotate _ i)) := by
        simp only [τ', finWrap]
        split_ifs
        · simpa using FlatTorus.angle_add_intCast (τ (finRotate _ i)) 1
        · rw [add_zero]
      rw [← he]
      exact hcl _ ⟨hlt.le, le_rfl⟩)
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset h1
      (Finset.singleton_subset_iff.2 h2)) ?_).symm
    rw [hE2, Finset.card_pair fun h => hrot i (σ.injective h).symm]
  have hbij : Function.Bijective
      (fun i => (⟨E i, hEf i, hE2 i⟩ : Face (faces T) 1)) := by
    constructor
    · intro i j h
      have he : arc i = arc j := by
        rw [← hEarc i, ← hEarc j]
        exact congrArg (openStarB T) (congrArg Subtype.val h)
      obtain ⟨θ, hθ⟩ := Set.nonempty_Ioo.2 (lt_nextAngle hmono hτ i)
      obtain ⟨θ', hθ', e⟩ := he.subset (Set.mem_image_of_mem FlatTorus.angle hθ)
      have e2 : θ = θ' := by rw [← hlift hθ, ← hlift hθ', e]
      exact arc_eq_of_mem hmono hθ (e2 ▸ hθ')
    · rintro ⟨s, hs, hs2⟩
      obtain ⟨x, hx⟩ := openStar_nonempty T hs
      obtain ⟨i, hi⟩ := hcover x (hstar hs2 x hx)
      have hxi : x ∈ openStarB T (E i) := by
        rw [hEarc i]
        exact ⟨_, hi, angle_circleLift _ _⟩
      exact ⟨i, Subtype.ext (edge_eq_of_mem_openStarB T (hE2 i) hs2 hxi hx)⟩
  refine ⟨hN2, fun s hs => card_le_two_of_mem_faces_flatTorus T hs, σ,
    Equiv.ofBijective _ hbij, fun i => τ' i - 1, finWrap, hEeq, ?_, sum_finWrap hN0, ?_⟩
  · intro i x hx h
    have h2 : x = T.toHomeomorph (T.complex.vertex (σ (finRotate _ i))) := by
      rw [h, hvert, FlatTorus.angle_eq_angle_iff]
      simp only [τ', finWrap]
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have h3 := eq_singleton_of_vertex_mem_openStarB T (Finset.singleton_nonempty (σ i)) (h2 ▸ hx)
    exact hrot i (σ.injective (Finset.singleton_inj.1 h3)).symm
  · intro i x hx
    obtain ⟨θ, hθ, rfl⟩ : x ∈ arc i := by rwa [← hEarc i, hEeq i]
    have h0 : (0 : ℝ) ≤ finWrap i ∧ ∃ n : ℤ, finWrap i = n := by
      unfold finWrap
      split_ifs
      · exact ⟨zero_le_one, 1, by simp⟩
      · exact ⟨le_rfl, 0, by simp⟩
    obtain ⟨n, hn⟩ := h0.2
    have h1 : τ' i - 1 ≤ τ i := by
      have := nextAngle_next_le hmono hτ hN2 i
      have := lt_nextAngle hmono hτ (finRotate _ i)
      simp only [τ']
      linarith
    have h2 := nextAngle_next_le hmono hτ hN2 i
    have h3 := lt_nextAngle hmono hτ (finRotate _ i)
    have h4 : τ i < θ ∧ θ < τ' i := hθ
    simp only [τ'] at h1 h4 ⊢
    rw [circleLift_angle_eq (c := τ (finRotate _ (finRotate _ i)) + finWrap (finRotate _ i) - 1)
        (τ := θ - finWrap i) (by linarith) (by linarith) n (by rw [hn]; ring),
      circleLift_angle_eq (τ := θ) (by linarith) (by linarith) 0 (by simp)]

end Circle

end Gauge
