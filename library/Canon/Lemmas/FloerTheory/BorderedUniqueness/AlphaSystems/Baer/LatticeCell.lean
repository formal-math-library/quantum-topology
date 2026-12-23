/-
The cell cut out of the plane by the lifts of two loops of a torus.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.Theta
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The cell of two loops on a torus

Two simple loops on `ℂ / (ℤ + ℤ i)` of classes `1` and `i` that meet only at the origin lift to
two paths from `0` to `1` and to `i`.  Their translates form a graph.  Four of these edges bound
a cell, and the rest of the graph lies outside it, as each further vertex is joined to infinity
by horizontal edges.  So two points of the cell differ by a lattice vector only on the boundary.

## Main definitions

* `FloerTheory.BorderedUniqueness.Baer.LoopPair`: the two paths.
* `FloerTheory.BorderedUniqueness.Baer.LoopPair.boundary`: the boundary of the cell.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.LoopPair.graph_diff_boundary_subset_outside`.
* `FloerTheory.BorderedUniqueness.Baer.LoopPair.mem_boundary_of_sub_mem`.
-/

open Set Filter Topology Jordan
open scoped ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

/-- The lattice of the Gaussian integers. -/
def lattice : AddSubgroup ℂ where
  carrier := {z | (∃ m : ℤ, (m : ℝ) = z.re) ∧ ∃ n : ℤ, (n : ℝ) = z.im}
  zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro z w ⟨⟨m, hm⟩, n, hn⟩ ⟨⟨m', hm'⟩, n', hn'⟩
    exact ⟨⟨m + m', by simp [hm, hm']⟩, n + n', by simp [hn, hn']⟩
  neg_mem' := by
    rintro z ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨⟨-m, by simp [hm]⟩, -n, by simp [hn]⟩

/-- An integer is in the lattice. -/
theorem intCast_mem_lattice (m : ℤ) : (m : ℂ) ∈ lattice := ⟨⟨m, by simp⟩, 0, by simp⟩

/-- One is in the lattice. -/
theorem one_mem_lattice : (1 : ℂ) ∈ lattice := by simpa using intCast_mem_lattice 1

/-- The imaginary unit is in the lattice. -/
theorem I_mem_lattice : Complex.I ∈ lattice := ⟨⟨0, by simp⟩, 1, by simp⟩

/-- The lattice is closed. -/
theorem isClosed_lattice : IsClosed (lattice : Set ℂ) := by
  have h : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  exact (h.preimage Complex.continuous_re).inter (h.preimage Complex.continuous_im)

/-- Zero is the only lattice point in the open unit disc. -/
theorem eq_zero_of_mem_lattice_of_norm_lt {z : ℂ} (hz : z ∈ lattice) (h : ‖z‖ < 1) : z = 0 := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := hz
  have h1 : |(m : ℝ)| < 1 := hm ▸ (Complex.abs_re_le_norm z).trans_lt h
  have h2 : |(n : ℝ)| < 1 := hn ▸ (Complex.abs_im_le_norm z).trans_lt h
  norm_cast at h1 h2
  rw [Int.abs_lt_one_iff] at h1 h2
  exact Complex.ext (by rw [← hm, h1]; simp) (by rw [← hn, h2]; simp)

/-- The end of the lift of a loop. -/
def step : Fin 2 → ℂ := ![1, Complex.I]

/-- The ends are lattice points. -/
theorem step_mem_lattice (i : Fin 2) : step i ∈ lattice := by
  fin_cases i <;> simp [step, one_mem_lattice, I_mem_lattice]

/-- The four vertices of the cell. -/
def corners : Set ℂ := {0, 1, 1 + Complex.I, Complex.I}

/-- Lifts to the plane of two simple loops of classes `1` and `i` which meet only at the
origin. -/
structure LoopPair where
  /-- The lifts. -/
  path : Fin 2 → ℝ → ℂ
  smooth : ∀ i, ∃ ε > (0 : ℝ), ContDiffOn ℝ ∞ (path i) (Ioo (-ε) (1 + ε))
  deriv_ne : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (path i) t ≠ 0
  start : ∀ i, path i 0 = 0
  finish : ∀ i, path i 1 = step i
  inj : ∀ i j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, path i s - path j t ∈ lattice →
    (s = 0 ∧ t = 0) ∨ (i = j ∧ s = t)

namespace LoopPair

variable (P : LoopPair)

/-- A translate of one of the two lifts. -/
def edge (i : Fin 2) (w : ℂ) : Set ℂ := (fun t => w + P.path i t) '' Icc (0 : ℝ) 1

/-- The union of all translates by lattice vectors. -/
def graph : Set ℂ := ⋃ i, ⋃ w ∈ lattice, P.edge i w

/-- The four edges about the cell. -/
def boundary : Set ℂ :=
  (P.edge 0 0 ∪ P.edge 1 1) ∪ (P.edge 1 0 ∪ P.edge 0 Complex.I)

/-- The lifts are continuous on their intervals. -/
theorem continuousOn_path (i : Fin 2) : ContinuousOn (P.path i) (Icc 0 1) := by
  obtain ⟨ε, hε, h⟩ := P.smooth i
  exact h.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- An inner point of a lift is no lattice point. -/
theorem path_notMem_lattice (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.path i t ∉ lattice := fun h => by
  rcases P.inj i i t (Ioo_subset_Ico_self ht) 0 ⟨le_rfl, one_pos⟩
      (by rwa [P.start, sub_zero]) with h' | h' <;>
    [exact ht.1.ne' h'.1; exact ht.1.ne' h'.2]

/-- Two points of lifts which differ by a lattice vector. -/
theorem eq_of_sub_mem {i j : Fin 2} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : P.path i s - P.path j t ∈ lattice) :
    (P.path i s ∈ lattice ∧ P.path j t ∈ lattice) ∨ (i = j ∧ s = t) := by
  by_cases hs' : P.path i s ∈ lattice
  · exact Or.inl ⟨hs', (sub_sub_cancel (P.path i s) (P.path j t)) ▸ sub_mem hs' h⟩
  have hs1 : s ≠ 1 := fun e => hs' (by rw [e, P.finish]; exact step_mem_lattice i)
  have ht1 : t ≠ 1 := fun e => hs' (by
    simpa [e, P.finish] using add_mem h (step_mem_lattice j))
  rcases P.inj i j s ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩ t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ h with
    h' | h'
  · exact absurd (by rw [h'.1, P.start]; exact zero_mem _) hs'
  · exact Or.inr h'

/-- The lattice points of a lift are its ends. -/
theorem eq_zero_or_one_of_mem_lattice {i : Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : P.path i t ∈ lattice) : t = 0 ∨ t = 1 := by
  by_contra! hne
  exact P.path_notMem_lattice i
    ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ h

/-- A lift is injective. -/
theorem injOn_path (i : Fin 2) : InjOn (P.path i) (Icc 0 1) := fun s hs t ht h => by
  rcases P.eq_of_sub_mem hs ht (by rw [h, sub_self]; exact zero_mem _) with ⟨hsl, htl⟩ | ⟨-, e⟩
  · have hne : step i ≠ 0 := by fin_cases i <;> simp [step]
    rcases P.eq_zero_or_one_of_mem_lattice hs hsl with rfl | rfl <;>
      rcases P.eq_zero_or_one_of_mem_lattice ht htl with rfl | rfl <;>
      simp_all [P.start, P.finish]
  · exact e

/-- The ends of an edge and no other lattice points lie on it. -/
theorem eq_or_eq_of_mem_edge {i : Fin 2} {w z : ℂ} (hw : w ∈ lattice) (hz : z ∈ P.edge i w)
    (hzl : z ∈ lattice) : z = w ∨ z = w + step i := by
  obtain ⟨t, ht, rfl⟩ := hz
  have hl : P.path i t ∈ lattice := by simpa using sub_mem hzl hw
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simp [P.start]
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · simp [P.finish]
  exact absurd hl (P.path_notMem_lattice i ⟨h0, h1⟩)

/-- The first end of an edge. -/
theorem left_mem_edge (i : Fin 2) (w : ℂ) : w ∈ P.edge i w :=
  ⟨0, left_mem_Icc.2 zero_le_one, by simp [P.start]⟩

/-- The second end of an edge. -/
theorem right_mem_edge (i : Fin 2) (w : ℂ) : w + step i ∈ P.edge i w :=
  ⟨1, right_mem_Icc.2 zero_le_one, by simp [P.finish]⟩

/-- Edges meet at lattice points only. -/
theorem mem_lattice_of_mem_edges {i j : Fin 2} {v w z : ℂ} (hv : v ∈ lattice) (hw : w ∈ lattice)
    (hz : z ∈ P.edge i v) (hz' : z ∈ P.edge j w) : z ∈ lattice ∨ (i = j ∧ v = w) := by
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨t, ht, h⟩ := hz'
  rcases P.eq_of_sub_mem hs ht (by
      rw [show P.path i s - P.path j t = w - v by linear_combination -h]
      exact sub_mem hw hv) with h' | ⟨rfl, rfl⟩
  · exact Or.inl (add_mem hv h'.1)
  · exact Or.inr ⟨rfl, add_right_cancel h.symm⟩

/-- An edge is an arc. -/
theorem isArc_edge (i : Fin 2) (w : ℂ) : IsArc (P.edge i w) w (w + step i) :=
  ⟨fun t => w + P.path i t, continuousOn_const.add (P.continuousOn_path i),
    fun _ hs _ ht h => P.injOn_path i hs ht (add_left_cancel h), rfl, by simp [P.start],
    by simp [P.finish]⟩

/-- Translating an edge by a vector. -/
theorem image_add_edge (i : Fin 2) (v w : ℂ) : (· + v) '' P.edge i w = P.edge i (w + v) := by
  rw [edge, edge, image_image]
  exact congrArg (fun g : ℝ → ℂ => g '' Icc (0 : ℝ) 1) (funext fun t => by ring)

/-- An edge of the graph. -/
theorem edge_subset_graph (i : Fin 2) {w : ℂ} (hw : w ∈ lattice) : P.edge i w ⊆ P.graph :=
  fun _ hz => mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨w, hw, hz⟩⟩

/-- The graph is invariant under the lattice. -/
theorem add_mem_graph {z v : ℂ} (hz : z ∈ P.graph) (hv : v ∈ lattice) : z + v ∈ P.graph := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hi
  exact P.edge_subset_graph i (add_mem hw hv) (P.image_add_edge i v w ▸ mem_image_of_mem _ hzw)

/-- The boundary is part of the graph. -/
theorem boundary_subset_graph : P.boundary ⊆ P.graph :=
  union_subset (union_subset (P.edge_subset_graph 0 (zero_mem _))
      (P.edge_subset_graph 1 one_mem_lattice))
    (union_subset (P.edge_subset_graph 1 (zero_mem _))
      (P.edge_subset_graph 0 I_mem_lattice))

/-- The lattice points of the boundary are the corners. -/
theorem mem_corners_of_mem_boundary {z : ℂ} (hz : z ∈ P.boundary) (hzl : z ∈ lattice) :
    z ∈ corners := by
  rcases hz with (h | h) | (h | h)
  all_goals
    rcases P.eq_or_eq_of_mem_edge (by first
      | exact zero_mem _ | exact one_mem_lattice | exact I_mem_lattice) h hzl with rfl | rfl
  all_goals simp [corners, step, add_comm]

/-- Two different edges meet only at common ends. -/
theorem eq_or_eq_of_mem_inter {i j : Fin 2} {v w z : ℂ} (hv : v ∈ lattice) (hw : w ∈ lattice)
    (hne : i ≠ j ∨ v ≠ w) (hz : z ∈ P.edge i v ∩ P.edge j w) :
    (z = v ∨ z = v + step i) ∧ (z = w ∨ z = w + step j) := by
  have hl : z ∈ lattice := (P.mem_lattice_of_mem_edges hv hw hz.1 hz.2).resolve_right
    fun h => hne.elim (· h.1) (· h.2)
  exact ⟨P.eq_or_eq_of_mem_edge hv hz.1 hl, P.eq_or_eq_of_mem_edge hw hz.2 hl⟩

/-- **The boundary is a Jordan curve.** -/
theorem isJordanCurve_boundary : IsJordanCurve P.boundary := by
  have h01 : (0 : ℂ) ≠ 1 + Complex.I := by simp [Complex.ext_iff]
  have h1 : IsArc (P.edge 0 0 ∪ P.edge 1 1) 0 (1 + Complex.I) := by
    have ha := P.isArc_edge 0 0
    rw [show (0 : ℂ) + step 0 = 1 by simp [step]] at ha
    refine ha.union (P.isArc_edge 1 1) (Subset.antisymm (fun z hz => ?_)
      (singleton_subset_iff.2 ⟨ha.right_mem, P.left_mem_edge 1 1⟩))
    obtain ⟨h | h, h'⟩ := P.eq_or_eq_of_mem_inter (zero_mem _) one_mem_lattice
      (Or.inl (by decide)) hz
    · rcases h' with h' | h' <;> simp [h, step, h01] at h'
    · simpa [step] using h
  have h2 : IsArc (P.edge 1 0 ∪ P.edge 0 Complex.I) 0 (1 + Complex.I) := by
    have hb := P.isArc_edge 1 0
    rw [show (0 : ℂ) + step 1 = Complex.I by simp [step]] at hb
    have ha := P.isArc_edge 0 Complex.I
    rw [show Complex.I + step 0 = 1 + Complex.I by simp [step, add_comm]] at ha
    refine hb.union ha (Subset.antisymm (fun z hz => ?_)
      (singleton_subset_iff.2 ⟨hb.right_mem, ha.left_mem⟩))
    obtain ⟨h | h, h'⟩ := P.eq_or_eq_of_mem_inter (zero_mem _) I_mem_lattice
      (Or.inl (by decide)) hz
    · rcases h' with h' | h' <;> simp [h, step, Complex.ext_iff] at h'
    · simpa [step] using h
  refine h1.isJordanCurve_union h2.symm (Subset.antisymm (fun z hz => ?_) ?_)
  · obtain ⟨ha | ha, hb | hb⟩ := hz
    · obtain ⟨h | h, h'⟩ := P.eq_or_eq_of_mem_inter (zero_mem _) (zero_mem _)
        (Or.inl (by decide)) ⟨ha, hb⟩
      · exact Or.inl h
      · rcases h' with h' | h'
        · exact Or.inl h'
        · simp [h, step, Complex.ext_iff] at h'
    · obtain ⟨h | h, h'⟩ := P.eq_or_eq_of_mem_inter (zero_mem _) I_mem_lattice
        (Or.inr Complex.I_ne_zero.symm) ⟨ha, hb⟩
      · exact Or.inl h
      · rcases h' with h' | h' <;> simp [h, step, Complex.ext_iff] at h'
    · obtain ⟨h | h, h'⟩ := P.eq_or_eq_of_mem_inter one_mem_lattice (zero_mem _)
        (Or.inr (by simp)) ⟨ha, hb⟩
      · rcases h' with h' | h' <;> simp [h, step, Complex.ext_iff] at h'
      · exact Or.inr (by simpa [step] using h)
    · obtain ⟨h | h, h'⟩ := P.eq_or_eq_of_mem_inter one_mem_lattice I_mem_lattice
        (Or.inl (by decide)) ⟨ha, hb⟩
      · rcases h' with h' | h' <;> simp [h, step, Complex.ext_iff] at h'
      · exact Or.inr (by simpa [step] using h)
  · rintro z (rfl | rfl)
    · exact ⟨h1.left_mem, h2.left_mem⟩
    · exact ⟨h1.right_mem, h2.right_mem⟩

/-- An edge off the boundary meets it at corners only. -/
theorem mem_corners_of_mem_edge {i : Fin 2} {w z : ℂ} (hw : w ∈ lattice)
    (hne : ¬ P.edge i w ⊆ P.boundary) (hz : z ∈ P.edge i w) (hzb : z ∈ P.boundary) :
    z ∈ corners := by
  refine P.mem_corners_of_mem_boundary hzb ?_
  rcases hzb with (h | h) | (h | h)
  all_goals
    refine (P.mem_lattice_of_mem_edges hw (by first
      | exact zero_mem _ | exact one_mem_lattice | exact I_mem_lattice) hz h).resolve_right ?_
    rintro ⟨rfl, rfl⟩
    exact hne fun y hy => by simp [boundary, hy]

/-- **A vertex that is no corner lies outside the cell**: horizontal edges join it to infinity. -/
theorem mem_outside_of_notMem_corners {z : ℂ} (hz : z ∈ lattice) (hzc : z ∉ corners) :
    z ∈ outside P.boundary := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := hz
  -- a direction away from the corners
  obtain ⟨d, hd, hfar⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∀ k : ℕ, z + ((d * k : ℤ) : ℂ) ∉ corners := by
    refine ⟨if 2 ≤ m then 1 else -1, by split_ifs <;> simp, fun k hk => hzc ?_⟩
    simp only [corners, mem_insert_iff, mem_singleton_iff, Complex.ext_iff, Complex.add_re,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, ← hm, ← hn] at hk ⊢
    norm_cast at hk ⊢
    split_ifs at hk <;> push_cast at hk <;> omega
  let u : ℕ → ℂ := fun k => z + ((d * k : ℤ) : ℂ)
  have hu : ∀ k, u k ∈ lattice := fun k => add_mem ⟨⟨m, hm⟩, n, hn⟩ (intCast_mem_lattice _)
  let base : ℕ → ℂ := fun k => if d = 1 then u k else u (k + 1)
  have hbase : ∀ k, base k ∈ lattice := fun k => by simp only [base]; split_ifs <;> exact hu _
  have hends : ∀ k, (base k = u k ∧ base k + step 0 = u (k + 1)) ∨
      (base k = u (k + 1) ∧ base k + step 0 = u k) := fun k => by
    rcases hd with rfl | rfl
    · exact Or.inl ⟨if_pos rfl, by simp [base, u, step]; ring⟩
    · exact Or.inr ⟨if_neg (by decide), by simp [base, u, step]; ring⟩
  have hmem : ∀ k, u k ∈ P.edge 0 (base k) ∧ u (k + 1) ∈ P.edge 0 (base k) := fun k => by
    rcases hends k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ P.left_mem_edge 0 _, h2 ▸ P.right_mem_edge 0 _⟩
    · exact ⟨h2 ▸ P.right_mem_edge 0 _, h1 ▸ P.left_mem_edge 0 _⟩
  set S : Set ℂ := ⋃ k, P.edge 0 (base k)
  have hS : IsPreconnected S :=
    IsPreconnected.iUnion_of_chain (fun k => (P.isArc_edge 0 _).isConnected.isPreconnected)
      fun k => ⟨u (k + 1), (hmem k).2, (hmem (k + 1)).1⟩
  have hSc : S ⊆ P.boundaryᶜ := iUnion_subset fun k x hx hxb => by
    have hb : ¬ P.edge 0 (base k) ⊆ P.boundary := fun h =>
      hfar k (P.mem_corners_of_mem_boundary (h (hmem k).1) (hu k))
    have hc := P.mem_corners_of_mem_edge (hbase k) hb hx hxb
    have hxl : x ∈ lattice := by
      rcases hc with rfl | rfl | rfl | rfl
      exacts [zero_mem _, one_mem_lattice, add_mem one_mem_lattice I_mem_lattice, I_mem_lattice]
    rcases P.eq_or_eq_of_mem_edge (hbase k) hx hxl with e | e <;>
      rcases hends k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact hfar _ (h1 ▸ e ▸ hc) | exact hfar _ (h2 ▸ e ▸ hc)
  have hz0 : z ∈ S := mem_iUnion.2 ⟨0, by simpa [u] using (hmem 0).1⟩
  refine ⟨hSc hz0, fun hb => ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  obtain ⟨k, hk⟩ := exists_nat_gt (R + ‖z‖)
  have h1 := hR (u k) (hS.subset_connectedComponentIn hz0 hSc (mem_iUnion.2 ⟨k, (hmem k).1⟩))
  have h2 : ‖((d * k : ℤ) : ℂ)‖ = k := by rcases hd with rfl | rfl <;> simp
  have h3 : ‖((d * k : ℤ) : ℂ)‖ ≤ ‖u k‖ + ‖z‖ := by
    simpa [u] using norm_sub_le (u k) z
  linarith

/-- An edge with both ends at corners is an edge of the boundary. -/
theorem edge_subset_boundary {i : Fin 2} {w : ℂ} (h : w ∈ corners) (h' : w + step i ∈ corners) :
    P.edge i w ⊆ P.boundary := by
  intro z hz
  rcases h with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    simp_all [corners, step, boundary, Complex.ext_iff]

/-- **The rest of the graph lies outside the cell.** -/
theorem graph_diff_boundary_subset_outside : P.graph \ P.boundary ⊆ outside P.boundary := by
  rintro z ⟨hz, hzb⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hi
  have hne : ¬ P.edge i w ⊆ P.boundary := fun h => hzb (h hzw)
  by_cases hzl : z ∈ lattice
  · refine P.mem_outside_of_notMem_corners hzl fun hc => hzb ?_
    rcases hc with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (P.left_mem_edge 0 0))
    · exact Or.inl (Or.inr (P.left_mem_edge 1 1))
    · exact Or.inl (Or.inr (by simpa [step] using P.right_mem_edge 1 1))
    · exact Or.inr (Or.inr (P.left_mem_edge 0 Complex.I))
  obtain ⟨t, ht, rfl⟩ := hzw
  have hin : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun e => hzl ?_, lt_of_le_of_ne ht.2 fun e => hzl ?_⟩
    · simpa [← e, P.start] using hw
    · simpa [e, P.finish] using add_mem hw (step_mem_lattice i)
  -- the open edge with one end outside
  obtain ⟨e, he, hec⟩ : ∃ e ∈ ({0, 1} : Set ℝ), w + P.path i e ∉ corners := by
    by_contra! h
    exact hne (P.edge_subset_boundary (by simpa [P.start] using h 0 (by simp))
      (by simpa [P.finish] using h 1 (by simp)))
  have hel : w + P.path i e ∈ lattice := by
    rcases he with rfl | rfl
    · simpa [P.start] using hw
    · simpa [P.finish] using add_mem hw (step_mem_lattice i)
  have hsub : insert e (Ioo (0 : ℝ) 1) ⊆ Icc 0 1 := insert_subset
    (by rcases he with rfl | rfl <;> simp) Ioo_subset_Icc_self
  have hconn : IsPreconnected (insert e (Ioo (0 : ℝ) 1)) :=
    isPreconnected_Ioo.subset_closure (subset_insert _ _)
      (by rw [closure_Ioo zero_ne_one]; exact hsub)
  set T := (fun s => w + P.path i s) '' insert e (Ioo (0 : ℝ) 1)
  have hT : IsPreconnected T :=
    hconn.image _ ((continuousOn_const.add (P.continuousOn_path i)).mono hsub)
  have hTc : T ⊆ P.boundaryᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hb
    have hc := P.mem_corners_of_mem_edge hw hne ⟨s, hsub hs, rfl⟩ hb
    rcases hs with rfl | hs
    · exact hec hc
    · refine P.path_notMem_lattice i hs ?_
      have : w + P.path i s ∈ lattice := by
        rcases hc with h | h | h | h <;> simp only at h <;> rw [h]
        exacts [zero_mem _, one_mem_lattice, add_mem one_mem_lattice I_mem_lattice, I_mem_lattice]
      simpa using sub_mem this hw
  exact connectedComponentIn_subset_outside (P.mem_outside_of_notMem_corners hel hec)
    (hT.subset_connectedComponentIn (mem_image_of_mem _ (mem_insert _ _)) hTc
      (mem_image_of_mem _ (mem_insert_of_mem _ hin)))

/-- The inside misses the graph. -/
theorem disjoint_inside_graph : Disjoint (inside P.boundary) P.graph :=
  disjoint_left.2 fun _ hz hg => disjoint_left.1 (disjoint_inside_outside _) hz
    (P.graph_diff_boundary_subset_outside ⟨hg, hz.1⟩)

/-- A translate of the inside by a lattice vector other than zero misses the inside. -/
theorem add_notMem_inside {z v : ℂ} (hz : z ∈ inside P.boundary) (hv : v ∈ lattice) (h0 : v ≠ 0) :
    z + v ∉ inside P.boundary := by
  intro hzv
  have hJ := P.isJordanCurve_boundary
  obtain ⟨γ, hγ, hγi, hγr⟩ := hJ
  have hconn : IsPreconnected (inside P.boundary) :=
    hγr ▸ (isConnected_inside_range hγ hγi).isPreconnected
  -- a translate of the inside that meets the inside is inside it
  have hsub : ∀ (a : ℂ), a ∈ lattice → ∀ x ∈ inside P.boundary, x + a ∈ inside P.boundary →
      (· + a) '' inside P.boundary ⊆ inside P.boundary := by
    intro a ha x hx hxa
    have hc : (· + a) '' inside P.boundary ⊆ P.boundaryᶜ := by
      rintro _ ⟨y, hy, rfl⟩ hb
      refine disjoint_left.1 P.disjoint_inside_graph hy ?_
      simpa using P.add_mem_graph (P.boundary_subset_graph hb) (neg_mem ha)
    exact ((hconn.image _ (continuous_add_const a).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hx) hc).trans (connectedComponentIn_subset_inside hxa)
  have hiter : ∀ k : ℕ, z + k * v ∈ inside P.boundary := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have := hsub v hv z hz hzv (mem_image_of_mem _ ih)
      simpa [add_mul, add_assoc] using this
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_inside P.isJordanCurve_boundary.isCompact)
  obtain ⟨k, hk⟩ := exists_nat_gt ((R + ‖z‖) / ‖v‖)
  rw [div_lt_iff₀ (norm_pos_iff.2 h0)] at hk
  have h1 := hR _ (hiter k)
  have h2 : ‖(k : ℂ) * v‖ ≤ ‖z + k * v‖ + ‖z‖ := by simpa using norm_sub_le (z + k * v) z
  rw [norm_mul, Complex.norm_natCast] at h2
  linarith

/-- **Two points of the cell differ by a lattice vector other than zero only on the boundary.** -/
theorem mem_boundary_of_sub_mem {y z : ℂ} (hy : y ∈ cell P.boundary) (hz : z ∈ cell P.boundary)
    (h : y - z ∈ lattice) (hne : y ≠ z) : y ∈ P.boundary ∧ z ∈ P.boundary := by
  have hgraph : ∀ {a b : ℂ}, a ∈ inside P.boundary → b ∈ P.boundary → a - b ∉ lattice :=
    fun {a b} ha hb hab => disjoint_left.1 P.disjoint_inside_graph ha (by
      simpa using P.add_mem_graph (P.boundary_subset_graph hb) hab)
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact absurd (by simpa using hy : z + (y - z) ∈ inside P.boundary)
      (P.add_notMem_inside hz h (sub_ne_zero.2 hne))
  · exact absurd h (hgraph hy hz)
  · exact absurd (by simpa using neg_mem h) (hgraph hz hy)
  · exact ⟨hy, hz⟩

end LoopPair

end FloerTheory.BorderedUniqueness.Baer

end
