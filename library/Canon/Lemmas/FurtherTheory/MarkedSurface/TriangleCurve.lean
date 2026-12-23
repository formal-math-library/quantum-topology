/-
Curves through the glued sides of triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# Curves through the sides of triangles

Curves in the surface glued from triangles are made of pieces in the triangles.

## Main results

* `MarkedSurface.exists_glued_curve`: pieces that fit together make up a family of curves.
* `MarkedSurface.exists_curve_through`, `MarkedSurface.exists_minimal_curve`: a curve runs through
  any triangles in which a side of each lies on the same edge as a side of the next.
-/

open Set unitInterval Surface

namespace MarkedSurface

variable {F E : Type*} {d : ℕ}

/-- Pieces in the triangles, joined at their ends, make up a continuous family of curves. -/
theorem exists_glued_curve {side : F → Fin 3 → E} {U : Type*} [TopologicalSpace U]
    {face : Fin (d + 1) → F} (y : Fin (d + 1) → C(U × unitInterval, stdSimplex ℝ (Fin 3)))
    (hy : ∀ (j : Fin (d + 1)) u (s : unitInterval), ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1) →
      (y j (u, s)).1 ∈ idealTriangle)
    (hglue : ∀ (j : Fin d) u h h',
      IdealRealization.mk side (face j.castSucc) ⟨(y j.castSucc (u, 1)).1, h⟩ =
        IdealRealization.mk side (face j.succ) ⟨(y j.succ (u, 0)).1, h'⟩) :
    ∃ H : C(U × Ioo (0 : ℝ) (d + 1), IdealRealization side),
      ∀ (j : Fin (d + 1)) u (s : unitInterval) (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1)),
        H (u, ⟨(j : ℕ) + s, h⟩) =
          IdealRealization.mk side (face j) ⟨(y j (u, s)).1, hy j u s h⟩ := by
  -- the piece over a time, and the local time
  have hfl : ∀ t : Ioo (0 : ℝ) (d + 1), ⌊t.1⌋₊ < d + 1 := fun t =>
    (Nat.floor_lt t.2.1.le).2 (by exact_mod_cast t.2.2)
  let idx : Ioo (0 : ℝ) (d + 1) → Fin (d + 1) := fun t => ⟨⌊t.1⌋₊, hfl t⟩
  let A : Fin (d + 1) → Set (U × Ioo (0 : ℝ) (d + 1)) := fun j =>
    {p | p.2.1 ∈ Icc ((j : ℕ) : ℝ) ((j : ℕ) + 1)}
  have hloc : ∀ (j : Fin (d + 1)) (p : A j), p.1.2.1 - (j : ℕ) ∈ Icc (0 : ℝ) 1 := fun j p =>
    ⟨sub_nonneg.2 p.2.1, sub_le_iff_le_add'.2 p.2.2⟩
  have hmem : ∀ (j : Fin (d + 1)) (p : A j),
      ((j : ℕ) + (⟨p.1.2.1 - (j : ℕ), hloc j p⟩ : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) (d + 1) :=
    fun j p => by simp
  let G : ∀ j : Fin (d + 1), A j → IdealRealization side := fun j p =>
    IdealRealization.mk side (face j) ⟨(y j (p.1.1, ⟨p.1.2.1 - (j : ℕ), hloc j p⟩)).1,
      hy j _ _ (hmem j p)⟩
  have hG : ∀ j, Continuous (G j) := fun j =>
    (IdealRealization.continuous_mk side (face j)).comp
      ((continuous_subtype_val.comp ((y j).continuous.comp (by fun_prop))).subtype_mk _)
  have hagree : ∀ (i j : Fin (d + 1)) (p : U × Ioo (0 : ℝ) (d + 1)) (hi : p ∈ A i) (hj : p ∈ A j),
      G i ⟨p, hi⟩ = G j ⟨p, hj⟩ := by
    have key : ∀ (i j : Fin (d + 1)) (p : U × Ioo (0 : ℝ) (d + 1)) (hi : p ∈ A i) (hj : p ∈ A j),
        (i : ℕ) < j → G i ⟨p, hi⟩ = G j ⟨p, hj⟩ := by
      intro i j p hi hj hij
      have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      have h2 : p.2.1 = (i : ℕ) + 1 := le_antisymm hi.2 (h1.trans hj.1)
      have h3 : (j : ℕ) = (i : ℕ) + 1 := by
        have : ((j : ℕ) : ℝ) ≤ (i : ℕ) + 1 := hj.1.trans_eq h2
        exact le_antisymm (by exact_mod_cast this) hij
      obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin d, k.castSucc = i ∧ k.succ = j :=
        ⟨⟨i, by omega⟩, rfl, Fin.ext (by simpa using h3.symm)⟩
      have e1 : (⟨p.2.1 - ((k.castSucc : Fin (d + 1)) : ℕ), hloc _ ⟨p, hi⟩⟩ : unitInterval) = 1 :=
        Subtype.ext (by simp [h2])
      have e0 : (⟨p.2.1 - ((k.succ : Fin (d + 1)) : ℕ), hloc _ ⟨p, hj⟩⟩ : unitInterval) = 0 :=
        Subtype.ext (by simp [h2])
      have m1 := hy _ p.1 _ (hmem _ ⟨p, hi⟩)
      have m0 := hy _ p.1 _ (hmem _ ⟨p, hj⟩)
      have := hglue k p.1 (e1 ▸ m1) (e0 ▸ m0)
      simp only [G]
      simp only [e1, e0]
      exact this
    intro i j p hi hj
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact key i j p hi hj h
    · obtain rfl := Fin.ext h
      rfl
    · exact (key j i p hj hi h).symm
  have hcov : ∀ p : U × Ioo (0 : ℝ) (d + 1), p ∈ A (idx p.2) := fun p =>
    ⟨Nat.floor_le p.2.2.1.le, (Nat.lt_floor_add_one _).le⟩
  have hcl : ∀ j, IsClosed (A j) := fun j =>
    isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)
  let H : U × Ioo (0 : ℝ) (d + 1) → IdealRealization side := fun p => G (idx p.2) ⟨p, hcov p⟩
  have hH : ∀ j (p : A j), H p.1 = G j p := fun j p => hagree _ _ _ _ _
  have hHc : Continuous H := by
    refine (locallyFinite_of_finite A).continuous (iUnion_eq_univ_iff.2 fun p => ⟨_, hcov p⟩)
      (fun j => hcl j) fun j => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hG j).congr fun p => (hH j p).symm
  refine ⟨⟨H, hHc⟩, fun j u s h => ?_⟩
  have hm : (u, (⟨(j : ℕ) + s, h⟩ : Ioo (0 : ℝ) (d + 1))) ∈ A j :=
    ⟨le_add_of_nonneg_right s.2.1, add_le_add_right s.2.2 _⟩
  have := hH j ⟨_, hm⟩
  simp only [ContinuousMap.coe_mk]
  rw [this]
  simp only [G]
  congr 3
  simp

/-- Every time of an arc with `d` crossings lies in the time of one of its pieces. -/
theorem exists_piece_time (t : Ioo (0 : ℝ) (d + 1)) :
    ∃ (j : Fin (d + 1)) (s : unitInterval) (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1)),
      t = ⟨(j : ℕ) + s, h⟩ := by
  have hfl : ⌊t.1⌋₊ < d + 1 := (Nat.floor_lt t.2.1.le).2 (by exact_mod_cast t.2.2)
  refine ⟨⟨⌊t.1⌋₊, hfl⟩, ⟨t.1 - ⌊t.1⌋₊, sub_nonneg.2 (Nat.floor_le t.2.1.le),
    sub_le_iff_le_add'.2 (Nat.lt_floor_add_one _).le⟩, ?_, ?_⟩
  · simp
  · exact Subtype.ext (by simp)

/-- Two points of the closed triangle are joined by a path inside the triangle. -/
theorem exists_path_inside (a b : stdSimplex ℝ (Fin 3)) :
    ∃ γ : C(unitInterval, stdSimplex ℝ (Fin 3)), γ 0 = a ∧ γ 1 = b ∧
      ∀ s, s ≠ 0 → s ≠ 1 → ∀ i, 0 < (γ s).1 i := by
  let f : unitInterval → Fin 3 → ℝ := fun s i =>
    (1 - s) ^ 2 * a.1 i + 2 * s * (1 - s) / 3 + s ^ 2 * b.1 i
  have ha := a.2.1
  have hb := b.2.1
  have hsum : ∀ s, ∑ i, f s i = 1 := fun s => by
    have h1 := a.2.2
    have h2 := b.2.2
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hf : ∀ s, f s ∈ stdSimplex ℝ (Fin 3) := fun s => by
    refine ⟨fun i => ?_, hsum s⟩
    have h0 := s.2.1
    have h1 := sub_nonneg.2 s.2.2
    have h2 := ha i
    have h3 := hb i
    positivity
  refine ⟨⟨fun s => ⟨f s, hf s⟩, by fun_prop⟩, ?_, ?_, fun s h0 h1 i => ?_⟩
  · exact Subtype.ext (funext fun i => by simp [f])
  · exact Subtype.ext (funext fun i => by simp [f])
  · have h0' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
    have h1' : 0 < 1 - (s : ℝ) := sub_pos.2 (lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h))
    have h2 := ha i
    have h3 := hb i
    show 0 < (1 - (s : ℝ)) ^ 2 * a.1 i + 2 * s * (1 - s) / 3 + (s : ℝ) ^ 2 * b.1 i
    positivity

/-- The middle of the side `k` of the closed triangle. -/
noncomputable def sideMiddle (k : Fin 3) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => if i = k + 2 then 0 else 1 / 2, fun i => by positivity, by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num⟩

theorem sideMiddle_mem (k : Fin 3) : (sideMiddle k).1 ∈ idealTriangle :=
  ⟨(sideMiddle k).2, fun i => by simp only [sideMiddle]; split_ifs <;> norm_num⟩

/-- The vertex of the closed triangle opposite to the side `k`. -/
noncomputable def oppositeVertex (k : Fin 3) : stdSimplex ℝ (Fin 3) :=
  ⟨Pi.single (k + 2) 1, single_mem_stdSimplex ℝ _⟩

/-- A vertex of the closed triangle has no other positive coordinate. -/
theorem eq_of_vertex {a : stdSimplex ℝ (Fin 3)} {i k : Fin 3} (hi : a.1 i = 1) (hk : a.1 k ≠ 0) :
    i = k := by
  by_contra e
  have h := Finset.add_le_sum (fun j _ => a.2.1 j) (Finset.mem_univ i) (Finset.mem_univ k) e
  rw [a.2.2, hi] at h
  exact hk (le_antisymm (by linarith) (a.2.1 k))

/-- A path inside the triangle avoids the vertices if its ends do. -/
theorem mem_idealTriangle_of_piece {x : C(unitInterval, stdSimplex ℝ (Fin 3))}
    (h : ∀ s, s ≠ 0 → s ≠ 1 → ∀ i, 0 < (x s).1 i) {s : unitInterval}
    (h0 : s = 0 → (x s).1 ∈ idealTriangle) (h1 : s = 1 → (x s).1 ∈ idealTriangle) :
    (x s).1 ∈ idealTriangle := by
  by_cases e0 : s = 0
  · exact h0 e0
  by_cases e1 : s = 1
  · exact h1 e1
  exact ⟨(x s).2, fun i hi => absurd ((eq_of_vertex hi (h s e0 e1 0).ne').symm.trans
    (eq_of_vertex hi (h s e0 e1 1).ne')) (by decide)⟩

/-- The point between two points of the closed triangle. -/
def between (u : unitInterval) (a b : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨(1 - u : ℝ) • a.1 + (u : ℝ) • b.1,
    convex_stdSimplex ℝ _ a.2 b.2 (sub_nonneg.2 u.2.2) u.2.1 (by ring)⟩

theorem between_apply (u : unitInterval) (a b : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    (between u a b).1 i = (1 - u) * a.1 i + u * b.1 i := rfl

theorem between_zero (a b : stdSimplex ℝ (Fin 3)) : between 0 a b = a :=
  Subtype.ext (by simp [between])

theorem between_one (a b : stdSimplex ℝ (Fin 3)) : between 1 a b = b :=
  Subtype.ext (by simp [between])

theorem continuous_between {X : Type*} [TopologicalSpace X] {u : X → unitInterval}
    {a b : X → stdSimplex ℝ (Fin 3)} (hu : Continuous u) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => between (u p) (a p) (b p) :=
  have h := continuous_subtype_val.comp hu
  (((continuous_const.sub h).smul (continuous_subtype_val.comp ha)).add
    (h.smul (continuous_subtype_val.comp hb))).subtype_mk _

/-- Between two points a coordinate vanishes only if it does at both. -/
theorem between_eq_zero {u : unitInterval} {a b : stdSimplex ℝ (Fin 3)} {i : Fin 3}
    (h : (between u a b).1 i = 0) : (u ≠ 1 → a.1 i = 0) ∧ (u ≠ 0 → b.1 i = 0) := by
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) (a.2.1 i))
    (mul_nonneg u.2.1 (b.2.1 i))).1 h
  exact ⟨fun hu => (mul_eq_zero.1 h1).resolve_left fun e => hu (Subtype.ext (sub_eq_zero.1 e).symm),
    fun hu => (mul_eq_zero.1 h2).resolve_left fun e => hu (Subtype.ext e)⟩

theorem between_mem {a b : stdSimplex ℝ (Fin 3)} (ha : a.1 ∈ idealTriangle)
    (hb : b.1 ∈ idealTriangle) (u : unitInterval) : (between u a b).1 ∈ idealTriangle :=
  ⟨(between u a b).2, fun i => ne_of_lt <| convex_Iio (1 : ℝ) (idealTriangle_lt_one ha i)
    (idealTriangle_lt_one hb i) (sub_nonneg.2 u.2.2) u.2.1 (by ring)⟩

/-- The middles of the sides with one label are one point. -/
theorem mk_sideMiddle {side : F → Fin 3 → E} {f g : F} {k l : Fin 3} (h : side f k = side g l) :
    IdealRealization.mk side f ⟨_, sideMiddle_mem k⟩ =
      IdealRealization.mk side g ⟨_, sideMiddle_mem l⟩ := by
  by_cases e : (f, k) = (g, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl
  · refine Quot.sound ⟨k, l, e, h, ?_⟩
    fin_cases k <;> fin_cases l <;> simp [sideMiddle]

/-- Points of two sides that are one point in the glued surface remain so on their ways to the
middles of the sides. -/
theorem mk_between_sideMiddle {side : F → Fin 3 → E} {f g : F} {k l : Fin 3}
    {x y : stdSimplex ℝ (Fin 3)} (hk : x.1 (k + 2) = 0) (hl : y.1 (l + 2) = 0) {hx hy}
    (h : IdealRealization.mk side f ⟨x.1, hx⟩ = IdealRealization.mk side g ⟨y.1, hy⟩)
    (u : unitInterval) :
    IdealRealization.mk side f ⟨_, between_mem (sideMiddle_mem k) hx u⟩ =
      IdealRealization.mk side g ⟨_, between_mem (sideMiddle_mem l) hy u⟩ := by
  let w : (p : (_ : F) × idealTriangle) → Fin 3 → (_ : F) × idealTriangle := fun p m =>
    ⟨p.1, (between u (sideMiddle m) ⟨p.2.1, p.2.2.1⟩).1, between_mem (sideMiddle_mem m) p.2.2 u⟩
  -- the points of the sides that go on their ways with `x`
  let P : (_ : F) × idealTriangle → Prop := fun p => ∃ m, p.2.1 (m + 2) = 0 ∧
    (Quot.mk (SideGlued side) (w p m)) = Quot.mk _ (w ⟨f, x.1, hx⟩ k)
  have hP : ∀ p q, SideGlued side p q → P p → P q := by
    rintro p q ⟨m, n, hne, hs, hm, hn, h1, h2⟩ ⟨m', hm', e⟩
    obtain rfl := side_unique p.2.2 hm hm'
    refine ⟨n, hn, (Quot.sound ?_).trans e⟩
    refine ⟨n, m, hne.symm, hs.symm, ?_⟩
    simp only [w, between_apply, hm, hn, h1, h2]
    fin_cases m <;> fin_cases n <;> simp [sideMiddle]
  have key : P ⟨g, ⟨y.1, hy⟩⟩ := by
    have := congrArg (Quot.lift P fun p q h => propext ⟨hP p q h, hP q p h.symm⟩) h
    exact this.mp ⟨k, hk, rfl⟩
  obtain ⟨m, hm, e⟩ := key
  obtain rfl := side_unique hy hm hl
  exact e.symm

/-- Triangles in which a side of each lies on the same edge as a side of the next are run through
by a curve, from a given vertex of the first to a given vertex of the last. -/
theorem exists_curve_through {side : F → Fin 3 → E} {face : Fin (d + 1) → F}
    {exit entry : Fin d → Fin 3}
    (hside : ∀ j, side (face j.castSucc) (exit j) = side (face j.succ) (entry j)) (v w : Fin 3) :
    ∃ (γ : C(Ioo (0 : ℝ) (d + 1), IdealRealization side))
      (x : Fin (d + 1) → C(unitInterval, stdSimplex ℝ (Fin 3))),
      x 0 0 = oppositeVertex v ∧ x (Fin.last d) 1 = oppositeVertex w ∧
      (∀ j : Fin d, x j.castSucc 1 = sideMiddle (exit j) ∧ x j.succ 0 = sideMiddle (entry j)) ∧
      (∀ j s, s ≠ 0 → s ≠ 1 → ∀ i, 0 < (x j s).1 i) ∧
      ∀ (j : Fin (d + 1)) (s : unitInterval) (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1)),
        ∃ hx : (x j s).1 ∈ idealTriangle,
          γ ⟨(j : ℕ) + s, h⟩ = IdealRealization.mk side (face j) ⟨(x j s).1, hx⟩ := by
  choose x hx0 hx1 hxi using fun j : Fin (d + 1) => exists_path_inside
    (Fin.cases (oppositeVertex v) (fun j => sideMiddle (entry j)) j : stdSimplex ℝ (Fin 3))
    (Fin.lastCases (oppositeVertex w) (fun j => sideMiddle (exit j)) j)
  have h1 : ∀ j : Fin d, x j.castSucc 1 = sideMiddle (exit j) := fun j => by simp [hx1]
  have h0 : ∀ j : Fin d, x j.succ 0 = sideMiddle (entry j) := fun j => by simp [hx0]
  have hm : ∀ (j : Fin (d + 1)) (s : unitInterval), ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1) →
      (x j s).1 ∈ idealTriangle := fun j s h => mem_idealTriangle_of_piece (hxi j)
    (fun e => by
      subst e
      exact Fin.cases (fun h => by simp at h) (fun i _ => h0 i ▸ sideMiddle_mem _) j h)
    (fun e => by
      subst e
      exact Fin.lastCases (fun h => by simp at h) (fun i _ => h1 i ▸ sideMiddle_mem _) j h)
  obtain ⟨H, hH⟩ := exists_glued_curve (side := side) (face := face) (U := Unit)
    (fun j => (x j).comp ⟨Prod.snd, continuous_snd⟩) (fun j _ => hm j) fun j _ h h' => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, h0, h1]
      exact mk_sideMiddle (hside j)
  exact ⟨H.comp ⟨fun t => ((), t), by fun_prop⟩, x, by simp [hx0], by simp [hx1],
    fun j => ⟨h1 j, h0 j⟩, hxi, fun j s h => ⟨hm j s h, hH j () s h⟩⟩

/-- If no triangle is left by the side by which it was entered, then the curve can be chosen so that
no side has both ends of a piece. -/
theorem exists_minimal_curve {side : F → Fin 3 → E} {face : Fin (d + 2) → F}
    {exit entry : Fin (d + 1) → Fin 3}
    (hside : ∀ j, side (face j.castSucc) (exit j) = side (face j.succ) (entry j))
    (hturn : ∀ j j' : Fin (d + 1), (j : ℕ) + 1 = j' → entry j ≠ exit j') :
    ∃ (γ : C(Ioo (0 : ℝ) ((d + 1 : ℕ) + 1), IdealRealization side))
      (x : Fin (d + 2) → C(unitInterval, stdSimplex ℝ (Fin 3))),
      (x 0 0).1 (exit 0 + 2) = 1 ∧ (x (Fin.last _) 1).1 (entry (Fin.last d) + 2) = 1 ∧
      (∀ j, x j.castSucc 1 = sideMiddle (exit j) ∧ x j.succ 0 = sideMiddle (entry j)) ∧
      (∀ j k, (x j 0).1 k = 0 → (x j 1).1 k ≠ 0) ∧
      (∀ j s, s ≠ 0 → s ≠ 1 → ∀ i, 0 < (x j s).1 i) ∧
      ∀ (j : Fin (d + 2)) (s : unitInterval)
        (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) ((d + 1 : ℕ) + 1)), ∃ hx : (x j s).1 ∈ idealTriangle,
          γ ⟨(j : ℕ) + s, h⟩ = IdealRealization.mk side (face j) ⟨(x j s).1, hx⟩ := by
  obtain ⟨γ, x, h0, h1, hx, hp, hγ⟩ := exists_curve_through (side := side) (face := face) hside
    (exit 0) (entry (Fin.last d))
  have hm : ∀ k l, (sideMiddle l).1 k = 0 ↔ k = l + 2 := fun k l => by simp [sideMiddle]
  have hv : ∀ k l, (oppositeVertex l).1 k = 0 ↔ k ≠ l + 2 := fun k l => by
    simp [oppositeVertex, Pi.single_apply]
  refine ⟨γ, x, by simp [h0, oppositeVertex], by simp [h1, oppositeVertex], hx, fun j k => ?_, hp,
    hγ⟩
  refine Fin.cases (fun e e' => ?_) (fun i => Fin.lastCases (fun e e' => ?_) (fun i e e' => ?_) i) j
  · rw [h0, hv] at e
    exact e ((hm _ _).1 ((hx 0).1 ▸ e'))
  · rw [(hx _).2, hm] at e
    exact (hv _ _).1 (h1 ▸ e') e
  · rw [(hx _).2, hm] at e
    rw [Fin.succ_castSucc, (hx _).1, hm, e] at e'
    exact hturn i.castSucc i.succ (by simp) (add_right_cancel e')

end MarkedSurface
