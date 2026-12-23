/-
The recorded rectangles of a toroidal grid are the embedded rectangles of the torus.
-/
import Canon.Lemmas.Brouwer.Rectangle
import Canon.Lemmas.Grid.Arc
import Canon.Lemmas.Grid.StabilizationBlock
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Rectangles on the torus

`Grid.RectB` records a rectangle of a toroidal grid of size `n` by four numbers. Here it is compared
with subsets of the torus `ℝ / n × ℝ / n`, whose vertical and horizontal circles consist of the
points with integral first and second coordinate.

An embedded rectangle is the image of the unit square under a continuous injective map that takes
the left and the right side into vertical circles and the lower and the upper side into horizontal
ones. The map lifts to the plane, where the image is the rectangle between four lines, so that the
image in the torus is the region which the record describes.

## Main results

* `Grid.RectB.bijOn_region`: the recorded rectangles correspond to the embedded rectangles.
* `Grid.RectB.toTorus_mem_interior_region_iff`: a marking in the square `c` lies in the interior of
  a rectangle exactly when the 2-chain of the rectangle contains `c`.
-/

open Set unitInterval Topology

namespace Grid

section Circle

variable {p u v : ℝ}

theorem coe_eq_coe_iff {x y : ℝ} : (x : AddCircle p) = y ↔ ∃ k : ℤ, y = x + k * p := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_comm (b := y - x), sub_eq_iff_eq_add']

theorem coe_mem_image_iff {S : Set ℝ} {x : ℝ} :
    (x : AddCircle p) ∈ ((↑) : ℝ → AddCircle p) '' S ↔ ∃ k : ℤ, x + k * p ∈ S := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨k, rfl⟩ := coe_eq_coe_iff.1 h.symm
    exact ⟨k, hy⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, (coe_eq_coe_iff.2 ⟨k, rfl⟩).symm⟩

theorem injOn_coe_Icc (h : v < u + p) : InjOn ((↑) : ℝ → AddCircle p) (Icc u v) := by
  intro x hx y hy hxy
  obtain ⟨k, rfl⟩ := coe_eq_coe_iff.1 hxy
  have h1 : (k : ℝ) < 1 := by
    by_contra! h
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h2 : (-1 : ℝ) < k := by
    by_contra! h
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : (-1 : ℤ) < k := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simp

/-- The complement of an arc is the arc between its endpoints on the other side. -/
theorem coe_notMem_arc (huv : u ≤ v) {x : ℝ} (hx : x ∈ Ioo v (u + p)) :
    (x : AddCircle p) ∉ ((↑) : ℝ → AddCircle p) '' Icc u v := by
  rintro h
  obtain ⟨k, hk⟩ := coe_mem_image_iff.1 h
  have h2 : (-1 : ℝ) < k := by
    by_contra! h
    nlinarith [hk.1, hk.2, hx.1, hx.2]
  have h3 : (k : ℝ) < 0 := by
    by_contra! h
    nlinarith [hk.1, hk.2, hx.1, hx.2]
  have h4 : (-1 : ℤ) < k := by exact_mod_cast h2
  have h5 : k < 0 := by exact_mod_cast h3
  omega

/-- An arc of the circle that is not the whole circle has the open arc as its interior. -/
theorem interior_image_Icc (huv : u ≤ v) (hp : v < u + p) :
    interior (((↑) : ℝ → AddCircle p) '' Icc u v) = (↑) '' Ioo u v := by
  apply Subset.antisymm
  · have h1 : ((↑) : ℝ → AddCircle p) '' Icc v (u + p) ⊆
        closure (((↑) : ℝ → AddCircle p) '' Icc u v)ᶜ := by
      rw [← closure_Ioo hp.ne]
      refine (image_closure_subset_closure_image (AddCircle.continuous_mk' p)).trans
        (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact coe_notMem_arc huv hy
    rw [closure_compl] at h1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := interior_subset hx
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, rfl⟩
    · rintro rfl
      exact h1 ⟨u + p, ⟨hp.le, le_rfl⟩, AddCircle.coe_add_period p u⟩ hx
    · rintro rfl
      exact h1 ⟨y, ⟨le_rfl, hp.le⟩, rfl⟩ hx
  · exact interior_maximal (image_mono Ioo_subset_Icc_self)
      (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)

/-- A path in the line over a single point of the circle is constant. -/
theorem eq_of_coe_eq {g : I → ℝ} (hg : Continuous g) {x : AddCircle p}
    (h : ∀ t, (g t : AddCircle p) = x) (s t : I) : g s = g t :=
  (AddCircle.isCoveringMap_coe p).const_of_comp hg (fun _ _ => (h _).trans (h _).symm) s t

/-- A map of the unit square to the circle lifts to the line. -/
theorem exists_lift (f : C(I × I, AddCircle p)) :
    ∃ F : C(I × I, ℝ), ∀ x, (F x : AddCircle p) = f x := by
  let g : C(ℝ × ℝ, AddCircle p) :=
    ⟨fun x => f (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2), by fun_prop⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (g (0, 0))
  obtain ⟨F, hF, -⟩ :=
    (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts g (0, 0) y hy
  refine ⟨⟨fun x => F (x.1, x.2), by fun_prop⟩, fun x => ?_⟩
  have := congrFun hF.2 ((x.1 : ℝ), (x.2 : ℝ))
  simpa [g] using this

end Circle

variable {n : ℕ}

section Arc

/-- The first number after `a` that is congruent to `b` modulo `n`. -/
def arcEnd (a b : Fin n) : ℝ := if a < b then b else b + n

theorem lt_arcEnd (a b : Fin n) : (a : ℝ) < arcEnd a b := by
  unfold arcEnd
  split_ifs with h
  · exact_mod_cast h
  · have : (a : ℝ) < n := by exact_mod_cast a.isLt
    have : (0 : ℝ) ≤ b := by positivity
    linarith

theorem arcEnd_lt {a b : Fin n} (h : a ≠ b) : arcEnd a b < a + n := by
  unfold arcEnd
  split_ifs with h'
  · have : (b : ℝ) < n := by exact_mod_cast b.isLt
    have : (0 : ℝ) ≤ a := by positivity
    linarith
  · have : (b : ℝ) < a := by exact_mod_cast lt_of_le_of_ne (not_lt.1 h') h.symm
    linarith

theorem coe_arcEnd (a b : Fin n) : (arcEnd a b : AddCircle (n : ℝ)) = (b : ℝ) := by
  unfold arcEnd
  split_ifs
  · rfl
  · exact AddCircle.coe_add_period _ _

theorem coe_fin_injective : Function.Injective fun i : Fin n => ((i : ℝ) : AddCircle (n : ℝ)) := by
  intro i j h
  obtain ⟨k, hk⟩ := coe_eq_coe_iff.1 h
  have hk' : (j.1 : ℤ) = i.1 + k * n := by exact_mod_cast hk
  have hi := i.isLt
  have hj := j.isLt
  have h1 : k < 1 := by
    by_contra! h
    nlinarith
  have h2 : -1 < k := by
    by_contra! h
    nlinarith
  obtain rfl : k = 0 := by omega
  omega

theorem exists_mem_Icc_natCast {u v : ℕ} (h : u < v) {y : ℝ} (hy : y ∈ Icc (u : ℝ) v) :
    ∃ m : ℕ, u ≤ m ∧ m < v ∧ y ∈ Icc (m : ℝ) (m + 1) := by
  rcases hy.2.eq_or_lt with rfl | hv
  · refine ⟨v - 1, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]
    constructor <;> push_cast <;> linarith
  · have h0 : 0 ≤ y := (Nat.cast_nonneg u).trans hy.1
    exact ⟨⌊y⌋₊, Nat.le_floor hy.1, (Nat.floor_lt h0).2 hv, Nat.floor_le h0,
      (Nat.lt_floor_add_one y).le⟩

/-- The unit segments counted by `InArc a b` make up the arc from `a` to `b`. -/
theorem iUnion_arc {a b : Fin n} (h : a ≠ b) :
    ⋃ i ∈ {i | InArc a b i}, ((↑) : ℝ → AddCircle (n : ℝ)) '' Icc (i : ℝ) (i + 1) =
      (↑) '' Icc (a : ℝ) (arcEnd a b) := by
  have he : arcEnd a b = ((if a < b then b.1 else b.1 + n : ℕ) : ℝ) := by
    unfold arcEnd
    split_ifs <;> push_cast <;> rfl
  have hab : a.1 < if a < b then b.1 else b.1 + n := by
    split_ifs with h'
    · exact h'
    · omega
  apply Subset.antisymm
  · refine iUnion₂_subset fun i hi => ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hia : a ≤ i
    · refine ⟨y, ⟨(Nat.cast_le.2 hia).trans hy.1, hy.2.trans ?_⟩, rfl⟩
      rw [he]
      have : i.1 + 1 ≤ if a < b then b.1 else b.1 + n := by
        have := i.isLt
        rcases hi with hi | hi <;> split_ifs <;> omega
      exact_mod_cast this
    · refine ⟨y + n, ⟨?_, ?_⟩, AddCircle.coe_add_period _ _⟩
      · have : a.1 ≤ i.1 + n := by omega
        have : (a : ℝ) ≤ i + n := by exact_mod_cast this
        linarith [hy.1]
      · rw [he]
        have : i.1 + 1 + n ≤ if a < b then b.1 else b.1 + n := by
          have := i.isLt
          rcases hi with hi | hi <;> split_ifs <;> omega
        have : (i : ℝ) + 1 + n ≤ ((if a < b then b.1 else b.1 + n : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith [hy.2]
  · rintro _ ⟨y, hy, rfl⟩
    rw [he] at hy
    obtain ⟨m, h1, h2, h3⟩ := exists_mem_Icc_natCast hab hy
    simp only [mem_iUnion, mem_ofPred_eq]
    by_cases hm : m < n
    · refine ⟨⟨m, hm⟩, ?_, y, h3, rfl⟩
      unfold InArc
      simp only [Fin.le_def, Fin.lt_def]
      split_ifs at h2 <;> omega
    · refine ⟨⟨m - n, ?_⟩, ?_, y - n, ?_, ?_⟩
      · have := b.isLt
        split_ifs at h2 <;> omega
      · unfold InArc
        simp only [Fin.le_def, Fin.lt_def]
        have := b.isLt
        split_ifs at h2 <;> omega
      · rw [Nat.cast_sub (not_lt.1 hm)]
        constructor <;> linarith [h3.1, h3.2]
      · exact (AddCircle.coe_add_period (n : ℝ) (y - n)).symm.trans (by rw [sub_add_cancel])

theorem coe_mem_image_arcEnd_iff (a b : Fin n) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) n) :
    (x : AddCircle (n : ℝ)) ∈ ((↑) : ℝ → AddCircle (n : ℝ)) '' Ioo (a : ℝ) (arcEnd a b) ↔
      a < b ∧ (a : ℝ) < x ∧ x < b ∨ b ≤ a ∧ ((a : ℝ) < x ∨ x < b) := by
  have ha : (a : ℝ) < n := by exact_mod_cast a.isLt
  have hb : (b : ℝ) < n := by exact_mod_cast b.isLt
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  obtain ⟨hx0, hxn⟩ := hx
  have hn : (0 : ℝ) < n := hx0.trans_lt hxn
  rw [coe_mem_image_iff]
  unfold arcEnd
  constructor
  · rintro ⟨k, h1, h2⟩
    have h3 : arcEnd a b < 2 * n := by
      unfold arcEnd
      split_ifs <;> linarith
    have h4 : (-1 : ℝ) < k := by
      by_contra! h
      nlinarith
    have h5 : (k : ℝ) < 2 := by
      by_contra! h
      change _ < arcEnd a b at h2
      nlinarith
    have h6 : (-1 : ℤ) < k := by exact_mod_cast h4
    have h7 : k < 2 := by exact_mod_cast h5
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [Int.cast_zero, zero_mul, add_zero] at h1 h2
      split_ifs at h2 with h
      · exact .inl ⟨h, h1, h2⟩
      · exact .inr ⟨not_lt.1 h, .inl h1⟩
    · rw [Int.cast_one, one_mul] at h1 h2
      split_ifs at h2 with h
      · linarith
      · exact .inr ⟨not_lt.1 h, .inr (by linarith)⟩
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1 | h1⟩)
    · exact ⟨0, by simpa using h1, by simpa [h] using h2⟩
    · exact ⟨0, by simpa using h1, by simp [h.not_gt]; linarith⟩
    · exact ⟨1, by simp; linarith, by simp [h.not_gt]; linarith⟩

/-- A point inside the unit segment from `i` to `i + 1` lies on the open arc from `a` to `b` exactly
when `InArc a b` counts this segment. -/
theorem coe_add_mem_arc_iff {a b : Fin n} (h : a ≠ b) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((i + s : ℝ) : AddCircle (n : ℝ)) ∈
      ((↑) : ℝ → AddCircle (n : ℝ)) '' Ioo (a : ℝ) (arcEnd a b) ↔ InArc a b i := by
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h1 : (a : ℝ) < i + s ↔ a ≤ i := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : (a : ℝ) < i + 1 := h.trans (by linarith [hs.2])
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · have : (a : ℝ) ≤ i := by exact_mod_cast h
      linarith [hs.1]
  have h2 : (i + s : ℝ) < b ↔ i < b := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : (i : ℝ) < b := lt_trans (by linarith [hs.1]) h
      exact_mod_cast this
    · have : (i : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [hs.2]
  rw [coe_mem_image_arcEnd_iff _ _ ⟨by linarith [hs.1, (Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i)],
    by linarith [hs.2]⟩, h1, h2]
  unfold InArc
  omega

/-- The point `i` lies on the open arc from `a` to `b` exactly when `InOpenArc a b i` holds. -/
theorem coe_mem_arc_iff {a b : Fin n} (h : a ≠ b) (i : Fin n) :
    ((i : ℝ) : AddCircle (n : ℝ)) ∈
      ((↑) : ℝ → AddCircle (n : ℝ)) '' Ioo (a : ℝ) (arcEnd a b) ↔ InOpenArc a b i := by
  rw [coe_mem_image_arcEnd_iff _ _ ⟨Nat.cast_nonneg _, Nat.cast_lt.2 i.isLt⟩, Nat.cast_lt,
    Nat.cast_lt, h.symm.le_iff_lt]
  unfold InOpenArc
  omega

theorem eq_of_inArc_iff {a b a' b' : Fin n} (h : a' ≠ b')
    (hi : ∀ i, InArc a b i ↔ InArc a' b' i) : a = a' ∧ b = b' := by
  have h1 := hi a
  have h2 := hi a'
  have h3 := hi b
  have h4 := hi b'
  unfold InArc at h1 h2 h3 h4
  omega

/-- A segment of the line between points over `i` and `j` goes to the arc from `i` to `j`. -/
theorem image_Icc_of_lt {u v : ℝ} {i j : Fin n} (hu : (u : AddCircle (n : ℝ)) = (i : ℝ))
    (hv : (v : AddCircle (n : ℝ)) = (j : ℝ)) (h : u < v) (h' : v < u + n) :
    i ≠ j ∧ ((↑) : ℝ → AddCircle (n : ℝ)) '' Icc u v = (↑) '' Icc (i : ℝ) (arcEnd i j) := by
  obtain ⟨k, rfl⟩ := coe_eq_coe_iff.1 hu.symm
  obtain ⟨l, rfl⟩ := coe_eq_coe_iff.1 hv.symm
  have hi : (i : ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j : ℝ) < n := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hkl : l = k ∨ l = k + 1 := by
    have h1 : (k : ℝ) - 1 < l := by
      by_contra! h
      nlinarith
    have h2 : (l : ℝ) < k + 2 := by
      by_contra! h
      nlinarith
    have h1' : k - 1 < l := by exact_mod_cast h1
    have h2' : l < k + 2 := by exact_mod_cast h2
    omega
  have key : i ≠ j ∧ (j : ℝ) + l * n = arcEnd i j + k * n := by
    unfold arcEnd
    rcases hkl with rfl | rfl
    · have h1 : (i : ℝ) < j := by linarith
      have h2 : i < j := by exact_mod_cast h1
      exact ⟨h2.ne, by rw [if_pos h2]⟩
    · push_cast at h' ⊢
      have h1 : (j : ℝ) < i := by linarith
      have h2 : j < i := by exact_mod_cast h1
      exact ⟨h2.ne', by rw [if_neg h2.not_gt]; ring⟩
  refine ⟨key.1, ?_⟩
  rw [key.2, ← image_add_const_Icc, image_image]
  exact image_congr fun y _ => (coe_eq_coe_iff.2 ⟨k, rfl⟩).symm

/-- A segment of the line whose endpoints `u` and `v`, in either order, lie over points `i` and `j`
goes to the arc from `l` to `r`, where `l` and `r` are `i` and `j` in the order of the line. -/
theorem exists_image_uIcc {u v : ℝ} {i j : Fin n} (hu : (u : AddCircle (n : ℝ)) = (i : ℝ))
    (hv : (v : AddCircle (n : ℝ)) = (j : ℝ)) (h : u ≠ v)
    (h' : InjOn ((↑) : ℝ → AddCircle (n : ℝ)) (uIcc u v)) :
    ∃ (l r : Fin n) (s t : I), (s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0) ∧ l ≠ r ∧
      ((↑) : ℝ → AddCircle (n : ℝ)) '' uIcc u v = (↑) '' Icc (l : ℝ) (arcEnd l r) ∧
      ∀ g : I → AddCircle (n : ℝ), g 0 = u → g 1 = v → g s = (l : ℝ) ∧ g t = (r : ℝ) := by
  have key : ∀ {u v : ℝ}, u < v → InjOn ((↑) : ℝ → AddCircle (n : ℝ)) (Icc u v) → v < u + n := by
    intro u v h h'
    by_contra! hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast i.pos
    have := h' (mem_Icc.2 ⟨le_rfl, h.le⟩) (mem_Icc.2 ⟨by linarith, hn⟩)
      (AddCircle.coe_add_period (n : ℝ) u).symm
    linarith
  rcases h.lt_or_gt with h | h
  · rw [uIcc_of_le h.le] at h' ⊢
    obtain ⟨h1, h2⟩ := image_Icc_of_lt hu hv h (key h h')
    exact ⟨i, j, 0, 1, .inl ⟨rfl, rfl⟩, h1, h2, fun g h0 h1 => ⟨h0.trans hu, h1.trans hv⟩⟩
  · rw [uIcc_of_ge h.le] at h' ⊢
    obtain ⟨h1, h2⟩ := image_Icc_of_lt hv hu h (key h h')
    exact ⟨j, i, 1, 0, .inr ⟨rfl, rfl⟩, h1, h2, fun g h0 h1 => ⟨h1.trans hv, h0.trans hu⟩⟩

end Arc

/-- The torus that carries the grids of size `n`: the square `[0, n] × [0, n]` with opposite sides
identified. The vertical circle `i` is the set of points with first coordinate `i`, the horizontal
circle `j` the set of points with second coordinate `j`. -/
abbrev GridTorus (n : ℕ) : Type := AddCircle (n : ℝ) × AddCircle (n : ℝ)

/-- The point of the torus below a point of the plane. -/
def toTorus (n : ℕ) : ℝ × ℝ → GridTorus n := Prod.map (↑) (↑)

theorem continuous_toTorus : Continuous (toTorus n) :=
  (AddCircle.continuous_mk' _).prodMap (AddCircle.continuous_mk' _)

theorem toTorus_add (x y x' y' : ℝ) :
    toTorus n (x, y) + toTorus n (x', y') = toTorus n (x + x', y + y') := rfl

theorem toTorus_arcEnd_left (a b : Fin n) (x : ℝ) :
    toTorus n (arcEnd a b, x) = toTorus n (b, x) :=
  Prod.ext (coe_arcEnd a b) rfl

theorem toTorus_arcEnd_right (a b : Fin n) (x : ℝ) :
    toTorus n (x, arcEnd a b) = toTorus n (x, b) :=
  Prod.ext rfl (coe_arcEnd a b)

/-- An embedded rectangle with its sides on the circles of the grid, as a continuous map of the unit
square to the torus: it is injective, takes the left and the right side of the square into vertical
circles, and takes the lower and the upper side into horizontal circles. -/
structure IsEmbeddedRectangle (f : C(I × I, GridTorus n)) : Prop where
  injective : Function.Injective f
  exists_left : ∃ i : Fin n, ∀ t, (f (0, t)).1 = (i : ℝ)
  exists_right : ∃ i : Fin n, ∀ t, (f (1, t)).1 = (i : ℝ)
  exists_bottom : ∃ j : Fin n, ∀ s, (f (s, 0)).2 = (j : ℝ)
  exists_top : ∃ j : Fin n, ∀ s, (f (s, 1)).2 = (j : ℝ)

namespace RectB

/-- The region of the torus that a recorded rectangle covers: the union of the closed unit squares
of its 2-chain. -/
def region (r : RectB n) : Set (GridTorus n) :=
  ⋃ c ∈ {c | r.chain c = 1},
    toTorus n '' (Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Icc (c.2 : ℝ) (c.2 + 1))

theorem region_eq (r : RectB n) : r.region =
    ((↑) '' Icc (r.left : ℝ) (arcEnd r.left r.right)) ×ˢ
      ((↑) '' Icc (r.bottom : ℝ) (arcEnd r.bottom r.top)) := by
  rw [← iUnion_arc r.left_ne_right, ← iUnion_arc r.bottom_ne_top]
  ext ⟨x, y⟩
  unfold region toTorus
  simp only [prodMap_image_prod, mem_iUnion, mem_prod, exists_prop, mem_ofPred_eq, Prod.exists,
    chain_eq_one_iff]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, hx, hy⟩
    exact ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩
  · rintro ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩
    exact ⟨i, j, ⟨hi, hj⟩, hx, hy⟩

theorem interior_region (r : RectB n) : interior r.region =
    ((↑) '' Ioo (r.left : ℝ) (arcEnd r.left r.right)) ×ˢ
      ((↑) '' Ioo (r.bottom : ℝ) (arcEnd r.bottom r.top)) := by
  rw [r.region_eq, interior_prod_eq,
    interior_image_Icc (lt_arcEnd _ _).le (arcEnd_lt r.left_ne_right),
    interior_image_Icc (lt_arcEnd _ _).le (arcEnd_lt r.bottom_ne_top)]

/-- A point in the open unit square `c`, such as a marking of a grid diagram, lies in the interior
of a rectangle exactly when `c` belongs to the 2-chain of the rectangle. -/
theorem toTorus_mem_interior_region_iff (r : RectB n) (c : Fin n × Fin n) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    toTorus n (c.1 + s, c.2 + t) ∈ interior r.region ↔ r.chain c = 1 := by
  rw [r.interior_region, chain_eq_one_iff, ← coe_add_mem_arc_iff r.left_ne_right _ hs,
    ← coe_add_mem_arc_iff r.bottom_ne_top _ ht]
  rfl

theorem region_injective : Function.Injective (region (n := n)) := by
  intro r r' h
  have h1 : ∀ i j, InArc r.left r.right i ∧ InArc r.bottom r.top j ↔
      InArc r'.left r'.right i ∧ InArc r'.bottom r'.top j := fun i j => by
    rw [← r.chain_eq_one_iff, ← r'.chain_eq_one_iff, ← r.toTorus_mem_interior_region_iff (i, j)
      (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num),
      ← r'.toTorus_mem_interior_region_iff (i, j) (s := 1 / 2) (t := 1 / 2) (by norm_num)
        (by norm_num), h]
  have h2 := (h1 _ _).1 ⟨inArc_left r.left_ne_right, inArc_left r.bottom_ne_top⟩
  obtain ⟨h3, h4⟩ := eq_of_inArc_iff r'.left_ne_right fun i => by
    simpa [h2.2, inArc_left r.bottom_ne_top] using h1 i r.bottom
  obtain ⟨h5, h6⟩ := eq_of_inArc_iff r'.bottom_ne_top fun j => by
    simpa [h2.1, inArc_left r.left_ne_right] using h1 r.left j
  cases r
  cases r'
  simp_all

end RectB

/-- An embedded rectangle covers the region of a recorded one, and its sides lie on the recorded
circles: the two vertical sides are the images of the sides `s` and `s'` of the square, the two
horizontal ones the images of the sides `t` and `t'`. -/
theorem IsEmbeddedRectangle.exists_rect {f : C(I × I, GridTorus n)} (hf : IsEmbeddedRectangle f) :
    ∃ (r : RectB n) (s s' t t' : I), (s = 0 ∧ s' = 1 ∨ s = 1 ∧ s' = 0) ∧
      (t = 0 ∧ t' = 1 ∨ t = 1 ∧ t' = 0) ∧ range f = r.region ∧
      (∀ x, (f (s, x)).1 = (r.left : ℝ)) ∧ (∀ x, (f (s', x)).1 = (r.right : ℝ)) ∧
      (∀ x, (f (x, t)).2 = (r.bottom : ℝ)) ∧ ∀ x, (f (x, t')).2 = (r.top : ℝ) := by
  obtain ⟨F₁, hF₁⟩ : ∃ F : C(I × I, ℝ), ∀ x, (F x : AddCircle (n : ℝ)) = (f x).1 :=
    exists_lift (ContinuousMap.fst.comp f)
  obtain ⟨F₂, hF₂⟩ : ∃ F : C(I × I, ℝ), ∀ x, (F x : AddCircle (n : ℝ)) = (f x).2 :=
    exists_lift (ContinuousMap.snd.comp f)
  obtain ⟨i, hi⟩ := hf.exists_left
  obtain ⟨j, hj⟩ := hf.exists_right
  obtain ⟨k, hk⟩ := hf.exists_bottom
  obtain ⟨l, hl⟩ := hf.exists_top
  let F : C(I × I, ℝ × ℝ) := F₁.prodMk F₂
  have hF : ∀ x, toTorus n (F x) = f x := fun x => Prod.ext (hF₁ x) (hF₂ x)
  have hinj : Function.Injective F := fun x y h => hf.injective (by rw [← hF, ← hF, h])
  have ha : ∀ t, (F (0, t)).1 = F₁ (0, 0) := fun t =>
    eq_of_coe_eq (g := fun t => F₁ (0, t)) (by fun_prop) (fun t => (hF₁ _).trans (hi t)) t 0
  have hb : ∀ t, (F (1, t)).1 = F₁ (1, 0) := fun t =>
    eq_of_coe_eq (g := fun t => F₁ (1, t)) (by fun_prop) (fun t => (hF₁ _).trans (hj t)) t 0
  have hc : ∀ s, (F (s, 0)).2 = F₂ (0, 0) := fun s =>
    eq_of_coe_eq (g := fun s => F₂ (s, 0)) (by fun_prop) (fun s => (hF₂ _).trans (hk s)) s 0
  have hd : ∀ s, (F (s, 1)).2 = F₂ (0, 1) := fun s =>
    eq_of_coe_eq (g := fun s => F₂ (s, 1)) (by fun_prop) (fun s => (hF₂ _).trans (hl s)) s 0
  have hr := Brouwer.range_eq_uIcc_prod_uIcc F hinj ha hb hc hd
  have hT : InjOn (toTorus n) (uIcc (F₁ (0, 0)) (F₁ (1, 0)) ×ˢ uIcc (F₂ (0, 0)) (F₂ (0, 1))) := by
    rw [← hr]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hF, hF] at h
    rw [hf.injective h]
  have hab : F₁ (0, 0) ≠ F₁ (1, 0) := fun h => zero_ne_one (congrArg Prod.fst (hinj (Prod.ext
    ((ha 0).trans (h.trans (hb 0).symm)) ((hc 0).trans (hc 1).symm))))
  have hcd : F₂ (0, 0) ≠ F₂ (0, 1) := fun h => zero_ne_one (congrArg Prod.snd (hinj (Prod.ext
    ((ha 0).trans (ha 1).symm) ((hc 0).trans (h.trans (hd 0).symm)))))
  obtain ⟨a, b, s, s', hs, hab', himg, hg⟩ := exists_image_uIcc ((hF₁ _).trans (hi 0))
    ((hF₁ _).trans (hj 0)) hab fun x hx y hy h => congrArg Prod.fst
      (hT (mk_mem_prod hx left_mem_uIcc) (mk_mem_prod hy left_mem_uIcc) (Prod.ext h rfl))
  obtain ⟨c, d, t, t', ht, hcd', himg', hg'⟩ := exists_image_uIcc ((hF₂ _).trans (hk 0))
    ((hF₂ _).trans (hl 0)) hcd fun x hx y hy h => congrArg Prod.snd
      (hT (mk_mem_prod left_mem_uIcc hx) (mk_mem_prod left_mem_uIcc hy) (Prod.ext rfl h))
  have hv := fun x => hg (fun s => (f (s, x)).1) ((hi x).trans ((hi 0).symm.trans (hF₁ _).symm))
    ((hj x).trans ((hj 0).symm.trans (hF₁ _).symm))
  have hh := fun x => hg' (fun t => (f (x, t)).2) ((hk x).trans ((hk 0).symm.trans (hF₂ _).symm))
    ((hl x).trans ((hl 0).symm.trans (hF₂ _).symm))
  refine ⟨⟨a, b, c, d, hab', hcd'⟩, s, s', t, t', hs, ht, ?_, fun x => (hv x).1, fun x => (hv x).2,
    fun x => (hh x).1, fun x => (hh x).2⟩
  have h1 : range f = toTorus n '' range F := by
    rw [← range_comp]
    exact congrArg range (funext fun x => (hF x).symm)
  rw [RectB.region_eq, h1, hr]
  unfold toTorus
  rw [prodMap_image_prod, himg, himg']

/-- Every recorded rectangle is the region of an embedded one. -/
theorem RectB.exists_isEmbeddedRectangle (r : RectB n) :
    ∃ f : C(I × I, GridTorus n), IsEmbeddedRectangle f ∧ range f = r.region := by
  obtain ⟨a, b, c, d, hab, hcd⟩ := r
  have h1 := lt_arcEnd a b
  have h3 := lt_arcEnd c d
  have hseg : ∀ {u v : ℝ}, u < v → ∀ s : I, u + s * (v - u) ∈ Icc u v := by
    intro u v h s
    constructor <;> nlinarith [s.2.1, s.2.2]
  let f : C(I × I, GridTorus n) := ⟨fun x => toTorus n (a + x.1 * (arcEnd a b - a),
    c + x.2 * (arcEnd c d - c)), continuous_toTorus.comp (by fun_prop)⟩
  have hf : ∀ s t, f (s, t) = toTorus n (a + s * (arcEnd a b - a), c + t * (arcEnd c d - c)) :=
    fun _ _ => rfl
  refine ⟨f, ⟨?_, ⟨a, fun t => ?_⟩, ⟨b, fun t => ?_⟩, ⟨c, fun s => ?_⟩, ⟨d, fun s => ?_⟩⟩, ?_⟩
  · rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have e1 := injOn_coe_Icc (arcEnd_lt hab) (hseg h1 s) (hseg h1 s') (congrArg Prod.fst h)
    have e2 := injOn_coe_Icc (arcEnd_lt hcd) (hseg h3 t) (hseg h3 t') (congrArg Prod.snd h)
    exact Prod.ext (Subtype.ext (mul_right_cancel₀ (sub_pos.2 h1).ne' (add_left_cancel e1)))
      (Subtype.ext (mul_right_cancel₀ (sub_pos.2 h3).ne' (add_left_cancel e2)))
  · simp [hf, toTorus]
  · simpa [hf, toTorus] using coe_arcEnd a b
  · simp [hf, toTorus]
  · simpa [hf, toTorus] using coe_arcEnd c d
  · rw [RectB.region_eq, ← prodMap_image_prod]
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, mk_mem_prod (hseg h1 x.1) (hseg h3 x.2), rfl⟩
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hx1 : (x - a) / (arcEnd a b - a) ∈ I := ⟨div_nonneg (sub_nonneg.2 hx.1) (by linarith),
        (div_le_one (sub_pos.2 h1)).2 (by linarith [hx.2])⟩
      have hy1 : (y - c) / (arcEnd c d - c) ∈ I := ⟨div_nonneg (sub_nonneg.2 hy.1) (by linarith),
        (div_le_one (sub_pos.2 h3)).2 (by linarith [hy.2])⟩
      refine ⟨(⟨_, hx1⟩, ⟨_, hy1⟩), ?_⟩
      rw [hf]
      simp only [div_mul_cancel₀ _ (sub_pos.2 h1).ne', div_mul_cancel₀ _ (sub_pos.2 h3).ne',
        add_sub_cancel]
      rfl

/-- **Recorded and embedded rectangles.** Every embedded rectangle of the torus with its sides on
the circles of the grid is the region of exactly one recorded rectangle, and every recorded
rectangle is the region of an embedded one. -/
theorem RectB.bijOn_region : BijOn (RectB.region (n := n)) univ
    {R | ∃ f, IsEmbeddedRectangle f ∧ range f = R} := by
  refine ⟨fun r _ => r.exists_isEmbeddedRectangle, RectB.region_injective.injOn, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨r, -, -, -, -, -, -, h, -⟩ := hf.exists_rect
  exact ⟨r, mem_univ r, h.symm⟩

end Grid
