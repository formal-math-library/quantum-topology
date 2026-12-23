/-
The rectangles of the cat map.
-/
import Canon.Lemmas.Links2.Graph.CatMap
import Canon.Lemmas.Links2.RectangleSurface.CircleFolding
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The rectangles of the cat map

The map `a ↦ a a b`, `b ↦ a b` of two loops on the torus belongs to the cat map.  Its rectangles are
two squares whose sides are in the golden section.  Glued together they are the torus: translates of
the two squares tile the plane, and the periods of the tiling are orthogonal.  The cat map is the
homeomorphism that stretches the squares.

## Main definitions

* `Published2.RectangleSurface.CatMap.folding`: the rectangles.
* `Published2.RectangleSurface.CatMap.homeomorph`: the glued surface is the torus.
* `Published2.RectangleSurface.CatMap.cat`: the cat map of the torus.
-/

noncomputable section

namespace Published2.RectangleSurface

open Set

namespace CatMap

open GraphHomology GraphMap

/-- The golden ratio less one. -/
def g : ℝ := Real.goldenRatio - 1

theorem g_mul_g : g * g = 1 - g := by
  have := Real.goldenRatio_sq
  unfold g
  linear_combination this

theorem g_mem : 3 / 5 < g ∧ g < 5 / 8 := by
  have h0 : 0 < g := sub_pos.2 Real.one_lt_goldenRatio
  constructor <;> nlinarith [g_mul_g]

/-- The side lengths of the rectangles, which are squares. -/
def side : Fin 4 → ℝ := ![g / 2, (1 - g) / 2, g / 2, (1 - g) / 2]

theorem sum_side : ∑ i, side i = 1 := by
  simp [side, Fin.sum_univ_four]
  ring

/-- The positions of the left sides on the circle around the face. -/
def facePos : Fin 4 → ℝ := ![(1 - g) / 2, 0, 1 - g / 2, 1 / 2]

/-- The positions of the ends on the circle around the vertex. -/
def vertexPos : Fin 4 → ℝ := ![0, g / 2, 1 / 2, 1 / 2 + g / 2]

theorem facePerm_apply (i : Fin 4) : torusLoops.facePerm i = i + 3 := by
  revert i
  decide

theorem next_apply (i : Fin 4) : torusLoops.next i = i + 1 := by
  revert i
  decide

/-- Real numbers that differ by an integer give the same point of the circle of length one. -/
theorem coe_eq_iff {x y : ℝ} : (x : UnitAddCircle) = y ↔ ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- The folding of the circle around the face. -/
def faces : CircleFolding torusLoops.facePerm side :=
  normFolding facePos (by decide) sum_side fun d => by
    rw [facePerm_apply, coe_eq_iff]
    fin_cases d
    · exact ⟨0, by simp [facePos, side]; ring⟩
    · exact ⟨0, by simp [facePos, side]⟩
    · exact ⟨-1, by simp [facePos, side]⟩
    · exact ⟨0, by simp [facePos, side]; ring⟩

/-- The folding of the circle around the vertex. -/
def vertices : CircleFolding torusLoops.next side :=
  normFolding vertexPos (by decide) sum_side fun d => by
    rw [next_apply, coe_eq_iff]
    fin_cases d
    · exact ⟨0, by simp [vertexPos, side]⟩
    · exact ⟨0, by simp [vertexPos, side]; ring⟩
    · exact ⟨0, by simp [vertexPos, side]; ring⟩
    · exact ⟨-1, by simp [vertexPos, side]; ring⟩

/-- The point of the torus at a point of the plane. The plane covers the torus with the periods
`(g, 1 - g) / 2` and `(1 - g, -g) / 2`. -/
def torus (x y : ℝ) : UnitAddCircle × UnitAddCircle :=
  (((8 + 6 * g) / 5 * x + (6 + 2 * g) / 5 * y : ℝ), ((6 + 2 * g) / 5 * x - (8 + 6 * g) / 5 * y : ℝ))

theorem torus_eq_iff {x y x' y' : ℝ} : torus x y = torus x' y' ↔
    ∃ m n : ℤ, x - x' = (m * g + n * (1 - g)) / 2 ∧ y - y' = (m * (1 - g) - n * g) / 2 := by
  have hg := g_mul_g
  rw [torus, torus, Prod.mk.injEq, coe_eq_iff, coe_eq_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨m, n, ?_, ?_⟩ <;> rw [← hm, ← hn] <;> grind
  · rintro ⟨m, n, hx, hy⟩
    refine ⟨⟨m, ?_⟩, n, ?_⟩ <;> grind

/-- The point of the torus at a point of the rectangle of a link. The squares of the two loops stand
next to each other on a line. -/
def toTorus (i : Fin 4) (z : ℂ) : UnitAddCircle × UnitAddCircle :=
  torus (![0, g / 2, g / 2, 1 / 2] i + ![1, 1, -1, -1] i * z.re)
    (![-g / 2, -g / 2, 0, 1 / 2 - g] i + ![1, 1, -1, -1] i * z.im)

/-- The points on the left sides have places on a horizontal segment. -/
theorem toTorus_of_im_eq {i : Fin 4} {z : ℂ} (hz : z ∈ rectangle side side i)
    (him : z.im = side i) : toTorus i z = torus (faces.height i z.re - (1 - g) / 2) 0 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := hz
  obtain ⟨hg, hg'⟩ := g_mem
  change _ = torus (‖((z.re + facePos i : ℝ) : UnitAddCircle)‖ - (1 - g) / 2) 0
  have hpos : z.re + facePos i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> simp [facePos, side] at h0 h1 ⊢ <;> constructor <;> linarith
  rw [UnitAddCircle.norm_coe_of_mem_Icc hpos, toTorus, him, torus_eq_iff]
  fin_cases i <;> simp only [facePos, side] at h0 h1 ⊢ <;> simp at h0 h1 ⊢
  · rw [abs_of_nonpos (by linarith)]
    exact ⟨0, 0, by push_cast; ring, by push_cast; ring⟩
  · rw [abs_of_nonpos (by linarith)]
    exact ⟨1, 1, by push_cast; ring, by push_cast; ring⟩
  · rw [abs_of_nonneg (by linarith)]
    exact ⟨0, 1, by push_cast; ring, by push_cast; ring⟩
  · rw [abs_of_nonneg (by linarith)]
    exact ⟨0, 1, by push_cast; ring, by push_cast; ring⟩

/-- The points on the sides at the ends of the links have places on a vertical segment. -/
theorem toTorus_of_re_eq {i : Fin 4} {z : ℂ} (hz : z ∈ rectangle side side i)
    (hre : z.re = side i) : toTorus i z = torus (g / 2) (vertices.height i z.im - g / 2) := by
  obtain ⟨-, h0, h1⟩ := hz
  obtain ⟨hg, hg'⟩ := g_mem
  change _ = torus (g / 2) (‖((z.im + vertexPos i : ℝ) : UnitAddCircle)‖ - g / 2)
  have hpos : z.im + vertexPos i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> simp [vertexPos, side] at h0 h1 ⊢ <;> constructor <;> linarith
  rw [UnitAddCircle.norm_coe_of_mem_Icc hpos, toTorus, hre, torus_eq_iff]
  fin_cases i <;> simp only [vertexPos, side] at h0 h1 ⊢ <;> simp at h0 h1 ⊢
  · rw [abs_of_nonpos (by linarith)]
    exact ⟨0, 0, by push_cast; ring, by push_cast; ring⟩
  · rw [abs_of_nonpos (by linarith)]
    exact ⟨0, 1, by push_cast; ring, by push_cast; ring⟩
  · rw [abs_of_nonneg (by linarith)]
    exact ⟨-1, 0, by push_cast; ring, by push_cast; ring⟩
  · rw [abs_of_nonneg (by linarith)]
    exact ⟨0, 0, by push_cast; ring, by push_cast; ring⟩

/-- Points that are glued have the same place on the torus. -/
theorem toTorus_eq_of_glued {p q : Σ i, rectangle side side i} (h : Glued faces vertices p q) :
    toTorus p.1 p.2 = toTorus q.1 q.2 := by
  rcases h with ⟨i, z, w, h⟩ | ⟨i, j, z, w, hz, hw, h⟩ | ⟨i, j, z, w, hz, hw, h⟩
  · have h1 : w.1.re = side i - z.1.re := eq_sub_of_add_eq' (congrArg Complex.re h)
    have h2 : w.1.im = side i - z.1.im := eq_sub_of_add_eq' (congrArg Complex.im h)
    simp only [toTorus, h1, h2]
    fin_cases i <;> simp [side, torusLoops] <;> congr 1 <;> ring
  · simp only [toTorus_of_im_eq z.2 hz, toTorus_of_im_eq w.2 hw,
      CircleFolding.height_eq_of_folds h]
  · simp only [toTorus_of_re_eq z.2 hz, toTorus_of_re_eq w.2 hw,
      CircleFolding.height_eq_of_folds h]

/-- The class of a point of a rectangle. -/
abbrev mk (i : Fin 4) (z : rectangle side side i) : Quot (Glued faces vertices) :=
  Quot.mk _ ⟨i, z⟩

theorem side_reverse (i : Fin 4) : side (torusLoops.reverse i) = side i := by
  fin_cases i <;> rfl

/-- The turned point of a rectangle. -/
def turn {i : Fin 4} (z : rectangle side side i) : rectangle side side (torusLoops.reverse i) :=
  ⟨⟨side i - z.1.re, side i - z.1.im⟩, by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := z.2
    simp only [rectangle, side_reverse]
    exact ⟨⟨sub_nonneg.2 h2, sub_le_self _ h1⟩, sub_nonneg.2 h4, sub_le_self _ h3⟩⟩

theorem mk_turn {i : Fin 4} (z : rectangle side side i) :
    mk i z = mk (torusLoops.reverse i) (turn z) :=
  Quot.sound (.turn i z (turn z) (Complex.ext (add_sub_cancel _ _) (add_sub_cancel _ _)))

/-- On the circle around the face the first two links come before the other two. -/
theorem exists_facePerm_pow {i j : Fin 4} (hi : i < 2) (hj : 2 ≤ j) :
    ∃ n : ℕ, j = (torusLoops.facePerm ^ n) i ∧
      ∑ k ∈ Finset.range n, side ((torusLoops.facePerm ^ k) i) + facePos i = facePos j := by
  have hi' : i = 0 ∨ i = 1 := by revert i; decide
  have hj' : j = 2 ∨ j = 3 := by revert j; decide
  rcases hi', hj' with ⟨rfl | rfl, rfl | rfl⟩
  · exact ⟨2, by decide, by simp [Finset.sum_range_succ, facePerm_apply, side, facePos]; ring⟩
  · exact ⟨1, by decide, by simp [side, facePos]; ring⟩
  · exact ⟨3, by decide, by
      simp [Finset.sum_range_succ, pow_succ, facePerm_apply, side, facePos]; ring⟩
  · exact ⟨2, by decide, by simp [Finset.sum_range_succ, facePerm_apply, side, facePos]; ring⟩

/-- On the circle around the vertex the first two links come before the other two. -/
theorem exists_next_pow {i j : Fin 4} (hi : i < 2) (hj : 2 ≤ j) :
    ∃ n : ℕ, j = (torusLoops.next ^ n) i ∧
      ∑ k ∈ Finset.range n, side ((torusLoops.next ^ k) i) + vertexPos i = vertexPos j := by
  have hi' : i = 0 ∨ i = 1 := by revert i; decide
  have hj' : j = 2 ∨ j = 3 := by revert j; decide
  rcases hi', hj' with ⟨rfl | rfl, rfl | rfl⟩
  · exact ⟨2, by decide, by simp [Finset.sum_range_succ, next_apply, side, vertexPos]; ring⟩
  · exact ⟨3, by decide, by
      simp [Finset.sum_range_succ, pow_succ, next_apply, side, vertexPos]; ring⟩
  · exact ⟨1, by decide, by simp [side, vertexPos]; ring⟩
  · exact ⟨2, by decide, by simp [Finset.sum_range_succ, next_apply, side, vertexPos]; ring⟩

theorem eq_zero_or_one {i : Fin 4} (hi : i < 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

theorem two_le_reverse {j : Fin 4} (hj : j < 2) : 2 ≤ torusLoops.reverse j := by
  revert j
  decide

/-- The upper sides are glued to the lower sides, when the points have the same place. -/
theorem mk_eq_of_im {i j : Fin 4} (hi : i < 2) (hj : j < 2) {z : rectangle side side i}
    {w : rectangle side side j} (hz : z.1.im = side i) (hw : w.1.im = 0)
    (h : facePos i + z.1.re = ![0, g / 2, 0, 0] j + w.1.re) : mk i z = mk j w := by
  obtain ⟨n, hn, hs⟩ := exists_facePerm_pow hi (j := torusLoops.reverse j) (two_le_reverse hj)
  obtain ⟨⟨h0, h1⟩, -⟩ := z.2
  obtain ⟨hg, hg'⟩ := g_mem
  refine (Quot.sound (.face i (torusLoops.reverse j) z (turn w) hz ?_
    (CircleFolding.folds_of_add_eq_one (c := facePos i) n hn (fun _ => rfl) ?_ ?_))).trans
      (mk_turn w).symm
  · change side j - w.1.im = side (torusLoops.reverse j)
    rw [hw, side_reverse, sub_zero]
  · fin_cases i <;> simp [facePos, side] at h0 h1 hi ⊢ <;> constructor <;> linarith
  · change z.1.re + facePos i + (_ + (side j - w.1.re) + facePos i) = 1
    have h2 : facePos (torusLoops.reverse j) + side j + ![0, g / 2, 0, 0] j = 1 := by
      fin_cases j <;> simp [facePos, side, torusLoops] at hj ⊢; ring
    linarith

/-- The sides on the right are glued to the sides on the left, when the points have the same
place. -/
theorem mk_eq_of_re {i j : Fin 4} (hi : i < 2) (hj : j < 2) {z : rectangle side side i}
    {w : rectangle side side j} (hz : z.1.re = side i) (hw : w.1.re = 0)
    (h : vertexPos i + z.1.im = ![(1 - g) / 2, 0, 0, 0] j + w.1.im) : mk i z = mk j w := by
  obtain ⟨n, hn, hs⟩ := exists_next_pow hi (j := torusLoops.reverse j) (two_le_reverse hj)
  obtain ⟨-, h0, h1⟩ := z.2
  obtain ⟨hg, hg'⟩ := g_mem
  refine (Quot.sound (.vertex i (torusLoops.reverse j) z (turn w) hz ?_
    (CircleFolding.folds_of_add_eq_one (c := vertexPos i) n hn (fun _ => rfl) ?_ ?_))).trans
      (mk_turn w).symm
  · change side j - w.1.re = side (torusLoops.reverse j)
    rw [hw, side_reverse, sub_zero]
  · fin_cases i <;> simp [vertexPos, side] at h0 h1 hi ⊢ <;> constructor <;> linarith
  · change z.1.im + vertexPos i + (_ + (side j - w.1.im) + vertexPos i) = 1
    have h2 : vertexPos (torusLoops.reverse j) + side j + ![(1 - g) / 2, 0, 0, 0] j = 1 := by
      fin_cases j <;> simp [vertexPos, side, torusLoops] at hj ⊢ <;> ring
    linarith

/-- Points of the squares of the two loops whose places differ by certain periods are glued. -/
theorem mk_eq_of_period {i j : Fin 4} (hi : i < 2) (hj : j < 2) (z : rectangle side side i)
    (w : rectangle side side j) {m n : ℤ}
    (hre : ![0, g / 2, 0, 0] i + z.1.re - (![0, g / 2, 0, 0] j + w.1.re) =
      (m * g + n * (1 - g)) / 2)
    (him : z.1.im - w.1.im = (m * (1 - g) - n * g) / 2)
    (hmn : (m, n) = (0, 0) ∨ (m, n) = (1, 0) ∨ (m, n) = (0, -1) ∨ (m, n) = (1, 1)) :
    mk i z = mk j w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := z.2
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := w.2
  obtain ⟨hg, hg'⟩ := g_mem
  rcases eq_zero_or_one hi with rfl | rfl <;> rcases eq_zero_or_one hj with rfl | rfl <;>
    simp only [Prod.mk.injEq] at hmn <;>
      rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [side] at h1 h2 h3 h4 h5 h6 h7 h8 hre him
  all_goals first
    | exact congrArg (mk _) (Subtype.ext (Complex.ext (by linarith) (by linarith)))
    | exact mk_eq_of_re hi hj (by simp [side]; linarith) (by linarith)
        (by simp [vertexPos]; linarith)
    | exact mk_eq_of_im hi hj (by simp [side]; linarith) (by linarith) (by simp [facePos]; linarith)
    | exact (mk_eq_of_re hj hi (by simp [side]; linarith) (by linarith)
        (by simp [vertexPos]; linarith)).symm

/-- The periods by which the places of points of the squares of the two loops can differ. -/
theorem abs_le_one_of_period {x y : ℝ} {m n : ℤ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ g / 2)
    (hxm : x = (m * g + n * (1 - g)) / 2) (hym : y = (m * (1 - g) - n * g) / 2) :
    |m| ≤ 1 ∧ |n| ≤ 1 := by
  obtain ⟨hg, hg'⟩ := g_mem
  have key {m : ℤ} {a b : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 1) (hab : a + |b| * g < 2 * (3 - 4 * g))
      (h : (m : ℝ) * (3 - 4 * g) = 2 * (a * x + b * y)) : |m| ≤ 1 := by
    by_contra! hm
    have hm' : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
    have h3 := congrArg abs h
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 3 - 4 * g), abs_two] at h3
    have h4 : |a * x + b * y| ≤ a * (1 / 2) + |b| * (g / 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      gcongr
    nlinarith
  have hgg := g_mul_g
  refine ⟨key (a := g) (b := 1 - g) (by linarith) ?_ ?_ (by grind),
    key (a := 1 - g) (b := -g) (by linarith) ?_ ?_ (by grind)⟩
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  · rw [abs_neg, abs_of_pos (by linarith)]
    linarith

/-- Points with the same place on the torus are glued. -/
theorem mk_eq_of_toTorus_eq {i j : Fin 4} (hi : i < 2) (hj : j < 2) (z : rectangle side side i)
    (w : rectangle side side j) (h : toTorus i z = toTorus j w) : mk i z = mk j w := by
  obtain ⟨m, n, hre, him⟩ := torus_eq_iff.1 h
  replace hre : ![0, g / 2, 0, 0] i + z.1.re - (![0, g / 2, 0, 0] j + w.1.re) =
      (m * g + n * (1 - g)) / 2 := by
    rw [← hre]
    rcases eq_zero_or_one hi with rfl | rfl <;> rcases eq_zero_or_one hj with rfl | rfl <;> simp
  replace him : z.1.im - w.1.im = (m * (1 - g) - n * g) / 2 := by
    rw [← him]
    rcases eq_zero_or_one hi with rfl | rfl <;> rcases eq_zero_or_one hj with rfl | rfl <;> simp
  obtain ⟨hg, hg'⟩ := g_mem
  have hplace {i : Fin 4} (hi : i < 2) (z : rectangle side side i) :
      ![0, g / 2, 0, 0] i + z.1.re ∈ Icc 0 (1 / 2) ∧ z.1.im ∈ Icc 0 (g / 2) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := z.2
    rcases eq_zero_or_one hi with rfl | rfl <;> simp [side] at h1 h2 h3 h4 ⊢ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨hz1, hz2⟩ := hplace hi z
  obtain ⟨hw1, hw2⟩ := hplace hj w
  obtain ⟨hm, hn⟩ := abs_le_one_of_period
    (abs_sub_le_iff.2 ⟨by linarith [hz1.2, hw1.1], by linarith [hz1.1, hw1.2]⟩)
    (abs_sub_le_iff.2 ⟨by linarith [hz2.2, hw2.1], by linarith [hz2.1, hw2.2]⟩) hre him
  have hback : w.1.im - z.1.im = ((-m : ℤ) * (1 - g) - (-n : ℤ) * g) / 2 := by
    push_cast
    linarith
  have hback' : ![0, g / 2, 0, 0] j + w.1.re - (![0, g / 2, 0, 0] i + z.1.re) =
      ((-m : ℤ) * g + (-n : ℤ) * (1 - g)) / 2 := by
    push_cast
    linarith
  rw [abs_le] at hm hn
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨hn1, hn2⟩ := hn
  by_cases hmn : (m, n) = (0, 0) ∨ (m, n) = (1, 0) ∨ (m, n) = (0, -1) ∨ (m, n) = (1, 1)
  · exact mk_eq_of_period hi hj z w hre him hmn
  by_cases hmn' : (-m, -n) = (0, 0) ∨ (-m, -n) = (1, 0) ∨ (-m, -n) = (0, -1) ∨ (-m, -n) = (1, 1)
  · exact (mk_eq_of_period hj hi w z hback' hback hmn').symm
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : m = 1 ∧ n = -1 ∨ m = -1 ∧ n = 1 := by
    interval_cases m <;> interval_cases n <;> simp_all
  all_goals
    push_cast at him
    linarith [hz2.1, hz2.2, hw2.1, hw2.2]

/-- Every point of the torus is the image of a point in a certain rectangle of the plane. -/
theorem exists_torus_eq (p : UnitAddCircle × UnitAddCircle) :
    ∃ x ∈ Icc 0 (1 / 2), ∃ y ∈ Icc (-g / 2) ((1 - g) / 2), torus x (y - g / 2) = p := by
  have hfract (q : UnitAddCircle) : ∃ a ∈ Ico (0 : ℝ) 1, (a : UnitAddCircle) = q := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨Int.fract r, ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩,
      coe_eq_iff.2 ⟨-⌊r⌋, by push_cast; linarith [Int.self_sub_floor r]⟩⟩
  obtain ⟨a, ha, ha'⟩ := hfract (p.1 + (torus 0 (g / 2)).1)
  obtain ⟨b, hb, hb'⟩ := hfract (p.2 + (torus 0 (g / 2)).2)
  obtain ⟨hg, hg'⟩ := g_mem
  have hgg := g_mul_g
  refine ⟨(a * g + b * (1 - g)) / 2, ⟨?_, ?_⟩, (a * (1 - g) - b * g) / 2, ⟨?_, ?_⟩,
    Prod.ext ?_ ?_⟩
  · nlinarith [ha.1, hb.1]
  · nlinarith [ha.2, hb.2]
  · nlinarith [ha.1, hb.2]
  · nlinarith [ha.2, hb.1]
  · rw [← add_left_inj (torus 0 (g / 2)).1, ← ha', torus, torus, ← AddCircle.coe_add]
    congr 1
    grind
  · rw [← add_left_inj (torus 0 (g / 2)).2, ← hb', torus, torus, ← AddCircle.coe_add]
    congr 1
    grind

/-- Every point of the torus is the place of a point of the squares. -/
theorem exists_toTorus_eq (p : UnitAddCircle × UnitAddCircle) :
    ∃ i, ∃ z ∈ rectangle side side i, toTorus i z = p := by
  obtain ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, rfl⟩ := exists_torus_eq p
  obtain ⟨hg, hg'⟩ := g_mem
  rcases le_total 0 y with h | h
  · rcases le_total x (g / 2) with h' | h'
    · refine ⟨0, ⟨x, y⟩, ⟨⟨hx, h'⟩, h, by simp [side]; linarith⟩, torus_eq_iff.2 ⟨0, 0, ?_, ?_⟩⟩ <;>
        simp; ring
    · refine ⟨1, ⟨x - g / 2, y⟩, ⟨⟨by simp; linarith, by simp [side]; linarith⟩, h,
        by simp [side]; linarith⟩, torus_eq_iff.2 ⟨0, 0, ?_, ?_⟩⟩ <;> simp; ring
  · rcases le_total ((1 - g) / 2) x with h' | h'
    · refine ⟨0, ⟨x - (1 - g) / 2, y + g / 2⟩, ⟨⟨by simp; linarith, by simp [side]; linarith⟩,
        by simp; linarith, by simp [side]; linarith⟩, torus_eq_iff.2 ⟨0, -1, ?_, ?_⟩⟩ <;>
          simp <;> ring
    · rcases le_total (-(1 - g) / 2) y with h'' | h''
      · refine ⟨1, ⟨x, y + (1 - g) / 2⟩, ⟨⟨hx, by simp [side]; linarith⟩,
          by simp; linarith, by simp [side]; linarith⟩, torus_eq_iff.2 ⟨1, 0, ?_, ?_⟩⟩ <;>
            simp; ring
      · refine ⟨0, ⟨x + g - 1 / 2, y + 1 / 2⟩, ⟨⟨by simp; linarith, by simp [side]; linarith⟩,
          by simp; linarith, by simp [side]; linarith⟩, torus_eq_iff.2 ⟨1, -1, ?_, ?_⟩⟩ <;>
            simp <;> ring

instance (i : Fin 4) : CompactSpace (rectangle side side i) :=
  isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm isCompact_Icc)

/-- Every point of the glued surface lies in the square of one of the two loops. -/
theorem exists_mk_eq (q : Quot (Glued faces vertices)) : ∃ i < 2, ∃ z, mk i z = q := by
  obtain ⟨⟨i, z⟩, rfl⟩ := Quot.exists_rep q
  by_cases hi : i < 2
  · exact ⟨i, hi, z, rfl⟩
  · exact ⟨torusLoops.reverse i, by clear z; revert i; decide, turn z, (mk_turn z).symm⟩

/-- The surface glued from the squares is the torus. -/
def homeomorph : Quot (Glued faces vertices) ≃ₜ UnitAddCircle × UnitAddCircle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (Quot.lift (fun p => toTorus p.1 p.2) fun _ _ => toTorus_eq_of_glued) (by
        refine ⟨fun p q h => ?_, fun p => ?_⟩
        · obtain ⟨i, hi, z, rfl⟩ := exists_mk_eq p
          obtain ⟨j, hj, w, rfl⟩ := exists_mk_eq q
          exact mk_eq_of_toTorus_eq hi hj z w h
        · obtain ⟨i, z, hz, h⟩ := exists_toTorus_eq p
          exact ⟨mk i ⟨z, hz⟩, h⟩)) (by
      refine continuous_quot_lift _ (continuous_sigma fun i => ?_)
      simp only [toTorus, torus]
      fun_prop)

/-- The cat map of the torus. -/
def cat : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle where
  toFun p := (2 • p.1 + p.2, p.1 + p.2)
  invFun p := (p.1 - p.2, 2 • p.2 - p.1)
  left_inv p := by ext <;> simp <;> abel
  right_inv p := by ext <;> simp <;> abel

/-- The cat map stretches one direction of the plane and shrinks the other. -/
theorem cat_torus (x y : ℝ) : cat (torus x y) = torus ((2 + g) * x) ((1 - g) * y) := by
  have hgg := g_mul_g
  refine Prod.ext ?_ ?_
  · refine (congrArg (· + _) (AddCircle.coe_nsmul 1).symm).trans
      ((AddCircle.coe_add 1 _ _).symm.trans (congrArg _ ?_))
    grind
  · refine (AddCircle.coe_add 1 _ _).symm.trans (congrArg _ ?_)
    grind

/-- The image of a strand lies over the rectangle that the map of the graph tells. -/
theorem exists_cat_toTorus (s : catMap.Strand) : ∃ y, ∀ z ∈ rectangle side side s.edge,
    y + z.im / (2 + g) ∈ Icc 0 (side (catMap.over s)) ∧ cat (toTorus s.edge z) =
      toTorus (catMap.over s) ⟨(2 + g) * z.re -
        (((catMap.onEdge s.edge).take s.index).map side).sum, y + z.im / (2 + g)⟩ := by
  obtain ⟨hg, hg'⟩ := g_mem
  have hgg := g_mul_g
  have hdiv (r : ℝ) : r / (2 + g) = (1 - g) * r := by
    rw [div_eq_iff (by linarith)]
    grind
  have key {i o : Fin 4} {b y : ℝ} (m n : ℤ)
      (hs : (![1, 1, -1, -1] i : ℝ) = ![1, 1, -1, -1] o)
      (hx : (2 + g) * ![0, g / 2, g / 2, 1 / 2] i - ![0, g / 2, g / 2, 1 / 2] o +
        ![1, 1, -1, -1] o * b = (m * g + n * (1 - g)) / 2)
      (hy : (1 - g) * ![-g / 2, -g / 2, 0, 1 / 2 - g] i - ![-g / 2, -g / 2, 0, 1 / 2 - g] o -
        ![1, 1, -1, -1] o * y = (m * (1 - g) - n * g) / 2)
      (hy0 : 0 ≤ y) (hy1 : y + (1 - g) * side i ≤ side o) (z : ℂ) (hz : z ∈ rectangle side side i) :
      y + z.im / (2 + g) ∈ Icc 0 (side o) ∧ cat (toTorus i z) =
        toTorus o ⟨(2 + g) * z.re - b, y + z.im / (2 + g)⟩ := by
    obtain ⟨-, h1, h2⟩ := hz
    rw [hdiv]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [toTorus, cat_torus, toTorus, torus_eq_iff]
    refine ⟨m, n, ?_, ?_⟩
    · rw [← hx, hs]
      ring
    · rw [← hy, hs]
      ring
  obtain ⟨i, k, hk⟩ := s
  fin_cases i
  · replace hk : k < 3 := hk
    interval_cases k
    · exact ⟨(1 - g) / 2, key (i := 0) (o := 0) 0 0 (by simp) (by simp [catMap, side])
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩
    · exact ⟨0, key (i := 0) (o := 0) 1 0 (by simp) (by simp [catMap, side])
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩
    · exact ⟨0, key (i := 0) (o := 1) 1 0 (by simp) (by simp [catMap, side]; grind)
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩
  · replace hk : k < 2 := hk
    interval_cases k
    · exact ⟨g - 1 / 2, key (i := 1) (o := 0) 2 1 (by simp) (by simp [catMap, side]; grind)
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩
    · exact ⟨g - 1 / 2, key (i := 1) (o := 1) 2 1 (by simp) (by simp [catMap, side]; grind)
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩
  · replace hk : k < 3 := hk
    interval_cases k
    · exact ⟨1 - 3 / 2 * g, key (i := 2) (o := 3) 1 0 (by simp) (by simp [catMap, side]; grind)
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩
    · exact ⟨(1 - g) / 2, key (i := 2) (o := 2) 1 0 (by simp) (by simp [catMap, side]; grind)
        (by simp) (by linarith) (by simp [side]; nlinarith)⟩
    · exact ⟨0, key (i := 2) (o := 2) 0 0 (by simp) (by simp [catMap, side]; grind)
        (by simp) (by linarith) (by simp [side]; nlinarith)⟩
  · replace hk : k < 2 := hk
    interval_cases k
    · exact ⟨0, key (i := 3) (o := 3) 2 1 (by simp) (by simp [catMap, side]; grind)
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩
    · exact ⟨g - 1 / 2, key (i := 3) (o := 2) 2 1 (by simp) (by simp [catMap, side]; grind)
        (by simp; grind) (by linarith) (by simp [side]; nlinarith)⟩

/-- The heights of the corners at the vertex. -/
theorem height_vertices_zero (i : Fin 4) :
    vertices.height i 0 = ![0, g / 2, 1 / 2, (1 - g) / 2] i := by
  obtain ⟨hg, hg'⟩ := g_mem
  change ‖((0 + vertexPos i : ℝ) : UnitAddCircle)‖ = _
  rw [zero_add, UnitAddCircle.norm_coe_of_mem_Icc (by
    fin_cases i <;> constructor <;> simp [vertexPos] <;> linarith)]
  fin_cases i <;> simp [vertexPos]
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]
    ring

/-- The rectangles of the cat map. -/
def folding : Folding catMap where
  length := side
  width := side
  length_pos i := by
    obtain ⟨hg, hg'⟩ := g_mem
    fin_cases i <;> simp [side] <;> linarith
  width_pos i := by
    obtain ⟨hg, hg'⟩ := g_mem
    fin_cases i <;> simp [side] <;> linarith
  length_reverse := side_reverse
  width_reverse := side_reverse
  faces := faces
  vertices := vertices
  eq_of_folds i j h := by
    obtain ⟨hg, hg'⟩ := g_mem
    have h' := CircleFolding.height_eq_of_folds h
    rw [height_vertices_zero, height_vertices_zero] at h'
    fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> linarith
  factor := 2 + g
  one_lt_factor := by linarith [g_mem.1]
  sum_length i := by
    have hgg := g_mul_g
    fin_cases i <;> simp [catMap, side] <;> grind
  sum_width j := by
    have hgg := g_mul_g
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_four]
    fin_cases j <;> simp [catMap, side] <;> grind
  stretch := homeomorph.trans (cat.trans homeomorph.symm)
  stretch_mk s := by
    obtain ⟨y, h⟩ := exists_cat_toTorus s
    refine ⟨y, fun z => ?_⟩
    intro x hx
    refine ⟨⟨⟨x, y + z.1.im / (2 + g)⟩, hx, (h z z.2).1⟩, rfl, ?_⟩
    change homeomorph.symm (cat (toTorus s.edge z)) = _
    rw [Homeomorph.symm_apply_eq]
    exact (h z z.2).2

end CatMap

end Published2.RectangleSurface
