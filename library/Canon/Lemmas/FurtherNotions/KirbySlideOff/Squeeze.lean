/-
A squeeze of the line that makes room for other strands.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardStrands
import Canon.Lemmas.Tangle.ProductClass

/-!
# The squeeze

The strands that lead from one standing 1-handle into the next one are squeezed together there,
since other strands run through this handle, too.

## Main definitions

* `FurtherNotions.KirbySlideOff.IsSqueeze`: an increasing diffeomorphism of the line that does this.

## Main results

* `FurtherNotions.KirbySlideOff.exists_isSqueeze`: there is such a diffeomorphism.
-/

open FurtherNotions.RelativeHandlebody TangleB

namespace FurtherNotions.KirbySlideOff

variable {v n m : ℕ} {f : ℝ → ℝ} {w : ℝ}

/-- The map `f` squeezes the places of `n` legs on the left foot of the standing handle `v` to the
first ones of `n + m` places.  It squeezes the interval of half width `w` round the centre of the
foot into the foot, to the left of the other `m` places. -/
structure IsSqueeze (v n m : ℕ) (f : ℝ → ℝ) (w : ℝ) : Prop where
  isIncrDiffeo : IsIncrDiffeo f
  eq_self : ∀ x ≤ 2 * (v : ℝ), f x = x
  apply_offset : ∀ j < n, f (2 * v + 1 / 2 + offset n j) = 2 * v + 1 / 2 + offset (n + m) j
  lt_width : 1 / 4 < w
  width_lt : w < 1 / 2
  lt_apply : 2 * v + 1 / 4 < f (2 * v + 1 / 2 - w)
  apply_lt : f (2 * v + 1 / 2 + w) < 2 * v + 3 / 4
  apply_lt_offset : ∀ j < m, f (2 * v + 1 / 2 + w) < 2 * v + 1 / 2 + offset (n + m) (n + j)

namespace IsSqueeze

variable {j : ℕ} (hf : IsSqueeze v n m f w)

include hf

/-- The squeeze sends the mirror image of the place `j` among `n` places to the place `n - 1 - j`
among `n + m` places. -/
theorem apply_sub_offset (hj : j < n) :
    f (2 * v + 1 / 2 - offset n j) = 2 * v + 1 / 2 + offset (n + m) (n - 1 - j) := by
  rw [← hf.apply_offset _ (show n - 1 - j < n by omega), offset_rev hj, sub_eq_add_neg]

/-- The squeeze sends the mirror image of the place `n - 1 - j` among `n` places to the place `j`
among `n + m` places. -/
theorem apply_sub_offset_rev (hj : j < n) :
    f (2 * v + 1 / 2 - offset n (n - 1 - j)) = 2 * v + 1 / 2 + offset (n + m) j := by
  rw [offset_rev hj, sub_neg_eq_add, hf.apply_offset j hj]

/-- The places on the other foot of the handle. -/
theorem sub_apply_sub_offset (hj : j < n) :
    4 * v + 2 - f (2 * v + 1 / 2 - offset n j) = 2 * v + 3 / 2 + offset (n + m) (m + j) := by
  have h := offset_rev (n := n + m) (j := m + j) (by omega)
  rw [hf.apply_sub_offset hj, show n - 1 - j = n + m - 1 - (m + j) by omega, h]
  ring

/-- The squeeze sends the points within `w` of the centre of the foot to points within `1 / 4` of
it. -/
theorem abs_apply_sub_lt {x : ℝ} (hx : |x| < w) :
    |f (2 * v + 1 / 2 - x) - (2 * v + 1 / 2)| < 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have h3 := hf.isIncrDiffeo.strictMono
    (show 2 * (v : ℝ) + 1 / 2 - w < 2 * v + 1 / 2 - x by linarith)
  have h4 := hf.isIncrDiffeo.strictMono
    (show 2 * (v : ℝ) + 1 / 2 - x < 2 * v + 1 / 2 + w by linarith)
  rw [abs_lt]
  constructor <;> linarith [hf.lt_apply, hf.apply_lt]

end IsSqueeze

/-- A place between the first `n` and the other places. -/
theorem exists_between_offset (n m : ℕ) : ∃ c : ℝ, |c| < 3 / 16 ∧ (∀ j < n, offset (n + m) j < c) ∧
    ∀ j < m, c < offset (n + m) (n + j) := by
  have h1 : (0 : ℝ) < (n + m : ℕ) + 1 := by positivity
  have h2 : 0 < ((n : ℝ) + 1 / 2) / ((n + m : ℕ) + 1) := by positivity
  have h3 : ((n : ℝ) + 1 / 2) / ((n + m : ℕ) + 1) < 1 := by
    rw [div_lt_one h1]
    push_cast
    linarith [m.cast_nonneg (α := ℝ)]
  refine ⟨3 / 8 * ((n + 1 / 2) / ((n + m : ℕ) + 1) - 1 / 2),
    abs_lt.2 ⟨by linarith, by linarith⟩, fun j hj => ?_, fun j hj => ?_⟩
  · have h4 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have h5 := div_lt_div_of_pos_right (show (j : ℝ) + 1 < n + 1 / 2 by linarith) h1
    rw [offset]
    linarith
  · have h5 := div_lt_div_of_pos_right (show (n : ℝ) + 1 / 2 < (n + j : ℕ) + 1 by
      push_cast
      linarith [j.cast_nonneg (α := ℝ)]) h1
    rw [offset]
    linarith

/-- The list of `a`, `b`, the first `n` values of `g` and `c` is strictly increasing if these values
increase and lie between `b` and `c`. -/
theorem pairwise_lt_places {a b c : ℝ} {g : ℕ → ℝ} (hab : a < b) (hbc : b < c) (hg : StrictMono g)
    (hgb : ∀ j < n, b < g j) (hgc : ∀ j < n, g j < c) :
    (a :: b :: ((List.range n).map g ++ [c])).Pairwise (· < ·) := by
  have h : (b :: ((List.range n).map g ++ [c])).Pairwise (· < ·) := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun y hy => ?_, List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => hg h),
      List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
    · obtain hy | hy := List.mem_append.1 hy
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
        exact hgb j (List.mem_range.1 hj)
      · rwa [List.mem_singleton.1 hy]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      rw [List.mem_singleton.1 hz]
      exact hgc j (List.mem_range.1 hj)
  refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
  obtain rfl | hy := List.mem_cons.1 hy
  · exact hab
  · exact hab.trans ((List.pairwise_cons.1 h).1 y hy)

/-- **There is a squeeze.** -/
theorem exists_isSqueeze (v n m : ℕ) : ∃ f w, IsSqueeze v n m f w := by
  obtain ⟨c, hc, hc1, hc2⟩ := exists_between_offset n m
  obtain ⟨hc3, hc4⟩ := abs_lt.1 hc
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ, ∀ k j, g k j = 2 * v + 1 / 2 + offset k j := ⟨_, fun _ _ => rfl⟩
  have hmono (k : ℕ) : StrictMono (g k) := fun i j hij => by
    rw [hg, hg]
    linarith [strictMono_offset k hij]
  have hoff {k j : ℕ} (hj : j < k) : g k j ∈ Set.Ioo (2 * (v : ℝ) + 5 / 16) (2 * v + 11 / 16) := by
    have := abs_lt.1 (abs_offset_lt hj)
    rw [hg]
    constructor <;> linarith
  obtain ⟨f, hf, hfv, hfm⟩ := exists_isIncrDiffeo_map_eq
    ((2 * v + 1 / 8) :: ((List.range n).map (g n) ++ [2 * (v : ℝ) + 7 / 8]))
    ((2 * v + 9 / 32) :: ((List.range n).map (g (n + m)) ++ [2 * (v : ℝ) + 1 / 2 + c])) (2 * v)
    (by simp)
    (pairwise_lt_places (by linarith) (by linarith) (hmono n)
      (fun j hj => by linarith [(hoff hj).1]) fun j hj => by linarith [(hoff hj).2])
    (pairwise_lt_places (by linarith) (by linarith) (hmono (n + m))
      (fun j hj => by linarith [(hoff (show j < n + m by omega)).1])
      fun j hj => by linarith [hc1 j hj, hg (n + m) j])
  rw [List.map_cons, List.map_append, List.map_map, List.map_singleton, List.cons.injEq] at hfm
  obtain ⟨h1, h2⟩ := hfm
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
  rw [List.map_inj_left] at h3
  rw [List.singleton_inj] at h4
  have e1 : 2 * (v : ℝ) + 1 / 2 - 3 / 8 = 2 * v + 1 / 8 := by ring
  have e2 : 2 * (v : ℝ) + 1 / 2 + 3 / 8 = 2 * v + 7 / 8 := by ring
  refine ⟨f, 3 / 8, hf, hfv, fun j hj => ?_, by norm_num, by norm_num, ?_, ?_, fun j hj => ?_⟩
  · rw [← hg, ← hg]
    exact h3 j (List.mem_range.2 hj)
  · rw [e1, h1]
    linarith
  · rw [e2, h4]
    linarith
  · rw [e2, h4]
    linarith [hc2 j hj]

end FurtherNotions.KirbySlideOff
