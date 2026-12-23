/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Extending a germ of space by clamping its coordinates

Let `f` be a map of space that fixes the points of a set `K` and keeps, near `K`, the order of the
coordinate in which two points differ most.  Move every point towards its image, but in every
coordinate at most by a small function `θ` of small slope that vanishes off a neighbourhood of `K`.
The result is injective, agrees with `f` near `K`, and is the identity off the neighbourhood.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.coord`: the coordinates of space.
* `FurtherTheorems.GraphHQFT.Thickening.KeepsOrder`: the order of the coordinate in which two points
  differ most is kept.
* `FurtherTheorems.GraphHQFT.Thickening.push`: the extension.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.coord_push_lt`: the extension keeps the order of this
  coordinate too.
* `FurtherTheorems.GraphHQFT.Thickening.injOn_push`: the extension is injective.
* `FurtherTheorems.GraphHQFT.Thickening.continuousOn_push`: the extension is continuous.
-/

open Set Filter Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The coordinates of space. -/
def coord : Fin 3 → ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ![.fst ℝ ℝ (ℝ × ℝ), (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))]

@[simp] theorem coord_zero (p : ℝ × ℝ × ℝ) : coord 0 p = p.1 := rfl

@[simp] theorem coord_one (p : ℝ × ℝ × ℝ) : coord 1 p = p.2.1 := rfl

@[simp] theorem coord_two (p : ℝ × ℝ × ℝ) : coord 2 p = p.2.2 := rfl

theorem coord_ext {p q : ℝ × ℝ × ℝ} (h : ∀ i, coord i p = coord i q) : p = q :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem abs_coord_sub_le (i : Fin 3) (p q : ℝ × ℝ × ℝ) : |coord i p - coord i q| ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  fin_cases i
  exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)]

theorem exists_abs_coord_sub_eq (p q : ℝ × ℝ × ℝ) : ∃ i, |coord i p - coord i q| = dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases max_choice |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) with h | h
  · exact ⟨0, h.symm⟩
  · rcases max_choice |p.2.1 - q.2.1| |p.2.2 - q.2.2| with h' | h'
    · exact ⟨1, (h.trans h').symm⟩
    · exact ⟨2, (h.trans h').symm⟩

/-- The point next to `r` of the interval with middle `a` and half-length `θ`. -/
def clamp (a θ r : ℝ) : ℝ :=
  max (a - θ) (min r (a + θ))

theorem abs_clamp_sub_le {a θ r : ℝ} (hθ : 0 ≤ θ) : |clamp a θ r - a| ≤ θ := by
  have h : clamp a θ r ≤ a + θ := max_le (by linarith) (min_le_right _ _)
  have h' : a - θ ≤ clamp a θ r := le_max_left _ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem clamp_of_abs_le {a θ r : ℝ} (h : |r - a| ≤ θ) : clamp a θ r = r := by
  have h' := abs_le.1 h
  rw [clamp, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem clamp_add_le {a b θ θ' r r' δ : ℝ} (h : a - θ + δ ≤ b - θ') (h' : r + δ ≤ r')
    (h'' : a + θ + δ ≤ b + θ') : clamp a θ r + δ ≤ clamp b θ' r' := by
  rw [clamp, max_add, min_add]
  exact max_le_max h (min_le_min h' h'')

theorem continuous_clamp : Continuous fun p : ℝ × ℝ × ℝ => clamp p.1 p.2.1 p.2.2 := by
  unfold clamp
  fun_prop

/-- The map `f` **keeps the order** of the coordinate in which `q` exceeds `p` most, and shortens
the difference of the points by the factor `m` at most. -/
def KeepsOrder (m : ℝ) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p q : ℝ × ℝ × ℝ) : Prop :=
  ∀ i, dist p q ≤ coord i q - coord i p → m * dist p q ≤ coord i (f q) - coord i (f p)

/-- The map that moves every point `p` towards `f p`, in every coordinate at most by `θ p`, and
`v p` of the way. -/
def push (v θ : ℝ × ℝ × ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + v p * (clamp p.1 (θ p) (f p).1 - p.1), p.2.1 + v p * (clamp p.2.1 (θ p) (f p).2.1 - p.2.1),
    p.2.2 + v p * (clamp p.2.2 (θ p) (f p).2.2 - p.2.2))

variable {v θ : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem coord_push (i : Fin 3) (p : ℝ × ℝ × ℝ) :
    coord i (push v θ f p) =
      coord i p + v p * (clamp (coord i p) (θ p) (coord i (f p)) - coord i p) := by
  fin_cases i <;> rfl

theorem push_of_eq_zero {p : ℝ × ℝ × ℝ} (h : v p * θ p = 0) : push v θ f p = p := by
  refine coord_ext fun i => ?_
  rw [coord_push]
  rcases mul_eq_zero.1 h with h | h
  · rw [h, zero_mul, add_zero]
  · have h' := abs_clamp_sub_le (a := coord i p) (r := coord i (f p)) h.ge
    rw [abs_nonpos_iff.1 (h'.trans h.le), mul_zero, add_zero]

theorem push_of_fixed {p : ℝ × ℝ × ℝ} (hθ : 0 ≤ θ p) (h : f p = p) : push v θ f p = p := by
  refine coord_ext fun i => ?_
  rw [coord_push, h, clamp_of_abs_le (by simpa using hθ), sub_self, mul_zero, add_zero]

theorem push_of_dist_le {p : ℝ × ℝ × ℝ} (h : dist (f p) p ≤ θ p) (i : Fin 3) :
    coord i (push v θ f p) = coord i p + v p * (coord i (f p) - coord i p) := by
  rw [coord_push, clamp_of_abs_le ((abs_coord_sub_le i _ _).trans h)]

/-- Where `f` moves the points less than `θ`, the extension is `f`. -/
theorem push_eq {p : ℝ × ℝ × ℝ} (hv : v p = 1) (h : dist (f p) p ≤ θ p) : push v θ f p = f p := by
  refine coord_ext fun i => ?_
  rw [push_of_dist_le h, hv, one_mul, add_sub_cancel]

private theorem add_mul_lt {a b A B v v' d m ε L : ℝ} (hd : 0 < d) (hab : b - a = d)
    (hv : v ∈ Icc (0 : ℝ) 1) (hm : m ≤ 1) (hAB : A + m * d ≤ B) (hB : |B - b| ≤ ε)
    (hvv : |v - v'| ≤ L * d) (hL : L * ε < m) : a + v * (A - a) < b + v' * (B - b) := by
  have h₁ : 0 ≤ (1 - v) * (1 - m) * d :=
    mul_nonneg (mul_nonneg (by linarith [hv.2]) (by linarith)) hd.le
  have h₂ : 0 ≤ v * (B - A - m * d) := mul_nonneg hv.1 (by linarith)
  have h₃ : |(v - v') * (B - b)| ≤ L * d * ε := by
    rw [abs_mul]
    exact mul_le_mul hvv hB (abs_nonneg _) ((abs_nonneg _).trans hvv)
  have h₄ : L * ε * d < m * d := mul_lt_mul_of_pos_right hL hd
  have h₅ := (abs_le.1 h₃).2
  have e : b + v' * (B - b) - (a + v * (A - a)) =
      (1 - v) * (1 - m) * d + v * (B - A - m * d) + m * d - (v - v') * (B - b) := by
    rw [← hab]
    ring
  linarith

/-- **The extension keeps the order** of the coordinate in which two points differ most. -/
theorem coord_push_lt {D : Set (ℝ × ℝ × ℝ)} {m ε L : ℝ} (hm : m ≤ 1 / 2)
    (hv : ∀ p ∈ D, v p ∈ Icc (0 : ℝ) 1) (hθ : ∀ p ∈ D, θ p ∈ Icc 0 ε)
    (hvL : ∀ p ∈ D, ∀ q ∈ D, |v p - v q| ≤ L * dist p q)
    (hθL : ∀ p ∈ D, ∀ q ∈ D, |θ p - θ q| ≤ 1 / 2 * dist p q) (hL : L * ε < m)
    (hf : ∀ p ∈ D, v p * θ p ≠ 0 → ∀ q ∈ D, v q * θ q ≠ 0 → KeepsOrder m f p q)
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D) (hpq : p ≠ q) {i : Fin 3}
    (hi : dist p q ≤ coord i q - coord i p) :
    coord i (push v θ f p) < coord i (push v θ f q) := by
  have hd : 0 < dist p q := dist_pos.2 hpq
  have hdi : coord i q - coord i p = dist p q := le_antisymm
    ((le_abs_self _).trans (by rw [dist_comm]; exact abs_coord_sub_le i q p)) hi
  have hθd := abs_le.1 (hθL p hp q hq)
  have hcp := abs_clamp_sub_le (a := coord i p) (r := coord i (f p)) (hθ p hp).1
  have hcq := abs_clamp_sub_le (a := coord i q) (r := coord i (f q)) (hθ q hq).1
  rw [coord_push, coord_push]
  by_cases h₁ : v p = 0
  · have := add_mul_lt hd hdi (hv p hp) (by linarith) (sub_add_cancel _ _).le
      (hcq.trans (hθ q hq).2) (hvL p hp q hq) hL
    rwa [h₁, zero_mul] at this ⊢
  by_cases h₂ : v q = 0
  · have := add_mul_lt (a := -coord i q) (b := -coord i p) (A := -clamp (coord i p) (θ p)
      (coord i (f p)) - m * dist p q) (B := -clamp (coord i p) (θ p) (coord i (f p))) hd
      (by linarith) (hv q hq) (by linarith) (sub_add_cancel _ _).le
      (by rw [← neg_add', abs_neg, ← sub_eq_add_neg]; exact hcp.trans (hθ p hp).2)
      (by rw [abs_sub_comm]; exact hvL p hp q hq) hL
    rw [h₂, zero_mul] at this ⊢
    linarith
  refine add_mul_lt hd hdi (hv p hp) (by linarith) ?_ (hcq.trans (hθ q hq).2) (hvL p hp q hq) hL
  have hmd : m * dist p q ≤ 1 / 2 * dist p q := mul_le_mul_of_nonneg_right hm hd.le
  replace hcp := abs_le.1 hcp
  replace hcq := abs_le.1 hcq
  by_cases h₃ : θ p = 0
  · linarith
  by_cases h₄ : θ q = 0
  · linarith
  exact clamp_add_le (by linarith)
    (by linarith [hf p hp (mul_ne_zero h₁ h₃) q hq (mul_ne_zero h₂ h₄) i hi]) (by linarith)

/-- **The extension is injective.** -/
theorem injOn_push {D : Set (ℝ × ℝ × ℝ)} {m ε L : ℝ} (hm : m ≤ 1 / 2)
    (hv : ∀ p ∈ D, v p ∈ Icc (0 : ℝ) 1) (hθ : ∀ p ∈ D, θ p ∈ Icc 0 ε)
    (hvL : ∀ p ∈ D, ∀ q ∈ D, |v p - v q| ≤ L * dist p q)
    (hθL : ∀ p ∈ D, ∀ q ∈ D, |θ p - θ q| ≤ 1 / 2 * dist p q) (hL : L * ε < m)
    (hf : ∀ p ∈ D, v p * θ p ≠ 0 → ∀ q ∈ D, v q * θ q ≠ 0 → KeepsOrder m f p q) :
    InjOn (push v θ f) D := by
  intro p hp q hq h
  by_contra hpq
  obtain ⟨i, hi⟩ := exists_abs_coord_sub_eq p q
  rcases abs_choice (coord i p - coord i q) with h' | h' <;> rw [h'] at hi
  · exact (coord_push_lt hm hv hθ hvL hθL hL hf hq hp (Ne.symm hpq) (i := i)
      (by rw [dist_comm, ← hi])).ne (by rw [h])
  · exact (coord_push_lt hm hv hθ hvL hθL hL hf hp hq hpq (i := i)
      (by rw [← hi, neg_sub])).ne (by rw [h])

/-- **The extension is continuous** with the parameters. -/
theorem continuousOn_push {K : Type*} [TopologicalSpace K] {v θ : K → ℝ × ℝ × ℝ → ℝ}
    {f : K → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (K × (ℝ × ℝ × ℝ))}
    (hv : ContinuousOn (fun p => v p.1 p.2) S) (hθ : ContinuousOn (fun p => θ p.1 p.2) S)
    (hθ₀ : ∀ p ∈ S, 0 ≤ θ p.1 p.2)
    (hf : ∀ p ∈ S, v p.1 p.2 * θ p.1 p.2 ≠ 0 → ContinuousWithinAt (fun p => f p.1 p.2) S p) :
    ContinuousOn (fun p => push (v p.1) (θ p.1) (f p.1) p.2) S := by
  have key : ∀ i, ContinuousOn (fun p => coord i (push (v p.1) (θ p.1) (f p.1) p.2)) S := by
    intro i p hp
    simp only [coord_push]
    refine ((coord i).continuous.comp continuous_snd).continuousWithinAt.add ?_
    by_cases h : v p.1 p.2 * θ p.1 p.2 = 0
    · have h₀ : v p.1 p.2 * (clamp (coord i p.2) (θ p.1 p.2) (coord i (f p.1 p.2)) - coord i p.2)
          = 0 := by
        simpa [coord_push] using congrArg (coord i) (push_of_eq_zero (f := f p.1) h)
      rw [ContinuousWithinAt, h₀]
      refine squeeze_zero_norm' (a := fun p => |v p.1 p.2 * θ p.1 p.2|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ₀ q hq)]
        exact mul_le_mul_of_nonneg_left (abs_clamp_sub_le (hθ₀ q hq)) (abs_nonneg _)
      · have : Tendsto (fun p => |v p.1 p.2 * θ p.1 p.2|) (𝓝[S] p) (𝓝 |v p.1 p.2 * θ p.1 p.2|) :=
          (hv.mul hθ).abs p hp
        rwa [h, abs_zero] at this
    · exact (hv p hp).mul ((continuous_clamp.continuousAt.comp_continuousWithinAt
        (f := fun p => (coord i p.2, θ p.1 p.2, coord i (f p.1 p.2)))
        (((coord i).continuous.comp continuous_snd).continuousWithinAt.prodMk
          ((hθ p hp).prodMk ((coord i).continuous.continuousAt.comp_continuousWithinAt
            (hf p hp h))))).sub ((coord i).continuous.comp continuous_snd).continuousWithinAt)
  exact (key 0).prodMk ((key 1).prodMk (key 2))

end FurtherTheorems.GraphHQFT.Thickening

end
