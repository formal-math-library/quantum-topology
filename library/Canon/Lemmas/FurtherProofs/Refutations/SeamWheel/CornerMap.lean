/-
Maps of pairs of points near a corner of the two-point space.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Carry
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Plateau

/-!
# Maps of pairs of points near the corner

A map from pairs of points of the half space to `ℝ³`, given near the boundary by the relative
position of one point to a lower one: a product of plateaus of its coordinates, times a weight, and
two of the coordinates, all cut off outside a box.

## Main definitions

* `FurtherProofs.SeamWheel.cornerMap`: the map.

## Main results

* `FurtherProofs.SeamWheel.of_cornerMap_ne_zero`: where its first component does not vanish.
* `FurtherProofs.SeamWheel.fderiv_cornerMap_apply`: its derivative there.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

/-- The space of the coordinates of a bulk point. -/
abbrev E₄ : Type :=
  EuclideanSpace ℝ (Fin (3 + 1))

/-- The derivative of a map with three given components. -/
theorem hasFDerivAt_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fin 3 → E → ℝ}
    {f' : Fin 3 → E →L[ℝ] ℝ} {x : E} (h0 : HasFDerivAt (f 0) (f' 0) x)
    (h1 : HasFDerivAt (f 1) (f' 1) x) (h2 : HasFDerivAt (f 2) (f' 2) x) :
    HasFDerivAt (fun w => ![f 0 w, f 1 w, f 2 w]) (ContinuousLinearMap.pi f') x := by
  refine hasFDerivAt_pi.2 fun k => ?_
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The function that is one on the box of half width `s` around the origin. -/
def window (s : ℝ) : E₄ → ℝ :=
  boxPlateau 0 fun _ => s⁻¹

theorem window_nonneg {s : ℝ} (u : E₄) : 0 ≤ window s u :=
  boxPlateau_nonneg u

theorem eventually_window_eq_one {s : ℝ} (hs : 0 < s) {u : E₄} (hu : ∀ i, |u i| < s) :
    ∀ᶠ v in 𝓝 u, window s v = 1 := by
  have h : ∀ i : Fin (3 + 1), ∀ᶠ v : E₄ in 𝓝 u, |v i| < s := fun i =>
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (hu i)
  filter_upwards [eventually_all.2 h] with v hv
  refine boxPlateau_eq_one fun i => ?_
  rw [Pi.zero_apply, sub_zero, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_one₀ hs]
  exact (hv i).le

theorem abs_lt_of_window_ne_zero {s : ℝ} (hs : 0 < s) {u : E₄} (hu : window s u ≠ 0)
    (i : Fin (3 + 1)) : |u i| < 2 * s := by
  have h := boxPlateau_pos_iff.1 ((window_nonneg u).lt_of_ne' hu) i
  rwa [Pi.zero_apply, sub_zero, abs_mul, abs_inv, abs_of_pos hs, inv_mul_lt_iff₀ hs, mul_comm] at h

/-- The factors of the components of a map near the corner that depend on the two points. -/
def cornerWeight (σ : E₄ → ℝ) : Fin 3 → E₄ × E₄ → ℝ :=
  ![fun z => window 100 z.1 * window 100 z.2 * σ z.2, fun z => window 200 z.1 * window 200 z.2,
    fun z => window 200 z.1 * window 200 z.2]

/-- The factors of the components of a map near the corner that depend on the relative position. -/
def cornerProfile (c a : Fin (3 + 1) → ℝ) (i j : Fin (3 + 1)) : Fin 3 → E₄ → ℝ :=
  ![boxPlateau c a, fun q => boxPlateau c (fun k => a k / 2) q * q i,
    fun q => boxPlateau c (fun k => a k / 2) q * q j]

/-- A map of pairs of points near the corner: a function of the relative position and two of its
coordinates, cut off. -/
def cornerMap (σ : E₄ → ℝ) (c a : Fin (3 + 1) → ℝ) (i j : Fin (3 + 1)) (z : E₄ × E₄) : Fin 3 → ℝ :=
  fun k => cornerWeight σ k z * cornerProfile c a i j k (relativePosition z.1 z.2)

variable {σ : E₄ → ℝ} {c a : Fin (3 + 1) → ℝ} {i j : Fin (3 + 1)} {z : E₄ × E₄}

/-- Where the first component does not vanish. -/
theorem of_cornerMap_ne_zero (h : cornerMap σ c a i j z 0 ≠ 0) (k : Fin (3 + 1)) :
    |z.1 k| < 200 ∧ |z.2 k| < 200 ∧ |a k * (relativePosition z.1 z.2 k - c k)| < 2 := by
  have h1 : window 100 z.1 * window 100 z.2 * σ z.2 *
      boxPlateau c a (relativePosition z.1 z.2) ≠ 0 := h
  have h2 := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  refine ⟨?_, ?_, boxPlateau_pos_iff.1
    ((boxPlateau_nonneg _).lt_of_ne' (right_ne_zero_of_mul h1)) k⟩
  · simpa using abs_lt_of_window_ne_zero (by norm_num) (left_ne_zero_of_mul h2) k |>.trans_eq
      (by norm_num : (2 : ℝ) * 100 = 200)
  · simpa using abs_lt_of_window_ne_zero (by norm_num) (right_ne_zero_of_mul h2) k |>.trans_eq
      (by norm_num : (2 : ℝ) * 100 = 200)

/-- Inside the boxes the map has a simple form. -/
theorem eventually_cornerMap_eq (h1 : ∀ k, |z.1 k| < 100) (h2 : ∀ k, |z.2 k| < 100)
    (h0 : z.2 0 ≠ 0) (hq : ∀ k, |a k * (relativePosition z.1 z.2 k - c k)| < 2) :
    ∀ᶠ w in 𝓝 z, cornerMap σ c a i j w = ![σ w.2 * boxPlateau c a (relativePosition w.1 w.2),
      relativePosition w.1 w.2 i, relativePosition w.1 w.2 j] := by
  have hrel := (contDiffAt_relativePosition (z := z) h0).continuousAt
  have hb : ∀ᶠ w in 𝓝 z,
      boxPlateau c (fun k => a k / 2) (relativePosition w.1 w.2) = 1 := by
    have : ∀ k : Fin (3 + 1), ∀ᶠ w in 𝓝 z, |a k * (relativePosition w.1 w.2 k - c k)| < 2 :=
      fun k => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (hq k)
    filter_upwards [eventually_all.2 this] with w hw
    refine boxPlateau_eq_one fun k => ?_
    rw [div_mul_eq_mul_div, abs_div, abs_two, div_le_one two_pos]
    exact (hw k).le
  have hw1 := fun s (hs : 0 < s) (h : ∀ k, |z.1 k| < s) =>
    continuousAt_fst.eventually (eventually_window_eq_one hs h)
  have hw2 := fun s (hs : 0 < s) (h : ∀ k, |z.2 k| < s) =>
    continuousAt_snd.eventually (eventually_window_eq_one hs h)
  filter_upwards [hb, hw1 100 (by norm_num) h1, hw2 100 (by norm_num) h2,
    hw1 200 (by norm_num) fun k => (h1 k).trans (by norm_num),
    hw2 200 (by norm_num) fun k => (h2 k).trans (by norm_num)] with w e1 e2 e3 e4 e5
  funext k
  fin_cases k <;> simp [cornerMap, cornerWeight, cornerProfile, e1, e2, e3, e4, e5]

/-- **The derivative of the map inside the boxes.** -/
theorem fderiv_cornerMap_apply (hσ : ContDiff ℝ ∞ σ) (h1 : ∀ k, |z.1 k| < 100)
    (h2 : ∀ k, |z.2 k| < 100) (h0 : z.2 0 ≠ 0)
    (hq : ∀ k, |a k * (relativePosition z.1 z.2 k - c k)| < 2) (e : E₄ × E₄) {m : E₄}
    (hm : (z.2 0)⁻¹ • (e.1 - carry z.1 z.2 e.2) = m) :
    fderiv ℝ (cornerMap σ c a i j) z e =
      ![σ z.2 * fderiv ℝ (boxPlateau c a) (relativePosition z.1 z.2) m +
        boxPlateau c a (relativePosition z.1 z.2) * fderiv ℝ σ z.2 e.2, m i, m j] := by
  have hrel := hasFDerivAt_relativePosition h0
  have hbox := ((contDiff_boxPlateau (c := c) (a := a)).differentiable (by simp)
    (relativePosition z.1 z.2)).hasFDerivAt.comp z hrel
  have hs := ((hσ.differentiable (by simp) z.2).hasFDerivAt).comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (E := E₄) (F := E₄))
  have h := hasFDerivAt_vec (f := ![fun w : E₄ × E₄ =>
      σ w.2 * boxPlateau c a (relativePosition w.1 w.2), fun w => relativePosition w.1 w.2 i,
      fun w => relativePosition w.1 w.2 j]) (f' := ![_, _, _]) (hs.mul hbox)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hrel)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z hrel)
  rw [(h.congr_of_eventuallyEq (eventually_cornerMap_eq h1 h2 h0 hq)).fderiv, ← hm]
  funext k
  fin_cases k
  · simp
  · simp
  · simp

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
