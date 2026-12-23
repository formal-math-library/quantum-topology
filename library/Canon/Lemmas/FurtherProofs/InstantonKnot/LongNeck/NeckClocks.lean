/-
Clocks at walls and on necks of all lengths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckTimes

/-!
# Clocks at walls and on necks of all lengths

The necks of a family of four-manifolds have all lengths from zero on.  A clock tells how much later
the time becomes on a neck of each length.  On short necks this depends on the place alone.  Long
necks are the neighbourhood of a wall, with a slab made longer; there the new time is the place.

## Main definitions

* `FurtherProofs.InstantonKnot.IsWallClock r g`: clocks at walls.
* `FurtherProofs.InstantonKnot.Slab.IsNeckClock S g f`: clocks on necks.

## Main result

* `FurtherProofs.InstantonKnot.exists_isWallClock`: **clocks exist**.
-/

open Set
open scoped ContDiff

namespace FurtherProofs.InstantonKnot

/-- **Clocks at walls.**  At the place `q` of the neighbourhood of a wall, where the time was `s`
before, it becomes later by `g (s, q)`, so that it is the place near the wall. -/
structure IsWallClock (r : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  eq_zero {s q : ℝ} : q ≤ -(r + 4 + 1 / 20) → g (s, q) = 0
  eq_length {s q : ℝ} : r + 4 + 1 / 20 ≤ q → g (s, q) = 2 * (r + 4) + 5 / 4
  add_eq {s q : ℝ} : |q| ≤ r + 4 → s + g (s, q) = q + (r + 4 + 9 / 8)
  pos {s : ℝ} (hs : s ∈ Icc (-1 / 20 : ℝ) (21 / 20)) (q : ℝ) {x y : ℝ} : 0 < x → 0 < y →
    0 < x + fderiv ℝ g (s, q) (x, y)

/-- **Clocks on necks.**  On a neck of the length `a` the time becomes later by `f (a, s, q)`.  Long
necks are the neighbourhood of the wall, with the slab `S` made longer. -/
structure Slab.IsNeckClock {r : ℝ} (S : Slab r) (g : ℝ × ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  eq_zero {a s q : ℝ} : q ≤ -(r + 4 + 1 / 20) → f (a, s, q) = 0
  eq_length {a s q : ℝ} : r + 4 + 1 / 20 ≤ q → f (a, s, q) = a
  zero_eq (s q : ℝ) : f (0, s, q) = 0
  /-- The clocks of short necks do not depend on the time before. -/
  congr {a s s' q : ℝ} : a ≤ 4 → f (a, s, q) = f (a, s', q)
  nonneg {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 4) (s q : ℝ) : 0 ≤ fderiv ℝ f (a, s, q) (0, 0, 1)
  pos {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (-1 / 20 : ℝ) (21 / 20)) (q : ℝ) {x y : ℝ} : 0 < x →
    0 < y → 0 < x + fderiv ℝ f (a, s, q) (0, x, y)
  eq_add {a s q : ℝ} : 0 ≤ a → f (4 * (r + 5) + a, s, q) =
    g (s, q) + (S.flow (2 * (r + 5) + 3 / 4 + a) (q + r) - (q + r))

/-- Smooth steps between two times. -/
private structure IsStep (c d : ℝ) (u : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  mem (t : ℝ) : u t ∈ Icc (0 : ℝ) 1
  eq_zero {t : ℝ} : t ≤ c → u t = 0
  eq_one {t : ℝ} : d ≤ t → u t = 1
  deriv_nonneg (t : ℝ) : 0 ≤ deriv u t
  mem_of_ne {t : ℝ} : deriv u t ≠ 0 → t ∈ Icc c d

/-- Smooth steps exist. -/
private theorem exists_isStep {c d : ℝ} (h : c < d) : ∃ u, IsStep c d u := by
  have h0 : 0 < d - c := sub_pos.2 h
  have h1 {t : ℝ} (ht : t ≤ c) : Real.smoothTransition ((t - c) / (d - c)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
  have h2 {t : ℝ} (ht : d ≤ t) : Real.smoothTransition ((t - c) / (d - c)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith))
  refine ⟨fun t => Real.smoothTransition ((t - c) / (d - c)), Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _), fun t => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, h1, h2, fun t => ?_, fun {t} => ?_⟩
  · refine Monotone.deriv_nonneg fun s t hst => Real.smoothTransition.monotone ?_
    gcongr
  · contrapose!
    intro ht
    rcases lt_or_ge t c with h3 | h3
    · exact (Filter.EventuallyEq.deriv_eq (f := fun _ => 0) <| by
        filter_upwards [Iio_mem_nhds h3] with s hs using h1 (le_of_lt hs)).trans (deriv_const _ _)
    · exact (Filter.EventuallyEq.deriv_eq (f := fun _ => 1) <| by
        filter_upwards [Ioi_mem_nhds (not_le.1 fun h4 => ht ⟨h3, h4⟩)] with s hs
          using h2 (le_of_lt hs)).trans (deriv_const _ _)

/-- The delay at the place `q`, where the time was `s` before: between the steps `u` and `v` the
time becomes `b q`, and it is later by `a` after them.  For `t = 0` the delay depends only on the
place. -/
private def delay (u v b : ℝ → ℝ) (a t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - t) * (a * u p.2) + t * (u p.2 * (b p.2 - p.1) + v p.2 * (a - (b p.2 - p.1)))

section

variable {u v b : ℝ → ℝ} {a t s q x y : ℝ}

private theorem contDiff_delay (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (delay u v b a t) := by
  unfold delay
  fun_prop

private theorem fderiv_delay (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hb : ContDiff ℝ ∞ b) :
    fderiv ℝ (delay u v b a t) (s, q) (x, y) = x * (t * (v q - u q)) +
      y * ((1 - t) * (a * deriv u q) + t * (deriv u q * (b q - s) + deriv v q * (a - (b q - s)) +
        (u q - v q) * deriv b q)) := by
  have h0 (q y : ℝ) : HasDerivAt (fun z : ℝ => q + z * y) y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add q
  have h1 {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
      HasDerivAt (fun z => w (q + z * y)) (deriv w q * y) 0 :=
    (hw.differentiable (by simp) q).hasDerivAt.comp_of_eq (0 : ℝ) (h0 q y) (by simp)
  have h2 := (h1 hb).sub (h0 s x)
  have h3 := (((h1 hu).const_mul a).const_mul (1 - t)).add
    ((((h1 hu).mul h2).add ((h1 hv).mul (h2.const_sub a))).const_mul t)
  have h4 := ((contDiff_delay (a := a) (t := t) hu hv hb).differentiable (by simp)
    (s, q)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((h0 s x).prodMk (h0 q y)) (by simp)
  refine (h4.unique h3).trans ?_
  simp only [zero_mul, add_zero, Pi.sub_apply]
  ring

/-- The new time grows with the place and the time before. -/
private theorem add_fderiv_delay_pos (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hb : ContDiff ℝ ∞ b) (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hvu : v q ≤ u q) (hv0 : 0 ≤ v q)
    (hu1 : u q ≤ 1) (hu' : 0 ≤ deriv u q) (hb' : 0 < deriv b q)
    (h : 0 ≤ t * (deriv u q * (b q - s))) (h' : 0 ≤ t * (deriv v q * (a - (b q - s))))
    (hx : 0 < x) (hy : 0 < y) : 0 < x + fderiv ℝ (delay u v b a t) (s, q) (x, y) := by
  have h2 : 0 ≤ (1 - t) * (a * deriv u q) := mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ha hu')
  have h5 : 0 ≤ t * (u q - v q) := mul_nonneg ht.1 (sub_nonneg.2 hvu)
  have h6 : t * (u q - v q) ≤ 1 := mul_le_one₀ ht.2 (sub_nonneg.2 hvu) (by linarith)
  have h7 : 0 < x * (1 - t * (u q - v q)) + y * (t * (u q - v q) * deriv b q) := by
    rcases h6.lt_or_eq with h7 | h7
    · exact add_pos_of_pos_of_nonneg (mul_pos hx (sub_pos.2 h7))
        (mul_nonneg hy.le (mul_nonneg h5 hb'.le))
    · simpa [h7] using mul_pos hy hb'
  rw [fderiv_delay hu hv hb]
  linarith [mul_nonneg hy.le (add_nonneg (add_nonneg h2 h) h')]

end

/-- **Clocks exist**, for all slabs at once. -/
theorem exists_isWallClock {r : ℝ} (hr : 0 ≤ r) :
    ∃ g, IsWallClock r g ∧ ∀ S : Slab r, ∃ f, S.IsNeckClock g f := by
  obtain ⟨u, hu⟩ := exists_isStep (show -(r + 4 + 1 / 20) < -(r + 4) by linarith)
  obtain ⟨v, hv⟩ := exists_isStep (show r + 4 < r + 4 + 1 / 20 by linarith)
  obtain ⟨χ, hχ⟩ := exists_isStep (show 2 * r + 37 / 4 < 4 * (r + 5) by linarith)
  have hvu (q : ℝ) : v q ≤ u q := (le_total q (r + 4)).elim
    (fun h => (hv.eq_zero h).trans_le (hu.mem q).1)
    fun h => (hv.mem q).2.trans_eq (hu.eq_one (by linarith)).symm
  have hg : ContDiff ℝ ∞ fun q : ℝ => q + (r + 4 + 9 / 8) := by fun_prop
  refine ⟨delay u v (fun q => q + (r + 4 + 9 / 8)) (2 * (r + 4) + 5 / 4) 1,
    ⟨contDiff_delay hu.contDiff hv.contDiff hg, fun {s q} hq => ?_, fun {s q} hq => ?_,
      fun {s q} hq => ?_, fun {s} hs q {x y} hx hy => ?_⟩, fun S => ?_⟩
  · simp [delay, hu.eq_zero hq, hv.eq_zero (show q ≤ r + 4 by linarith)]
  · simp [delay, hu.eq_one (show -(r + 4) ≤ q by linarith), hv.eq_one hq]
  · have h1 := abs_le.1 hq
    simp [delay, hu.eq_one h1.1, hv.eq_zero h1.2]
  · refine add_fderiv_delay_pos hu.contDiff hv.contDiff hg ⟨zero_le_one, le_rfl⟩ (by linarith)
      (hvu q) (hv.mem q).1 (hu.mem q).2 (hu.deriv_nonneg q) (by simp) ?_ ?_ hx hy
    · by_cases h4 : deriv u q = 0
      · simp [h4]
      have h5 := hu.mem_of_ne h4
      exact mul_nonneg zero_le_one (mul_nonneg (hu.deriv_nonneg q) (by linarith [h5.1, hs.2]))
    · by_cases h4 : deriv v q = 0
      · simp [h4]
      have h5 := hv.mem_of_ne h4
      exact mul_nonneg zero_le_one (mul_nonneg (hv.deriv_nonneg q) (by linarith [h5.2, hs.1]))
  let b (a q : ℝ) : ℝ := S.flow (a - (2 * r + 37 / 4)) (q + r) + 41 / 8
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2 := (S.contDiff_flow.comp
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.add contDiff_const))).add contDiff_const
  have hb1 (a : ℝ) : ContDiff ℝ ∞ (b a) := hb.comp (contDiff_const.prodMk contDiff_id)
  have hb' (a q : ℝ) : 0 < deriv (b a) q := by
    have h1 := (((S.left (a - (2 * r + 37 / 4))).hasDerivAt (q + r)).comp_add_const q r).add_const
      (41 / 8)
    exact h1.deriv.symm ▸ (S.left _).deriv_pos _
  let f (p : ℝ × ℝ × ℝ) : ℝ := delay u v (b p.1) p.1 (χ p.1) p.2
  have hf : ContDiff ℝ ∞ f := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => b p.1 p.2.2 - p.2.1 :=
      (hb.comp (contDiff_fst.prodMk contDiff_snd.snd)).sub contDiff_snd.fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => χ p.1 := hχ.contDiff.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => u p.2.2 := hu.contDiff.comp contDiff_snd.snd
    exact ((contDiff_const.sub h2).mul (contDiff_fst.mul h3)).add (h2.mul ((h3.mul h1).add
      ((hv.contDiff.comp contDiff_snd.snd).mul (contDiff_fst.sub h1))))
  have hfd (a s q x y : ℝ) : fderiv ℝ f (a, s, q) (0, x, y) =
      fderiv ℝ (delay u v (b a) a (χ a)) (s, q) (x, y) :=
    (DFunLike.congr_fun ((hf.differentiable (by simp) (a, s, q)).hasFDerivAt.comp (s, q)
      (hasFDerivAt_prodMk_right a (s, q))).fderiv (x, y)).symm
  refine ⟨f, hf, fun {a s q} hq => ?_, fun {a s q} hq => ?_, fun s q => ?_, fun {a s s' q} ha => ?_,
    fun {a} ha s q => ?_, fun {a s} ha hs q {x y} hx hy => ?_, fun {a s q} ha => ?_⟩
  · simp [f, delay, hu.eq_zero hq, hv.eq_zero (show q ≤ r + 4 by linarith)]
  · simp only [f, delay, hu.eq_one (show -(r + 4) ≤ q by linarith), hv.eq_one hq]
    ring
  · simp [f, delay, hχ.eq_zero (show 0 ≤ 2 * r + 37 / 4 by linarith)]
  · simp [f, delay, hχ.eq_zero (show a ≤ 2 * r + 37 / 4 by linarith)]
  · rw [hfd, fderiv_delay hu.contDiff hv.contDiff (hb1 a),
      hχ.eq_zero (show a ≤ 2 * r + 37 / 4 by linarith [ha.2])]
    simpa using mul_nonneg ha.1 (hu.deriv_nonneg q)
  · rw [hfd]
    refine add_fderiv_delay_pos hu.contDiff hv.contDiff (hb1 a) (hχ.mem a) ha (hvu q) (hv.mem q).1
      (hu.mem q).2 (hu.deriv_nonneg q) (hb' a q) ?_ ?_ hx hy
    · by_cases h4 : deriv u q = 0
      · simp [h4]
      have h5 := hu.mem_of_ne h4
      refine mul_nonneg (hχ.mem a).1 (mul_nonneg (hu.deriv_nonneg q) ?_)
      simp only [b]
      rw [S.flow_of_le (by linarith [h5.2, S.nonneg])]
      linarith [h5.1, hs.2]
    · rcases le_or_gt a (2 * r + 37 / 4) with h4 | h4
      · simp [hχ.eq_zero h4]
      by_cases h5 : deriv v q = 0
      · simp [h5]
      have h6 := hv.mem_of_ne h5
      refine mul_nonneg (hχ.mem a).1 (mul_nonneg (hv.deriv_nonneg q) ?_)
      simp only [b]
      rw [S.flow_of_ge (by linarith) (by linarith [h6.1, S.le])]
      linarith [h6.2, hs.1]
  · have h1 : 4 * (r + 5) + a - (2 * r + 37 / 4) = 2 * (r + 5) + 3 / 4 + a := by ring
    simp only [f, delay, b, hχ.eq_one (show 4 * (r + 5) ≤ 4 * (r + 5) + a by linarith), h1]
    rcases le_total q (-(r + 4)) with h2 | h2
    · rw [hv.eq_zero (show q ≤ r + 4 by linarith), S.flow_of_le (by linarith [S.nonneg])]
      ring
    rw [hu.eq_one h2]
    rcases le_total q (r + 4) with h3 | h3
    · rw [hv.eq_zero h3]
      ring
    · rw [S.flow_of_ge (by linarith) (by linarith [S.le])]
      ring

end FurtherProofs.InstantonKnot
