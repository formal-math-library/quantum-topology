/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Turn

/-!
# The mirror image of a box outside the box

A tangle in a box of height `h` runs on along vertical half-lines below and above the box.  The map
`FurtherTheorems.TangleCobordism.outer h` of the plane of its diagram puts the mirror image of the box
to the left of the box and turns the half-lines around, so that they come back to the box from below
and from above.  It is smooth and injective where it is used, it avoids the box, and it reverses the
orientation of the plane.  The map `FurtherTheorems.TangleCobordism.outerSpace h` of space does this
over the plane and keeps the depth.

## Main results

* `FurtherTheorems.TangleCobordism.injOn_outer`
* `FurtherTheorems.TangleCobordism.outer_notMem_box`
* `FurtherTheorems.TangleCobordism.det2_fderiv_outer_neg`
-/

open scoped ContDiff Topology
open Filter

namespace FurtherTheorems.TangleCobordism

open TangleB (det2 proj)

variable {h : ℝ} {p : ℝ × ℝ}

/-- What the half-turn adds to the height. -/
noncomputable def turnLift (x u : ℝ) : ℝ := x * (1 - turnSign u ^ 2) - u * (1 + turnSign u)

/-- The mirror image of a box of height `h` outside the box, with the lines that come back to the
box. -/
noncomputable def outer (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(p.1 * turnSign (p.2 - h - 2) * turnSign (-2 - p.2)),
    p.2 + turnLift p.1 (p.2 - h - 2) - turnLift p.1 (-2 - p.2))

theorem contDiff_outer (h : ℝ) : ContDiff ℝ ∞ (outer h) := by
  have ht {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p => turnSign (f p) :=
    contDiff_turnSign.comp hf
  have hl {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p => turnLift p.1 (f p) :=
    (contDiff_fst.mul (contDiff_const.sub ((ht hf).pow 2))).sub
      (hf.mul (contDiff_const.add (ht hf)))
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - h - 2 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => -2 - p.2 := by fun_prop
  exact ((contDiff_fst.mul (ht h1)).mul (ht h2)).neg.prodMk
    ((contDiff_snd.add (hl h1)).sub (hl h2))

theorem turnLift_of_le {x u : ℝ} (hu : u ≤ -1 / 2) : turnLift x u = 0 := by
  rw [turnLift, turnSign_of_le hu]
  ring

/-- Above the height `-3/2` the map is a half-turn about a point above the box. -/
theorem outer_of_neg_le (hp : -3 / 2 ≤ p.2) :
    outer h p = ((turn (p.1, p.2 - h - 2)).1, h + 2 + (turn (p.1, p.2 - h - 2)).2) := by
  have h1 : -2 - p.2 ≤ -1 / 2 := by linarith
  rw [outer, turnLift_of_le h1, turnSign_of_le h1, turnLift, turn]
  ext
  · simp
  · simp only
    ring

/-- The map is symmetric under turning the box upside down. -/
theorem outer_flip (h : ℝ) (p : ℝ × ℝ) :
    outer h (p.1, h - p.2) = ((outer h p).1, h - (outer h p).2) := by
  have h1 : h - p.2 - h - 2 = -2 - p.2 := by ring
  have h2 : -2 - (h - p.2) = p.2 - h - 2 := by ring
  rw [outer, outer, h1, h2]
  ext
  · simp only
    ring
  · simp only
    ring

/-- Over the box the map is the reflection in the left side of the box. -/
theorem outer_of_mem_Icc (h1 : -3 / 2 ≤ p.2) (h2 : p.2 ≤ h + 3 / 2) :
    outer h p = (-p.1, p.2) := by
  rw [outer_of_neg_le h1, turn_of_le (show p.2 - h - 2 ≤ -1 / 2 by linarith)]
  ext
  · rfl
  · simp only
    ring

/-- High above the box the lines come back to the box. -/
theorem outer_of_ge (h0 : 0 ≤ h) (hp : h + 5 / 2 ≤ p.2) :
    outer h p = (p.1, 2 * h + 4 - p.2) := by
  rw [outer_of_neg_le (by linarith), turn_of_ge (show 1 / 2 ≤ p.2 - h - 2 by linarith)]
  ext
  · rfl
  · simp only
    ring

/-- Far below the box the lines come back to the box. -/
theorem outer_of_le (h0 : 0 ≤ h) (hp : p.2 ≤ -5 / 2) : outer h p = (p.1, -4 - p.2) := by
  have h1 := outer_flip h (p.1, h - p.2)
  simp only [sub_sub_cancel] at h1
  rw [show p = (p.1, p.2) from rfl, h1, outer_of_ge h0 (show h + 5 / 2 ≤ h - p.2 by linarith)]
  ext
  · rfl
  · simp only
    ring

/-- The part of the plane on which the map is used: the strip over the box, up to the height at
which the lines come back to the box. -/
def outerStrip (h : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ -4 ≤ p.2 ∧ p.2 ≤ h + 4}

theorem flip_mem_outerStrip (hp : p ∈ outerStrip h) : (p.1, h - p.2) ∈ outerStrip h :=
  ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩

/-- Above the middle of the box the points are moved to points above the middle of the box; before
the lines come back, those that are moved to the right of the left side of the box come to lie high
above the box. -/
theorem outer_upper (h0 : 0 < h) (hp : p ∈ outerStrip h) (h1 : h / 2 < p.2) :
    h / 2 < (outer h p).2 ∧ (p.2 < h + 3 → 0 ≤ (outer h p).1 → h + 1 < (outer h p).2) := by
  obtain ⟨hx, -, h4⟩ := hp
  rcases le_total (h + 5 / 2) p.2 with h3 | h3
  · rw [outer_of_ge h0.le h3]
    exact ⟨by simp only; linarith, fun h5 _ => by simp only; linarith⟩
  rcases le_or_gt p.2 (h + 3 / 2) with h2 | h2
  · rw [outer_of_mem_Icc (by linarith) h2]
    exact ⟨h1, fun _ h5 => absurd h5 (by simpa using hx)⟩
  rw [outer_of_neg_le (by linarith), turn]
  simp only
  set u := p.2 - h - 2 with hu
  have a1 : |turnSign u| ≤ 1 := abs_le.2 ⟨neg_one_le_turnSign u, turnSign_le_one u⟩
  have a2 : 0 ≤ p.1 * (1 - turnSign u ^ 2) :=
    mul_nonneg hx.le (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 a1))
  have a3 : u * turnSign u ≤ |u| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg u) a1
  have a4 : |u| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨by linarith, fun _ _ => by linarith⟩

/-- Below the middle of the box the points are moved to points below the middle of the box; before
the lines come back, those that are moved to the right of the left side of the box come to lie far
below the box. -/
theorem outer_lower (h0 : 0 < h) (hp : p ∈ outerStrip h) (h1 : p.2 < h / 2) :
    (outer h p).2 < h / 2 ∧ (-3 < p.2 → 0 ≤ (outer h p).1 → (outer h p).2 < -1) := by
  have h2 := outer_upper h0 (flip_mem_outerStrip hp) (show h / 2 < h - p.2 by linarith)
  rw [outer_flip] at h2
  obtain ⟨h3, h4⟩ := h2
  simp only at h3 h4
  exact ⟨by linarith, fun h5 h6 => by linarith [h4 (by linarith) h6]⟩

/-- The mirror image and the lines avoid the box and its surroundings, before the lines come
back. -/
theorem outer_notMem_box (h0 : 0 < h) (hx : 0 < p.1) (h1 : -3 < p.2) (h2 : p.2 < h + 3)
    (h3 : 0 ≤ (outer h p).1) : (outer h p).2 < -1 ∨ h + 1 < (outer h p).2 := by
  have hp : p ∈ outerStrip h := ⟨hx, by linarith, by linarith⟩
  rcases lt_trichotomy p.2 (h / 2) with h4 | h4 | h4
  · exact Or.inl ((outer_lower h0 hp h4).2 h1 h3)
  · rw [outer_of_mem_Icc (by linarith) (by linarith)] at h3
    exact absurd h3 (by simpa using hx)
  · exact Or.inr ((outer_upper h0 hp h4).2 h2 h3)

/-- Different points of the strip are moved to different points. -/
theorem injOn_outer (h0 : 0 < h) : Set.InjOn (outer h) (outerStrip h) := by
  have key : ∀ p ∈ outerStrip h, ∀ q ∈ outerStrip h, -3 / 2 ≤ p.2 → -3 / 2 ≤ q.2 →
      outer h p = outer h q → p = q := by
    intro p hp q hq h1 h2 he
    rw [outer_of_neg_le h1, outer_of_neg_le h2] at he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    have e3 := injOn_turn (show (p.1, p.2 - h - 2) ∈ {p : ℝ × ℝ | 0 < p.1} from hp.1)
      (show (q.1, q.2 - h - 2) ∈ {p : ℝ × ℝ | 0 < p.1} from hq.1)
      (Prod.ext e1 (add_left_cancel e2))
    obtain ⟨e4, e5⟩ := Prod.ext_iff.1 e3
    exact Prod.ext e4 (by simpa using e5)
  have key' : ∀ p ∈ outerStrip h, ∀ q ∈ outerStrip h, p.2 ≤ h / 2 → q.2 ≤ h / 2 →
      outer h p = outer h q → p = q := by
    intro p hp q hq h1 h2 he
    have e := key _ (flip_mem_outerStrip hp) _ (flip_mem_outerStrip hq)
      (show -3 / 2 ≤ h - p.2 by linarith) (show -3 / 2 ≤ h - q.2 by linarith)
      (by rw [outer_flip, outer_flip, he])
    obtain ⟨e4, e5⟩ := Prod.ext_iff.1 e
    exact Prod.ext e4 (by simpa using e5)
  intro p hp q hq he
  rcases le_or_gt p.2 (h / 2) with h1 | h1 <;> rcases le_or_gt q.2 (h / 2) with h2 | h2
  · exact key' p hp q hq h1 h2 he
  · have e1 := (outer_upper h0 hq h2).1
    have e2 : (outer h p).2 ≤ h / 2 := by
      rcases h1.eq_or_lt with h3 | h3
      · rw [outer_of_mem_Icc (by linarith) (by linarith)]
        exact h3.le
      · exact (outer_lower h0 hp h3).1.le
    rw [he] at e2
    exact absurd e1 (not_lt.2 e2)
  · have e1 := (outer_upper h0 hp h1).1
    have e2 : (outer h q).2 ≤ h / 2 := by
      rcases h2.eq_or_lt with h3 | h3
      · rw [outer_of_mem_Icc (by linarith) (by linarith)]
        exact h3.le
      · exact (outer_lower h0 hq h3).1.le
    rw [← he] at e2
    exact absurd e1 (not_lt.2 e2)
  · exact key p hp q hq (by linarith) (by linarith) he

/-- The map reverses the orientation of the plane. -/
theorem det2_fderiv_outer_neg (h0 : 0 < h) (hx : 0 < p.1) :
    det2 (fderiv ℝ (outer h) p (1, 0)) (fderiv ℝ (outer h) p (0, 1)) < 0 := by
  have key : ∀ p : ℝ × ℝ, 0 < p.1 → -3 / 2 < p.2 →
      det2 (fderiv ℝ (outer h) p (1, 0)) (fderiv ℝ (outer h) p (0, 1)) < 0 := by
    intro p hx hp
    have e : outer h =ᶠ[𝓝 p] fun q => (0, h + 2) + turn (q - (0, h + 2)) := by
      filter_upwards [(continuous_snd.tendsto p).eventually (lt_mem_nhds hp)] with q hq
      rw [outer_of_neg_le hq.le, show q - (0, h + 2) = (q.1, q.2 - h - 2) by
        ext
        · simp
        · simp only [Prod.snd_sub]
          ring]
      ext <;> simp
    rw [e.fderiv_eq, fderiv_const_add, fderiv_comp_sub]
    exact det2_fderiv_turn_neg (by simpa using hx)
  rcases lt_or_ge (-3 / 2) p.2 with hp | hp
  · exact key p hx hp
  · let F : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hF : ∀ q, F q = (q.1, -q.2) := fun q => rfl
    have e : outer h = fun q => (0, h) + F (outer h ((0, h) + F q)) := by
      funext q
      rw [hF q, show ((0, h) : ℝ × ℝ) + (q.1, -q.2) = (q.1, h - q.2) by
        ext
        · simp
        · simp [sub_eq_add_neg], outer_flip, hF]
      ext <;> simp
    have hd : HasFDerivAt (outer h) (fderiv ℝ (outer h) ((0, h) + F p)) ((0, h) + F p) :=
      ((contDiff_outer h).differentiable (by simp)).differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun q => (0, h) + F (outer h ((0, h) + F q)))
        (F.comp ((fderiv ℝ (outer h) ((0, h) + F p)).comp F)) p :=
      (F.hasFDerivAt.comp p (hd.comp p (F.hasFDerivAt.const_add _))).const_add _
    rw [← e] at h1
    have h2 := key ((0, h) + F p) (by simpa [hF] using hx) (by
      rw [hF]
      simp only [Prod.snd_add]
      linarith)
    have hdet : ∀ v w, det2 (F v) (F w) = -det2 v w := fun v w => by
      simp only [hF, det2]
      ring
    rw [h1.fderiv]
    show det2 (F (fderiv ℝ (outer h) ((0, h) + F p) (F (1, 0))))
      (F (fderiv ℝ (outer h) ((0, h) + F p) (F (0, 1)))) < 0
    rw [hdet, det2_map, hdet]
    simpa [det2] using h2

/-- No velocity is lost under the map. -/
theorem eq_zero_of_fderiv_outer_eq_zero (h0 : 0 < h) (hx : 0 < p.1) {v : ℝ × ℝ}
    (hv : fderiv ℝ (outer h) p v = 0) : v = 0 := by
  have h1 := det2_map (fderiv ℝ (outer h) p) v (-v.2, v.1)
  rw [hv, show det2 0 (fderiv ℝ (outer h) p (-v.2, v.1)) = 0 by simp [det2]] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left (det2_fderiv_outer_neg h0 hx).ne
  simp only [det2] at h2
  have h3 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h4 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext h3 h4

end FurtherTheorems.TangleCobordism
