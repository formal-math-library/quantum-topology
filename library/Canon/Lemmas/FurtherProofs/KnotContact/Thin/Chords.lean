/-
The Reeb chords of a knot near a round circle.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Critical

/-!
# The chords of a thin knot

Sliced strands close up to a thin knot with nondegenerate chords: at each slice there is a short
chord from each strand to each other one, and a long one from each strand to each strand on the
other side of the axis.

## Main definitions

* `KnotContact.Thin.IsAt`: near a parameter the knot follows a strand.

## Main results

* `KnotContact.Thin.IsSliced.exists_chords`: the chords of a thin knot and their degrees.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- Two chords with the same ends are equal. -/
private theorem eq_of_ends {K : SpaceKnot} {c c' : ReebChord K} (hs : c.start.1 = c'.start.1)
    (ht : c.finish.1 = c'.finish.1) : c = c' := by
  have key : c.length • c.start.2 = c'.length • c'.start.2 := by
    simpa [ReebChord.finish, reebFlow, hs] using ht
  obtain ⟨-, -, hn, -⟩ := c.start_mem
  obtain ⟨-, -, hn', -⟩ := c'.start_mem
  have hl : c.length = c'.length := by
    simpa [norm_smul, hn, hn', abs_of_pos c.length_pos, abs_of_pos c'.length_pos] using
      congrArg norm key
  rw [hl] at key
  exact ReebChord.ext (Prod.ext hs (smul_right_injective Space c'.length_pos.ne' key)) hl

namespace Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot}

theorem hasDerivAt_point (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (point r z ε i) !₂[ε * deriv (r i) t * Real.cos t - (1 + ε * r i t) * Real.sin t,
      ε * deriv (r i) t * Real.sin t + (1 + ε * r i t) * Real.cos t, ε * deriv (z i) t] t := by
  have h1 := (((h.contDiff_r i).differentiable (by simp) t).hasDerivAt.const_mul ε).const_add 1
  have h2 := ((h.contDiff_z i).differentiable (by simp) t).hasDerivAt.const_mul ε
  refine hasDerivAt_vec ((h1.mul (Real.hasDerivAt_cos t)).congr_deriv ?_)
    ((h1.mul (Real.hasDerivAt_sin t)).congr_deriv ?_) h2
  · ring
  · ring

theorem deriv_deriv_point (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n) {t : ℝ}
    (ht : deriv (r i) t = 0) : deriv (deriv (point r z ε i)) t =
      !₂[(ε * deriv (deriv (r i)) t - (1 + ε * r i t)) * Real.cos t,
        (ε * deriv (deriv (r i)) t - (1 + ε * r i t)) * Real.sin t,
          ε * deriv (deriv (z i)) t] := by
  have h1 := (((h.contDiff_r i).differentiable (by simp) t).hasDerivAt.const_mul ε).const_add 1
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun t => ε * deriv f t) (ε * deriv (deriv f) t) t := fun {f} hf =>
    ((show ContDiff ℝ ∞ (deriv f) from hf.deriv').differentiable (by simp) t).hasDerivAt.const_mul ε
  have h2 := hd (h.contDiff_r i)
  rw [show deriv (point r z ε i) = _ from funext fun t => (hasDerivAt_point h ε i t).deriv]
  refine (hasDerivAt_vec (((h2.mul (Real.hasDerivAt_cos t)).sub
    (h1.mul (Real.hasDerivAt_sin t))).congr_deriv ?_)
      (((h2.mul (Real.hasDerivAt_sin t)).add (h1.mul (Real.hasDerivAt_cos t))).congr_deriv ?_)
        (hd (h.contDiff_z i))).deriv
  · rw [ht]
    ring
  · rw [ht]
    ring

/-- The differential of the distance of two points of strands. -/
theorem inner_point_sub (h : IsConfLoop ρ r z) (ε : ℝ) (i j : Fin n) (t t' : ℝ) :
    ⟪point r z ε i t - point r z ε j t', deriv (point r z ε i) t⟫ =
      slope 1 (r i) (z i) (r j) (z j) ε t t' := by
  rw [(hasDerivAt_point h ε i t).deriv, inner_sub_left, point, point, cyl, cyl, inner_vec,
    inner_vec, slope, Real.cos_sub, Real.sin_sub]
  have h1 := Real.sin_sq_add_cos_sq t
  linear_combination (1 + ε * r i t) * ε * deriv (r i) t * h1

theorem deriv_comp_mul_add (f : ℝ → Space) (a c : ℝ) :
    deriv (fun x => f (a * x + c)) = fun x => a • deriv f (a * x + c) := by
  funext x
  rw [deriv_comp_mul_left a (fun y => f (y + c)) x, deriv_comp_add_const]

/-- Near the parameter `s` the knot follows the strand `i` from the angle `t` on. -/
def IsAt (r z : Fin n → ℝ → ℝ) (ε : ℝ) (K : SpaceKnot) (s : ℝ) (i : Fin n) (t : ℝ) : Prop :=
  K 0 = fun x => point r z ε i (n * x + (t - n * s))

namespace IsAt

variable {s t : ℝ} {i : Fin n}

theorem apply (h : IsAt r z ε K s i t) : K 0 s = point r z ε i t := by
  rw [h]
  simp

theorem deriv (h : IsAt r z ε K s i t) : deriv (K 0) s = (n : ℝ) • deriv (point r z ε i) t := by
  rw [h, deriv_comp_mul_add]
  simp

theorem deriv_deriv (h : IsAt r z ε K s i t) :
    _root_.deriv (_root_.deriv (K 0)) s =
      (n : ℝ) ^ 2 • _root_.deriv (_root_.deriv (point r z ε i)) t := by
  rw [h, deriv_comp_mul_add, deriv_fun_const_smul_field, deriv_comp_mul_add]
  simp [smul_smul, sq]

end IsAt

theorem point_add (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n) (t : ℝ) (k : ℤ) :
    point r z ε i (t + k * (2 * Real.pi)) = point r z ε ((ρ ^ k) i) t := by
  rw [point, point, h.shift_r_int, h.shift_z_int, cyl_add_int_mul_two_pi]

/-- Each parameter of the knot belongs to a strand and an angle, up to full turns. -/
theorem IsKnot.exists_isAt (h : IsConfLoop ρ r z) (hK : IsKnot r z ε K) (s u : ℝ) :
    ∃ i, ∃ t ∈ Ico u (u + 2 * Real.pi), IsAt r z ε K s i t := by
  obtain ⟨i, hi⟩ := hK
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (n * s) u
  refine ⟨(ρ ^ (-k)) i, _, hk, funext fun x => ?_⟩
  rw [← point_add h, hi]
  congr 1
  push_cast
  rw [zsmul_eq_mul]
  ring

/-- The knot passes through all points of the strands. -/
theorem IsKnot.exists_parameter (h : IsConfLoop ρ r z) (hρ : ∀ i j, ρ.SameCycle i j)
    (hK : IsKnot r z ε K) (i : Fin n) (t : ℝ) : ∃ s, IsAt r z ε K s i t := by
  obtain ⟨j, hj⟩ := hK
  obtain ⟨k, rfl⟩ := hρ j i
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  refine ⟨(t + k * (2 * Real.pi)) / n, funext fun x => ?_⟩
  rw [← point_add h, hj, mul_div_cancel₀ _ hn]
  congr 1
  ring

variable {s s' t t' : ℝ} {i j : Fin n}

theorem chordEquations_eq_zero_iff (h : IsConfLoop ρ r z) (hs : IsAt r z ε K s i t)
    (hs' : IsAt r z ε K s' j t') : chordEquations (K 0) (s, s') = 0 ↔
      slope 1 (r i) (z i) (r j) (z j) ε t t' = 0 ∧ slope 1 (r j) (z j) (r i) (z i) ε t' t = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  rw [← inner_point_sub h, ← inner_point_sub h, chordEquations, Prod.mk_eq_zero, ← inner_neg_left,
    neg_sub]
  simp only [hs.deriv, hs'.deriv, hs.apply, hs'.apply, inner_smul_right, mul_eq_zero, hn, false_or]

/-- The Hessian of a chord between two strands. -/
theorem hessian_eq_smul (hs : IsAt r z ε K s i t) (hs' : IsAt r z ε K s' j t')
    (c : ReebChord K) (hc : K 0 s = c.start.1) (hc' : K 0 s' = c.finish.1) {a b d : ℝ}
    (ha : ⟪deriv (point r z ε i) t, deriv (point r z ε i) t⟫ +
      ⟪point r z ε i t - point r z ε j t', deriv (deriv (point r z ε i)) t⟫ = a)
    (hb : -⟪deriv (point r z ε i) t, deriv (point r z ε j) t'⟫ = b)
    (hd : ⟪deriv (point r z ε j) t', deriv (point r z ε j) t'⟫ -
      ⟪point r z ε i t - point r z ε j t', deriv (deriv (point r z ε j)) t'⟫ = d) :
    c.hessian = (n : ℝ) ^ 2 • !![a, b; b, d] := by
  rw [ReebChord.hessian, ← hc, ← hc', ← ha, ← hb, ← hd]
  simp only [deriv_parameter]
  simp only [hs.deriv, hs'.deriv, hs.deriv_deriv, hs'.deriv_deriv, hs.apply, hs'.apply,
    inner_smul_right, inner_smul_left]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- The Hessian of a short chord at a slice. -/
theorem hessian_short (h : IsConfLoop ρ r z) (hs : IsAt r z ε K s i t) (hs' : IsAt r z ε K s' j t)
    (c : ReebChord K) (hc : K 0 s = c.start.1) (hc' : K 0 s' = c.finish.1)
    (hr : ∀ i, deriv (r i) t = 0) (hz : ∀ i, deriv (z i) t = 0) :
    c.hessian = (n : ℝ) ^ 2 • !![(1 + ε * r i t) * (1 + ε * r j t) + ε ^ 2 *
        ((r i t - r j t) * deriv (deriv (r i)) t + (z i t - z j t) * deriv (deriv (z i)) t),
      -((1 + ε * r i t) * (1 + ε * r j t)); -((1 + ε * r i t) * (1 + ε * r j t)),
      (1 + ε * r i t) * (1 + ε * r j t) - ε ^ 2 *
        ((r i t - r j t) * deriv (deriv (r j)) t + (z i t - z j t) * deriv (deriv (z j)) t)] := by
  have h1 := Real.sin_sq_add_cos_sq t
  refine hessian_eq_smul hs hs' c hc hc' ?_ ?_ ?_ <;>
  simp only [(hasDerivAt_point h ε _ t).deriv, deriv_deriv_point h ε _ (hr _), inner_sub_left,
    point, cyl, inner_vec, hr, hz]
  · linear_combination ((1 + ε * r i t) ^ 2 + (ε * r i t - ε * r j t) *
      (ε * deriv (deriv (r i)) t - (1 + ε * r i t))) * h1
  · linear_combination (-(1 + ε * r i t) * (1 + ε * r j t)) * h1
  · linear_combination ((1 + ε * r j t) ^ 2 - (ε * r i t - ε * r j t) *
      (ε * deriv (deriv (r j)) t - (1 + ε * r j t))) * h1

/-- The Hessian of a long chord at a slice. -/
theorem hessian_long (h : IsConfLoop ρ r z) (hs : IsAt r z ε K s i t)
    (hs' : IsAt r z ε K s' j (t + Real.pi))
    (c : ReebChord K) (hc : K 0 s = c.start.1) (hc' : K 0 s' = c.finish.1)
    (hr : deriv (r i) t = 0) (hz : deriv (z i) t = 0) (hr' : deriv (r j) (t + Real.pi) = 0)
    (hz' : deriv (z j) (t + Real.pi) = 0) : c.hessian = (n : ℝ) ^ 2 •
      !![-((1 + ε * r i t) * (1 + ε * r j (t + Real.pi))) + ε * (
        (2 + ε * r i t + ε * r j (t + Real.pi)) * deriv (deriv (r i)) t +
          ε * (z i t - z j (t + Real.pi)) * deriv (deriv (z i)) t),
        (1 + ε * r i t) * (1 + ε * r j (t + Real.pi));
        (1 + ε * r i t) * (1 + ε * r j (t + Real.pi)),
        -((1 + ε * r i t) * (1 + ε * r j (t + Real.pi))) + ε * (
        (2 + ε * r i t + ε * r j (t + Real.pi)) * deriv (deriv (r j)) (t + Real.pi) -
          ε * (z i t - z j (t + Real.pi)) * deriv (deriv (z j)) (t + Real.pi))] := by
  have h1 := Real.sin_sq_add_cos_sq t
  refine hessian_eq_smul hs hs' c hc hc' ?_ ?_ ?_ <;>
  simp only [(hasDerivAt_point h ε _ _).deriv, deriv_deriv_point h ε _ hr,
    deriv_deriv_point h ε _ hr', inner_sub_left, point, cyl, inner_vec, hr, hz, hr', hz',
    Real.cos_add_pi, Real.sin_add_pi]
  · linear_combination ((1 + ε * r i t) ^ 2 + (2 + ε * r i t + ε * r j (t + Real.pi)) *
      (ε * deriv (deriv (r i)) t - (1 + ε * r i t))) * h1
  · linear_combination ((1 + ε * r i t) * (1 + ε * r j (t + Real.pi))) * h1
  · linear_combination ((1 + ε * r j (t + Real.pi)) ^ 2 + (2 + ε * r i t + ε * r j (t + Real.pi)) *
      (ε * deriv (deriv (r j)) (t + Real.pi) - (1 + ε * r j (t + Real.pi)))) * h1

theorem _root_.KnotContact.ReebChord.degree_of_smul (c : ReebChord K) {M : Matrix (Fin 2) (Fin 2) ℝ}
    {a : ℝ} (ha : 0 < a) (h : c.hessian = a • M) : (c.hessian.det ≠ 0 ↔ M.det ≠ 0) ∧
      c.degree = if M.det < 0 then 1 else if M.trace < 0 then 2 else 0 := by
  have h1 : 0 < a ^ 2 := pow_pos ha 2
  simp [ReebChord.degree, h, Matrix.trace_smul, mul_neg_iff, ha.not_gt, ha, h1,
    h1.not_gt, ha.ne']

theorem deriv_deriv_distance (h : IsConfLoop ρ r z) (i j : Fin n) (hr : ∀ i, deriv (r i) t = 0)
    (hz : ∀ i, deriv (z i) t = 0) :
    deriv (deriv fun t => (r i t - r j t) ^ 2 + (z i t - z j t) ^ 2) t =
      2 * ((r i t - r j t) * (deriv (deriv (r i)) t - deriv (deriv (r j)) t) +
        (z i t - z j t) * (deriv (deriv (z i)) t - deriv (deriv (z j)) t)) := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t := fun {f} hf =>
    ⟨(hf.differentiable (by simp) t).hasDerivAt,
      ((show ContDiff ℝ ∞ (deriv f) from hf.deriv').differentiable (by simp) t).hasDerivAt⟩
  obtain ⟨a, a'⟩ := hd (h.contDiff_r i)
  obtain ⟨b, b'⟩ := hd (h.contDiff_r j)
  obtain ⟨c, c'⟩ := hd (h.contDiff_z i)
  obtain ⟨d, d'⟩ := hd (h.contDiff_z j)
  rw [deriv_distance h]
  refine ((((a.sub b).mul (a'.sub b')).add ((c.sub d).mul (c'.sub d'))).const_mul 2).deriv.trans ?_
  simp [hr, hz]

theorem deriv_deriv_width (h : IsConfLoop ρ r z) (i j : Fin n) (t : ℝ) :
    deriv (deriv fun t => r i t + r j (t + Real.pi)) t =
      deriv (deriv (r i)) t + deriv (deriv (r j)) (t + Real.pi) := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    fun {f} hf t =>
      ((show ContDiff ℝ ∞ (deriv f) from hf.deriv').differentiable (by simp) t).hasDerivAt
  rw [deriv_width h]
  exact ((hd (h.contDiff_r i) t).add ((hd (h.contDiff_r j) _).comp_add_const t Real.pi)).deriv

/-- If a function is bounded by another one, so is its derivative at the zeros of the latter. -/
private theorem abs_deriv_le_of_abs_le {f g : ℝ → ℝ} {f' g' C : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (h0 : g t = 0) (h : ∀ x, |f x| ≤ C * |g x|) : |f'| ≤ C * |g'| := by
  have h1 : f t = 0 := abs_nonpos_iff.1 ((h t).trans_eq (by simp [h0]))
  refine le_of_tendsto_of_tendsto' (hasDerivAt_iff_tendsto_slope.1 hf).abs
    ((hasDerivAt_iff_tendsto_slope.1 hg).abs.const_mul C) fun x => ?_
  rw [slope_def_field, slope_def_field, h1, h0, sub_zero, sub_zero, abs_div, abs_div,
    mul_div_assoc']
  exact div_le_div_of_nonneg_right (h x) (abs_nonneg _)

/-- The values and the second derivatives of a strand. -/
private def jet (r z : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : Fin 4 → ℝ :=
  ![r i t, z i t, deriv (deriv (r i)) t, deriv (deriv (z i)) t]

/-- What depends continuously on the size of a thin knot and on the strands at a few angles keeps
its sign when the knot shrinks, uniformly. -/
private theorem eventually_mul_pos {k : ℕ} {F : ℝ → (Fin k → Fin 4 → ℝ) → ℝ}
    (hF : Continuous fun x : ℝ × (Fin k → Fin 4 → ℝ) => F x.1 x.2) (C D : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (i : Fin k → Fin n) (t : Fin k → ℝ), 1 ≤ D * |F 0 fun a => jet r z (i a) (t a)| →
        0 < F ε (fun a => jet r z (i a) (t a)) * F 0 fun a => jet r z (i a) (t a) := by
  have hF0 : Continuous (F 0) := hF.comp (continuous_const.prodMk continuous_id)
  have h1 := ((isCompact_Icc (a := fun (_ : Fin k) (_ : Fin 4) => -C)
    (b := fun _ _ => C)).inter_right (isClosed_le continuous_const (continuous_const.mul hF0.abs) :
      IsClosed {y | 1 ≤ D * |F 0 y|})).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun ε y => 0 < F ε y * F 0 y) fun y hy =>
          (hF.mul (hF0.comp continuous_snd)).continuousAt.eventually_const_lt
            (mul_self_pos.2 fun h0 => by
              have := hy.2
              norm_num [h0] at this)
  filter_upwards [nhdsWithin_le_nhds h1] with ε hε ρ r z h i t h0
  have h2 (a b) : |jet r z (i a) (t a) b| ≤ C := by
    fin_cases b
    exacts [(h.abs_le _ _).1, (h.abs_le _ _).2, (h.abs_deriv_deriv_le _ _).1,
      (h.abs_deriv_deriv_le _ _).2]
  exact hε _ ⟨⟨fun a b => (abs_le.1 (h2 a b)).1, fun a b => (abs_le.1 (h2 a b)).2⟩, h0⟩

/-- A steep wave is sharply curved at the slices. -/
private theorem IsWave.one_le (hm : 0 < m) {C : ℝ} {f : ℝ → ℝ} (hf : IsWave m f)
    (ht : Real.sin (2 * m * t) = 0) (h0 : deriv f t = 0)
    (h : ∀ t, |Real.sin (2 * m * t)| ≤ C * |deriv f t|) : 1 ≤ C * |deriv (deriv f) t| := by
  have h1 : HasDerivAt (fun t => Real.sin (2 * m * t)) (2 * m * Real.cos (2 * m * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * m : ℝ)).sin
  refine le_trans ?_ (abs_deriv_le_of_abs_le h1 (differentiableAt_of_deriv_ne_zero fun h2 => by
    simpa [h2] using hf.deriv_deriv_mul_neg t ht).hasDerivAt h0 h)
  have h2 : |Real.cos (2 * m * t)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    simpa [ht] using Real.sin_sq_add_cos_sq (2 * m * t)
  have h3 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  rw [abs_mul, h2, mul_one, abs_of_nonneg (by positivity)]
  linarith

/-- The degree of a short chord. -/
private theorem eventually_degree_short (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ {t : ℝ}, Real.sin (2 * m * t) = 0 → ∀ {i j}, i ≠ j →
      ∀ (K : SpaceKnot) (s s' : ℝ) (c : ReebChord K), IsAt r z ε K s i t → IsAt r z ε K s' j t →
        K 0 s = c.start.1 → K 0 s' = c.finish.1 →
          c.hessian.det ≠ 0 ∧ c.degree = if 0 < Real.cos (2 * m * t) then 1 else 0 := by
  let A (k : Fin 2) (y : Fin 2 → Fin 4 → ℝ) : ℝ :=
    (y 0 0 - y 1 0) * y k 2 + (y 0 1 - y 1 1) * y k 3
  let P (ε : ℝ) (y : Fin 2 → Fin 4 → ℝ) : ℝ := (1 + ε * y 0 0) * (1 + ε * y 1 0)
  filter_upwards [self_mem_nhdsWithin,
    eventually_mul_pos (k := 2) (F := fun ε y => P ε y * (A 0 y - A 1 y) -
      ε ^ 2 * (A 0 y * A 1 y)) (by fun_prop) C (2 * C),
    eventually_mul_pos (k := 2) (F := fun ε y => 2 * P ε y +
      ε ^ 2 * (A 0 y - A 1 y)) (by fun_prop) C 1] with ε (hε : 0 < ε) h1 h2 ρ r z h t ht i j hij K s
        s' c hs hs' hcs hcs'
  have hr (i) : deriv (r i) t = 0 := h.deriv_r i t ht
  have hz (i) : deriv (z i) t = 0 := h.deriv_z i t ht
  set y := fun a => jet r z (![i, j] a) (![t, t] a)
  have hM : c.hessian = (n : ℝ) ^ 2 • !![P ε y + ε ^ 2 * A 0 y, -P ε y; -P ε y,
    P ε y - ε ^ 2 * A 1 y] := hessian_short h.toIsConfLoop hs hs' c hcs hcs' hr hz
  have hD : deriv (deriv fun t => (r i t - r j t) ^ 2 + (z i t - z j t) ^ 2) t =
      2 * (A 0 y - A 1 y) := by
    rw [deriv_deriv_distance h.toIsConfLoop i j hr hz]
    change _ = 2 * ((r i t - r j t) * deriv (deriv (r i)) t +
      (z i t - z j t) * deriv (deriv (z i)) t -
        ((r i t - r j t) * deriv (deriv (r j)) t + (z i t - z j t) * deriv (deriv (z j)) t))
    ring
  have h3 := (h.distance i j hij).deriv_deriv_mul_neg t ht
  have h4 := (h.distance i j hij).one_le hm ht (by
    simp [deriv_distance h.toIsConfLoop, hr, hz]) fun t => h.le_deriv_distance i j t hij
  rw [hD] at h3 h4
  have h5 := h1 h ![i, j] ![t, t] (h4.trans_eq (by simp [P, y, abs_mul]; ring))
  have h6 := h2 h ![i, j] ![t, t] (by norm_num [P])
  obtain ⟨h7, h8⟩ := c.degree_of_smul (pow_pos (Nat.cast_pos.2 i.pos) 2) hM
  rw [h7, h8, Matrix.det_fin_two_of, Matrix.trace_fin_two_of,
    show (P ε y + ε ^ 2 * A 0 y) * (P ε y - ε ^ 2 * A 1 y) - -P ε y * -P ε y =
      ε ^ 2 * (P ε y * (A 0 y - A 1 y) - ε ^ 2 * (A 0 y * A 1 y)) by ring,
    show P ε y + ε ^ 2 * A 0 y + (P ε y - ε ^ 2 * A 1 y) = 2 * P ε y + ε ^ 2 * (A 0 y - A 1 y)
      by ring]
  have hP : P 0 y = 1 := by simp [P]
  change 0 < _ * (P 0 y * (A 0 y - A 1 y) - 0 ^ 2 * _) at h5
  change 0 < _ * (2 * P 0 y + 0 ^ 2 * _) at h6
  rw [hP, one_mul, zero_pow two_ne_zero, zero_mul, sub_zero] at h5
  rw [hP, zero_pow two_ne_zero, zero_mul, add_zero] at h6
  by_cases hc : 0 < Real.cos (2 * m * t)
  · have h9 := mul_neg_of_pos_of_neg (pow_pos hε 2) (neg_of_mul_pos_left h5
      (by linarith [neg_of_mul_neg_left h3 hc.le]))
    rw [if_pos h9, if_pos hc]
    exact ⟨h9.ne, rfl⟩
  · have h9 := mul_pos (pow_pos hε 2) (pos_of_mul_pos_left h5
      (by linarith [pos_of_mul_neg_left h3 (not_lt.1 hc)]))
    rw [if_neg h9.not_gt, if_neg (pos_of_mul_pos_left h6 (by norm_num)).not_gt, if_neg hc]
    exact ⟨h9.ne', rfl⟩

/-- The degree of a long chord. -/
private theorem eventually_degree_long (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ {t : ℝ}, Real.sin (2 * m * t) = 0 → ∀ {i j} (K : SpaceKnot) (s s' : ℝ) (c : ReebChord K),
        IsAt r z ε K s i t → IsAt r z ε K s' j (t + Real.pi) → K 0 s = c.start.1 →
          K 0 s' = c.finish.1 →
            c.hessian.det ≠ 0 ∧ c.degree = if 0 < Real.cos (2 * m * t) then 2 else 1 := by
  let P (ε : ℝ) (y : Fin 2 → Fin 4 → ℝ) : ℝ := (1 + ε * y 0 0) * (1 + ε * y 1 0)
  let A (ε : ℝ) (y : Fin 2 → Fin 4 → ℝ) : ℝ :=
    (2 + ε * y 0 0 + ε * y 1 0) * y 0 2 + ε * (y 0 1 - y 1 1) * y 0 3
  let B (ε : ℝ) (y : Fin 2 → Fin 4 → ℝ) : ℝ :=
    (2 + ε * y 0 0 + ε * y 1 0) * y 1 2 - ε * (y 0 1 - y 1 1) * y 1 3
  filter_upwards [self_mem_nhdsWithin,
    eventually_mul_pos (k := 2) (F := fun ε y => P ε y * (A ε y + B ε y) -
      ε * (A ε y * B ε y)) (by fun_prop) C (C / 2),
    eventually_mul_pos (k := 2) (F := fun ε y => -(2 * P ε y) + ε * (A ε y + B ε y))
      (by fun_prop) C 1] with ε (hε : 0 < ε) h1 h2 ρ r z h t ht i j K s s' c hs hs' hcs hcs'
  have ht' := (sin_slice_add_pi m t).trans ht
  set y := fun a => jet r z (![i, j] a) (![t, t + Real.pi] a)
  have hM : c.hessian = (n : ℝ) ^ 2 • !![-P ε y + ε * A ε y, P ε y; P ε y, -P ε y + ε * B ε y] :=
    hessian_long h.toIsConfLoop hs hs' c hcs hcs' (h.deriv_r i t ht) (h.deriv_z i t ht)
      (h.deriv_r j _ ht') (h.deriv_z j _ ht')
  have hP : P 0 y = 1 := by simp [P]
  have hW : 2 * deriv (deriv fun t => r i t + r j (t + Real.pi)) t = A 0 y + B 0 y := by
    rw [deriv_deriv_width h.toIsConfLoop i j]
    simp [A, B, y, jet]
    ring
  have h3 := (h.width i j).deriv_deriv_mul_neg t ht
  have h4 := (h.width i j).one_le hm ht (by
    simp [deriv_width h.toIsConfLoop, h.deriv_r _ _ ht, h.deriv_r _ _ ht']) (h.le_deriv_width i j)
  have h5 := h1 h ![i, j] ![t, t + Real.pi] (h4.trans_eq (by
    change _ = C / 2 * |P 0 y * (A 0 y + B 0 y) - 0 * _|
    rw [hP, ← hW, one_mul, zero_mul, sub_zero, abs_mul, abs_two]
    ring))
  have h6 := h2 h ![i, j] ![t, t + Real.pi] (by norm_num [P])
  obtain ⟨h7, h8⟩ := c.degree_of_smul (pow_pos (Nat.cast_pos.2 i.pos) 2) hM
  rw [h7, h8, Matrix.det_fin_two_of, Matrix.trace_fin_two_of,
    show (-P ε y + ε * A ε y) * (-P ε y + ε * B ε y) - P ε y * P ε y =
      -(ε * (P ε y * (A ε y + B ε y) - ε * (A ε y * B ε y))) by ring,
    show -P ε y + ε * A ε y + (-P ε y + ε * B ε y) = -(2 * P ε y) + ε * (A ε y + B ε y) by ring]
  change 0 < _ * (P 0 y * (A 0 y + B 0 y) - 0 * _) at h5
  change 0 < _ * (-(2 * P 0 y) + 0 * _) at h6
  rw [hP, one_mul, zero_mul, sub_zero, ← hW] at h5
  rw [hP, zero_mul, add_zero] at h6
  by_cases hc : 0 < Real.cos (2 * m * t)
  · have h9 := neg_pos_of_neg (mul_neg_of_pos_of_neg hε (neg_of_mul_pos_left h5
      (by linarith [neg_of_mul_neg_left h3 hc.le])))
    rw [if_neg h9.not_gt, if_pos (neg_of_mul_pos_left h6 (by norm_num)), if_pos hc]
    exact ⟨h9.ne', rfl⟩
  · have h9 := neg_neg_of_pos (mul_pos hε (pos_of_mul_pos_left h5
      (by linarith [pos_of_mul_neg_left h3 (not_lt.1 hc)])))
    rw [if_pos h9, if_neg hc]
    exact ⟨h9.ne, rfl⟩

/-- No line normal to the knot at three points begins at a slice. -/
private theorem eventually_ne (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ {t : ℝ}, Real.sin (2 * m * t) = 0 → ∀ i j j',
      (j ≠ j' → (2 + ε * r i t + ε * r j (t + Real.pi)) * (z j' (t + Real.pi) - z i t) ≠
        (2 + ε * r i t + ε * r j' (t + Real.pi)) * (z j (t + Real.pi) - z i t)) ∧
      (i ≠ j → ε * (r j t - r i t) * (z j' (t + Real.pi) - z i t) ≠
        -((2 + ε * r i t + ε * r j' (t + Real.pi)) * (z j t - z i t))) := by
  filter_upwards [eventually_mul_pos (k := 3) (F := fun ε y =>
      (2 + ε * y 0 0 + ε * y 1 0) * (y 2 1 - y 0 1) -
        (2 + ε * y 0 0 + ε * y 2 0) * (y 1 1 - y 0 1)) (by fun_prop) C (C / 2),
    eventually_mul_pos (k := 3) (F := fun ε y => ε * (y 1 0 - y 0 0) * (y 2 1 - y 0 1) -
      -((2 + ε * y 0 0 + ε * y 2 0) * (y 1 1 - y 0 1))) (by fun_prop) C (C / 2)]
    with ε h1 h2 ρ r z h t ht i j j'
  refine ⟨fun hij => sub_ne_zero.1 (left_ne_zero_of_mul (h1 h.toIsSteep ![i, j, j']
      ![t, t + Real.pi, t + Real.pi] ?_).ne'),
    fun hij => sub_ne_zero.1 (left_ne_zero_of_mul (h2 h.toIsSteep ![i, j, j']
      ![t, t, t + Real.pi] ?_).ne')⟩
  · refine (h.le_height j' j _ hij.symm ((sin_slice_add_pi m t).trans ht)).trans_eq ?_
    rw [show C * |z j' (t + Real.pi) - z j (t + Real.pi)| =
      C / 2 * |2 * (z j' (t + Real.pi) - z j (t + Real.pi))| by rw [abs_mul, abs_two]; ring]
    congr 2
    simp [jet]
    ring
  · refine (h.le_height j i _ hij.symm ht).trans_eq ?_
    rw [show C * |z j t - z i t| = C / 2 * |2 * (z j t - z i t)| by rw [abs_mul, abs_two]; ring]
    congr 2
    simp [jet]

/-- A thin knot passes once through each of its points. -/
theorem eq_of_point_eq (h : IsConfLoop ρ r z) (hε : 0 < ε)
    (e : point r z ε i t = point r z ε j t') :
    (r i t = r j t' ∧ z i t = z j t') ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := cyl_eq_cyl (add_pos one_pos (mul_pos hε (h.pos i t)))
    (add_pos one_pos (mul_pos hε (h.pos j t'))) e
  refine ⟨?_, h2⟩
  simpa [hε.ne'] using h1

theorem angle_mul (hm : 0 < m) (k : ℕ) : 2 * m * (k * (Real.pi / (2 * m))) = k * Real.pi := by
  field_simp

theorem exists_slice (hm : 0 < m) (ht : t ∈ Ico 0 (2 * Real.pi)) (h0 : Real.sin (2 * m * t) = 0) :
    ∃ k : Fin (4 * m), t = k * (Real.pi / (2 * m)) := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : (0 : ℝ) ≤ k := by
    refine nonneg_of_mul_nonneg_left (hk.symm ▸ ?_) Real.pi_pos
    exact mul_nonneg (by positivity) ht.1
  have h2 : (k : ℝ) < 4 * m := by
    refine lt_of_mul_lt_mul_right (hk.trans_lt ?_) Real.pi_pos.le
    nlinarith [ht.2]
  lift k to ℕ using by exact_mod_cast h1
  refine ⟨⟨k, by exact_mod_cast h2⟩, ?_⟩
  push_cast at hk ⊢
  rw [mul_div_assoc', hk]
  field_simp

theorem slice_injective (h : IsConfLoop ρ r z) (hm : 0 < m) (hε : 0 < ε) {k k' : Fin (4 * m)}
    (e : point r z ε i (k * (Real.pi / (2 * m))) = point r z ε j (k' * (Real.pi / (2 * m)))) :
    k = k' ∧ i = j := by
  obtain ⟨⟨h1, h2⟩, q, hq⟩ := eq_of_point_eq h hε e
  have h3 : (k : ℤ) - k' = 4 * m * q := by
    have h4 : (k : ℝ) - k' = 4 * m * q := by
      have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
      field_simp at hq
      linarith
    exact_mod_cast h4
  have h5 : (k : ℤ) - k' = 0 := Int.eq_zero_of_abs_lt_dvd ⟨q, h3⟩ (by
    rw [abs_lt]
    omega)
  obtain rfl : k = k' := Fin.ext (by omega)
  exact ⟨rfl, h.inj _ i j h1 h2⟩

theorem point_ne_point_add_pi (h : IsConfLoop ρ r z) (hε : 0 < ε) (i j : Fin n) (t : ℝ) :
    point r z ε i t ≠ point r z ε j (t + Real.pi) := fun e => by
  obtain ⟨-, q, hq⟩ := eq_of_point_eq h hε e
  have h1 : (q : ℝ) * 2 = -1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : q * 2 = -1 := by exact_mod_cast h1
  omega

/-- The names of chords are determined by the ends. -/
theorem ChordName.eq_of_ends (h : IsConfLoop ρ r z) (hm : 0 < m) (hε : 0 < ε)
    {x y : ChordName n m} (h1 : x.start r z ε = y.start r z ε)
    (h2 : x.finish r z ε = y.finish r z ε) : x = y := by
  rcases x with ⟨k, ⟨⟨i, j⟩, hp⟩⟩ | ⟨k, i, j⟩ <;>
    rcases y with ⟨k', ⟨⟨i', j'⟩, hp'⟩⟩ | ⟨k', i', j'⟩ <;>
    obtain ⟨rfl, rfl⟩ := slice_injective h hm hε h1
  · obtain ⟨-, rfl⟩ := slice_injective h hm hε h2
    rfl
  · exact absurd h2 (point_ne_point_add_pi h hε _ _ _)
  · exact absurd h2.symm (point_ne_point_add_pi h hε _ _ _)
  · obtain ⟨⟨h3, h4⟩, -⟩ := eq_of_point_eq h hε h2
    rw [h.inj _ _ _ h3 h4]

theorem point_sub_point (r z : Fin n → ℝ → ℝ) (ε : ℝ) (i j : Fin n) (t : ℝ) :
    point r z ε j t - point r z ε i t = cyl (ε * (r j t - r i t), ε * (z j t - z i t)) t := by
  ext a
  fin_cases a <;> simp [point, cyl] <;> ring

theorem point_add_pi_sub_point (r z : Fin n → ℝ → ℝ) (ε : ℝ) (i j : Fin n) (t : ℝ) :
    point r z ε j (t + Real.pi) - point r z ε i t =
      cyl (-(2 + ε * r i t + ε * r j (t + Real.pi)), ε * (z j (t + Real.pi) - z i t)) t := by
  ext a
  fin_cases a <;> simp [point, cyl] <;> ring

theorem mul_eq_of_cyl_eq_smul {a b : ℝ × ℝ} {v : Space} {σ τ : ℝ} (ha : cyl a t = σ • v)
    (hb : cyl b t = τ • v) : a.1 * b.2 = b.1 * a.2 := by
  have h1 := Real.sin_sq_add_cos_sq t
  have ha0 := congrArg (fun v : Space => v 0) ha
  have ha1 := congrArg (fun v : Space => v 1) ha
  have ha2 := congrArg (fun v : Space => v 2) ha
  have hb0 := congrArg (fun v : Space => v 0) hb
  have hb1 := congrArg (fun v : Space => v 1) hb
  have hb2 := congrArg (fun v : Space => v 2) hb
  simp [cyl] at ha0 ha1 ha2 hb0 hb1 hb2
  rw [ha2, hb2]
  linear_combination (-v 2 * (a.1 * τ - b.1 * σ)) * h1 + v 2 * τ * Real.sin t * ha1 +
    v 2 * τ * Real.cos t * ha0 - v 2 * σ * Real.sin t * hb1 - v 2 * σ * Real.cos t * hb0

/-- The chords of a thin knot are short or long ones at the slices. -/
theorem IsSteep.eventually_exists_name {m : ℕ} (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ c : ReebChord K,
        ∃ x : ChordName n m, c.start.1 = x.start r z ε ∧ c.finish.1 = x.finish r z ε := by
  filter_upwards [IsSteep.eventually_slice C] with ε h1 ρ r z h K hK c
  obtain ⟨s, s', hs, hs', hne, h0⟩ := c.exists_parameters
  obtain ⟨i, t, ht, hi⟩ := hK.exists_isAt h.toIsConfLoop s 0
  obtain ⟨j, t', ht', hj⟩ := hK.exists_isAt h.toIsConfLoop s' (t - Real.pi / 2)
  obtain ⟨h5, h6⟩ := (chordEquations_eq_zero_iff h.toIsConfLoop hi hj).1 h0
  rw [zero_add] at ht
  rw [← hs, ← hs', hi.apply, hj.apply]
  obtain ⟨rfl, rfl⟩ | ⟨h7, h8⟩ := h1 h i j t t' ⟨ht'.1, by linarith [ht'.2]⟩ h5 h6
  · exact absurd (hi.apply.trans hj.apply.symm) hne
  · obtain ⟨k, rfl⟩ := exists_slice hm ht h7
    obtain rfl | rfl := h8
    · exact ⟨.short k ⟨(i, j), fun (e : i = j) =>
        hne (by rw [hi.apply, hj.apply, e])⟩, rfl, rfl⟩
    · exact ⟨.long k i j, rfl, rfl⟩

private theorem sin_slice (hm : 0 < m) (k : Fin (4 * m)) :
    Real.sin (2 * m * (k * (Real.pi / (2 * m)))) = 0 := by
  rw [angle_mul hm, Real.sin_nat_mul_pi]

/-- **The chords of a thin knot**, for all wavy strands with one bound. -/
theorem IsSteep.eventually_exists_chords {m : ℕ} (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i j, ρ.SameCycle i j) → ∀ K : SpaceKnot, IsKnot r z ε K → HasMorseChords K ∧
        ∃ e : ChordName n m ≃ ReebChord K, ∀ x, (e x).start.1 = x.start r z ε ∧
          (e x).finish.1 = x.finish r z ε ∧ (e x).degree = x.degree := by
  have hk := sin_slice hm
  have hc (k : ℕ) : 0 < Real.cos (2 * m * (k * (Real.pi / (2 * m)))) ↔ Even k := by
    rw [angle_mul hm, Real.cos_nat_mul_pi]
    obtain hk | hk := k.even_or_odd
    · simp [hk]
    · simp [hk.neg_one_pow, Nat.not_even_iff_odd.2 hk]
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_exists_name hm C,
    eventually_degree_short hm C, eventually_degree_long hm C]
    with ε (hε : 0 < ε) h1 h2 h3 ρ r z h hρ K hK
  have hA (x : ChordName n m) : ∃ c : ReebChord K, c.start.1 = x.start r z ε ∧
      c.finish.1 = x.finish r z ε ∧ c.hessian.det ≠ 0 ∧ c.degree = x.degree := by
    rcases x with ⟨k, ⟨⟨i, j⟩, hp⟩⟩ | ⟨k, i, j⟩
    · obtain ⟨s, hs⟩ := hK.exists_parameter h.toIsConfLoop hρ i (k * (Real.pi / (2 * m)))
      obtain ⟨s', hs'⟩ := hK.exists_parameter h.toIsConfLoop hρ j (k * (Real.pi / (2 * m)))
      obtain ⟨c, hc1, hc2⟩ := exists_reebChord
        (fun e => hp (slice_injective h.toIsConfLoop hm hε (hs.apply.symm.trans
          (e.trans hs'.apply))).2) ((chordEquations_eq_zero_iff h.toIsConfLoop hs hs').2
            (by simp [slope, h.deriv_r _ _ (hk k), h.deriv_z _ _ (hk k)]))
      obtain ⟨h5, h6⟩ := h2 h (hk k) hp K s s' c hs hs' hc1.symm hc2.symm
      exact ⟨c, hc1.trans hs.apply, hc2.trans hs'.apply, h5, h6.trans (if_congr (hc k) rfl rfl)⟩
    · obtain ⟨s, hs⟩ := hK.exists_parameter h.toIsConfLoop hρ i (k * (Real.pi / (2 * m)))
      obtain ⟨s', hs'⟩ := hK.exists_parameter h.toIsConfLoop hρ j
        (k * (Real.pi / (2 * m)) + Real.pi)
      have hk' := (sin_slice_add_pi m _).trans (hk k)
      obtain ⟨c, hc1, hc2⟩ := exists_reebChord
        (fun e => point_ne_point_add_pi h.toIsConfLoop hε _ _ _ (hs.apply.symm.trans
          (e.trans hs'.apply))) ((chordEquations_eq_zero_iff h.toIsConfLoop hs hs').2
            (by simp [slope, h.deriv_r _ _ (hk k), h.deriv_z _ _ (hk k), h.deriv_r _ _ hk',
              h.deriv_z _ _ hk']))
      obtain ⟨h5, h6⟩ := h3 h (hk k) K s s' c hs hs' hc1.symm hc2.symm
      exact ⟨c, hc1.trans hs.apply, hc2.trans hs'.apply, h5, h6.trans (if_congr (hc k) rfl rfl)⟩
  choose e he1 he2 he3 he4 using hA
  have hC (c : ReebChord K) : ∃ x, e x = c := by
    obtain ⟨x, hx, hx'⟩ := h1 h K hK c
    exact ⟨x, eq_of_ends ((he1 x).trans hx.symm) ((he2 x).trans hx'.symm)⟩
  refine ⟨fun c => ?_, .ofBijective e ⟨fun x y hxy => ?_, hC⟩, fun x => ⟨he1 x, he2 x, he4 x⟩⟩
  · obtain ⟨x, rfl⟩ := hC c
    exact he3 x
  · exact ChordName.eq_of_ends h.toIsConfLoop hm hε ((he1 x).symm.trans (hxy ▸ he1 y))
      ((he2 x).symm.trans (hxy ▸ he2 y))

/-- **The chords of a thin knot**, for all sliced strands with one bound. -/
theorem IsTame.eventually_exists_chords {m : ℕ} (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i j, ρ.SameCycle i j) → ∀ K : SpaceKnot, IsKnot r z ε K →
        HasMorseChords K ∧ HasSimpleLines (unitConormal K) ∧
        ∃ e : ChordName n m ≃ ReebChord K, ∀ x, (e x).start.1 = x.start r z ε ∧
          (e x).finish.1 = x.finish r z ε ∧ (e x).degree = x.degree := by
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_exists_chords hm C, eventually_ne C]
    with ε (hε : 0 < ε) h1 h2 ρ r z h hρ K hK
  obtain ⟨h3, e, he⟩ := h1 h.toIsSteep hρ K hK
  refine ⟨h3, fun x hx σ τ hσ hτ hxσ hxτ => ?_, e, he⟩
  obtain ⟨y, hy⟩ := e.surjective ⟨x, σ, hσ, hx, hxσ⟩
  obtain ⟨y', hy'⟩ := e.surjective ⟨x, τ, hτ, hx, hxτ⟩
  by_cases hyy : y = y'
  · subst hyy
    exact congrArg ReebChord.length (hy.symm.trans hy')
  have h5 : x.1 = y.start r z ε := (congrArg (fun c => c.start.1) hy).symm.trans (he y).1
  have h6 : x.1 = y'.start r z ε := (congrArg (fun c => c.start.1) hy').symm.trans (he y').1
  have h7 : y.finish r z ε = x.1 + σ • x.2 :=
    (he y).2.1.symm.trans (congrArg (fun c => c.finish.1) hy)
  have h8 : y'.finish r z ε = x.1 + τ • x.2 :=
    (he y').2.1.symm.trans (congrArg (fun c => c.finish.1) hy')
  exfalso
  rcases y with ⟨k, ⟨⟨i, j⟩, hp⟩⟩ | ⟨k, i, j⟩ <;>
    rcases y' with ⟨k', ⟨⟨i', j'⟩, hp'⟩⟩ | ⟨k', i', j'⟩ <;>
    obtain ⟨rfl, rfl⟩ := slice_injective h.toIsConfLoop hm hε (h5.symm.trans h6) <;>
    rw [h5, ← sub_eq_iff_eq_add'] at h7 h8
  · have h9 := mul_eq_of_cyl_eq_smul ((point_sub_point r z ε i j _).symm.trans h7)
      ((point_sub_point r z ε i j' _).symm.trans h8)
    exact (h.general _ (sin_slice hm k)).line i j j' hp (fun e => hyy (by subst e; rfl))
      (Ne.symm hp') (mul_left_cancel₀ (pow_ne_zero 2 hε.ne') (by linear_combination h9))
  · have h9 := mul_eq_of_cyl_eq_smul ((point_sub_point r z ε i j _).symm.trans h7)
      ((point_add_pi_sub_point r z ε i j' _).symm.trans h8)
    exact (h2 h (sin_slice hm k) i j j').2 hp (mul_left_cancel₀ hε.ne' (by linear_combination h9))
  · have h9 := mul_eq_of_cyl_eq_smul ((point_add_pi_sub_point r z ε i j _).symm.trans h7)
      ((point_sub_point r z ε i j' _).symm.trans h8)
    exact (h2 h (sin_slice hm k) i j' j).2 hp' (mul_left_cancel₀ hε.ne' (by linear_combination -h9))
  · have h9 := mul_eq_of_cyl_eq_smul ((point_add_pi_sub_point r z ε i j _).symm.trans h7)
      ((point_add_pi_sub_point r z ε i j' _).symm.trans h8)
    exact (h2 h (sin_slice hm k) i j j').1 (fun e => hyy (by rw [e]))
      (mul_left_cancel₀ hε.ne' (by linear_combination -h9))

/-- The chords of a thin knot with sliced strands are short or long ones at the slices. -/
theorem IsSliced.eventually_exists_name {m : ℕ} (hm : 0 < m) (h : IsSliced m ρ r z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K → ∀ c : ReebChord K,
      ∃ x : ChordName n m, c.start.1 = x.start r z ε ∧ c.finish.1 = x.finish r z ε :=
  let ⟨C, _, hC⟩ := h.exists_isTame hm
  (IsSteep.eventually_exists_name hm C).mono fun _ hε => hε hC.toIsSteep

/-- **The chords of a thin knot** with sliced strands. -/
theorem IsSliced.exists_chords {m : ℕ} (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      HasMorseChords K ∧ HasSimpleLines (unitConormal K) ∧
      ∃ e : ChordName n m ≃ ReebChord K, ∀ x, (e x).start.1 = x.start r z ε ∧
        (e x).finish.1 = x.finish r z ε ∧ (e x).degree = x.degree :=
  let ⟨C, _, hC⟩ := h.exists_isTame hm
  (IsTame.eventually_exists_chords hm C).mono fun _ hε => hε hC hρ

end Thin

end KnotContact
