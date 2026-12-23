/-
Discs of the quadric with one boundary arc on the fibre over the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.DoubledHalf
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discs with an edge on the fibre

A point of the quadric is real if it belongs to a line through the origin.  So a disc whose last
boundary arc lies on the fibre over the origin is doubled along this arc by reflection.  The doubled
disc has angles along its boundary like a disc without such an arc, and the arcs of the other half
run back.

## Main definition

* `KnotContact.IsEdgedPath w x Q lift s t`: the boundary of `w` is real on the last arc and the
  image of a path on the others.

## Main results

* `KnotContact.IsEdgedPath.isSineLift`, `KnotContact.IsEdgedPath.isTurnLift`: angles along the
  boundary of the doubled disc.
-/

open Filter Set Topology
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

/-- The map `w` of the half plane is holomorphic and continuous up to the boundary and at infinity.
Its boundary is real right of the last of the points `x i`, and left of it, cut at these points, it
is the image under `Q` of the path `lift`, which runs on the arc `j` from `s j` to `t j`. -/
structure IsEdgedPath (w : ℂ → Fin 3 → ℂ) {l : ℕ} (x : Fin (l + 1) → ℝ)
    (Q : (Fin 3 → ℝ) → Fin 3 → ℂ) (lift : ℝ → Fin 3 → ℝ) (s t : Fin (l + 1) → Fin 3 → ℝ) : Prop
    extends IsLeftPath x lift s t where
  strictMono : StrictMono x
  continuousOn : ContinuousOn w upperHalf
  differentiableOn : DifferentiableOn ℂ w {z | 0 < z.im}
  tendsto : Tendsto w (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (Q (s 0)))
  im_eq_zero : ∀ y : ℝ, x (Fin.last l) ≤ y → ∀ i, (w y i).im = 0
  eq : ∀ y < x (Fin.last l), (∀ i, y ≠ x i) → w y = Q (lift y)
  eq_cut : ∀ i, w (x i) = Q (t i)

theorem IsLeftPath.comp {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] {l : ℕ}
    {x : Fin (l + 1) → ℝ} {f : ℝ → E} {a b : Fin (l + 1) → E} (h : IsLeftPath x f a b) {g : E → E'}
    (hg : Continuous g) : IsLeftPath x (fun y => g (f y)) (fun i => g (a i)) fun i => g (b i) where
  continuousAt y hy hy' := hg.continuousAt.comp (h.continuousAt y hy hy')
  tendsto_atBot := (hg.tendsto _).comp h.tendsto_atBot
  tendsto_left i := (hg.tendsto _).comp (h.tendsto_left i)
  tendsto_right i := (hg.tendsto _).comp (h.tendsto_right i)

/-- Angles that agree at the slices, and differ little between them. -/
theorem eq_of_sin_eq_zero_of_abs_sub_le {m : ℕ} (hm : 0 < m) {ψ θ : ℝ}
    (h : |ψ - θ| ≤ |Real.sin (2 * m * θ)| / (4 * m)) :
    (Real.sin (2 * m * θ) = 0 → ψ = θ) ∧ (Real.sin (2 * m * ψ) = 0 → Real.sin (2 * m * θ) = 0) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [h1, abs_zero, zero_div] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  · have h3 : |Real.sin (2 * m * θ)| ≤ 2 * m * |ψ - θ| := by
      have h4 : Real.sin (2 * m * θ) = Real.sin (2 * m * (θ - ψ)) * Real.cos (2 * m * ψ) := by
        rw [show 2 * m * θ = 2 * m * (θ - ψ) + 2 * m * ψ by ring, Real.sin_add, h1, mul_zero,
          add_zero]
      rw [h4, abs_mul, abs_sub_comm]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ((Real.abs_sin_le_abs).trans_eq ?_)
      rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h
    have h5 : |ψ - θ| = 0 := by nlinarith [abs_nonneg (ψ - θ)]
    rw [h5, mul_zero] at h3
    exact abs_nonpos_iff.1 h3

namespace IsEdgedPath

variable {w : ℂ → Fin 3 → ℂ} {l : ℕ} {x : Fin (l + 1) → ℝ} {Q : (Fin 3 → ℝ) → Fin 3 → ℂ}
  {lift : ℝ → Fin 3 → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ} (h : IsEdgedPath w x Q lift s t)
include h

/-- The limit at infinity is real. -/
theorem im_top_eq_zero (i : Fin 3) : (Q (s 0) i).im = 0 := by
  have h2 := ((Complex.continuous_im.comp (continuous_apply i)).tendsto _).comp (h.tendsto.comp
    (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop))
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (x (Fin.last l))] with y hy
  exact (h.im_eq_zero y hy i).symm

/-- The third coordinate of the doubled disc as a sine. -/
theorem isSineLift {Λ : (Fin 3 → ℝ) → ℂ} (hΛ : Continuous Λ) (hQ : ∀ v, Q v 2 = Complex.sin (Λ v)) :
    IsSineLift (doubled (x (Fin.last l)) fun z => w z 2) (doubledPoint x)
      (doubledPath (x (Fin.last l)) (fun a => Real.pi - conj a) fun y => Λ (lift y))
      (doubledEnd (fun a => Real.pi - conj a) (fun j => Λ (s j)) fun j => Λ (t j))
      (doubledEnd (fun a => Real.pi - conj a) (fun j => Λ (t j)) fun j => Λ (s j)) := by
  have h1 := (h.toIsLeftPath.comp hΛ).double h.strictMono (σ := fun a => Real.pi - conj a)
    (by fun_prop)
  have hc : ContinuousOn (fun z => w z 2) upperHalf :=
    (continuous_apply 2).comp_continuousOn h.continuousOn
  have hr (y : ℝ) (hy : x (Fin.last l) ≤ y) := h.im_eq_zero y hy 2
  refine { h1 with
    strictMono := strictMono_doubledPoint h.strictMono
    continuousOn := continuousOn_doubled hr hc
    differentiableOn := differentiableOn_doubled hr hc (differentiableOn_pi.1 h.differentiableOn 2)
    tendsto := ?_
    sin_eq := fun y hy => ?_ }
  · have h2 : doubledEnd (fun a : ℂ => Real.pi - conj a) (fun j => Λ (s j)) (fun j => Λ (t j)) 0 =
        Λ (s 0) := doubledEnd_castAdd 0
    rw [h2, ← hQ]
    exact tendsto_doubled (Complex.conj_eq_iff_im.2 (h.im_top_eq_zero 2))
      (((continuous_apply 2).tendsto _).comp h.tendsto)
  · obtain ⟨hy0, hne⟩ := ne_of_ne_doubledPoint hy
    have h2 := congrFun (h.eq (x (Fin.last l) - y ^ 2) (sub_lt_self _ (by positivity)) hne) 2
    rw [hQ, Complex.ofReal_sub, Complex.ofReal_pow] at h2
    rcases lt_or_gt_of_ne hy0 with h3 | h3
    · rw [doubledPath, if_pos h3, doubled, if_pos (by simpa using h3.le), h2]
    · rw [doubledPath, if_neg h3.not_gt, doubled, if_neg (by simpa using h3), Complex.conj_ofReal,
        h2, Complex.sin_pi_sub, Complex.sin_conj]

/-- The turns of the doubled disc round the axis. -/
theorem isTurnLift {m : ℕ} (hm : 0 < m) {Ψ θ : (Fin 3 → ℝ) → ℝ} (hΨ : Continuous Ψ)
    (hQ0 : ∀ v, Q v 0 + Q v 1 * Complex.I ≠ 0 ∧ Q v 0 - Q v 1 * Complex.I ≠ 0)
    (hQ : ∀ v, Q v 0 + Q v 1 * Complex.I = (‖Q v 0 + Q v 1 * Complex.I‖ /
      ‖Q v 0 - Q v 1 * Complex.I‖ : ℝ) * (Q v 0 - Q v 1 * Complex.I) *
        Complex.exp (2 * Ψ v * Complex.I))
    (hθ : ∀ v, |Ψ v - θ v| ≤ |Real.sin (2 * m * θ v)| / (4 * m))
    (hQ' : ∀ v, Real.sin (2 * m * θ v) = 0 →
      ‖Q v 0 + Q v 1 * Complex.I‖ = ‖Q v 0 - Q v 1 * Complex.I‖)
    (hst : ∀ j, Real.sin (2 * m * θ (s j)) = 0 ∧ Real.sin (2 * m * θ (t j)) = 0) :
    IsTurnLift
      (fun z => doubled (x (Fin.last l)) (fun z => w z 0) z +
        doubled (x (Fin.last l)) (fun z => w z 1) z * Complex.I)
      (fun z => doubled (x (Fin.last l)) (fun z => w z 0) z -
        doubled (x (Fin.last l)) (fun z => w z 1) z * Complex.I) m (doubledPoint x)
      (doubledPath (x (Fin.last l)) id fun y => Ψ (lift y))
      (doubledEnd id (fun j => θ (s j)) fun j => θ (t j))
      (doubledEnd id (fun j => θ (t j)) fun j => θ (s j)) := by
  set c := x (Fin.last l) with hc
  let u (v : Fin 3 → ℂ) : ℂ := v 0 + v 1 * Complex.I
  let v (v : Fin 3 → ℂ) : ℂ := v 0 - v 1 * Complex.I
  have hu : Continuous u := by fun_prop
  have hv : Continuous v := by fun_prop
  -- the doubled disc over its half
  have hval (y : ℝ) : (y ≤ 0 → (doubled c (fun z => w z 0) y + doubled c (fun z => w z 1) y *
        Complex.I = u (w (c - y ^ 2 : ℝ)) ∧ doubled c (fun z => w z 0) y -
          doubled c (fun z => w z 1) y * Complex.I = v (w (c - y ^ 2 : ℝ)))) ∧
      (0 < y → (doubled c (fun z => w z 0) y + doubled c (fun z => w z 1) y *
        Complex.I = conj (v (w (c - y ^ 2 : ℝ))) ∧ doubled c (fun z => w z 0) y -
          doubled c (fun z => w z 1) y * Complex.I = conj (u (w (c - y ^ 2 : ℝ))))) := by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · simp [doubled, hy, u, v]
    · simp [doubled, hy.not_ge, u, v, sub_eq_add_neg]
  have hst' (v : Fin 3 → ℝ) := eq_of_sin_eq_zero_of_abs_sub_le hm (hθ v)
  have h1 := (h.toIsLeftPath.comp hΨ).double h.strictMono (σ := id) continuous_id
  simp only [(hst' _).1 (hst _).1, (hst' _).1 (hst _).2] at h1
  have hmem (y : ℝ) : ∃ v', w (c - y ^ 2 : ℝ) = Q v' := by
    by_cases h2 : ∃ i, c - y ^ 2 = x i
    · obtain ⟨i, hi⟩ := h2
      exact ⟨_, hi ▸ h.eq_cut i⟩
    · push Not at h2
      exact ⟨_, h.eq _ (lt_of_le_of_ne (by nlinarith) (h2 (Fin.last l))) h2⟩
  have hne (y : ℝ) : u (w (c - y ^ 2 : ℝ)) ≠ 0 ∧ v (w (c - y ^ 2 : ℝ)) ≠ 0 := by
    obtain ⟨v', hv'⟩ := hmem y
    rw [hv']
    exact hQ0 v'
  have hr (i : Fin 3) (y : ℝ) (hy : c ≤ y) := h.im_eq_zero y hy i
  have hcont (i : Fin 3) : ContinuousOn (doubled c fun z => w z i) upperHalf :=
    continuousOn_doubled (hr i) ((continuous_apply i).comp_continuousOn h.continuousOn)
  have hdiff (i : Fin 3) : DifferentiableOn ℂ (doubled c fun z => w z i) {z | 0 < z.im} :=
    differentiableOn_doubled (hr i) ((continuous_apply i).comp_continuousOn h.continuousOn)
      (differentiableOn_pi.1 h.differentiableOn i)
  have hlim (i : Fin 3) : Tendsto (doubled c fun z => w z i) (cocompact ℂ ⊓ 𝓟 upperHalf)
      (𝓝 (Q (s 0) i)) :=
    tendsto_doubled (Complex.conj_eq_iff_im.2 (h.im_top_eq_zero i))
      (((continuous_apply i).tendsto _).comp h.tendsto)
  have hnorm (y : ℝ) : (‖doubled c (fun z => w z 0) y + doubled c (fun z => w z 1) y * Complex.I‖ =
      ‖doubled c (fun z => w z 0) y - doubled c (fun z => w z 1) y * Complex.I‖) ↔
        ‖u (w (c - y ^ 2 : ℝ))‖ = ‖v (w (c - y ^ 2 : ℝ))‖ := by
    rcases le_or_gt y 0 with h2 | h2
    · rw [((hval y).1 h2).1, ((hval y).1 h2).2]
    · rw [((hval y).2 h2).1, ((hval y).2 h2).2, RCLike.norm_conj, RCLike.norm_conj, eq_comm]
  refine { h1 with
    strictMono := strictMono_doubledPoint h.strictMono
    continuousOn := ⟨(hcont 0).add ((hcont 1).mul continuousOn_const),
      (hcont 0).sub ((hcont 1).mul continuousOn_const)⟩
    differentiableOn := ⟨(hdiff 0).add ((hdiff 1).mul_const _),
      (hdiff 0).sub ((hdiff 1).mul_const _)⟩
    exists_tendsto := ⟨_, _, (hQ0 (s 0)).1, hQ' _ (hst 0).1, (hlim 0).add ((hlim 1).mul_const _),
      (hlim 0).sub ((hlim 1).mul_const _)⟩
    ne_zero := fun y => ?_
    eq := fun y hy => ?_
    norm_eq := fun y hy h0 => ?_
    norm_eq_cut := fun i => ?_
    sin_eq_zero := fun i => ?_ }
  · rcases le_or_gt y 0 with h2 | h2
    · rw [((hval y).1 h2).1, ((hval y).1 h2).2]
      exact hne y
    · rw [((hval y).2 h2).1, ((hval y).2 h2).2, map_ne_zero, map_ne_zero]
      exact (hne y).symm
  · obtain ⟨hy0, hyx⟩ := ne_of_ne_doubledPoint hy
    have h2 := h.eq (c - y ^ 2) (sub_lt_self _ (by positivity)) hyx
    have h3 : u (w (c - y ^ 2 : ℝ)) = (‖u (w (c - y ^ 2 : ℝ))‖ / ‖v (w (c - y ^ 2 : ℝ))‖ : ℝ) *
        v (w (c - y ^ 2 : ℝ)) * Complex.exp (2 * Ψ (lift (c - y ^ 2)) * Complex.I) := by
      rw [h2]
      exact hQ _
    rcases lt_or_gt_of_ne hy0 with h4 | h4
    · rw [((hval y).1 h4.le).1, ((hval y).1 h4.le).2, doubledPath, if_pos h4]
      exact h3
    · rw [((hval y).2 h4).1, ((hval y).2 h4).2, doubledPath, if_neg h4.not_gt, RCLike.norm_conj,
        RCLike.norm_conj, id]
      have h5 := congrArg conj h3
      rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, map_ofNat, mul_neg, Complex.exp_neg] at h5
      have h6 : ((‖u (w (c - y ^ 2 : ℝ))‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.2 (hne y).1
      have h7 : ((‖v (w (c - y ^ 2 : ℝ))‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.2 (hne y).2
      rw [h5, Complex.ofReal_div, Complex.ofReal_div]
      field_simp
  · obtain ⟨hy0, hyx⟩ := ne_of_ne_doubledPoint hy
    have h2 := h.eq (c - y ^ 2) (sub_lt_self _ (by positivity)) hyx
    rw [hnorm, h2]
    refine hQ' _ ((hst' _).2 ?_)
    simpa [doubledPath] using h0
  · obtain ⟨j, hj⟩ := exists_sub_doubledPoint_sq h.strictMono i
    rw [hnorm, hj, h.eq_cut]
    exact hQ' _ (hst j).2
  · induction i using Fin.addCases (m := l + 1) (n := l + 1) with
    | left i => exact ⟨doubledEnd_castAdd i ▸ (hst i).1, doubledEnd_castAdd i ▸ (hst i).2⟩
    | right i => exact ⟨doubledEnd_natAdd i ▸ (hst _).2, doubledEnd_natAdd i ▸ (hst _).1⟩

end IsEdgedPath

end KnotContact
