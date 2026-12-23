/-
Rotations which make a full turn across one half of a tube.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimeMap
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection
import Canon.Lemmas.FurtherProofs.Orbifold.Join.HalfNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross

/-!
# Rotations across one half of a tube

Let a surface lie in `Y` with a collar, and let `ξ` be a section of imaginary unit quaternions over
the surface.  In the cylinder over `Y` the collar gives a tube round the surface at the time zero.
Across one half of the tube, at the positive or at the negative times, the rotations about the axis
`ξ` make a full turn, whose width is the distance from the time zero.  Off the middle of the tube
the unit quaternions are smooth up to their signs.

## Main definition

* `FurtherProofs.Orbifold.Join.tubeRotor`: the unit quaternions.

## Main results

* `FurtherProofs.Orbifold.Join.eventually_tubeRotor`: **smoothness** up to signs.
* `FurtherProofs.Orbifold.Join.exists_collarRotor_eq`: the rotations at a fixed time.
* `FurtherProofs.Orbifold.Join.tubeRotor_halfPolar`: the rotations on a circle about the surface.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Real Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

section

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]

open scoped Classical in
/-- Across one half of a tube, at the positive or at the negative times, the rotations about the
axis `ξ` make a full turn. -/
def tubeRotor (w : OpenPartialHomeomorph (ℝ × S) Y) (σ : Bool) (ξ : S → ℍ[ℝ]) (q : ℝ × Y) : ℍ[ℝ] :=
  if q.2 ∈ w.target ∧ 0 < bif σ then q.1 else -q.1 then
    rotor (smoothTransition ((1 - (w.symm q.2).1 / q.1) / 2)) (ξ (w.symm q.2).2)
  else 1

variable {w : OpenPartialHomeomorph (ℝ × S) Y} {σ : Bool} {ξ : S → ℍ[ℝ]}

private theorem tubeRotor_apply {t : ℝ} {p : ℝ × S} (hp : p ∈ w.source) :
    tubeRotor w σ ξ (t, w p) = if 0 < bif σ then t else -t then
      rotor (smoothTransition ((1 - p.1 / t) / 2)) (ξ p.2) else 1 := by
  simp [tubeRotor, hp, w.map_source hp]

theorem norm_tubeRotor (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (q : ℝ × Y) :
    ‖tubeRotor w σ ξ q‖ = 1 := by
  unfold tubeRotor
  split_ifs
  exacts [norm_rotor (h1 _) _, norm_one]

/-- Where the height in the collar is greater than the time, the unit quaternions are real. -/
private theorem tubeRotor_eq_or {q : ℝ × Y} (h : q.2 ∈ w.target → |q.1| ≤ |(w.symm q.2).1|) :
    tubeRotor w σ ξ q = 1 ∨ tubeRotor w σ ξ q = -1 := by
  unfold tubeRotor
  split_ifs with h1
  · have h2 : q.1 ≠ 0 := by
      rintro h2
      cases σ <;> simp [h2] at h1
    have h3 : 1 ≤ |(w.symm q.2).1 / q.1| := by
      rw [abs_div, one_le_div (abs_pos.2 h2)]
      exact h h1.1
    obtain h3 | h3 := le_abs.1 h3
    · exact .inl (by simp [smoothTransition.zero_of_nonpos
        (by linarith : (1 - (w.symm q.2).1 / q.1) / 2 ≤ 0), rotor])
    · exact .inr (by simp [smoothTransition.one_of_one_le
        (by linarith : 1 ≤ (1 - (w.symm q.2).1 / q.1) / 2), rotor])
  · exact .inl rfl

private theorem continuous_signedTime {X : Type*} [TopologicalSpace X] (σ : Bool) :
    Continuous fun p : ℝ × X => bif σ then p.1 else -p.1 := by
  cases σ
  exacts [continuous_fst.neg, continuous_fst]

/-- Off this half of the tube and its middle, the unit quaternions are real near each point. -/
private theorem eventually_tubeRotor_eq_or [T2Space Y] [CompactSpace S] (hs : w.source = univ)
    {q : ℝ × Y} (hq : ∀ s, (0, w (0, s)) ≠ q)
    (h : ¬(q.2 ∈ w.target ∧ 0 < bif σ then q.1 else -q.1)) :
    ∀ᶠ p in 𝓝 q, tubeRotor w σ ξ p = 1 ∨ tubeRotor w σ ξ p = -1 := by
  by_cases hw : q.2 ∈ w.target
  · rcases eq_or_ne q.1 0 with h0 | h0
    · have h1 : 0 < |(w.symm q.2).1| := abs_pos.2 fun h1 => hq (w.symm q.2).2 (Prod.ext h0.symm (by
        show w (0, _) = q.2
        rw [← h1]
        exact w.right_inv hw))
      have h2 : ContinuousAt (fun p : ℝ × Y => |(w.symm p.2).1| - |p.1|) q :=
        ((w.continuousAt_symm hw).comp continuousAt_snd).fst.abs.sub continuousAt_fst.abs
      filter_upwards [h2.eventually_const_lt (u := 0) (by simpa [h0] using h1)] with p hp
      exact tubeRotor_eq_or fun _ => (sub_pos.1 hp).le
    · have h1 : (bif σ then q.1 else -q.1) < 0 := (not_lt.1 fun h1 => h ⟨hw, h1⟩).lt_of_ne (by
        cases σ <;> simpa)
      filter_upwards [(continuous_signedTime σ).continuousAt.eventually_lt_const h1] with p hp
      exact .inl (if_neg fun h3 => hp.not_gt h3.2)
  · have hK : IsClosed (w '' (Icc (-(|q.1| + 1)) (|q.1| + 1) ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (w.continuousOn.mono (hs ▸ subset_univ _))).isClosed
    filter_upwards [continuous_snd.continuousAt.eventually (hK.isOpen_compl.mem_nhds (x := q.2) (by
        rintro ⟨p, -, h2⟩
        exact hw (h2 ▸ w.map_source (hs ▸ mem_univ p)))),
      continuous_fst.abs.continuousAt.eventually_lt_const (lt_add_one |q.1|)] with p hp hp1
    refine tubeRotor_eq_or fun hp2 => hp1.le.trans (le_of_not_gt fun h1 => hp ⟨w.symm p.2,
      ⟨abs_le.1 h1.le, mem_univ _⟩, w.right_inv hp2⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [OrbifoldSpace I Y] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {TS : MetricFrame I' S n} {G : QuaternionBundle TS}
  {F : QuaternionBundle T}

/-- **At a fixed time** the rotations are those across a collar of another width. -/
theorem exists_collarRotor_eq (hs : w.source = univ)
    (hw : G.cylinder.AgreesAlong F.toMetricBundle w) {t : ℝ} (ht : 0 < bif σ then t else -t) :
    ∃ v : OpenPartialHomeomorph (ℝ × S) Y, v.source = univ ∧
      G.cylinder.AgreesAlong F.toMetricBundle v ∧ (∀ s, v (0, s) = w (0, s)) ∧
        ∀ (ξ : S → ℍ[ℝ]) (y : Y), tubeRotor w σ ξ (t, y) =
          collarRotor v (bif σ then -ξ else ξ) y ∨
            tubeRotor w σ ξ (t, y) = -collarRotor v (bif σ then -ξ else ξ) y := by
  have h0 : 0 < |t| := abs_pos.2 (by rintro rfl; cases σ <;> simp at ht)
  obtain ⟨j, hjs, hj, hjG⟩ := G.toMetricBundle.exists_agreesAlong_timeMap (h := fun _ => 0)
    (isSmoothFunction_const 0) (g := fun p => |t| * p.1) isOpen_univ
    (contDiff_const.mul contDiff_fst).contDiffOn
    (fun p _ q _ h => Prod.ext (mul_left_cancel₀ h0.ne' (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
    fun p _ => by
      have h1 : HasDerivAt (fun x => |t| * x) (|t| * 1) p.1 := (hasDerivAt_id p.1).const_mul |t|
      exact (h1.deriv.trans (mul_one _)).ge.trans_lt' h0
  have hvs : (j.trans w).source = univ := by simp [hjs, hs]
  refine ⟨j.trans w, hvs, hjG.trans hw, fun s => congrArg w ((hj _).trans (by simp)), fun ξ y => ?_⟩
  by_cases hy : y ∈ w.target
  · obtain ⟨⟨h, s⟩, hp, rfl⟩ := w.image_source_eq_target ▸ hy
    have h1 : j (h / |t|, s) = (h, s) := (hj _).trans (Prod.ext (mul_div_cancel₀ _ h0.ne') rfl)
    have h1 : w (h, s) = j.trans w (h / |t|, s) := congrArg w h1.symm
    rw [tubeRotor_apply hp, if_pos ht, h1, collarRotor_apply (hvs.ge (mem_univ _))]
    cases σ
    · have ht : 0 < -t := ht
      rw [abs_of_neg (neg_pos.1 ht), div_neg, ← sub_eq_neg_add]
      exact .inl rfl
    · have ht : 0 < t := ht
      rw [abs_of_pos ht, show (1 - h / t) / 2 = 1 - (h / t + 1) / 2 by ring,
        smoothTransition_one_sub, rotor_one_sub]
      exact .inr rfl
  · refine .inl ((if_neg fun h => hy h.1).trans (if_neg fun h => hy ?_).symm)
    obtain ⟨p, hp, rfl⟩ := (j.trans w).image_source_eq_target ▸ h
    exact w.map_source hp.2

variable [I.Boundaryless] [I'.Boundaryless]

/-- The rotations are smooth over their half of the tube. -/
private theorem isSmoothAt_tubeRotor (hw : G.cylinder.AgreesAlong F.toMetricBundle w)
    (hξ : G.IsSmooth ξ) {q : ℝ × Y} (hq : q.2 ∈ w.target ∧ 0 < bif σ then q.1 else -q.1) :
    F.cylinder.IsSmoothAt (tubeRotor w σ ξ) q := by
  have hq' : q ∈ (tube w).target := ⟨mem_univ _, hq.1⟩
  have h0 : q.1 ≠ 0 := by
    rintro h2
    cases σ <;> simp [h2] at hq
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ × OrbifoldSpace.Cover I' S => p.2.1 / p.1)
      (q.1, (w.symm q.2).1, OrbifoldSpace.lift (w.symm q.2).2) :=
    (contMDiff_fst.comp contMDiff_snd).contMDiffAt.div₀ contMDiff_fst.contMDiffAt h0
  have h2 : IsSmoothFunctionAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I'))
      (fun p : ℝ × ℝ × S => smoothTransition ((1 - p.2.1 / p.1) / 2)) ((tube w).symm q) :=
    ContMDiffAt.comp (g := fun x => smoothTransition ((1 - x) / 2)) _
      (smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const 2)).contMDiff.contMDiffAt h1
  rw [← (tube w).right_inv hq']
  refine ((agreesAlong_tube hw).isCovered.isSmoothAt_comp_iff ((tube w).map_target hq')).1
    ((isSmoothAt_rotor (F := G.cylinder.cylinder) h2
      (hξ.comp_snd.comp_snd.isSmoothAt _)).congr_of_eventuallyEq ?_)
  filter_upwards [(tube w).open_source.mem_nhds ((tube w).map_target hq'),
    (continuous_signedTime σ).continuousAt.eventually_const_lt hq.2] with p hp hp'
  exact (tubeRotor_apply hp.2).trans (if_pos hp')

/-- **Off the middle of the tube** the unit quaternions are smooth near each point, or real. -/
theorem eventually_tubeRotor [T2Space Y] [CompactSpace S] (hs : w.source = univ)
    (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hξ : G.IsSmooth ξ) (σ : Bool) {q : ℝ × Y}
    (hq : ∀ s, (0, w (0, s)) ≠ q) : (∀ᶠ p in 𝓝 q, F.cylinder.IsSmoothAt (tubeRotor w σ ξ) p) ∨
      ∀ᶠ p in 𝓝 q, tubeRotor w σ ξ p = 1 ∨ tubeRotor w σ ξ p = -1 := by
  by_cases h : q.2 ∈ w.target ∧ 0 < bif σ then q.1 else -q.1
  · refine .inl ?_
    filter_upwards [continuous_snd.continuousAt.eventually (w.open_target.mem_nhds h.1),
      (continuous_signedTime σ).continuousAt.eventually_const_lt h.2] with p hp hp'
    exact isSmoothAt_tubeRotor hw hξ ⟨hp, hp'⟩
  · exact .inr (eventually_tubeRotor_eq_or hs hq h)

end

/-- The angles on the two halves of the circle. -/
private theorem exp_sub_arctan {σ : Bool} {c : Circle}
    (hc : 0 < bif σ then (c : ℂ).im else -(c : ℂ).im) :
    Circle.exp ((bif σ then π / 2 else -(π / 2)) - arctan ((c : ℂ).re / (c : ℂ).im)) = c := by
  have h0 : (c : ℂ).im ≠ 0 := by
    intro h
    cases σ <;> simp [h] at hc
  have h1 : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    have h2 := Circle.normSq_coe c
    rw [Complex.normSq_apply] at h2
    linarith
  have h2 : √(1 + ((c : ℂ).re / (c : ℂ).im) ^ 2) = |(c : ℂ).im|⁻¹ := by
    rw [show 1 + ((c : ℂ).re / (c : ℂ).im) ^ 2 = ((c : ℂ).im⁻¹) ^ 2 by field_simp; linarith,
      sqrt_sq_eq_abs, abs_inv]
  refine Circle.coe_injective (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    cases σ
    · have hc : 0 < -(c : ℂ).im := hc
      rw [show (bif false then π / 2 else -(π / 2)) - arctan ((c : ℂ).re / (c : ℂ).im) =
        -(arctan ((c : ℂ).re / (c : ℂ).im) + π / 2) by simp; ring, cos_neg, cos_add_pi_div_two,
        sin_arctan, h2, abs_of_neg (neg_pos.1 hc)]
      field_simp
    · have hc : 0 < (c : ℂ).im := hc
      rw [cond_true, cos_pi_div_two_sub, sin_arctan, h2, abs_of_pos hc]
      field_simp
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    cases σ
    · have hc : 0 < -(c : ℂ).im := hc
      rw [show (bif false then π / 2 else -(π / 2)) - arctan ((c : ℂ).re / (c : ℂ).im) =
        -(arctan ((c : ℂ).re / (c : ℂ).im) + π / 2) by simp; ring, sin_neg, sin_add_pi_div_two,
        cos_arctan, h2, abs_of_neg (neg_pos.1 hc)]
      field_simp
    · have hc : 0 < (c : ℂ).im := hc
      rw [cond_true, sin_pi_div_two_sub, cos_arctan, h2, abs_of_pos hc]
      field_simp

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
  {w : OpenPartialHomeomorph (ℝ × S) Y} {σ : Bool} {ξ : S → ℍ[ℝ]}

/-- **On a circle about the surface** the rotations are those across a collar in the product of the
surface and the circle. -/
theorem tubeRotor_halfPolar (hs : w.source = univ)
    {z : OpenPartialHomeomorph (ℝ × S) (S × Circle)} (hz : z.source = univ)
    (hz' : ∀ p, z p = (p.2, Circle.exp ((bif σ then π / 2 else -(π / 2)) - arctan p.1)))
    {X : Type*} (k : X → S × Circle) (p : ℝ × X) :
    tubeRotor w σ ξ (tube w (halfPolar false k p)) = collarRotor z ξ (k p.2) := by
  set c : Circle := (k p.2).2 with hc
  have hρ := exp_pos (2 * π * ((p.1 - 1) / 2))
  set ρ := exp (2 * π * ((p.1 - 1) / 2))
  have h1 : toPlane (halfPolar false k p) = -((ρ : ℂ) * c)⁻¹ := rfl
  have h2 : (halfPolar false k p).1 = ρ⁻¹ * (c : ℂ).im := by
    refine (congrArg Complex.im h1).trans ?_
    simp [mul_comm]
  have h3 : (halfPolar false k p).2.1 = -(ρ⁻¹ * (c : ℂ).re) := by
    refine (congrArg Complex.re h1).trans ?_
    simp [mul_comm]
  have h4 : (0 < bif σ then (halfPolar false k p).1 else -(halfPolar false k p).1) ↔
      0 < bif σ then (c : ℂ).im else -(c : ℂ).im := by
    rw [h2]
    cases σ
    · exact (by rw [← mul_neg] : -(ρ⁻¹ * (c : ℂ).im) = ρ⁻¹ * -(c : ℂ).im) ▸
        mul_pos_iff_of_pos_left (inv_pos.2 hρ)
    · exact mul_pos_iff_of_pos_left (inv_pos.2 hρ)
  refine (tubeRotor_apply (t := (halfPolar false k p).1) (hs.ge (mem_univ _))).trans ?_
  by_cases h : 0 < bif σ then (c : ℂ).im else -(c : ℂ).im
  · have h5 : z ((c : ℂ).re / (c : ℂ).im, (k p.2).1) = k p.2 :=
      (hz' _).trans (Prod.ext rfl (exp_sub_arctan h))
    rw [if_pos (h4.2 h), ← h5, collarRotor_apply (hz.ge (mem_univ _)), h2, h3, neg_div,
      mul_div_mul_left _ _ (inv_ne_zero hρ.ne'), sub_neg_eq_add, add_comm]
    rfl
  · refine (if_neg (h4.not.2 h)).trans (if_neg fun h5 => h ?_).symm
    obtain ⟨q, -, h6⟩ := z.image_source_eq_target.ge h5
    rw [hz'] at h6
    rw [hc, ← h6]
    cases σ
    · show 0 < -(Circle.exp (-(π / 2) - arctan q.1) : ℂ).im
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← neg_add', sin_neg, neg_neg, add_comm,
        sin_add_pi_div_two]
      exact cos_arctan_pos _
    · show 0 < (Circle.exp (π / 2 - arctan q.1) : ℂ).im
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_div_two_sub]
      exact cos_arctan_pos _

end FurtherProofs.Orbifold.Join
