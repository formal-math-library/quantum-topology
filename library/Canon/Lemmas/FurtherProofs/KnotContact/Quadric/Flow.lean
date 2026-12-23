/-
The structure of the quadric on lines through the origin.
-/
import Canon.Lemmas.KnotContact.FlowStructure
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical

/-!
# The structure of the quadric on lines through the origin

The covectors over a line through the origin that point along it lie over the zero section of the
quadric.  There the structure of the quadric is the one that the Reeb flow carries from the planes
through the origin, and the two have the same derivative on the vectors along the line.  So the
linearised equation of the cylinder over a chord on such a line has no term of order zero.

## Main results

* `KnotContact.quadricStructure_eq_flowStructure`, `KnotContact.fderiv_quadricStructure_apply`.
* `KnotContact.linearPotential_line`: the term of order zero vanishes.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

open StructureModels (standard standard_apply)

variable {x : Phase}

/-- The structure carried by the flow, in components. -/
theorem flowStructure_frameVector (hx : x.2 ≠ 0) {v w : Space} (σ τ : ℝ)
    (hv : ⟪direction x, v⟫ = 0) (hw : ⟪direction x, w⟫ = 0) :
    flowStructure x (frameVector x σ τ v w) =
      frameVector x τ (-σ) ((1 + level x ^ 2) • w - level x • v) (level x • w - v) := by
  have h0 := norm_ne_zero_iff.2 hx
  have hx2 := norm_smul_direction hx
  have hl : ⟪x.2, x.1⟫ = ‖x.2‖ * level x := by
    rw [level, real_inner_comm, ← real_inner_smul_right, hx2]
  have hshear (t : ℝ) {u : Space} (hu : ⟪direction x, u⟫ = 0) :
      flowShear x (‖x.2‖ • (t • direction x + u)) = level x • u := by
    have h1 : ⟪x.2, ‖x.2‖ • (t • direction x + u)⟫ = ‖x.2‖ ^ 2 * t := by
      nth_rw 1 [← hx2]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hu,
        real_inner_self_eq_norm_sq, norm_direction hx]
      ring
    rw [flowShear_apply, h1, hl, inv_mul_cancel_left₀ (pow_ne_zero 2 h0)]
    nth_rw 4 [← hx2]
    match_scalars <;> field_simp
    ring
  have h2 : ⟪direction x, level x • w - v⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hv, hw]
  have e1 : flowMap (-1) x (frameVector x σ τ v w) =
      (σ • direction x + v - level x • w, ‖x.2‖ • (τ • direction x + w)) := by
    rw [flowMap_apply, frameVector, hshear τ hw, neg_one_smul, ← sub_eq_add_neg]
  have e2 : standard x (σ • direction x + v - level x • w, ‖x.2‖ • (τ • direction x + w)) =
      (τ • direction x + w, ‖x.2‖ • (-σ • direction x + (level x • w - v))) := by
    rw [standard_apply, inv_smul_smul₀ h0]
    refine Prod.ext rfl ?_
    module
  rw [flowStructure, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2,
    flowMap_apply, hshear _ h2, frameVector]
  refine Prod.ext ?_ rfl
  module

/-- Points of a line through the origin with covectors along it lie over the zero section. -/
theorem foot_eq_zero (hx : x.2 ≠ 0) {h : ℝ} (e : x.1 = h • x.2) : foot x = 0 := by
  have e1 : x.1 = (h * ‖x.2‖) • direction x := by rw [e, mul_smul, norm_smul_direction hx]
  rw [foot, level, e1, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_direction hx, one_pow,
    mul_one, sub_self]

/-- On the lines through the origin the structure of the quadric is that carried by the flow. -/
theorem quadricStructure_eq_flowStructure (hx : x.2 ≠ 0) (h : foot x = 0) :
    quadricStructure (fun _ => 1) x = flowStructure x := by
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  have h0 : 1 + level x ^ 2 ≠ 0 := by positivity
  rw [quadricStructure, planarStructure_frameVector hx _ _ hv hw,
    flowStructure_frameVector hx _ _ hv hw]
  simp only [h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one, div_one, one_mul, sub_self, zero_add, even_two, Even.neg_pow, div_self h0]
  congr 1 <;> module

/-- The two structures on a horizontal vector. -/
theorem quadricStructure_horizontal (hx : x.2 ≠ 0) (u : Space) :
    quadricStructure (fun _ => 1) x (u, 0) = flowStructure x (u, 0) +
      (1 - (√(1 + ‖foot x‖ ^ 2))⁻¹) • (level x • (u - ⟪direction x, u⟫ • direction x),
        ‖x.2‖ • (u - ⟪direction x, u⟫ • direction x)) := by
  have hv : ⟪direction x, u - ⟪direction x, u⟫ • direction x⟫ = 0 := by
    simp [inner_sub_right, inner_smul_right, norm_direction hx]
  have hu : (u, 0) = frameVector x ⟪direction x, u⟫ 0 (u - ⟪direction x, u⟫ • direction x) 0 := by
    simp [frameVector]
  have hc : √(1 + ‖foot x‖ ^ 2) ≠ 0 := by positivity
  rw [hu, quadricStructure, planarStructure_frameVector hx _ _ hv (inner_zero_right _),
    flowStructure_frameVector hx _ _ hv (inner_zero_right _)]
  generalize √(1 + ‖foot x‖ ^ 2) = c at hc ⊢
  generalize u - ⟪direction x, u⟫ • direction x = v
  have e : (1 + (-(1 * level x / c)) ^ 2) / (1 - 1 + 1 * (c + level x ^ 2 / c)) = c⁻¹ := by
    rw [sub_self, zero_add, one_mul, one_mul]
    field_simp
  rw [e]
  simp only [frameVector, smul_zero, add_zero, zero_smul, zero_add, zero_sub]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    match_scalars
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd]
    module

/-- On these lines the derivatives of the two structures agree on horizontal vectors along the
line. -/
theorem fderiv_quadricStructure_apply (hx : x.2 ≠ 0) (h : foot x = 0) (X : Phase) (k : ℝ) :
    fderiv ℝ (quadricStructure fun _ => 1) x X (k • direction x, 0) =
      fderiv ℝ flowStructure x X (k • direction x, 0) := by
  have hU : {y : Phase | y.2 ≠ 0} ∈ 𝓝 x :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx
  set u : Space := k • direction x
  have hQ : DifferentiableAt ℝ (quadricStructure fun _ => 1) x :=
    ((isCylindrical_quadricStructure contDiff_const fun _ => by simp).contDiffOn.contDiffAt
      hU).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ flowStructure x :=
    (contDiffAt_flowStructure hx).differentiableAt (by simp)
  have hd := contDiffOn_direction.contDiffAt hU
  have hf : ContDiffAt ℝ ∞ (fun y => 1 - (√(1 + ‖foot y‖ ^ 2))⁻¹) x :=
    contDiffAt_const.sub ((contDiffOn_sqrt_foot.contDiffAt hU).inv (by positivity))
  have hv : ContDiffAt ℝ ∞ (fun y => u - ⟪direction y, u⟫ • direction y) x :=
    contDiffAt_const.sub ((hd.inner ℝ contDiffAt_const).smul hd)
  have hg : ContDiffAt ℝ ∞ (fun y => (level y • (u - ⟪direction y, u⟫ • direction y),
      ‖y.2‖ • (u - ⟪direction y, u⟫ • direction y))) x :=
    ((contDiffOn_level.contDiffAt hU).smul hv).prodMk ((contDiffOn_norm_snd.contDiffAt hU).smul hv)
  have h0 := (hf.differentiableAt (by simp)).hasFDerivAt.smul
    (hg.differentiableAt (by simp)).hasFDerivAt
  have hu : u - ⟪direction x, u⟫ • direction x = 0 := by
    simp [u, real_inner_smul_right, norm_direction hx]
  have hF' := hF.hasFDerivAt.clm_apply (hasFDerivAt_const (u, (0 : Space)) x)
  have hQ' := hQ.hasFDerivAt.clm_apply (hasFDerivAt_const (u, (0 : Space)) x)
  have h1 := hQ'.unique ((hF'.add h0).congr_of_eventuallyEq (by
    filter_upwards [hU] with y hy using quadricStructure_horizontal hy u))
  simpa [h, hu, Prod.mk_zero_zero] using congrArg (fun L : Phase →L[ℝ] Phase => L X) h1

variable {K : SpaceKnot} {c : ReebChord K} {J : Phase → Phase →L[ℝ] Phase} {r a : ℝ}

/-- A point of the cylinder over a chord on a line through the origin. -/
theorem chordCylinder_line (ha : c.start.1 = a • c.start.2) (w : ℂ) :
    direction (chordCylinder c w) = c.start.2 ∧ foot (chordCylinder c w) = 0 ∧
      (chordCylinder c w).1 = (a + w.im / Real.pi * c.length) • c.start.2 := by
  have hn := norm_chord_covector c
  have hd : direction (chordCylinder c w) = c.start.2 := by
    simp [direction, chordCylinder, norm_smul, hn, smul_smul, (Real.exp_pos _).ne']
  have h1 : (chordCylinder c w).1 = (a + w.im / Real.pi * c.length) • c.start.2 := by
    rw [chordCylinder, ha, add_smul]
  refine ⟨hd, ?_, h1⟩
  rw [foot, level, hd, h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
    sub_self]

/-- The points of the chord are in every ball about the origin that contains its ends. -/
theorem norm_chordCylinder_lt (h0 : ‖c.start.1‖ < r) (h1 : ‖c.finish.1‖ < r) {w : ℂ}
    (hw : w ∈ endStrip) : ‖(chordCylinder c w).1‖ < r := by
  have ht : w.im / Real.pi ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hw.1 Real.pi_nonneg, (div_le_one Real.pi_pos).2 hw.2⟩
  have h := (convex_ball (0 : Space) r).add_smul_sub_mem (mem_ball_zero_iff.2 h0)
    (mem_ball_zero_iff.2 h1) ht
  rw [ReebChord.finish, reebFlow, add_sub_cancel_left, smul_smul] at h
  exact mem_ball_zero_iff.1 h

/-- **Over such a chord the term of order zero vanishes.** -/
theorem linearPotential_line (ha : c.start.1 = a • c.start.2) (h0 : ‖c.start.1‖ < r)
    (h1 : ‖c.finish.1‖ < r)
    (hJ : ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ < r → J x = quadricStructure (fun _ => 1) x) {w : ℂ}
    (hw : w ∈ endStrip) : linearPotential J (chordCylinder c) endStrip w = 0 := by
  have hne (v : ℂ) : (chordCylinder c v).2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero c)
  have hJv {v : ℂ} (hv : v ∈ endStrip) :
      J (chordCylinder c v) = flowStructure (chordCylinder c v) := by
    rw [hJ _ (hne v) (norm_chordCylinder_lt h0 h1 hv),
      quadricStructure_eq_flowStructure (hne v) (chordCylinder_line ha v).2.1]
  have hΨ : EqOn (fun v => complexFrame J (chordCylinder c v))
      (fun v => complexFrame flowStructure (chordCylinder c v)) endStrip := fun v hv => by
    simp only [complexFrame, hJv hv]
  have hev : J =ᶠ[𝓝 (chordCylinder c w)] quadricStructure fun _ => 1 := by
    have h2 : ∀ᶠ x : Phase in 𝓝 (chordCylinder c w), x.2 ≠ 0 :=
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds (hne w)
    have h3 : ∀ᶠ x : Phase in 𝓝 (chordCylinder c w), ‖x.1‖ < r :=
      (isOpen_lt continuous_fst.norm continuous_const).mem_nhds (norm_chordCylinder_lt h0 h1 hw)
    filter_upwards [h2, h3] with x hx hr using hJ x hx hr
  have hV : fderivWithin ℝ (chordCylinder c) endStrip w I =
      ((c.length / Real.pi) • direction (chordCylinder c w), 0) := by
    rw [(hasFDerivAt_chordCylinder c w).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_endStrip w hw),
      (chordCylinder_line ha w).1]
    simp
  rw [← linearPotential_flowStructure c hw, linearPotential, linearPotential, hJv hw,
    fderivWithin_congr hΨ (hΨ hw), show complexFrame J (chordCylinder c w) = _ from hΨ hw, hV,
    hev.fderiv_eq]
  congr 2
  refine ContinuousLinearMap.ext fun ζ => ?_
  exact fderiv_quadricStructure_apply (hne w) (chordCylinder_line ha w).2.1 _ _

end KnotContact

end
