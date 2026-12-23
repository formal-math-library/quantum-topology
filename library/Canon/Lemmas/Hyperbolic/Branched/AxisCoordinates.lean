/-
Coordinates about a cone axis.
-/
import Canon.Lemmas.FurtherTheory.ConeManifoldChart
import Canon.Lemmas.Hyperbolic.Branched.AxisChart
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Coordinates about a cone axis

A point of the axis of a cone chart has a neighbourhood that is homeomorphic to `ℂ × ℝ`, the
singular points going to `0 × ℝ`.  In logarithmic coordinates the complement of the axis is
unrolled onto the cone of infinite angle, one turn in `ℂ` being the rotation through the cone angle.

## Main result

* `Hyperbolic.Branched.AxisChart.exists_coordinates`.
-/

open Set Metric Topology

noncomputable section

namespace Hyperbolic.Branched.AxisChart

open ConeModel InfiniteCone

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} {y : Y} (C : AxisChart Y Sing y)

/-- The chart as an isometry onto a ball of the model cone. -/
theorem exists_conePolar : ∃ ψ : Y → ℂ × ℝ,
    (∀ p ∈ ball (axisPt 0) C.radius, ψ (C.fold p) = conePolar C.angle p.rad p.ang p.height) ∧
      (∀ a ∈ ball y C.radius, ∀ b ∈ ball y C.radius, rawDist C.angle (ψ a) (ψ b) = dist a b) ∧
        ψ '' ball y C.radius = {c | rawDist C.angle (ψ y) c < C.radius} := by
  have hα := C.angle_pos
  have : Nonempty InfiniteCone := ⟨axisPt 0⟩
  have hsh : ∀ (k : ℤ) p, conePolar C.angle (shift (k * C.angle) p).rad
      (shift (k * C.angle) p).ang (shift (k * C.angle) p).height =
        conePolar C.angle p.rad p.ang p.height := fun k p => by
    rcases eq_or_ne p.rad 0 with h0 | h0
    · rw [eq_axisPt h0, shift_axisPt]
    · rw [ang_shift h0, rad_shift, height_shift, conePolar, conePolar,
        show 2 * Real.pi * (p.ang + k * C.angle) / C.angle =
          2 * Real.pi * p.ang / C.angle + k * (2 * Real.pi) by field_simp]
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  choose! s hs hfs hs' using fun x (hx : x ∈ ball y C.radius) => C.exists_fold hx 0
  have key : ∀ p ∈ ball (axisPt 0) C.radius, conePolar C.angle (s (C.fold p)).rad
      (s (C.fold p)).ang (s (C.fold p)).height = conePolar C.angle p.rad p.ang p.height :=
    fun p hp => by
      obtain ⟨k, hk⟩ := C.exists_shift_eq hp (hs _ (C.fold_mem_ball hp))
        (hfs _ (C.fold_mem_ball hp)).symm
      rw [hk, hsh]
  have hd : ∀ p q : InfiniteCone, (p.rad = 0 ∨ q.rad = 0 ∨ |p.ang - q.ang| ≤ C.angle / 2) →
      rawDist C.angle (conePolar C.angle p.rad p.ang p.height)
        (conePolar C.angle q.rad q.ang q.height) = dist p q := fun p q h => by
    rw [← rawDist_conePolar_eq_dist hα h 0, zero_add, zero_add]
  have ho := mem_ball_self (x := axisPt 0) C.radius_pos
  refine ⟨fun x => conePolar C.angle (s x).rad (s x).ang (s x).height, key,
    fun a ha b hb => ?_, ?_⟩
  · obtain ⟨q, hq, rfl, hq'⟩ := C.exists_fold hb (s a).ang
    have h : (s a).rad = 0 ∨ q.rad = 0 ∨ |(s a).ang - q.ang| ≤ C.angle / 2 :=
      hq'.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (by rwa [abs_sub_comm]))
    simp only [key q hq]
    rw [hd _ _ h, ← C.dist_fold (hs a ha) hq h, hfs a ha]
  · have hy := key _ ho
    rw [C.fold_center] at hy
    simp only [hy]
    ext c
    obtain ⟨θ, hθ⟩ := exists_conePolar_eq hα c
    set p := ofPolar ‖c.1‖ θ c.2 (norm_nonneg _)
    have hp : conePolar C.angle p.rad p.ang p.height = c := by
      rw [← hθ]
      rcases eq_or_ne ‖c.1‖ 0 with h0 | h0
      · simp [p, ofPolar, h0, conePolar]
      · simp [p, ofPolar, h0]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_ofPred_eq, hd _ _ (Or.inl rfl), dist_comm, ← C.dist_fold_center (hs a ha), hfs a ha]
      exact ha
    · intro hc
      rw [mem_ofPred_eq, ← hp, hd _ _ (Or.inl rfl), dist_comm] at hc
      exact ⟨_, C.fold_mem_ball hc, (key p hc).trans hp⟩

/-- **Coordinates about the axis.** -/
theorem exists_coordinates {ρ : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ C.radius) :
    ∃ (φ : OpenPartialHomeomorph Y (ℂ × ℝ)) (v : ℂ × ℝ → InfiniteCone),
      y ∈ φ.source ∧ φ.target = univ ∧ (∀ x ∈ φ.source, x ∈ Sing ↔ (φ x).1 = 0) ∧
        Continuous v ∧ (∀ q, v q ∈ punctured ρ) ∧
          (∀ w t, v (w + 2 * Real.pi * Complex.I, t) = shift C.angle (v (w, t))) ∧
            ∀ w t, φ.symm (Complex.exp w, t) = C.fold (v (w, t)) := by
  have hα := C.angle_pos
  have hπ := Real.pi_pos
  obtain ⟨ψ, hψ, hd, him⟩ := C.exists_conePolar
  have hsub := ball_subset_ball (x := y) hle
  have ho := mem_ball_self (x := axisPt 0) C.radius_pos
  have hy : ψ y = 0 := by
    have := hψ _ ho
    rw [C.fold_center] at this
    rw [this]
    simp [conePolar, axisPt]
  obtain ⟨e, rfl, hes, het⟩ := FurtherTheory.exists_openPartialHomeomorph_coe_eq hρ
    (congrArg Prod.fst hy) (fun a ha b hb => hd a (hsub ha) b (hsub hb))
    (image_ball_of_le hρ hle hd him)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e.open_target (e y)
    (by rw [het, mem_ofPred_eq, rawDist_self]; exact half_pos hρ)
  rw [hy] at hball
  set b := OpenPartialHomeomorph.univBall (0 : ℂ × ℝ) δ
  have hb : ∀ q, b q ∈ ball (0 : ℂ × ℝ) δ := fun q => by
    rw [← OpenPartialHomeomorph.univBall_target _ hδ]
    exact b.map_source (by simp [b])
  set κ : ℂ × ℝ → ℝ := fun q => δ * (√(1 + ‖q‖ ^ 2))⁻¹
  have hκ : ∀ q, 0 < κ q := fun q => by positivity
  have hbq : ∀ q, b q = κ q • q := fun q => by
    simp only [b, OpenPartialHomeomorph.univBall, dif_pos hδ]
    change OpenPartialHomeomorph.unitBallBall 0 δ hδ (OpenPartialHomeomorph.univUnitBall q) = _
    simp [OpenPartialHomeomorph.univUnitBall_apply, κ, mul_smul]
  have hpos : ∀ q : ℂ × ℝ, 0 < κ (Complex.exp q.1, q.2) * Real.exp q.1.re := fun q =>
    mul_pos (hκ _) (Real.exp_pos _)
  set v : ℂ × ℝ → InfiniteCone := fun q => ofPolar (κ (Complex.exp q.1, q.2) * Real.exp q.1.re)
    (C.angle / (2 * Real.pi) * q.1.im) (κ (Complex.exp q.1, q.2) * q.2) (hpos q).le
  have hv : ∀ q : ℂ × ℝ, conePolar C.angle (v q).rad (v q).ang (v q).height =
      b (Complex.exp q.1, q.2) := fun q => by
    rw [hbq]
    simp only [v, ofPolar, if_neg (hpos q).ne', conePolar]
    refine Prod.ext ?_ rfl
    rw [show 2 * Real.pi * (C.angle / (2 * Real.pi) * q.1.im) / C.angle = q.1.im by field_simp]
    simp only [Prod.smul_fst, Complex.real_smul]
    generalize κ (Complex.exp q.1, q.2) = k
    conv_rhs => rw [← Complex.re_add_im q.1, Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  have hvd : ∀ q, dist (v q) (axisPt 0) < ρ / 2 := fun q => by
    have h1 := rawDist_conePolar_eq_dist hα (p := axisPt 0) (q := v q) (Or.inl rfl) 0
    have h2 : rawDist C.angle (e y) (b (Complex.exp q.1, q.2)) < ρ / 2 :=
      het.subset (hball (hb _))
    rw [zero_add, zero_add, hv] at h1
    rw [dist_comm, ← h1]
    convert h2
    rw [hy]
    simp [conePolar, axisPt]
  have hvρ : ∀ q, v q ∈ ball (axisPt 0) C.radius := fun q =>
    mem_ball.2 ((hvd q).trans (by linarith))
  have hbs : b.source = univ := by simp [b]
  have hbt : b.target = ball 0 δ := OpenPartialHomeomorph.univBall_target _ hδ
  refine ⟨e.trans b.symm, v, ?_, ?_, fun x hx => ?_, ?_, fun q => ⟨?_, hpos q⟩, fun w t => ?_,
    fun w t => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hbt, hes]
    exact ⟨mem_ball_self (half_pos hρ), by rw [mem_preimage, hy]; exact mem_ball_self hδ⟩
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hbs,
      OpenPartialHomeomorph.symm_symm, univ_inter]
    exact eq_univ_of_forall fun q => hball (hb q)
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    have hxe : b (b.symm (e x)) = e x := b.right_inv hx.2
    obtain ⟨p, hp, rfl, -⟩ :=
      C.exists_fold (hsub (ball_subset_ball (half_le_self hρ.le) (hes ▸ hx.1))) 0
    rw [C.mem_sing_iff hp, ← conePolar_fst_eq_zero_iff C.angle _ p.ang p.height, ← hψ p hp, ← hxe,
      hbq, Prod.smul_fst, smul_eq_zero, or_iff_right (hκ _).ne']
    rfl
  · have hκc : Continuous κ := continuous_const.mul (Continuous.inv₀ (by fun_prop)
      fun q => (Real.sqrt_pos.2 (by positivity)).ne')
    have hκe : Continuous fun q : ℂ × ℝ => κ (Complex.exp q.1, q.2) := hκc.comp (by fun_prop)
    exact continuousOn_univ.1 (continuousOn_ofPolar (fun q => (hpos q).le)
      (by fun_prop) (by fun_prop) (by fun_prop))
  · exact mem_ball.2 ((hvd q).trans (half_lt_self hρ))
  · have hp : (v (w, t)).rad ≠ 0 := (hpos (w, t)).ne'
    have he : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    refine InfiniteCone.ext ?_ ?_ ?_
    · rw [rad_shift]
      simp [v, ofPolar, he]
    · rw [ang_shift hp]
      simp only [v, ofPolar, if_neg (hpos _).ne', Complex.add_im]
      simp
      field_simp
    · rw [height_shift]
      simp [v, ofPolar, he]
  · show e.symm (b (Complex.exp w, t)) = _
    have hs : C.fold (v (w, t)) ∈ e.source := by
      rw [hes, mem_ball, C.dist_fold_center (hvρ _)]
      exact hvd _
    rw [← hv (w, t), ← hψ _ (hvρ _), e.left_inv hs]

end Hyperbolic.Branched.AxisChart
