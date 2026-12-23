/-
The complex structure of an endomorphism without real eigenvalues.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex structures from endomorphisms without real eigenvalues

Let `a` be an element of a real Banach algebra, for instance an endomorphism, such that all
`cos ψ - sin ψ a` are invertible.  The mean over a half turn of the elements
`(cos ψ a + sin ψ) (cos ψ - sin ψ a)⁻¹` is an element with square `-1`.  It depends smoothly on `a`
and is `a` itself if `a² = -1`.  If an alternating pairing is positive on all pairs `(v, a v)`, it
is positive on the pairs for the new element, too.  So the complex structures tamed by a pairing
are a smooth retract of a convex set.

## Main definitions

* `IsUnreal a`: no real number is an eigenvalue of `a`.
* `complexPart a`: the complex structure.

## Main results

* `complexPart_mul_self`, `complexPart_eq_self`, `complexPart_map`, `contDiffOn_complexPart`.
* `isUnreal_of_pos`, `pos_complexPart`: endomorphisms tamed by a pairing.
-/

open Set MeasureTheory
open scoped Real ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The denominator `cos ψ - sin ψ a` of the element `a` turned by the angle `ψ`. -/
def turnDen (a : R) (ψ : ℝ) : R := Real.cos ψ • 1 - Real.sin ψ • a

/-- The element `a` turned by the angle `ψ`, `(cos ψ a + sin ψ) (cos ψ - sin ψ a)⁻¹`. -/
def turn (a : R) (ψ : ℝ) : R := (Real.cos ψ • a + Real.sin ψ • 1) * Ring.inverse (turnDen a ψ)

/-- No real number is an eigenvalue of `a`: all `cos ψ - sin ψ a` are invertible. -/
def IsUnreal (a : R) : Prop := ∀ ψ, IsUnit (turnDen a ψ)

variable {a : R}

/-- The turned element times its denominator is its numerator. -/
theorem turn_mul_turnDen (h : IsUnreal a) (ψ : ℝ) :
    turn a ψ * turnDen a ψ = Real.cos ψ • a + Real.sin ψ • 1 := by
  rw [turn, mul_assoc, Ring.inverse_mul_cancel _ (h ψ), mul_one]

/-- The turned element is determined by its numerator and denominator. -/
theorem eq_turn (h : IsUnreal a) {ψ : ℝ} {x : R}
    (hx : x * turnDen a ψ = Real.cos ψ • a + Real.sin ψ • 1) : x = turn a ψ :=
  (h ψ).mul_left_injective (hx.trans (turn_mul_turnDen h ψ).symm)

/-- A half turn brings the turned element back. -/
theorem turn_add_pi (h : IsUnreal a) (ψ : ℝ) : turn a (ψ + π) = turn a ψ := by
  refine (eq_turn h ?_).symm
  have h1 : turnDen a (ψ + π) = -turnDen a ψ := by
    simp only [turnDen, Real.cos_add_pi, Real.sin_add_pi, neg_smul]; abel
  rw [h1, mul_neg, turn_mul_turnDen h, Real.cos_add_pi, Real.sin_add_pi]
  simp only [neg_smul, neg_add]

/-- What commutes with `a` commutes with the denominators. -/
theorem commute_turnDen {b : R} (hb : Commute a b) (ψ : ℝ) : Commute (turnDen a ψ) b :=
  ((Commute.one_left b).smul_left _).sub_left (hb.smul_left _)

/-- What commutes with `a` commutes with the turned elements. -/
theorem commute_turn (h : IsUnreal a) {b : R} (hb : Commute a b) (ψ : ℝ) :
    Commute (turn a ψ) b := by
  refine (h ψ).mul_left_injective ?_
  change turn a ψ * b * turnDen a ψ = b * turn a ψ * turnDen a ψ
  rw [mul_assoc, ← (commute_turnDen hb ψ).eq, ← mul_assoc, mul_assoc b, turn_mul_turnDen h]
  exact (hb.smul_left _).add_left ((Commute.one_left b).smul_left _)

/-- The addition theorem of the tangent, for turned elements. -/
theorem sin_smul_one_add_turn_mul (h : IsUnreal a) (ψ χ : ℝ) :
    Real.sin (ψ - χ) • (1 + turn a ψ * turn a χ) = Real.cos (ψ - χ) • (turn a ψ - turn a χ) := by
  have hc : turn a χ * turnDen a ψ = turnDen a ψ * turn a χ :=
    (commute_turn h (commute_turnDen (Commute.refl a) ψ).symm χ)
  have hd : turnDen a χ * turnDen a ψ = turnDen a ψ * turnDen a χ :=
    commute_turnDen (commute_turnDen (Commute.refl a) ψ).symm χ
  have h1 := turn_mul_turnDen h ψ
  have h2 := turn_mul_turnDen h χ
  refine ((h ψ).mul (h χ)).mul_left_injective ?_
  change _ • (1 + turn a ψ * turn a χ) * (turnDen a ψ * turnDen a χ)
    = _ • (turn a ψ - turn a χ) * (turnDen a ψ * turnDen a χ)
  have e1 : turn a ψ * turn a χ * (turnDen a ψ * turnDen a χ) =
      (Real.cos ψ • a + Real.sin ψ • 1) * (Real.cos χ • a + Real.sin χ • 1) := by
    rw [← h1, ← h2, mul_assoc, ← mul_assoc (turn a χ), hc]; simp only [mul_assoc]
  have e2 : turn a ψ * (turnDen a ψ * turnDen a χ) =
      (Real.cos ψ • a + Real.sin ψ • 1) * turnDen a χ := by rw [← mul_assoc, h1]
  have e3 : turn a χ * (turnDen a ψ * turnDen a χ) =
      (Real.cos χ • a + Real.sin χ • 1) * turnDen a ψ := by rw [← hd, ← mul_assoc, h2]
  rw [smul_mul_assoc, smul_mul_assoc, add_mul, sub_mul, e1, e2, e3, one_mul, Real.sin_sub,
    Real.cos_sub]
  simp only [turnDen, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one]
  module

/-- The turned element is smooth in the element and the angle. -/
theorem contDiffAt_turn [CompleteSpace R] {p : R × ℝ} (h : IsUnit (turnDen p.1 p.2)) :
    ContDiffAt ℝ ∞ (fun q : R × ℝ => turn q.1 q.2) p := by
  obtain ⟨u, hu⟩ := h
  have hd : ContDiff ℝ ∞ fun q : R × ℝ => turnDen q.1 q.2 := by
    unfold turnDen
    exact ((Real.contDiff_cos.comp contDiff_snd).smul contDiff_const).sub
      ((Real.contDiff_sin.comp contDiff_snd).smul contDiff_fst)
  have hn : ContDiff ℝ ∞ fun q : R × ℝ => Real.cos q.2 • q.1 + Real.sin q.2 • (1 : R) :=
    ((Real.contDiff_cos.comp contDiff_snd).smul contDiff_fst).add
      ((Real.contDiff_sin.comp contDiff_snd).smul contDiff_const)
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : R → R) (turnDen p.1 p.2) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  exact hn.contDiffAt.mul (hi.comp (f := fun q : R × ℝ => turnDen q.1 q.2) p hd.contDiffAt)

/-- The turned element is continuous in the angle. -/
theorem continuous_turn [CompleteSpace R] (h : IsUnreal a) : Continuous (turn a) :=
  continuous_iff_continuousAt.2 fun ψ =>
    ((contDiffAt_turn (p := (a, ψ)) (h ψ)).continuousAt).comp
      (Continuous.prodMk_right a).continuousAt

/-- The complex structure of an element without real eigenvalues: the mean of the turned
elements. -/
def complexPart (a : R) : R := π⁻¹ • ∫ ψ in (0 : ℝ)..π, turn a ψ

/-- The mean of the products of two turned elements with a fixed angle between them is `-1`. -/
theorem integral_turn_mul_turn [CompleteSpace R] (h : IsUnreal a) {δ : ℝ} (hδ : δ ∈ Ioo 0 π) :
    ∫ ψ in (0 : ℝ)..π, turn a ψ * turn a (ψ + δ) = -(π • (1 : R)) := by
  have hs : Real.sin δ ≠ 0 := (Real.sin_pos_of_mem_Ioo hδ).ne'
  have hc := continuous_turn h
  have hp : Function.Periodic (turn a) π := turn_add_pi h
  have hcδ : Continuous fun ψ => turn a (ψ + δ) := hc.comp (continuous_id.add continuous_const)
  have h1 : ∫ ψ in (0 : ℝ)..π, turn a (ψ + δ) = ∫ ψ in (0 : ℝ)..π, turn a ψ := by
    rw [intervalIntegral.integral_comp_add_right (turn a) δ, zero_add, add_comm π δ]
    simpa using hp.intervalIntegral_add_eq δ 0
  have h2 : ∀ ψ, 1 + turn a ψ * turn a (ψ + δ) =
      -((Real.sin δ)⁻¹ * Real.cos δ) • (turn a ψ - turn a (ψ + δ)) := fun ψ => by
    have := sin_smul_one_add_turn_mul h ψ (ψ + δ)
    rw [sub_add_cancel_left, Real.sin_neg, Real.cos_neg, neg_smul] at this
    rw [neg_smul, mul_smul, ← this, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h3 : ∫ ψ in (0 : ℝ)..π, (1 + turn a ψ * turn a (ψ + δ)) = 0 := by
    simp_rw [h2]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) (hcδ.intervalIntegrable _ _), h1, sub_self, smul_zero]
  have h4 : IntervalIntegrable (fun ψ => turn a ψ * turn a (ψ + δ)) volume 0 π :=
    (hc.mul hcδ).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) h4,
    intervalIntegral.integral_const, sub_zero] at h3
  exact eq_neg_of_add_eq_zero_right h3

/-- **The complex part is a complex structure.** -/
theorem complexPart_mul_self [CompleteSpace R] (h : IsUnreal a) :
    complexPart a * complexPart a = -1 := by
  have hc := continuous_turn h
  have hp : Function.Periodic (turn a) π := turn_add_pi h
  have hc2 : Continuous fun q : ℝ × ℝ => turn a q.1 * turn a (q.1 + q.2) :=
    (hc.comp continuous_fst).mul (hc.comp (continuous_fst.add continuous_snd))
  have h1 : ∀ ψ, ∫ δ in (0 : ℝ)..π, turn a (ψ + δ) = ∫ δ in (0 : ℝ)..π, turn a δ := fun ψ => by
    rw [intervalIntegral.integral_comp_add_left (turn a) ψ, add_zero]
    simpa using hp.intervalIntegral_add_eq ψ 0
  have h2 : (∫ ψ in (0 : ℝ)..π, turn a ψ) * ∫ δ in (0 : ℝ)..π, turn a δ =
      ∫ ψ in (0 : ℝ)..π, ∫ δ in (0 : ℝ)..π, turn a ψ * turn a (ψ + δ) := by
    refine (((ContinuousLinearMap.mul ℝ R).flip _).intervalIntegral_comp_comm
      (hc.intervalIntegrable 0 π)).symm.trans (intervalIntegral.integral_congr fun ψ _ => ?_)
    refine Eq.trans ?_ ((ContinuousLinearMap.mul ℝ R (turn a ψ)).intervalIntegral_comp_comm
      ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 π)).symm
    exact congrArg (turn a ψ * ·) (h1 ψ).symm
  have h3 : ∫ ψ in (0 : ℝ)..π, ∫ δ in (0 : ℝ)..π, turn a ψ * turn a (ψ + δ) =
      ∫ δ in (0 : ℝ)..π, ∫ ψ in (0 : ℝ)..π, turn a ψ * turn a (ψ + δ) :=
    intervalIntegral_intervalIntegral_swap
      ((hc2.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have h4 : ∫ δ in (0 : ℝ)..π, ∫ ψ in (0 : ℝ)..π, turn a ψ * turn a (ψ + δ) =
      ∫ δ in (0 : ℝ)..π, -(π • (1 : R)) := by
    exact intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun δ hδ =>
      integral_turn_mul_turn h hδ
  rw [complexPart, smul_mul_smul_comm, h2, h3, h4, intervalIntegral.integral_const, sub_zero,
    smul_neg, smul_neg, smul_smul, smul_smul]
  have : π⁻¹ * π⁻¹ * π * π = 1 := by field_simp
  rw [this, one_smul]

/-- If `a² = -1`, the complex part of `a` is `a`. -/
theorem complexPart_eq_self [CompleteSpace R] (h : IsUnreal a) (h2 : a * a = -1) :
    complexPart a = a := by
  have h1 : ∀ ψ, turn a ψ = a := fun ψ => by
    refine (eq_turn h ?_).symm
    rw [turnDen, mul_sub, mul_smul_comm, mul_smul_comm, h2, mul_one, smul_neg, sub_neg_eq_add]
  simp_rw [complexPart, h1]
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ Real.pi_ne_zero,
    one_smul]

/-- A homomorphism of algebras carries the denominators along. -/
theorem turnDen_map {R' : Type*} [NormedRing R'] [NormedAlgebra ℝ R'] (φ : R →A[ℝ] R') (a : R)
    (ψ : ℝ) : turnDen (φ a) ψ = φ (turnDen a ψ) := by
  simp only [turnDen, map_sub, map_smul, map_one]

/-- A homomorphism of algebras makes no real eigenvalues. -/
theorem IsUnreal.map {R' : Type*} [NormedRing R'] [NormedAlgebra ℝ R'] (h : IsUnreal a)
    (φ : R →A[ℝ] R') : IsUnreal (φ a) := fun ψ => by
  rw [turnDen_map]
  exact (h ψ).map φ

/-- The complex part is carried along by homomorphisms of algebras. -/
theorem complexPart_map {R' : Type*} [NormedRing R'] [NormedAlgebra ℝ R'] [CompleteSpace R]
    [CompleteSpace R'] (h : IsUnreal a) (φ : R →A[ℝ] R') :
    complexPart (φ a) = φ (complexPart a) := by
  have ht : ∀ ψ, turn (φ a) ψ = φ (turn a ψ) := fun ψ => by
    refine (eq_turn (h.map φ) ?_).symm
    rw [turnDen_map, ← map_mul, turn_mul_turnDen h, map_add, map_smul, map_smul, map_one]
  have := φ.toContinuousLinearMap.intervalIntegral_comp_comm
    ((continuous_turn h).intervalIntegrable (μ := volume) 0 π)
  rw [complexPart, complexPart, map_smul]
  simp_rw [ht]
  exact congrArg _ this

/-- Having no real eigenvalue is an open condition. -/
theorem isOpen_setOf_isUnreal [CompleteSpace R] : IsOpen {a : R | IsUnreal a} := by
  have hp : ∀ a : R, Function.Periodic (turnDen a) (2 * π) := fun a ψ => by
    simp only [turnDen, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hd : Continuous fun q : R × ℝ => turnDen q.1 q.2 := by
    unfold turnDen; fun_prop
  refine isOpen_iff_mem_nhds.2 fun a ha => ?_
  have h1 : ∀ᶠ b in 𝓝 a, ∀ ψ ∈ Icc 0 (2 * π), IsUnit (turnDen b ψ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun ψ _ =>
      hd.continuousAt.eventually (Units.isOpen.mem_nhds (ha ψ))
  filter_upwards [h1] with b hb ψ
  obtain ⟨χ, hχ, h⟩ := (hp b).exists_mem_Ico₀ Real.two_pi_pos ψ
  exact h ▸ hb χ (Ico_subset_Icc_self hχ)

end Algebra

/-- The complex part is smooth where there are no real eigenvalues. -/
theorem contDiffOn_complexPart {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] : ContDiffOn ℝ ∞ (complexPart : R → R) {a | IsUnreal a} := by
  have := FiniteDimensional.complete ℝ R
  have h : ContDiffOn ℝ ∞ (fun q : R × ℝ => turn q.1 q.2) ({a | IsUnreal a} ×ˢ univ) :=
    fun q hq => (contDiffAt_turn ((show IsUnreal q.1 from hq.1) q.2)).contDiffWithinAt
  exact (ParametricInterval.contDiffOn_integral isOpen_setOf_isUnreal h).const_smul _


section Taming

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : V →L[ℝ] V →L[ℝ] ℝ} {A : V →L[ℝ] V}

/-- An endomorphism that an alternating pairing tames has no real eigenvalue. -/
theorem isUnreal_of_pos (hB : ∀ v, B v v = 0) (hA : ∀ v ≠ 0, 0 < B v (A v)) : IsUnreal A := by
  intro ψ
  have hi : Function.Injective ⇑(turnDen A ψ : V →L[ℝ] V) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h0 => ?_
    have h1 : Real.cos ψ • v = Real.sin ψ • A v := by
      simpa [turnDen, sub_eq_zero] using hv
    have h2 : Real.sin ψ * B v (A v) = 0 := by
      have := congrArg (B v) h1
      simpa [hB] using this.symm
    have h3 : Real.sin ψ = 0 := (mul_eq_zero.1 h2).resolve_right (hA v h0).ne'
    rw [h3, zero_smul, smul_eq_zero] at h1
    have h4 := Real.sin_sq_add_cos_sq ψ
    rw [h3, h1.resolve_right h0] at h4
    norm_num at h4
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hi, LinearMap.surjective_of_injective (f := (turnDen A ψ).toLinearMap) hi⟩

/-- The turned endomorphisms of a tamed one are tamed. -/
theorem pos_turn (hB : ∀ v, B v v = 0) (hA : ∀ v ≠ 0, 0 < B v (A v)) (ψ : ℝ) :
    ∀ v ≠ 0, 0 < B v (turn A ψ v) := by
  intro v hv
  have hu := isUnreal_of_pos hB hA
  set w := Ring.inverse (turnDen A ψ) v with hw
  have h1 : turnDen A ψ w = v := by
    have := congrArg (fun f : V →L[ℝ] V => f v) (Ring.mul_inverse_cancel _ (hu ψ))
    exact this
  have h2 : turn A ψ v = Real.cos ψ • A w + Real.sin ψ • w := by
    simp [turn, hw]
  have h3 : w ≠ 0 := fun h => hv (by rw [← h1, h, map_zero])
  have h4 : B (A w) w = -B w (A w) := by
    have := hB (w + A w)
    simp only [map_add, add_apply, hB, zero_add, add_zero] at this
    linarith
  rw [h2]
  nth_rewrite 1 [← h1]
  have h5 : B (turnDen A ψ w) (Real.cos ψ • A w + Real.sin ψ • w) = B w (A w) := by
    simp only [turnDen, sub_apply, smul_apply,
      one_apply_eq_self, map_sub, map_smul, map_add, smul_eq_mul, hB, h4]
    linear_combination (B w (A w)) * Real.sin_sq_add_cos_sq ψ
  rw [h5]
  exact hA w h3

/-- The complex part of a tamed endomorphism is tamed. -/
theorem pos_complexPart (hB : ∀ v, B v v = 0) (hA : ∀ v ≠ 0, 0 < B v (A v)) :
    ∀ v ≠ 0, 0 < B v (complexPart A v) := by
  intro v hv
  have hc := continuous_turn (isUnreal_of_pos hB hA)
  let L : (V →L[ℝ] V) →L[ℝ] ℝ := (B v).comp (ContinuousLinearMap.apply ℝ V v)
  have h1 : B v (complexPart A v) = Real.pi⁻¹ * ∫ ψ in (0 : ℝ)..π, B v (turn A ψ v) := by
    have := L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 π)
    change L (complexPart A) = _
    rw [complexPart, map_smul, smul_eq_mul, ← this]
    rfl
  rw [h1]
  exact mul_pos (inv_pos.2 Real.pi_pos) (intervalIntegral.intervalIntegral_pos_of_pos
    ((L.continuous.comp hc).intervalIntegrable (μ := volume) 0 π)
    (fun ψ => pos_turn hB hA ψ v hv) Real.pi_pos)

end Taming

end FurtherProofs.TautFoliation
