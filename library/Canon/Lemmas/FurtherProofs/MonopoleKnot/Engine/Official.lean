/-
The spinors of a vector field on a framed three-manifold as the sections of a metric bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.HopfLift
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.ChernFormClosed.Basic
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# The spinors of a vector field

On a framed three-manifold the spinors of a vector field without zeros are functions with values in
the quaternions, but the complex numbers act on them by the direction of the field, which depends on
the point.  Right multiplication by a lift of the direction makes this action constant.  There are
two lifts, on two open sets, so the spinors become the sections of a bundle.

## Main definitions

* `FurtherProofs.MonopoleKnot.sliceCover`: the two open sets.
* `FurtherProofs.MonopoleKnot.sliceSpinors`: the bundle, with the connection of the spinors.
* `FurtherProofs.MonopoleKnot.toSpinor`: spinors as sections.

## Main results

* `FurtherProofs.MonopoleKnot.deriv_toSpinor`: the covariant derivatives.
* `FurtherProofs.MonopoleKnot.phase_toSpinor`: the complex structure.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (imQ imQ_re imQCLM direction spinCoeff spinorDeriv spinorSMul baseConnection
  starQuaternionCLM)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

include h0 in
private theorem isLifted_iff {b : Bool} {y : Y} :
    IsLifted b (direction he u y) ↔ direction he u y 0 ≠ if b then 1 else -1 := by
  refine and_iff_right ?_
  rw [dotProduct, ← SeibergWitten.sum_direction_sq he u (h0 y)]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- A framed three-manifold, covered by the sets on which the two lifts of the direction of a vector
field are smooth. -/
def sliceCover : FrameCover (𝓡 3) Y 3 where
  Index := Bool
  countable_index := inferInstance
  source b := {y | IsLifted b (direction he u y)}
  isOpen_source b := by
    simp only [isLifted_iff he h0]
    exact isOpen_ne_fun ((continuous_apply 0).comp
      (SeibergWitten.contMDiff_direction he u hu h0).continuous) continuous_const
  exists_mem_source y := by
    by_cases h : direction he u y 0 = 1
    · exact ⟨false, (isLifted_iff he h0).2 (by norm_num [h])⟩
    · exact ⟨true, (isLifted_iff he h0).2 h⟩
  frame _ := e
  isLocalFrameOn _ := he.mono (subset_univ _)
  exists_turn _ _ _ _ _ := ⟨1, one_mem _, fun i => by simp [Matrix.one_apply]⟩

/-- The lift of the direction of the field. -/
private def lift (u : (x : Y) → TangentSpace (𝓡 3) x) (b : Bool) (y : Y) : unitary ℍ[ℝ] :=
  hopfLift b (direction he u y)

/-- The form of the connection on the determinant line in the frame of a lift. -/
private def liftForm (u : (x : Y) → TangentSpace (𝓡 3) x) (b : Bool) (i : Fin 3) (y : Y) : ℝ :=
  ⟪(lift he u b y : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]), frameDeriv e i (fun y => (lift he u b y : ℍ[ℝ])) y⟫

section

variable {he} {b : Bool} {y : Y}

include hu h0 in
private theorem contMDiffAt_lift (hb : y ∈ (sliceCover he hu h0).source b) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (lift he u b y : ℍ[ℝ])) y :=
  (contDiffAt_hopfLift hb).comp_contMDiffAt (SeibergWitten.contMDiff_direction he u hu h0 y)

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem frameDeriv_congr {f g : Y → ℍ[ℝ]} (h : f =ᶠ[𝓝 y] g) (i : Fin 3) :
    frameDeriv e i f y = frameDeriv e i g y :=
  congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e i y)) h.mfderiv_eq

include hu h0 in
/-- The derivatives of a lift. -/
private theorem frameDeriv_lift (hb : y ∈ (sliceCover he hu h0).source b) (i : Fin 3) :
    frameDeriv e i (fun y => (lift he u b y : ℍ[ℝ])) y =
      liftForm he u b i y • (lift he u b y * (Complex.I : ℍ[ℝ])) +
        baseConnection he u i y * lift he u b y := by
  have hr := (contMDiffAt_lift hu h0 hb).mdifferentiableAt (by simp)
  have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) y :=
    (imQCLM.contMDiff.comp (SeibergWitten.contMDiff_direction he u hu h0)).mdifferentiableAt
      (by simp)
  rw [baseConnection, smul_mul_assoc, neg_smul, ← sub_eq_add_neg]
  refine eq_of_lift (hopfLift_mul hb) ?_ ?_
  · have h1 : (fun y => (lift he u b y : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) +
        imQ (direction he u y) * lift he u b y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [((sliceCover he hu h0).isOpen_source b).mem_nhds hb] with z hz
      exact eq_neg_iff_add_eq_zero.1 (hopfLift_mul hz)
    have h2 := frameDeriv_congr (e := e) h1 i
    have h3 := frameDeriv_fun_add e i
      (f := fun y => (lift he u b y : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]))
      (g := fun y => imQ (direction he u y) * lift he u b y) (hr.mul mdifferentiableAt_const)
      (hn.mul hr)
    rw [h2, frameDeriv_fun_const, frameDeriv_fun_mul e i hr mdifferentiableAt_const,
      frameDeriv_fun_mul e i hn hr, frameDeriv_fun_const, mul_zero, zero_add] at h3
    rw [eq_neg_iff_add_eq_zero, h3, add_comm (_ * (lift he u b y : ℍ[ℝ]))]
  · set w := frameDeriv e i (fun y => (lift he u b y : ℍ[ℝ])) y
    have h1 : frameDeriv e i (fun y => ⟪(lift he u b y : ℍ[ℝ]), lift he u b y⟫) y =
        ⟪w, lift he u b y⟫ + ⟪(lift he u b y : ℍ[ℝ]), w⟫ :=
      frameDeriv_fun_bilin e i (innerSL ℝ) hr hr
    have h2 (y : Y) : ⟪(lift he u b y : ℍ[ℝ]), lift he u b y⟫ = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, CStarRing.norm_coe_unitary, one_pow]
    simp only [h2, frameDeriv_fun_const, real_inner_comm (lift he u b y : ℍ[ℝ]) w] at h1
    linarith

variable (he) in
/-- The potential of the connection on spinors in the frame of a lift. -/
private def liftPotential (u : (x : Y) → TangentSpace (𝓡 3) x) (b : Bool) (y : Y) :
    TangentSpace (𝓡 3) y →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  ∑ i, (he.coeff i y).smulRight ((1 / 2 : ℝ) • LinearMap.mulLeft ℝ (spinCoeff he i y) -
    liftForm he u b i y • phase Complex.I)

private theorem liftPotential_apply (i : Fin 3) (p : ℍ[ℝ]) : liftPotential he u b y (e i y) p =
    (1 / 2 : ℝ) • (spinCoeff he i y * p) - liftForm he u b i y • (p * (Complex.I : ℍ[ℝ])) := by
  rw [liftPotential, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [he.coeff_self (mem_univ y), phase_apply]
  · intro j _ hj
    simp [he.coeff_self (mem_univ y), hj.symm]
  · simp

private theorem inner_liftPotential (v : TangentSpace (𝓡 3) y) (p q : ℍ[ℝ]) :
    ⟪liftPotential he u b y v p, q⟫ + ⟪p, liftPotential he u b y v q⟫ = 0 := by
  have h (i : Fin 3) : ⟪liftPotential he u b y (e i y) p, q⟫ +
      ⟪p, liftPotential he u b y (e i y) q⟫ = 0 := by
    have h1 : (spinCoeff he i y).re = 0 := rfl
    simp [liftPotential_apply, Quaternion.inner_def, h1]
    ring
  rw [he.coeff_sum_eq (fun y => v) (mem_univ y)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add, h, mul_zero,
    Finset.sum_const_zero]

include hu h0 in
private theorem contMDiffAt_liftPotential (hb : y ∈ (sliceCover he hu h0).source b) (i : Fin 3)
    (p : ℍ[ℝ]) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => liftPotential he u b y (e i y) p) y := by
  have hr := contMDiffAt_lift hu h0 hb
  have hd := contMDiffAt_frameDeriv (he.contMDiffAt isOpen_univ (mem_univ y) i) hr
  have h1 := (SeibergWitten.contMDiff_spinCoeff (he := he) i).contMDiffAt (x := y)
  have h : ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] => (1 / 2 : ℝ) • (q.1 * p) -
      ⟪q.2.1 * (Complex.I : ℍ[ℝ]), q.2.2⟫ • (p * (Complex.I : ℍ[ℝ])) :=
    ((contDiff_fst.mul contDiff_const).const_smul _).sub
      ((((contDiff_fst.comp contDiff_snd).mul contDiff_const).inner ℝ
        (contDiff_snd.comp contDiff_snd)).smul contDiff_const)
  exact (h.comp_contMDiffAt (h1.prodMk_space (hr.prodMk_space hd))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => liftPotential_apply i p)

include hu h0 in
/-- The law of the change of frames. -/
private theorem liftPotential_mul {k l : Bool} (hk : y ∈ (sliceCover he hu h0).source k)
    (hl : y ∈ (sliceCover he hu h0).source l) (i : Fin 3) (p : ℍ[ℝ]) :
    liftPotential he u l y (e i y) p * (star (lift he u l y : ℍ[ℝ]) * lift he u k y) =
      frameDeriv e i (fun y => p * (star (lift he u l y : ℍ[ℝ]) * lift he u k y)) y +
        liftPotential he u k y (e i y) (p * (star (lift he u l y : ℍ[ℝ]) * lift he u k y)) := by
  have hr := (contMDiffAt_lift hu h0 hk).mdifferentiableAt (by simp)
  have hs := (contMDiffAt_lift hu h0 hl).mdifferentiableAt (by simp)
  have hs' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (lift he u l y : ℍ[ℝ])) y :=
    starQuaternionCLM.mdifferentiableAt.comp y hs
  have hB : star (baseConnection he u i y) = -baseConnection he u i y :=
    Quaternion.star_eq_neg.2 ((SeibergWitten.direction_relations
      (SeibergWitten.contMDiff_direction he u hu h0) (fun y => by
        rw [← SeibergWitten.sum_direction_sq he u (h0 y), Fin.sum_univ_three]) y).2 i).2
  have hI : star (Complex.I : ℍ[ℝ]) = -(Complex.I : ℍ[ℝ]) := by simp
  rw [frameDeriv_fun_mul e i (q := fun y => star (lift he u l y : ℍ[ℝ]) * lift he u k y)
      mdifferentiableAt_const (hs'.mul hr), frameDeriv_fun_const, zero_mul, add_zero,
    frameDeriv_fun_mul e i hs' hr, SeibergWitten.frameDeriv_star_quaternion i hs,
    frameDeriv_lift hu h0 hk, frameDeriv_lift hu h0 hl, star_add, star_mul, hB,
    Quaternion.star_smul, star_mul, hI, liftPotential_apply, liftPotential_apply]
  simp only [mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_neg,
    mul_assoc]
  abel

private theorem contDiff_star_mul (p : ℍ[ℝ]) :
    ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] => p * (star q.1 * q.2) :=
  contDiff_const.mul ((starQuaternionCLM.contDiff.comp contDiff_fst).mul contDiff_snd)

end

/-- The spinors of a vector field without zeros. -/
def sliceSpinors : BundleCover (sliceCover he hu h0) ℍ[ℝ] where
  change k l y := Unitary.mulRight ℝ (star (lift he u l y) * lift he u k y)
  contMDiffOn_change k l p y hy := ((contDiff_star_mul p).comp_contMDiffAt
    ((contMDiffAt_lift hu h0 hy.2).prodMk_space (contMDiffAt_lift hu h0 hy.1))).contMDiffWithinAt
  change_change k l m y p _ _ _ := by
    rw [← Unitary.mulRight_mul_apply, mul_assoc, ← mul_assoc (lift he u l y), Unitary.mul_star_self,
      one_mul]
  potential b := liftPotential he u b
  contMDiffOn_potential b i p y hy := (contMDiffAt_liftPotential hu h0 hy i p).contMDiffWithinAt
  inner_potential b y := inner_liftPotential
  change_potential k l m i y p hk hl _ := liftPotential_mul hu h0 hk hl i p

variable {x : Y}

/-- The gauges differ by complex numbers. -/
theorem exists_sliceSpinors_turn_eq {b : Bool} (hb : x ∈ (sliceCover he hu h0).source b) :
    ∃ z : ℂ, ∀ p, (sliceSpinors he hu h0).toMetricBundle.turn b x p = phase z p := by
  obtain ⟨z, hz⟩ := exists_star_mul_eq (imQ_re _)
    (hopfLift_mul ((sliceCover he hu h0).mem_source_first x)) (hopfLift_mul hb)
  refine ⟨z, fun p => ?_⟩
  rw [phase_apply, ← hz]
  exact congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L p) ((sliceSpinors he hu h0).turn_of_mem hb)

/-- The potentials. -/
theorem exists_sliceSpinors_form_eq (b : Bool) (i : Fin 3) (x : Y) : ∃ a : ℝ, ∀ p,
    (sliceSpinors he hu h0).toMetricBundle.form b i x p =
      (1 / 2 : ℝ) • (spinCoeff he i x * p) - a • phase Complex.I p :=
  ⟨_, liftPotential_apply i⟩

/-- A spinor as a section. -/
def toSpinor (Φ : Y → ℍ[ℝ]) : Y → ℍ[ℝ] :=
  (sliceCover he hu h0).glue fun b y => Φ y * lift he u b y

variable {Φ : Y → ℍ[ℝ]}

private theorem mul_lift_mul (b c : Bool) (p : ℍ[ℝ]) :
    p * lift he u c x * (star (lift he u c x : ℍ[ℝ]) * lift he u b x) = p * lift he u b x := by
  rw [← mul_assoc, mul_assoc p, Unitary.mul_star_self_of_mem (lift he u c x).2, mul_one]

private theorem read_toSpinor {b : Bool} (hb : x ∈ (sliceCover he hu h0).source b) :
    (sliceSpinors he hu h0).toMetricBundle.read b (toSpinor he hu h0 Φ) x = Φ x * lift he u b x :=
  (sliceSpinors he hu h0).read_glue (fun k l x _ _ => mul_lift_mul he k l (Φ x)) hb

/-- At each point spinors are turned by a unit quaternion. -/
theorem exists_toSpinor_eq (x : Y) : ∃ r : unitary ℍ[ℝ],
    (r : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -(imQ (direction he u x) * r) ∧
      ∀ Φ : Y → ℍ[ℝ], toSpinor he hu h0 Φ x = Φ x * r :=
  ⟨_, hopfLift_mul ((sliceCover he hu h0).mem_source_first x), fun _ => rfl⟩

theorem bijective_toSpinor : Function.Bijective (toSpinor he hu h0) := by
  choose r hr using exists_toSpinor_eq he hu h0
  refine ⟨fun Φ Ψ h => funext fun y => ?_, fun f => ⟨fun y => f y * star (r y : ℍ[ℝ]), ?_⟩⟩
  · have h1 := congrFun h y
    rw [(hr y).2, (hr y).2] at h1
    exact (Unitary.mulRight ℝ (r y)).injective h1
  · funext y
    rw [(hr y).2, mul_assoc, Unitary.star_mul_self_of_mem (r y).2, mul_one]

theorem norm_toSpinor : ‖toSpinor he hu h0 Φ x‖ = ‖Φ x‖ := CStarRing.norm_mul_coe_unitary _ _

/-- **The complex structure.** -/
theorem phase_toSpinor (z : ℂ) : phase z (toSpinor he hu h0 Φ x) =
    toSpinor he hu h0 (fun x => spinorSMul (direction he u x) z (Φ x)) x := by
  obtain ⟨r, hr, h⟩ := exists_toSpinor_eq he hu h0 x
  rw [h, h, phase_eq, phase_apply, spinorSMul, mul_assoc, hr, mul_neg, smul_neg, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, ← sub_eq_add_neg,
    Quaternion.coe_mul_eq_smul, mul_smul_comm]

/-- **Smooth spinors** are smooth sections. -/
theorem isSmooth_toSpinor :
    (sliceSpinors he hu h0).toMetricBundle.IsSmooth (toSpinor he hu h0 Φ) ↔
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ := by
  have h2 : ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] => q.1 * q.2 := contDiff_fst.mul contDiff_snd
  refine ⟨fun h y => ?_, fun h => (sliceSpinors he hu h0).isSmooth_glue
    (fun k l x _ _ => mul_lift_mul he k l (Φ x)) fun k y hy =>
      (h2.comp_contMDiffAt ((h y).prodMk_space (contMDiffAt_lift hu h0 hy))).contMDiffWithinAt⟩
  obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source y
  have hm := ((sliceCover he hu h0).isOpen_source b).mem_nhds hb
  refine (h2.comp_contMDiffAt (((h b).contMDiffAt hm).prodMk_space
    (starQuaternionCLM.contMDiff.contMDiffAt.comp y
      (contMDiffAt_lift hu h0 hb)))).congr_of_eventuallyEq ?_
  filter_upwards [hm] with z hz
  refine Eq.trans ?_ (congrArg (· * star (lift he u b z : ℍ[ℝ])) (read_toSpinor he hu h0 hz).symm)
  rw [mul_assoc, Unitary.mul_star_self_of_mem (lift he u b z).2, mul_one]

private theorem read_toSpinor_eventuallyEq {b : Bool} (hb : x ∈ (sliceCover he hu h0).source b) :
    (sliceSpinors he hu h0).toMetricBundle.read b (toSpinor he hu h0 Φ) =ᶠ[𝓝 x]
      fun y => Φ y * lift he u b y := by
  filter_upwards [((sliceCover he hu h0).isOpen_source b).mem_nhds hb] with z hz
  exact read_toSpinor he hu h0 hz

variable (hΦ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) Φ x)
include hΦ

theorem isDiffAt_toSpinor :
    (sliceSpinors he hu h0).toMetricBundle.IsDiffAt (toSpinor he hu h0 Φ) x := by
  obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source x
  exact (MetricBundle.isDiffAt_iff hb).2
    ((hΦ.mul ((contMDiffAt_lift hu h0 hb).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (read_toSpinor_eventuallyEq he hu h0 hb))

/-- **The covariant derivatives** of a spinor. -/
theorem deriv_toSpinor (i : Fin 3) :
    (sliceSpinors he hu h0).toMetricBundle.deriv i (toSpinor he hu h0 Φ) x =
      toSpinor he hu h0 (fun x => spinorDeriv he u x 0 (Φ x) (frameDeriv e · Φ x) i) x := by
  obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source x
  set F := (sliceSpinors he hu h0).toMetricBundle
  have h1 := read_toSpinor_eventuallyEq he hu h0 (Φ := Φ) hb
  apply (F.turn b x).injective
  refine (MetricBundle.turn_deriv hb (isDiffAt_toSpinor he hu h0 hΦ) i).trans (Eq.trans
    (congrArg₂ (· + ·) (frameDeriv_congr (e := e) h1 i)
      (congrArg (liftPotential he u b x (e i x)) h1.self_of_nhds))
        (Eq.trans ?_ (read_toSpinor he hu h0 hb).symm))
  rw [frameDeriv_fun_mul e i hΦ ((contMDiffAt_lift hu h0 hb).mdifferentiableAt (by simp)),
    frameDeriv_lift hu h0 hb, liftPotential_apply, spinorDeriv, baseConnection]
  simp only [Pi.zero_apply, zero_div, zero_smul, sub_zero, add_mul, sub_mul, mul_add, mul_smul_comm,
    smul_mul_assoc, mul_assoc]
  module

end FurtherProofs.MonopoleKnot
