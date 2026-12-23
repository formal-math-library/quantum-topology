/-
Gauge transformations which fix the connection that is flat near a circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatConnection

/-!
# Stabilisers near a circle of latitude

The first imaginary unit is a parallel section of the bundle of quaternion algebras of a complex
line.  It is so for the connection on the projective plane which is flat near a circle of latitude.
So the gauge transformations which fix this connection near a parallel circle extend to the plane.

## Main results

* `FurtherProofs.InstantonKnot.defect_latitudeConnection`: the parallel section.
* `FurtherProofs.InstantonKnot.IsFrozen.exists_gaugeTransform_eq_self`: the extension.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T)

namespace LineBundle

theorem turn_ofPair_I (k : T.Index) (x : M) :
    L.toQuaternionBundle.turn k x (ofPair Complex.I 0) = ofPair Complex.I 0 := by
  refine (lineTurn_apply _ _).trans ?_
  ext <;> simp

/-- The first imaginary unit is a smooth section. -/
theorem isSmooth_ofPair_I : L.toQuaternionBundle.IsSmooth fun _ => ofPair Complex.I 0 := fun k =>
  (contMDiffOn_const (c := ofPair Complex.I 0)).congr fun x _ => L.turn_ofPair_I k x

/-- **The first imaginary unit is parallel.** -/
theorem deriv_ofPair_I (i : Fin n) (x : M) :
    L.toQuaternionBundle.deriv i (fun _ => ofPair Complex.I 0) x = 0 := by
  have h1 : L.toQuaternionBundle.read (T.index x) (fun _ => ofPair Complex.I 0) =
      fun _ => ofPair Complex.I 0 := funext fun x => L.turn_ofPair_I _ x
  have h2 : L.toQuaternionBundle.form (T.index x) i x (ofPair Complex.I 0) = 0 := by
    show L.rate (T.index x) i x • timesJ (Complex.I * partJ (ofPair Complex.I 0)) = 0
    have h3 : partJ (ofPair Complex.I 0) = 0 := by apply Complex.ext <;> rfl
    rw [h3, mul_zero, map_zero, smul_zero]
  rw [MetricBundle.deriv, h1, frameDeriv_fun_const, h2, add_zero, map_zero]

end LineBundle

/-- A one-form which commutes with a constant quaternion in a gauge commutes with it. -/
theorem QuaternionBundle.ofGauge_mul_eq [CompleteSpace E] (F : QuaternionBundle T) (k : T.Index)
    (C : Set M) {g : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {p : ℍ[ℝ]} (hp : ∀ x, F.turn k x p = p)
    (hg : ∀ x i, g x i * p = p * g x i) (x : M) (i : Fin n) :
    F.forms.ofGauge k C g x i * p = p * F.forms.ofGauge k C g x i := by
  by_cases hx : x ∈ C
  · have h1 : F.forms.ofGauge k C g x i = (F.turn k x).symm (∑ j, T.turn k x j i • g x j) := by
      rw [MetricBundle.ofGauge, indicator_of_mem hx]
      rfl
    refine (F.turn k x).injective ?_
    rw [h1, F.turn_mul, F.turn_mul, hp, LinearIsometryEquiv.apply_symm_apply, Finset.sum_mul,
      Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, hg]
  · rw [F.forms.ofGauge_of_notMem k g hx]
    simp

end General

variable {t R : ℝ} {G : latitudeFrame.Stretch}

/-- **The first imaginary unit is parallel** for the connection which is flat near the circle. -/
theorem defect_latitudeConnection : (latitudeBundle.stretch G).defect (latitudeConnection G t R)
    (latitudeConnection G t R) (fun _ => ofPair Complex.I 0) = 0 := by
  refine funext fun x => PiLp.ext fun i => ?_
  have h1 := (latitudeBundle.stretch G).ofGauge_mul_eq none (latitudeTube t R)
    (g := fun x => tubeForm t R (latitudeCoord t x)) (p := ofPair Complex.I 0)
    (fun x => (latitudeCover.line (by simp)).turn_ofPair_I none x) (fun y j => ?_) x i
  · have h2 : (latitudeBundle.stretch G).deriv i (fun _ => ofPair Complex.I 0) x = 0 := by
      refine (MetricBundle.deriv_stretch G latitudeBundle.toMetricBundle i _ x).trans
        (Finset.sum_eq_zero fun j _ => ?_)
      rw [(latitudeCover.line (by simp)).deriv_ofPair_I, smul_zero]
    rw [QuaternionBundle.defect_apply, h2, zero_add]
    exact sub_eq_zero.2 h1
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, tubeForm t R (latitudeCoord t y) j = r • ofPair Complex.I 0 :=
      ⟨_, rfl⟩
    rw [hr, smul_mul_assoc, mul_smul_comm]

variable (U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R))
  (hU : U.gauge = (none : latitudeCover.Index)) (hU' : U.map = latitudeMap t)

include hU hU'

/-- **Gauge transformations which fix the connection near a parallel circle** extend to the
plane. -/
theorem IsFrozen.exists_gaugeTransform_eq_self (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1)
    (hR : R ∈ Ioo 0 (1 / 32)) {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ ≤ R / 2)
    {O : Set ProjectivePlane} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hvO : ∀ s, U.map (v.1 + s, v.2) ∈ O) {w : ProjectivePlane → ℍ[ℝ]}
    (hw : ∀ x ∈ O, (latitudeBundle.stretch G).IsSmoothAt w x) (hw1 : ∀ x ∈ O, ‖w x‖ = 1)
    (hBw : ∀ x ∈ O, (latitudeBundle.stretch G).gaugeTransform w (latitudeConnection G t R) x =
      latitudeConnection G t R x) : ∃ g ∈ (latitudeBundle.stretch G).gaugeGroup, EqOn g w O ∧
        (latitudeBundle.stretch G).gaugeTransform g (latitudeConnection G t R) =
          latitudeConnection G t R := by
  refine U.exists_gaugeTransform_eq_self (ξ := fun _ => ofPair Complex.I 0) (Real.sqrt_nonneg _)
    Real.pi_pos.le (v := v) ⟨by linarith [norm_nonneg v.2], by linarith [hR.1]⟩
    (isConnection_latitudeConnection ht hR) (latitudeCover.line (by simp)).isSmooth_ofPair_I
    (fun _ => ?_) (fun _ => rfl) defect_latitudeConnection ?_ hO hOc hvO hw hw1 hBw
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simp
  · have h1 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (mul_lt_of_lt_one_right Real.pi_pos ht.2)
    rw [hG.holonomy_eq U hU hU' ht hR hv]
    exact fun h => h1.ne' (neg_eq_zero.1 (congrArg QuaternionAlgebra.imI h))

end FurtherProofs.InstantonKnot
