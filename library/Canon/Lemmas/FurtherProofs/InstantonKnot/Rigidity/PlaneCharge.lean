/-
The charge of the odd bundle on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.StretchedCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.PlaneVolume

/-!
# The charge of the odd bundle

The density of the charge of the standard connection of the odd bundle on the projective plane is
one, so its charge is the volume of the plane.  It is the same for all connections and all
Riemannian metrics.

## Main results

* `FurtherProofs.InstantonKnot.integral_chargeDensity_latitudeBundle`: the charge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The curvature of the standard connection in a gauge. -/
private theorem curvature_latitudeBundle {k : latitudeFrame.Index} (x : latitudeFrame.piece k)
    (i j : Fin 4) : PropertyP.curvature (latitudeFrame.isLocalFrameOn_gaugeFrame k)
      (latitudeBundle.localForm k 0) i j x =
        (kaehlerMatrix i j : ℝ) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  refine sub_eq_zero.1 (QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, latitudeBundle.re_curvature_localForm_zero x i j, Quaternion.re_smul]
    simp
  · have h1 : Complex.im (inner ℂ (planeBasis.vec i) (planeBasis.vec j)) = kaehlerMatrix i j := by
      fin_cases i <;> fin_cases j <;>
        simp [planeBasis, kaehlerMatrix, EuclideanSpace.inner_single_left]
    have h2 : ⁅((Complex.I : ℂ) : ℍ[ℝ]), v⁆ = (2 : ℝ) • timesJ (Complex.I * partJ v) := by
      ext <;> simp [Ring.lie_def, timesJ, partJ] <;> ring
    have h3 (p q : ℍ[ℝ]) (r : ℝ) : ⁅p - r • q, v⁆ = ⁅p, v⁆ - r • ⁅q, v⁆ := by
      simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    have h4 := ProjectiveCover.gaugeCurvature_line (C := latitudeCover) (hE := by simp) (k := k)
      (x := (x : ProjectivePlane)) x.2 i j
    rw [h3, latitudeBundle.lie_curvature_localForm_zero x i j v,
      LineBundle.gaugeCurvature_toQuaternionBundle x.2, h4, h1, h2, smul_smul, mul_comm, sub_self]

/-- **The density of the charge** of the standard connection of the odd bundle. -/
theorem chargeDensity_latitudeBundle (x : ProjectivePlane) :
    latitudeBundle.chargeDensity 0 x = 1 := by
  let y : latitudeFrame.piece (latitudeFrame.index x) := ⟨x, latitudeFrame.mem_source_index x⟩
  have h := QuaternionBundle.chargeDensity_localForm (F := latitudeBundle)
    QuaternionBundle.isConnection_zero y
  rw [← h, PropertyP.chargeDensity]
  simp only [curvature_latitudeBundle, real_inner_smul_left, real_inner_smul_right,
    Quaternion.inner_self, Quaternion.normSq_def']
  simp [Fin.sum_univ_three, kaehlerMatrix]

/-- **The charge of the odd bundle.** -/
theorem integral_chargeDensity_latitudeBundle [MeasurableSpace ProjectivePlane]
    [BorelSpace ProjectivePlane] (G : latitudeFrame.Stretch)
    {A : ProjectivePlane → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hA : (latitudeBundle.stretch G).IsConnection A) :
    ∫ x, (latitudeBundle.stretch G).chargeDensity A x ∂(latitudeFrame.stretch G).volume =
      Real.pi ^ 2 / 2 := by
  have h0 : (latitudeBundle.stretch G).IsConnection 0 := QuaternionBundle.isConnection_zero
  have hi {B : ProjectivePlane → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
      (hB : (latitudeBundle.stretch G).IsConnection B) :
      Integrable ((latitudeBundle.stretch G).chargeDensity B) (latitudeFrame.stretch G).volume :=
    (QuaternionBundle.continuous_chargeDensity hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 := (QuaternionBundle.integral_chargeDensity_sub_eq_zero h0 hA
    (HasCompactSupport.of_compactSpace _)).2
  rw [integral_sub (hi hA) (hi h0), sub_eq_zero] at h1
  have h2 : (latitudeBundle.stretch G).chargeDensity 0 = fun x => (G.toFun x).det := by
    funext x
    have h3 : G.components (0 : ProjectivePlane → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) = 0 :=
      funext fun x => PiLp.ext fun i => by simp [G.components_apply]
    have h4 := latitudeBundle.chargeDensity_stretch G
      (MetricBundle.isSmooth_zero.isSmoothAt x)
    rwa [h3, chargeDensity_latitudeBundle, mul_one] at h4
  have hm : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
    G.continuous_det.measurable.inv.ennreal_ofReal
  rw [h1, h2, G.volume_stretch, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h3 (x : ProjectivePlane) :
      (ENNReal.ofReal (G.toFun x).det⁻¹).toReal • (G.toFun x).det = 1 := by
    rw [ENNReal.toReal_ofReal (inv_pos.2 (G.det_pos x)).le, smul_eq_mul,
      inv_mul_cancel₀ (G.det_pos x).ne']
  simp only [h3]
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, volume_latitudeFrame_univ,
    ENNReal.toReal_ofReal (by positivity)]

end FurtherProofs.InstantonKnot
