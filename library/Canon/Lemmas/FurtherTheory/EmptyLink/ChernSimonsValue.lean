/-
The Chern-Simons functional of singular connections for the empty link.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.InstantonFloer.KillingForm

/-!
# The Chern-Simons functional for the empty link

On smooth connections over a closed framed three-manifold the functional of singular connections is
`-16 π²` times the difference of the functional of the trivial bundle, which is made with the trace
of two-by-two matrices and divided by `8 π²`.

## Main result

* `FurtherTheory.EmptyLink.chernSimonsIntegral_eq`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory Manifold InstantonFloer.Closed FarTopology.InstantonClosed
open InstantonFloer (chernSimonsIntegral formPairing weakDerivatives)

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace FurtherTheory.EmptyLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {B₀ B c : Form M}

/-- The pairing with the Killing form is eight times the product of quaternions. -/
theorem formPairing_eq_l2Inner (f : Form M) (hc : ∀ a x, (c a x).re = 0) :
    formPairing e.toFun f c = 8 * l2Inner e f c := by
  rw [formPairing, l2Inner, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [SingularInstanton.killingForm_quaternion, Quaternion.inner_def]
  simp [Quaternion.re_mul, hc a x]

variable [T2Space M] [CompactSpace M]

/-- The curvature with weak derivatives is that of a smooth connection. -/
theorem starCurvature_weakDerivatives (hB : IsConnection B) (i : Fin 3) :
    InstantonFloer.starCurvature e.isFrame B (weakDerivatives e.isFrame B) i
      =ᵐ[frameVolume e.toFun] starCurvature e B i := by
  have hd : ∀ a b, IsWeakFrameDeriv e.isFrame a (B b) (e.deriv a (B b)) := fun a b =>
    isWeakFrameDeriv_frameDeriv e.isFrame a ((hB b).1.of_le (by simp))
  have h : ∀ a b, weakDerivatives e.isFrame B a b =ᵐ[frameVolume e.toFun] e.deriv a (B b) :=
    fun a b => IsWeakFrameDeriv.ae_eq
      (by rw [weakDerivatives, dif_pos ⟨_, hd a b⟩]; exact Exists.choose_spec _) (hd a b)
  filter_upwards [h (i + 1) (i + 2), h (i + 2) (i + 1)] with x h1 h2
  rw [InstantonFloer.starCurvature, h1, h2]
  rfl

/-- **The functional for the empty link** on smooth connections. -/
theorem chernSimonsIntegral_eq (hB₀ : IsConnection B₀) (hB : IsConnection B) :
    chernSimonsIntegral e.isFrame B₀ B =
      -(16 * Real.pi ^ 2) * (chernSimons e B - chernSimons e B₀) := by
  have hc : IsConnection (B - B₀) := fun a =>
    ⟨(hB a).1.sub (hB₀ a).1, fun x => by simp [(hB a).2 x, (hB₀ a).2 x]⟩
  have hs : IsSmoothPath fun t : ℝ => B₀ + t • (B - B₀) := fun a =>
    ((hB₀ a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hc a).1.comp contMDiff_snd))
  have hv : ∀ t, formVelocity (fun s : ℝ => B₀ + s • (B - B₀)) t = B - B₀ := fun t =>
    funext fun a => funext fun x =>
      ((((hasDerivAt_id t).smul_const ((B - B₀) a x)).const_add (B₀ a x)).congr_deriv
        (one_smul ℝ _)).deriv
  have hl : ∀ t : ℝ, IsConnection (B₀ + t • (B - B₀)) := fun t => hB₀.add (hc.smul t)
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => chernSimons e (B₀ + s • (B - B₀)))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (starCurvature e (B₀ + t • (B - B₀))) (B - B₀)) t :=
    fun t => by
      have h := hasDerivAt_chernSimons e hs hl t
      rwa [hv] at h
  have h2 : ∀ t : ℝ, formPairing e.toFun (InstantonFloer.starCurvature e.isFrame
      (B₀ + t • (B - B₀)) (weakDerivatives e.isFrame (B₀ + t • (B - B₀)))) (B - B₀) =
        -(16 * Real.pi ^ 2) * (-(1 / (2 * Real.pi ^ 2)) *
          l2Inner e (starCurvature e (B₀ + t • (B - B₀))) (B - B₀)) := fun t => by
    rw [formPairing_eq_l2Inner _ fun a => (hc a).2, l2Inner, l2Inner, integral_congr_ae (g :=
      fun x => ∑ a, ⟪starCurvature e (B₀ + t • (B - B₀)) a x, (B - B₀) a x⟫)]
    · field_simp
      ring
    · filter_upwards [ae_all_iff.2 fun i => starCurvature_weakDerivatives (hl t) i] with x hx
      simp only [hx]
  have h3 : Continuous fun t : ℝ =>
      l2Inner e (starCurvature e (B₀ + t • (B - B₀))) (B - B₀) := by
    have := isLocallyFiniteMeasure_frameVolume e.isFrame
    have h := continuous_parametric_integral_of_continuous (μ := frameVolume e.toFun)
      (f := fun (t : ℝ) x => ∑ a, ⟪starCurvature e (B₀ + t • (B - B₀)) a x, (B - B₀) a x⟫)
      (continuous_finsetSum _ fun a _ => (isSmoothPath_starCurvature e hs a).continuous.inner
        ((hc a).1.continuous.comp continuous_snd)) (isCompact_univ (X := M))
    rwa [Measure.restrict_univ] at h
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    ((continuous_const.mul h3).intervalIntegrable 0 1)
  rw [chernSimonsIntegral]
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, h4, one_smul, zero_smul, add_zero, add_sub_cancel]

end FurtherTheory.EmptyLink

end
