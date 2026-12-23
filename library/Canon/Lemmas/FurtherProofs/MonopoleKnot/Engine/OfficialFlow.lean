/-
The Seiberg-Witten equations on a cylinder over a framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialPath

/-!
# The Seiberg-Witten equations on a cylinder

A path of configurations on a framed three-manifold solves the Seiberg-Witten equations on the
cylinder if it follows the gradient of the Chern-Simons-Dirac functional.  If the one-form on the
cylinder has a component in the direction of the line, the path also moves by the infinitesimal
gauge transformation of this component.

## Main results

* `FurtherProofs.MonopoleKnot.equation_toPath`: the equations.
* `FurtherProofs.MonopoleKnot.gauge_toPath`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open MonopoleFloer (gradient gaugeField starCurvature)
open SeibergWitten (imQ direction spinorSMul spinorDeriv)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0) {x : Y}

/-- The square of a spinor. -/
theorem spinorSquare_toSpinor {Φ : Y → ℍ[ℝ]} (k : Fin 3) :
    spinorSquare (toSpinor he hu h0 Φ x) k =
      -(SeibergWitten.quadratic (direction he u x) (Φ x) (Pi.single k 1)).im := by
  obtain ⟨r, hr, h⟩ := exists_toSpinor_eq he hu h0 x
  set n := direction he u x
  set N := imQ n
  have h1 : Φ x * r * (Complex.I : ℍ[ℝ]) * star (Φ x * r) = -(Φ x * N * star (Φ x)) := by
    rw [star_mul, mul_assoc (Φ x), hr, mul_neg, neg_mul, mul_assoc, mul_assoc N, ← mul_assoc _ _
      (star (Φ x)), Unitary.mul_star_self_of_mem r.2, one_mul, ← mul_assoc]
  rw [h, SeibergWitten.im_quadratic_eq_cliffordCLM]
  simp only [spinorSquare, h1, SeibergWitten.cliffordCLM_apply, Quaternion.inner_def]
  have h2 (v : Fin 3 → ℝ) : (imQ v).re = 0 ∧ (imQ v).imI = v 0 ∧
    (imQ v).imJ = v 1 ∧ (imQ v).imK = v 2 := ⟨rfl, rfl, rfl, rfl⟩
  fin_cases k <;> simp [N, h2] <;> ring

/-- The trivial bundle over a cylinder. -/
theorem cylinder_trivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} (T : MetricFrame I N n) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (MetricBundle.trivial T V).cylinder = MetricBundle.trivial T.cylinder V := by
  have h : (MetricBundle.trivial T V).cylinder.form = (MetricBundle.trivial T.cylinder V).form :=
    funext fun k => funext fun i => Fin.cases rfl (fun _ => rfl) i
  exact (MetricBundle.mk.injEq ..).mpr ⟨rfl, h⟩

private theorem clifford_single_succ (k : Fin 3) (q : ℍ[ℝ]) :
    clifford (EuclideanSpace.single k.succ 1) q = -SeibergWitten.clifford (Pi.single k 1) q := by
  have h1 (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧
    (toQuaternion v).imI = v 1 ∧ (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 :=
      ⟨rfl, rfl, rfl, rfl⟩
  have h2 (v : Fin 3 → ℝ) : (imQ v).re = 0 ∧ (imQ v).imI = v 0 ∧
    (imQ v).imJ = v 1 ∧ (imQ v).imK = v 2 := ⟨rfl, rfl, rfl, rfl⟩
  have h3 : star (toQuaternion (EuclideanSpace.single k.succ 1)) =
      -imQ (Pi.single k 1) := by
    ext <;> fin_cases k <;> simp [h1, h2]
  rw [clifford_apply, h3, neg_mul]
  rfl

variable {p : ℝ × Y} {c : ℝ → Y → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  (hz : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
    fun p : ℝ × Y => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2))
include hz

private theorem isDiffAt_form (p : ℝ × Y) :
    (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame ℝ).cylinder.forms.IsDiffAt
      (fun q => (toPath he hu h0 c z q).fst) p := by
  rw [cylinder_trivial]
  exact (MetricBundle.isDiffAt_prod.1 (((isSmooth_toPath he hu h0).2 hz).isDiffAt p)).1

/-- The curvature in the direction of the line. -/
theorem curvature_toPath_zero (k : Fin 3) :
    (cylinderSpinors he hu h0).curvature (fun q => (toPath he hu h0 c z q).fst) 0 k.succ p =
      deriv (fun t => (z t).1 p.2 k) p.1 / 2 - frameDeriv e k (c p.1) p.2 := by
  rw [SpincBundle.curvature, lineCurvature_cylinderSpinors_zero, ← cylinder_trivial,
    MetricBundle.extDeriv_cylinder_zero (isDiffAt_form he hu h0 hz p), zero_add,
    MetricBundle.deriv_trivial, ← deriv_div_const]
  rfl

/-- The curvature on the slices. -/
theorem curvature_toPath_succ (k : Fin 3) :
    (cylinderSpinors he hu h0).curvature (fun q => (toPath he hu h0 c z q).fst) (k + 1).succ
      (k + 2).succ p = starCurvature he u (z p.1).1 p.2 k / 2 := by
  have h := (MetricBundle.isDiffAt_forms_cylinder (isDiffAt_form he hu h0 hz p)).2.slice
  rw [SpincBundle.curvature, lineCurvature_cylinderSpinors_succ, ← cylinder_trivial,
    MetricBundle.extDeriv_cylinder_succ (isDiffAt_form he hu h0 hz p),
    extDeriv_sliceCover he hu h0 h, MetricBundle.deriv_trivial, MetricBundle.deriv_trivial]
  have h1 (j : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (z p.1).1 y j) p.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] => q.2.1 j := by fun_prop
    exact ((h2.comp_contMDiff hz).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have h2 (i j : Fin 3) : frameDeriv e i (fun y => (z p.1).1 y j / 2) p.2 =
      frameDeriv e i (fun y => (z p.1).1 y j) p.2 / 2 := by
    simp only [div_eq_inv_mul]
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℝ (2 : ℝ)⁻¹) (h1 j)
  refine (congrArg (_ + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (h2 (k + 1) (k + 2))
    (h2 (k + 2) (k + 1))) (Finset.sum_congr rfl fun m _ => rfl :
      _ = ∑ m, structureFunction he (k + 1) (k + 2) m p.2 * ((z p.1).1 p.2 m / 2)))).trans ?_
  simp only [starCurvature, SeibergWitten.curvature, Pi.zero_apply, frameDeriv_fun_const,
    Fin.sum_univ_three]
  ring

private theorem dirac_toPath :
    (cylinderSpinors he hu h0).dirac (fun q => (toPath he hu h0 c z q).fst)
      (fun q => (toPath he hu h0 c z q).snd) p =
        toSpinor he hu h0 (fun y => deriv (fun t => (z t).2 y) p.1 +
          MonopoleFloer.diracOperator he u (z p.1).1 (z p.1).2 y +
            c p.1 y • spinorSMul (direction he u y) Complex.I ((z p.1).2 y)) p.2 := by
  obtain ⟨r, hr, h⟩ := exists_toSpinor_eq he hu h0 p.2
  have h1 : (cylinderSpinors he hu h0).plus.IsDiffAt (fun q => (toPath he hu h0 c z q).snd) p :=
    (MetricBundle.isDiffAt_prod.1 (((isSmooth_toPath he hu h0).2 hz).isDiffAt p)).2
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => (z p.1).2 p.2 :=
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz
  have h2 : (cylinderSpinors he hu h0).plus.deriv 0 (fun q => (toPath he hu h0 c z q).snd) p =
      deriv (fun t => (z t).2 p.2) p.1 * r := by
    refine (MetricBundle.cylinder_deriv_zero h1).trans ?_
    have h3 : DifferentiableAt ℝ (fun t => (z t).2 p.2) p.1 :=
      ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) p.1
    refine (congrArg (fun f => deriv f p.1) (funext fun t => h (z t).2)).trans ?_
    exact deriv_mul_const h3 _
  have h3 (i : Fin 3) : (cylinderSpinors he hu h0).plus.deriv i.succ
      (fun q => (toPath he hu h0 c z q).snd) p = spinorDeriv he u p.2 0
        ((z p.1).2 p.2) (frameDeriv e · (z p.1).2 p.2) i * r :=
    (MetricBundle.cylinder_deriv_succ h1 i).trans ((deriv_toSpinor he hu h0
      ((hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) i).trans (h _))
  have h4 : phase Complex.I (toPath he hu h0 c z p).snd =
      spinorSMul (direction he u p.2) Complex.I ((z p.1).2 p.2) * r :=
    (phase_toSpinor he hu h0 Complex.I).trans (h _)
  rw [SpincBundle.dirac, Fin.sum_univ_succ, clifford_single_zero]
  simp only [SpincBundle.covariant, h2, h3, h4, clifford_single_succ]
  have h5 (i : Fin 3) : spinorDeriv he u p.2 ((z p.1).1 p.2) ((z p.1).2 p.2)
      (frameDeriv e · (z p.1).2 p.2) i = spinorDeriv he u p.2 0
        ((z p.1).2 p.2) (frameDeriv e · (z p.1).2 p.2) i + ((z p.1).1 p.2 i / 2) •
          spinorSMul (direction he u p.2) Complex.I ((z p.1).2 p.2) := by
    simp [spinorDeriv, spinorSMul, sub_eq_add_neg]
  refine Eq.trans ?_ (h _).symm
  simp only [MonopoleFloer.diracOperator, SeibergWitten.dirac, h5, add_mul, neg_mul, Finset.sum_mul,
    Finset.sum_neg_distrib, SeibergWitten.clifford, mul_assoc, smul_mul_assoc]
  rw [add_assoc, add_comm (_ • _) (-_), ← add_assoc]
  rfl

/-- **The Seiberg-Witten equations on a cylinder** are the equations of the gradient flow, up to an
infinitesimal gauge transformation. -/
theorem equation_toPath :
    (cylinderSpinors he hu h0).equation (toPath he hu h0 c z) = toPath he hu h0 0 fun t =>
      (fun y i => deriv (fun t => (z t).1 y i) t, fun y => deriv (fun t => (z t).2 y) t) +
        gradient he u 0 (z t) + orbitDirection he u (z t) (c t) := by
  funext p
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · refine Fin.cases rfl (fun k => ?_) i
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (curvature_toPath_zero he hu h0 hz k)
      (curvature_toPath_succ he hu h0 hz k)) (spinorSquare_toSpinor he hu h0 k)).trans ?_
    have h (a b c d : ℝ) : a / 2 - b + c / 2 + -d = (a + (c - 2 * d + 0) + -2 * b) / 2 := by ring
    exact h _ _ _ _
  · refine (dirac_toPath he hu h0 hz).trans (congrArg (fun Φ => toSpinor he hu h0 Φ p.2)
      (funext fun y => congrArg (_ + · + _) (add_zero _).symm))

omit hz in
/-- **Gauge transformations on a cylinder** are paths of gauge transformations. -/
theorem gauge_toPath {g : ℝ × Y → ℂ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) :
    gauge (sliceCover he hu h0).toMetricFrame.cylinder g (toPath he hu h0 c z) =
      toPath he hu h0 (fun t y => c t y - ((g (t, y))⁻¹ * deriv (fun t => g (t, y)) t).im)
        fun t => gaugeField he u (fun y => g (t, y)) (z t) := by
  funext p
  have hg1 := (hg p).mdifferentiableAt (by simp)
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · refine Fin.cases ?_ (fun k => ?_) i
    · refine congrArg (fun w => c p.1 p.2 - ((g p)⁻¹ * w).im) ?_
      exact frameDeriv_cylinderFrame_zero hg1
    · refine (congrArg (fun w => (z p.1).1 p.2 k / 2 - ((g p)⁻¹ * w).im)
        (frameDeriv_cylinderFrame_succ hg1 k)).trans ?_
      have h (a b : ℝ) : a / 2 - b = (a - 2 * b) / 2 := by ring
      exact h _ _
  · exact phase_toSpinor he hu h0 (g p)

end FurtherProofs.MonopoleKnot
