/-
The gauge fixing row of the linearised operator at the trivial connection is not onto.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.Manifold.Divergence.Frame

/-!
# The linearised operator of the constant trajectory at the trivial connection

On a non-empty closed 3-manifold the whole linearised operator of the constant trajectory at the
trivial connection, gauge fixing included, is onto for no perturbation: the mean of the function
component of an image has a decaying primitive, so it integrates to zero over time, while the mean
of a bump in time does not.  So transversality of trajectories, which asks only the 1-form row to
be onto, is weaker than surjectivity of the whole operator.

* `GaugeAnalysis.InstantonClosed.integral_inner_covAdjoint_zero`: the divergence of a 1-form has mean
  zero.
* `GaugeAnalysis.InstantonClosed.not_surjOn_linearizedOperator_trivial`: the failure of surjectivity.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace GaugeAnalysis.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- On a closed manifold `d_0^* b` is orthogonal to the constant functions. -/
theorem integral_inner_covAdjoint_zero {b : Form M}
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) (q : ℍ[ℝ]) :
    ∫ x, ⟪covAdjoint e 0 b x, q⟫ ∂Manifold.frameVolume e.toFun = 0 := by
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => by simp⟩
  have hd : ∀ (p : ℍ[ℝ]) a x, e.deriv a (fun _ : M => p) x = 0 := fun p a x => by
    simp [OrientedFrame.deriv, Manifold.frameDeriv]
    rfl
  have h := integral_inner_extendedHessian (e := e) (0 : Form M) h0 (0, b) (fun _ => q, 0)
    contMDiff_const hb contMDiff_const (fun _ => contMDiff_const)
  have hzero : extendedHessian e (0 : Form M) ((fun _ => q, 0) : Pair M) = 0 := by
    have hd0 : ∀ a x, e.deriv a (0 : M → ℍ[ℝ]) x = 0 := hd 0
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint, hd0, Ring.lie_def]
    · simp [extendedHessian, covDeriv, starCovCurl, hd, hd0, Ring.lie_def]
  rw [hzero] at h
  simpa [pairInner, extendedHessian] using h

/-- **Gauge fixing obstructs surjectivity.**  On a non-empty closed manifold the linearised
operator of the constant trajectory at the trivial connection is onto the decaying sections for no
perturbation. -/
theorem not_surjOn_linearizedOperator_trivial [Nonempty M] (P : PerturbationFamily e)
    (π : P.Element) :
    ¬ SurjOn (linearizedOperator P π fun _ => (0 : Form M)) (sections e) (sections e) := by
  intro hS
  set μ := Manifold.frameVolume e.toFun
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  let q : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let w : PairPath M := fun t => (fun _ => φ t • q, 0)
  have hw : w ∈ sections e := by
    refine mem_sections_of_eq_zero (R := 2) ⟨⟨?_, fun a => contMDiff_const⟩, fun t x =>
      ⟨mul_zero (φ t), fun a => by simp [w]⟩⟩ fun t ht => ?_
    · exact ((φ.contDiff.smul contDiff_const).contMDiff).comp contMDiff_fst
    · have : φ t = 0 := φ.zero_of_le_dist (by simpa [Real.dist_eq] using ht.le)
      ext <;> simp [w, this]
  obtain ⟨u, hu, huw⟩ := hS hw
  set γ : ℝ → M → ℍ[ℝ] := fun t => (u t).1
  have hγ : IsSmoothFamily γ := hu.1
  have hb : ∀ t a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((u t).2 a) := fun t a =>
    contMDiff_slice (F := fun t => (u t).2 a) (hu.2.1 a) t
  -- the equation of the gauge fixing row
  have heq : ∀ t x, deriv (fun s => γ s x) t = φ t • q + covAdjoint e 0 (u t).2 x := fun t x => by
    have h := congrFun (congrArg Prod.fst (congrFun huw t)) x
    simp [linearizedOperator, timeDeriv, hessian, extendedHessian, w] at h
    rw [← h]
    simp [γ]
  set G : ℝ → ℝ := fun t => ∫ x, ⟪γ t x, q⟫ ∂μ
  have hcont : ∀ t, Continuous (γ t) := fun t => (contMDiff_slice hγ t).continuous
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set V : ℝ := μ.real univ
  have hG : ∀ t, HasDerivAt G (φ t * V) t := fun t => by
    have hd := hasDerivAt_integral_family e (f := fun t x => ⟪γ t x, q⟫)
      (f' := fun t x => ⟪deriv (fun s => γ s x) t, q⟫) (fun t => (hcont t).inner continuous_const)
      ((contMDiff_timeDeriv hγ).continuous.inner continuous_const) (fun t x => by
        have := ((contDiff_time hγ x).differentiable (by simp) t).hasDerivAt.inner ℝ
          (hasDerivAt_const t q)
        simpa using this) t
    refine hd.congr_deriv ?_
    have hA := integral_inner_covAdjoint_zero (e := e) (hb t) q
    have hc : Continuous fun x => ⟪covAdjoint e 0 (u t).2 x, q⟫ := by
      have h1 : ∀ x, covAdjoint e 0 (u t).2 x = deriv (fun s => γ s x) t - φ t • q := fun x => by
        rw [heq t x, add_sub_cancel_left]
      simp only [h1]
      exact (((contMDiff_slice (contMDiff_timeDeriv hγ) t).continuous).sub
        continuous_const).inner continuous_const
    simp only [heq, inner_add_left]
    rw [integral_add (hint continuous_const) (hint hc), hA, integral_const]
    simp only [V, μ, real_inner_smul_left, smul_eq_mul, add_zero]
    rw [show ⟪q, q⟫ = (1 : ℝ) by rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]; simp [q]]
    ring
  -- the primitive decays at both ends
  obtain ⟨δ, hδ, hs⟩ := hu.2.2.2
  obtain ⟨C, hC⟩ := hs 0 []
  have hbound : ∀ t, |G t| ≤ V * (C * Real.exp (-δ * |t|) * ‖q‖) := fun t => by
    rw [mul_comm V, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa [OrientedFrame.iteratedDeriv, γ] using (hC t (mem_univ t) x).1) (norm_nonneg q))
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop → Tendsto G l (𝓝 0) := fun hl => by
    refine squeeze_zero_norm hbound ?_
    have := ((Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul
      C).mul_const ‖q‖ |>.const_mul V
    simpa using this
  have hφi : Integrable fun t => φ t * V :=
    (φ.continuous.mul continuous_const).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have hzero : ∫ t, φ t * V = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hG hφi (hlim tendsto_abs_atBot_atTop)
      (hlim tendsto_abs_atTop_atTop)
  have hV : 0 < V := ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne'
    (measure_ne_top μ univ)
  rw [integral_mul_const] at hzero
  exact (mul_pos φ.integral_pos hV).ne' hzero

end GaugeAnalysis.InstantonClosed
