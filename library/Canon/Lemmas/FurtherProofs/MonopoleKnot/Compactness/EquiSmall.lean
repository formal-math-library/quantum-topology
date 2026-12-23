/-
Paths of monopole fields in Coulomb gauge do not concentrate.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Smallness
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SliceEnergy

/-!
# Paths of monopole fields do not concentrate

Paths of monopole fields on a slab, in Coulomb gauge, which form a Cauchy sequence in `L²` and whose
energy and speed do not concentrate at a time, are small in `L⁴` near each point, all at once.

## Main definition

* `FurtherProofs.MonopoleKnot.formCoeff`: the coefficients of order zero of the operator of Dirac
  type on one-forms.

## Main results

* `FurtherProofs.MonopoleKnot.sum_valueSymbol_slabField`: the values of that operator are given by
  the divergence, the velocity and the curvature of the path.
* `FurtherProofs.MonopoleKnot.isEquiSmall_slabField`: paths in Coulomb gauge do not concentrate.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Filter MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.InstantonKnot (valueSymbol isDiracSymbol_valueSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- The norm over a slab of a function whose norms over the slices are bounded. -/
private theorem eLpNorm_slab_le {V : Type*} [NormedAddCommGroup V] {f : ℝ × Y → V}
    (hf : Continuous f) {k : ℕ} (hk : k ≠ 0) {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ} (hh : Continuous h)
    (hle : ∀ t ∈ Icc a b, ∫ y, ‖f (t, y)‖ ^ k ∂frameVolume e ≤ h t) {ε : ℝ≥0}
    (hε : ∫ t in a..b, h t ≤ ε ^ k) :
    eLpNorm f k ((frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ)) ≤ ε := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hμ : (frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ) =
      (volume.restrict (Icc a b)).prod (frameVolume e) := by
    rw [frameVolume_cylinderFrame he, ← Measure.prod_restrict, Measure.restrict_univ]
  have hm : MemLp f k ((volume.restrict (Icc a b)).prod (frameVolume e)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Icc a b ×ˢ (univ : Set Y)) hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    rw [← hμ]
    exact (ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).2 (ae_of_all _ hC)
  rw [hμ, hm.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  have h1 : ∫ p, ‖f p‖ ^ k ∂(volume.restrict (Icc a b)).prod (frameVolume e) ≤ ε ^ k := by
    rw [integral_prod _ hm.integrable_norm_pow']
    refine le_trans ?_ hε
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_on (continuous_integral_frameVolume he
      (hf.norm.pow k)).continuousOn.integrableOn_Icc hh.continuousOn.integrableOn_Icc
        measurableSet_Icc hle
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h1 (by positivity))).trans_eq
    ?_
  rw [Real.pow_rpow_inv_natCast ε.coe_nonneg hk, ENNReal.ofReal_coe_nnreal]

variable {u : (x : Y) → TangentSpace (𝓡 3) x} {c : ℝ → Y → ℝ} {w : ℝ → MonopoleFloer.Field Y}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The velocity of a smooth path for a smooth connection is smooth. -/
theorem isSmoothFamily_gaugeVelocity (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (hw : IsSmoothFamily w) : IsSmoothFamily (gaugeVelocity he u c w) := by
  have hc2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2 / 2 :=
    (show ContDiff ℝ ∞ fun t : ℝ => t / 2 from contDiff_id.div_const 2).comp_contMDiff hc
  have h1 (k : Fin 3) := contMDiff_frameDeriv_family he k (F := fun t y => c t y / 2) hc2
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      (w p.1).2 p.2 * imQ (direction he u p.2) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hw.2
      (contMDiff_family_of_point (imQCLM.contMDiff.comp hdir))
  refine ⟨(isSmoothFamily_timeDeriv hw 1).1.add (contMDiff_pi_space.2 fun k =>
    (contMDiff_const (c := (-2 : ℝ)) (I' := 𝓘(ℝ, ℝ))).mul (h1 k)),
      (isSmoothFamily_timeDeriv hw 1).2.add ((hc2.smul h2.neg).congr fun p => ?_)⟩
  simp [orbitDirection, spinorSMul]

/-- The coefficients of order zero of the Dirac operator of forms on the cylinder. -/
def formCoeff (k : Fin 4) (p : ℝ × Y) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 (Fin.cons (-frameDivergence (isLocalFrameOn_cylinderFrame he) k p) fun i =>
    structureFunction (isLocalFrameOn_cylinderFrame he) (i + 1).succ (i + 2).succ k p)

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The divergence, the velocity and the curvature of a path of fields are given by an operator of
Dirac type. -/
theorem sum_valueSymbol_slabField
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (hw : IsSmoothFamily w) (p : ℝ × Y) :
    ∑ k, valueSymbol ℝ k (frameDeriv (cylinderFrame e) k (fun x => (slabField c w x).fst) p) =
      WithLp.toLp 2 (Fin.cons (slabDivergence he c w p) fun i =>
        (gaugeVelocity he u c w p.1).1 p.2 i + starCurvature he u (w p.1).1 p.2 i -
          starCurvature he u 0 p.2 i) + ∑ k, (slabField c w p).fst k • formCoeff he k p := by
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞
      fun x => (slabField c w x).fst :=
    (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contMDiff.comp (contMDiff_slabField hc hw)
  have hd (j k : Fin 4) : frameDeriv (cylinderFrame e) k (fun x => (slabField c w x).fst) p j =
      frameDeriv (cylinderFrame e) k (fun x => (slabField c w x).fst j) p :=
    (frameDeriv_clm_apply (cylinderFrame e) k (EuclideanSpace.proj j)
      (hA.mdifferentiableAt (by simp))).symm
  have hs (j : Fin 4) : (∑ k, (slabField c w p).fst k • formCoeff he k p) j =
      ∑ k, (slabField c w p).fst k * formCoeff he k p j := by
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  rw [sum_valueSymbol]
  ext j
  rw [PiLp.add_apply, hs]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero, formCoeff, slabDivergence, hd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · have hw1 (k : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun x : ℝ × Y => (w x.1).1 x.2 k := contMDiff_pi_space.1 hw.1 k
    have h1 : frameDeriv (cylinderFrame e) 0 (fun x => (slabField c w x).fst i.succ) p =
        (timeDeriv 1 w p.1).1 p.2 i :=
      (PropertyP.frameDeriv_cylinderFrame_zero ((hw1 i).mdifferentiableAt (by simp))).trans
        (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hw p.1 p.2).1 i).deriv
    have h2 (j : Fin 3) : frameDeriv (cylinderFrame e) j.succ (fun x => (slabField c w x).fst 0) p =
        frameDeriv e j (c p.1) p.2 :=
      PropertyP.frameDeriv_cylinderFrame_succ (hc.mdifferentiableAt (by simp)) j
    have h3 (j k : Fin 3) : frameDeriv (cylinderFrame e) j.succ
        (fun x => (slabField c w x).fst k.succ) p = frameDeriv e j (fun y => (w p.1).1 y k) p.2 :=
      PropertyP.frameDeriv_cylinderFrame_succ ((hw1 k).mdifferentiableAt (by simp)) j
    have h4 : frameDeriv e i (fun y => c p.1 y / 2) p.2 = frameDeriv e i (c p.1) p.2 / 2 := by
      have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c p.1) :=
        hc.comp (contMDiff_const.prodMk contMDiff_id)
      simpa [div_eq_inv_mul] using frameDeriv_clm_apply e i ((2⁻¹ : ℝ) • .id ℝ ℝ)
        (h.mdifferentiableAt (x := p.2) (by simp))
    have h5 : ∑ k, (slabField c w p).fst k * structureFunction (isLocalFrameOn_cylinderFrame he)
        (i + 1).succ (i + 2).succ k p =
        ∑ k, structureFunction he (i + 1) (i + 2) k p.2 * (w p.1).1 p.2 k := by
      rw [Fin.sum_univ_succ, PropertyP.structureFunction_cylinderFrame_time he, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun k _ => by
        rw [PropertyP.structureFunction_cylinderFrame_succ he, mul_comm]
        rfl
    simp only [Fin.cons_succ, formCoeff, PropertyP.selfDual, hd, h1, h2, h3, h4, h5,
      gaugeVelocity, Prod.fst_add, Pi.add_apply, orbitDirection, starCurvature,
      SeibergWitten.curvature, Pi.zero_apply, mul_zero, Finset.sum_const_zero, frameDeriv_fun_const]
    ring

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The coefficients of order zero are continuous. -/
theorem continuous_formCoeff (k : Fin 4) : Continuous (formCoeff he k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (continuous_frameDivergence (isLocalFrameOn_cylinderFrame he) k).neg
  · exact (contMDiff_structureFunction (isLocalFrameOn_cylinderFrame he) _ _ _).continuous

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The coefficients of order zero are bounded on slabs. -/
theorem exists_norm_sum_smul_formCoeff_le (a b : ℝ) : ∃ C : ℝ≥0, ∀ p ∈ Icc a b ×ˢ (univ : Set Y),
    ∀ v : PiLp 2 fun _ : Fin 4 => ℝ, ‖∑ k, v k • formCoeff he k p‖₊ ≤ C * ‖v‖₊ := by
  choose B hB using fun k => (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ (univ : Set Y)) (continuous_formCoeff he k).continuousOn
  refine ⟨∑ k, (B k).toNNReal, fun p hp v => (nnnorm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [nnnorm_smul, mul_comm]
  exact mul_le_mul' (NNReal.coe_le_coe.1 ((hB k p hp).trans (Real.le_coe_toNNReal _)))
    (PiLp.nnnorm_apply_le v k)

/-- **Paths of monopole fields in Coulomb gauge do not concentrate** if their energy and their speed
do not concentrate at a time. -/
theorem isEquiSmall_slabField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {a b : ℝ} {c : ℕ → ℝ → Y → ℝ} {w : ℕ → ℝ → MonopoleFloer.Field Y}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    (hw : ∀ n, IsSmoothFamily (w n))
    (hdiv : ∀ n x, x.1 ∈ Icc a b → slabDivergence he (c n) (w n) x = 0)
    (h0 : Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 0
      (slabField (c m.1) (w m.1) - slabField (c m.2) (w m.2))) atTop (𝓝 0))
    (hE : ∀ t₀ ∈ Ioo a b, ∀ ε > 0, ∃ δ > 0, ∀ n, ∫ t in (t₀ - δ)..(t₀ + δ),
      (sliceEnergy he u (w n t) + fieldNorm e 0 (gaugeVelocity he u (c n) (w n) t) ^ 2) ≤ ε)
    {K : Set (ℝ × Y)} (hK : K ⊆ Ioo a b ×ˢ univ) :
    IsEquiSmall (cylinderFrame e) K (range fun n => slabField (c n) (w n)) := by
  intro x hx ε hε
  have hx' : x.1 ∈ Ioo a b := (hK hx).1
  have hce := isLocalFrameOn_cylinderFrame he
  have hdir := contMDiff_direction he u hu hu0
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hx0 : frameVolume (cylinderFrame e) {x} = 0 := by
    rw [frameVolume_cylinderFrame he, ← singleton_prod_singleton, Measure.prod_prod]
    simp
  have hV (n : ℕ) := isSmoothFamily_gaugeVelocity he hdir (hc n) (hw n)
  set h : ℕ → ℝ → ℝ := fun n t =>
    sliceEnergy he u (w n t) + fieldNorm e 0 (gaugeVelocity he u (c n) (w n) t) ^ 2 with hh
  have hhc (n : ℕ) : Continuous (h n) := (continuous_integral_frameVolume he
    (continuous_sliceDensity he hdir (hw n))).add (continuous_fieldNorm_sq he (hV n) 0)
  have hn0 (n : ℕ) (t : ℝ) : 0 ≤ h n t :=
    add_nonneg (integral_nonneg (sliceDensity_nonneg he u (w n t))) (sq_nonneg _)
  have hE' (η : ℝ) (hη : 0 < η) : ∃ δ > 0, Icc (x.1 - δ) (x.1 + δ) ⊆ Icc a b ∧
      ∀ n, ∫ t in (x.1 - δ)..(x.1 + δ), h n t ≤ η := by
    obtain ⟨δ, hδ, hle⟩ := hE x.1 hx' η hη
    have h1 := sub_pos.2 hx'.1
    have h2 := sub_pos.2 hx'.2
    have h3 := min_le_right δ (min (x.1 - a) (b - x.1))
    have h4 := h3.trans (min_le_left _ _)
    have h5 := h3.trans (min_le_right _ _)
    refine ⟨min δ (min (x.1 - a) (b - x.1)), by positivity,
      Icc_subset_Icc (by linarith) (by linarith), fun n => le_trans ?_ (hle n)⟩
    have h6 := min_le_left δ (min (x.1 - a) (b - x.1))
    have h7 : 0 < min δ (min (x.1 - a) (b - x.1)) := by positivity
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ (hn0 n)) ((hhc n).intervalIntegrable _ _)
  set A : ℕ → ℝ × Y → PiLp 2 fun _ : Fin 4 => ℝ := fun n p => (slabField (c n) (w n) p).fst
  have hA (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞ (A n) :=
    (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contMDiff.comp
      (contMDiff_slabField (hc n) (hw n))
  -- the form
  obtain ⟨U, hU, hAU⟩ : ∃ U ∈ 𝓝 x, ∀ n,
      eLpNorm (A n) 4 ((frameVolume (cylinderFrame e)).restrict U) ≤ (ε / 2 : ℝ≥0) := by
    refine exists_eLpNorm_four_le_of_dirac (by simp) hce (isDiracSymbol_valueSymbol (V := ℝ))
      (isCompact_Icc.prod isCompact_univ) (K := Icc a b ×ˢ univ) ?_ hx0 hA ?_ (fun η hη => ?_)
        (half_pos hε)
    · exact mem_interior_iff_mem_nhds.2 (prod_mem_nhds (Icc_mem_nhds hx'.1 hx'.2) univ_mem)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
        fun m => eLpNorm_mono fun p => WithLp.norm_fst_le _
          ((slabField (c m.1) (w m.1) - slabField (c m.2) (w m.2)) p)
    obtain ⟨δ, hδ, hδab, hint⟩ := hE' ((η / 2 : ℝ≥0) ^ 2 / 2) (by positivity)
    obtain ⟨C, hC⟩ := exists_norm_sum_smul_formCoeff_le he a b
    refine ⟨Icc (x.1 - δ) (x.1 + δ) ×ˢ univ,
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem, C, fun m n => ?_⟩
    set S : ℕ → ℝ × Y → PiLp 2 fun _ : Fin 4 => ℝ := fun n p => WithLp.toLp 2 (Fin.cons 0 fun i =>
      (gaugeVelocity he u (c n) (w n) p.1).1 p.2 i + starCurvature he u (w n p.1).1 p.2 i) with hS
    have hSc (n : ℕ) : Continuous (S n) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      Fin.cases continuous_const (fun i => ((continuous_apply i).comp (hV n).1.continuous).add
        (contMDiff_starCurvature_family he hdir (hw n) i).continuous) j)
    have hSn (n : ℕ) : eLpNorm (S n) 2 ((frameVolume (cylinderFrame e)).restrict
        (Icc (x.1 - δ) (x.1 + δ) ×ˢ univ)) ≤ (η / 2 : ℝ≥0) := by
      refine eLpNorm_slab_le he (hSc n) two_ne_zero (by linarith) (h := fun t => 2 * h n t)
        (continuous_const.mul (hhc n)) (fun t _ => ?_) ?_
      · have hi := integrable_sliceDensity he hdir (isSmoothField_slice (hw n) t)
        have hi' : Integrable (fun y => ‖(gaugeVelocity he u (c n) (w n) t).2 y‖ ^ 2 +
            ∑ i, (gaugeVelocity he u (c n) (w n) t).1 y i ^ 2) (frameVolume e) :=
          integrable_frameVolume he (((isSmoothField_slice (hV n) t).2.continuous.norm.pow 2).add
            (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
              (isSmoothField_slice (hV n) t).1.continuous).pow 2))
        have h1 : 2 * h n t = ∫ y, 2 * (sliceDensity he u (w n t) y +
            (‖(gaugeVelocity he u (c n) (w n) t).2 y‖ ^ 2 +
              ∑ i, (gaugeVelocity he u (c n) (w n) t).1 y i ^ 2)) ∂frameVolume e := by
          rw [integral_const_mul, integral_add hi hi', ← fieldNorm_zero_sq]
          rfl
        rw [h1]
        refine integral_mono (integrable_frameVolume he (((hSc n).comp
          (Continuous.prodMk_right t)).norm.pow 2)) ((hi.add hi').const_mul 2) fun y => ?_
        have h2 : ∑ i, ((gaugeVelocity he u (c n) (w n) t).1 y i +
            starCurvature he u (w n t).1 y i) ^ 2 ≤ 2 * (∑ i, starCurvature he u (w n t).1 y i ^ 2 +
              ∑ i, (gaugeVelocity he u (c n) (w n) t).1 y i ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by
            rw [add_comm (starCurvature he u (w n t).1 y i ^ 2)]
            exact add_sq_le
        simp only [EuclideanSpace.norm_sq_eq, hS, Fin.sum_univ_succ (n := 3), Fin.cons_zero,
          Fin.cons_succ, Real.norm_eq_abs, sq_abs]
        rw [zero_pow two_ne_zero, zero_add]
        refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
        · exact le_add_of_nonneg_left (by positivity)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [intervalIntegral.integral_const_mul]
        linarith [hint n]
    have hd (p : ℝ × Y) (hp : p ∈ Icc (x.1 - δ) (x.1 + δ) ×ˢ univ) :
        ∑ i, valueSymbol ℝ i (frameDeriv (cylinderFrame e) i (A m - A n) p) =
          S m p - S n p + ∑ k, (A m - A n) p k • formCoeff he k p := by
      have h1 (i : Fin 4) : frameDeriv (cylinderFrame e) i (A m - A n) p =
          frameDeriv (cylinderFrame e) i (A m) p - frameDeriv (cylinderFrame e) i (A n) p :=
        congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ =>
          L (cylinderFrame e i p)) (((hA m).mdifferentiableAt (by simp)).hasMFDerivAt.sub
            ((hA n).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      simp only [h1, map_sub, Finset.sum_sub_distrib]
      rw [sum_valueSymbol_slabField he (u := u) (hc m) (hw m),
        sum_valueSymbol_slabField he (u := u) (hc n) (hw n), hdiv m p (hδab hp.1),
        hdiv n p (hδab hp.1)]
      have h2 (n : ℕ) : (WithLp.toLp 2 (Fin.cons 0 fun i => (gaugeVelocity he u (c n) (w n) p.1).1
          p.2 i + starCurvature he u (w n p.1).1 p.2 i - starCurvature he u 0 p.2 i) :
            PiLp 2 fun _ : Fin 4 => ℝ) =
          S n p - WithLp.toLp 2 (Fin.cons 0 (starCurvature he u 0 p.2)) := by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp [hS]
      simp only [h2, Pi.sub_apply, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]
      abel
    have hU : MeasurableSet (Icc (x.1 - δ) (x.1 + δ) ×ˢ (univ : Set Y)) :=
      measurableSet_Icc.prod MeasurableSet.univ
    have hQ : Continuous fun p => ∑ k, (A m - A n) p k • formCoeff he k p :=
      continuous_finsetSum _ fun k _ => ((EuclideanSpace.proj k).continuous.comp
        ((hA m).continuous.sub (hA n).continuous)).smul (continuous_formCoeff he k)
    rw [eLpNorm_congr_ae ((ae_restrict_iff' hU).2 (ae_of_all _ hd))]
    refine (eLpNorm_add_le ((hSc m).sub (hSc n)).aestronglyMeasurable hQ.aestronglyMeasurable
      one_le_two).trans (add_le_add ?_ ?_)
    · refine ((eLpNorm_sub_le (hSc m).aestronglyMeasurable (hSc n).aestronglyMeasurable
        one_le_two).trans (add_le_add (hSn m) (hSn n))).trans_eq ?_
      rw [← ENNReal.coe_add, add_halves]
    · refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ((ae_restrict_iff' hU).2
        (ae_of_all _ fun p hp => hC p ⟨hδab hp.1, hp.2⟩ ((A m - A n) p))) 2).trans ?_
      exact mul_le_mul' le_rfl (eLpNorm_mono_measure _
        (Measure.restrict_mono (prod_mono_left hδab) le_rfl))
  -- the spinor
  obtain ⟨δ, hδ, -, hint⟩ := hE' ((ε / 2 : ℝ≥0) ^ 4) (by positivity)
  have hΦ (n : ℕ) : eLpNorm (fun p : ℝ × Y => (w n p.1).2 p.2) 4 ((frameVolume
      (cylinderFrame e)).restrict (Icc (x.1 - δ) (x.1 + δ) ×ˢ univ)) ≤ (ε / 2 : ℝ≥0) :=
    eLpNorm_slab_le he (hw n).2.continuous four_ne_zero (by linarith) (hhc n) (fun t _ =>
      (integral_norm_pow_four_le he hdir (isSmoothField_slice (hw n) t)).trans
        (le_add_of_nonneg_right (sq_nonneg _))) (hint n)
  refine ⟨U ∩ Icc (x.1 - δ) (x.1 + δ) ×ˢ univ, inter_mem hU
    (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem), ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 (p : ℝ × Y) : ‖slabField (c n) (w n) p‖ ≤ ‖A n p‖ + ‖(w n p.1).2 p.2‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    change ‖A n p‖ ^ 2 + ‖(w n p.1).2 p.2‖ ^ 2 ≤ _
    rw [add_sq, add_assoc, add_comm (2 * _ * _), ← add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  refine (eLpNorm_mono_real h1).trans ((eLpNorm_add_le (hA n).continuous.norm.aestronglyMeasurable
    (hw n).2.continuous.norm.aestronglyMeasurable (by norm_num)).trans ?_)
  rw [eLpNorm_norm, eLpNorm_norm, ← add_halves ε, ENNReal.coe_add]
  exact add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
    (hAU n)) ((eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
      (hΦ n))

end FurtherProofs.MonopoleKnot
