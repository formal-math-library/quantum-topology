/-
The norms of paths of fields on a cylinder, by derivatives along the frame of the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevSize
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame

/-!
# The norms of paths of fields

A path of fields on a closed three-manifold `Y` is a function on the cylinder `ℝ × Y`.  Its norm of
order `k` over `[0, 1] × Y`, taken with the derivatives in the time and along the frame of `Y`, and
that of the function, taken with the derivatives along the frame of the cylinder, bound each other.

## Main definition

* `FurtherProofs.MonopoleKnot.cylinderField z`: the function on the cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.exists_pathNormNat_le`: the two norms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*}

/-- The function on the cylinder of a path of fields. -/
def cylinderField (z : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) : (Fin 3 → ℝ) × ℍ[ℝ] :=
  ((z p.1).1 p.2, (z p.1).2 p.2)

/-- A path is determined by its function on the cylinder. -/
theorem cylinderField_injective :
    Function.Injective (cylinderField : (ℝ → MonopoleFloer.Field Y) → _) := fun _ _ h ↦
  funext fun t ↦ Prod.ext (funext fun y ↦ congrArg Prod.fst (congrFun h (t, y)))
    (funext fun y ↦ congrArg Prod.snd (congrFun h (t, y)))

/-- One more derivative in the time. -/
theorem timeDeriv_succ (j : ℕ) (z : ℝ → MonopoleFloer.Field Y) :
    timeDeriv (j + 1) z = timeDeriv 1 (timeDeriv j z) := by
  funext t
  simp only [timeDeriv, iteratedDeriv_succ, iteratedDeriv_zero]

/-- One more derivative in the time, taken first. -/
theorem timeDeriv_succ' (j : ℕ) (z : ℝ → MonopoleFloer.Field Y) :
    timeDeriv j (timeDeriv 1 z) = timeDeriv (j + 1) z := by
  funext t
  simp only [timeDeriv, iteratedDeriv_succ', iteratedDeriv_zero]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {z : ℝ → MonopoleFloer.Field Y}

/-- The derivative of a path of fields along the frame of the slices. -/
def sliceDeriv (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (i : Fin 3)
    (z : ℝ → MonopoleFloer.Field Y) : ℝ → MonopoleFloer.Field Y := fun t ↦
  (frameDeriv e i (z t).1, frameDeriv e i (z t).2)

/-- A smooth path is a smooth function on the cylinder. -/
theorem contMDiff_cylinderField (hz : IsSmoothFamily z) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ (cylinderField z) :=
  hz.1.prodMk_space hz.2

/-- The derivative in the time. -/
theorem cylinderField_timeDeriv (hz : IsSmoothFamily z) :
    cylinderField (timeDeriv 1 z) = frameDeriv (cylinderFrame e) 0 (cylinderField z) := by
  funext p
  rw [PropertyP.frameDeriv_cylinderFrame_zero
    ((contMDiff_cylinderField hz).mdifferentiableAt (by simp))]
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun s : ℝ ↦ (s, p.2) :=
    contMDiff_id.prodMk contMDiff_const
  have h1 := ((hz.1.comp hc).contDiff.differentiable (by simp) p.1).hasDerivAt
  have h2 := ((hz.2.comp hc).contDiff.differentiable (by simp) p.1).hasDerivAt
  refine Eq.trans ?_ (h1.prodMk h2).deriv.symm
  simp only [cylinderField, timeDeriv, iteratedDeriv_one]
  rfl

/-- The derivatives along the slices. -/
theorem cylinderField_sliceDeriv (hz : IsSmoothFamily z) (i : Fin 3) :
    cylinderField (sliceDeriv e i z) = frameDeriv (cylinderFrame e) i.succ (cylinderField z) := by
  funext p
  rw [PropertyP.frameDeriv_cylinderFrame_succ
    ((contMDiff_cylinderField hz).mdifferentiableAt (by simp))]
  have h : MDifferentiableAt (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ])
      (fun y ↦ cylinderField z (p.1, y)) p.2 :=
    ((contMDiff_cylinderField hz).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  exact Prod.ext (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]) h)
    (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]) h)

/-- The sum of the squares of the derivatives of order `l` of a path of fields along the slices. -/
def fieldDensity (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (l : ℕ)
    (z : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) : ℝ :=
  derivNormSq e l (z p.1).2 p.2 + ∑ i, derivNormSq e l (fun q ↦ (z p.1).1 q i) p.2

/-- It is not negative. -/
theorem fieldDensity_nonneg (l : ℕ) (z : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) :
    0 ≤ fieldDensity e l z p :=
  add_nonneg (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun _ _ ↦ derivNormSq_nonneg _ _ _)

/-- The derivatives of the next order are those of the derivatives. -/
theorem fieldDensity_succ (hz : IsSmoothFamily z) (l : ℕ) (p : ℝ × Y) :
    fieldDensity e (l + 1) z p = ∑ i, fieldDensity e l (sliceDeriv e i z) p := by
  have h (i k : Fin 3) : frameDeriv e i (fun q ↦ (z p.1).1 q k) =
      fun q ↦ frameDeriv e i (z p.1).1 q k := funext fun q ↦
    frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k)
      ((hz.1.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
  simp only [fieldDensity, derivNormSq, h, sliceDeriv, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

variable [IsManifold (𝓡 3) ∞ Y]

section Integral

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The integral over `[0, 1] × Y`. -/
def cylinderIntegral (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (G : ℝ × Y → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ y, G (t, y) ∂frameVolume e

/-- It is not negative for functions which are not. -/
theorem cylinderIntegral_nonneg {G : ℝ × Y → ℝ} (h : ∀ p, 0 ≤ G p) : 0 ≤ cylinderIntegral e G :=
  integral_nonneg fun t ↦ integral_nonneg fun y ↦ h (t, y)

end Integral

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The derivatives of a smooth path along the slices. -/
theorem isSmoothFamily_sliceDeriv (hz : IsSmoothFamily z) (i : Fin 3) :
    IsSmoothFamily (sliceDeriv e i z) :=
  ⟨SeibergWitten.contMDiff_frameDeriv_family he i (F := fun t ↦ (z t).1) hz.1,
    SeibergWitten.contMDiff_frameDeriv_family he i (F := fun t ↦ (z t).2) hz.2⟩

/-- The derivatives in the time and along the slices commute. -/
theorem timeDeriv_sliceDeriv [T2Space Y] [CompactSpace Y] (hz : IsSmoothFamily z) (i : Fin 3)
    (j : ℕ) : timeDeriv j (sliceDeriv e i z) = sliceDeriv e i (timeDeriv j z) := by
  induction j with
  | zero => funext t; simp [timeDeriv, sliceDeriv]
  | succ j ih =>
    have hj := isSmoothFamily_timeDeriv hz j
    rw [timeDeriv_succ, ih, timeDeriv_succ j z]
    refine cylinderField_injective ?_
    rw [cylinderField_timeDeriv (e := e) (isSmoothFamily_sliceDeriv he hj i),
      cylinderField_sliceDeriv hj, cylinderField_sliceDeriv (isSmoothFamily_timeDeriv hj 1),
      cylinderField_timeDeriv (e := e) hj]
    have h := frameDeriv_frameDeriv_sub (isLocalFrameOn_cylinderFrame he) 0 i.succ
      (contMDiff_cylinderField hj)
    simp only [PropertyP.structureFunction_cylinderFrame_eq_zero he (Or.inl rfl), zero_smul,
      Finset.sum_const_zero, sub_eq_zero] at h
    exact funext h

/-- It is continuous for a smooth path. -/
theorem continuous_fieldDensity (hz : IsSmoothFamily z) (l : ℕ) :
    Continuous (fieldDensity e l z) :=
  (continuous_derivNormSq_family he l (F := fun t ↦ (z t).2) hz.2).add
    (continuous_finsetSum _ fun i _ ↦ continuous_derivNormSq_family he l
      (F := fun t y ↦ (z t).1 y i) (hz.form_apply i))

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The integral of a sum of continuous functions. -/
theorem cylinderIntegral_sum {κ : Type*} (s : Finset κ) {G : κ → ℝ × Y → ℝ}
    (hG : ∀ k ∈ s, Continuous (G k)) :
    cylinderIntegral e (fun p ↦ ∑ k ∈ s, G k p) = ∑ k ∈ s, cylinderIntegral e (G k) := by
  simp only [cylinderIntegral]
  rw [← integral_finsetSum _ fun k hk ↦
    (continuous_integral_frameVolume he (hG k hk)).continuousOn.integrableOn_Icc]
  exact integral_congr_ae (ae_of_all _ fun t ↦ integral_finsetSum _ fun k hk ↦
    integrable_frameVolume he ((hG k hk).comp (Continuous.prodMk_right t)))

/-- The integral increases with the continuous function. -/
theorem cylinderIntegral_mono {G G' : ℝ × Y → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (h : ∀ p, G p ≤ G' p) : cylinderIntegral e G ≤ cylinderIntegral e G' :=
  integral_mono (continuous_integral_frameVolume he hG).continuousOn.integrableOn_Icc
    (continuous_integral_frameVolume he hG').continuousOn.integrableOn_Icc fun t ↦
      integral_mono (integrable_frameVolume he (hG.comp (Continuous.prodMk_right t)))
        (integrable_frameVolume he (hG'.comp (Continuous.prodMk_right t))) fun y ↦ h (t, y)

/-- The square of the norm of a path. -/
theorem pathNormNat_sq (hz : IsSmoothFamily z) (k : ℕ) :
    pathNormNat e k z ^ 2 = ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
      cylinderIntegral e (fieldDensity e l (timeDeriv j z)) := by
  rw [pathNormNat, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [cylinderIntegral]
    rw [← integral_finsetSum _ fun l _ ↦ (continuous_integral_frameVolume he
      (continuous_fieldDensity he (isSmoothFamily_timeDeriv hz j) l)).continuousOn.integrableOn_Icc]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    exact Real.sq_sqrt (Finset.sum_nonneg fun l _ ↦ integral_nonneg fun y ↦
      fieldDensity_nonneg l (timeDeriv j z) (t, y))
  · exact Finset.sum_nonneg fun j _ ↦ integral_nonneg fun t ↦ sq_nonneg _

/-- The derivatives of the next order in the square of the norm. -/
theorem cylinderIntegral_succ [T2Space Y] (hz : IsSmoothFamily z) (j l : ℕ) :
    cylinderIntegral e (fieldDensity e (l + 1) (timeDeriv j z)) =
      ∑ i, cylinderIntegral e (fieldDensity e l (timeDeriv j (sliceDeriv e i z))) := by
  have hj := isSmoothFamily_timeDeriv hz j
  simp only [timeDeriv_sliceDeriv he hz]
  rw [← cylinderIntegral_sum he _ fun i _ ↦
    continuous_fieldDensity he (isSmoothFamily_sliceDeriv he hj i) l]
  exact congrArg (cylinderIntegral e) (funext fun p ↦ fieldDensity_succ hj l p)

/-- **The recursion for the norms of paths**: the norm of order `k + 1` bounds those of order `k` of
the path and of its derivatives. -/
theorem pathNormNat_succ_le [T2Space Y] (hz : IsSmoothFamily z) (k : ℕ) :
    pathNormNat e k z ≤ pathNormNat e (k + 1) z ∧
    pathNormNat e k (timeDeriv 1 z) ≤ pathNormNat e (k + 1) z ∧
    (∀ i, pathNormNat e k (sliceDeriv e i z) ≤ pathNormNat e (k + 1) z) ∧
    pathNormNat e (k + 1) z ≤ pathNormNat e k z + pathNormNat e k (timeDeriv 1 z) +
      ∑ i, pathNormNat e k (sliceDeriv e i z) := by
  set B : ℕ → ℕ → (ℝ → MonopoleFloer.Field Y) → ℝ := fun j l w ↦
    cylinderIntegral e (fieldDensity e l (timeDeriv j w))
  have hB (j l : ℕ) (w : ℝ → MonopoleFloer.Field Y) : 0 ≤ B j l w :=
    cylinderIntegral_nonneg (fieldDensity_nonneg l _)
  have hs (i : Fin 3) := isSmoothFamily_sliceDeriv he hz i
  have h0 (k : ℕ) (w : ℝ → MonopoleFloer.Field Y) : 0 ≤ pathNormNat e k w := Real.sqrt_nonneg _
  have hsucc (j l : ℕ) : B j (l + 1) z = ∑ i, B j l (sliceDeriv e i z) :=
    cylinderIntegral_succ he hz j l
  have h1 : pathNormNat e (k + 1) z ^ 2 =
      pathNormNat e k (timeDeriv 1 z) ^ 2 + ∑ l ∈ Finset.range (k + 2), B 0 l z := by
    rw [pathNormNat_sq he hz, pathNormNat_sq he (isSmoothFamily_timeDeriv hz 1),
      Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, timeDeriv_succ']
    rfl
  have h2 (w : ℝ → MonopoleFloer.Field Y) (hw : IsSmoothFamily w) :
      ∑ l ∈ Finset.range (k + 1), B 0 l w ≤ pathNormNat e k w ^ 2 := by
    rw [pathNormNat_sq he hw]
    exact Finset.single_le_sum (f := fun j ↦ ∑ l ∈ Finset.range (k - j + 1), B j l w)
      (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hB j l w) (Finset.mem_range.2 (Nat.succ_pos k))
  refine ⟨?_, ?_, fun i ↦ ?_, ?_⟩
  · rw [← sq_le_sq₀ (h0 _ _) (h0 _ _), pathNormNat_sq he hz, pathNormNat_sq he hz]
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) fun l _ _ ↦ hB j l z).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun j _ _ ↦ Finset.sum_nonneg fun l _ ↦ hB j l z)
  · rw [← sq_le_sq₀ (h0 _ _) (h0 _ _), h1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hB 0 l z)
  · rw [← sq_le_sq₀ (h0 _ _) (h0 _ _), pathNormNat_sq he hz, pathNormNat_sq he (hs i)]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ (k + 1))) fun j _ _ ↦ Finset.sum_nonneg fun l _ ↦ hB j l z)
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
      Finset.sum_range_succ' _ (k - j + 1)]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun l _ ↦ ?_) (hB j 0 z)
    exact (Finset.single_le_sum (f := fun i ↦ B j l (sliceDeriv e i z)) (fun i _ ↦ hB j l _)
      (Finset.mem_univ i)).trans_eq (hsucc j l).symm
  · have h3 : B 0 0 z ≤ pathNormNat e k z ^ 2 :=
      (Finset.single_le_sum (f := fun l ↦ B 0 l z) (fun l _ ↦ hB 0 l z)
        (Finset.mem_range.2 (Nat.succ_pos k))).trans (h2 z hz)
    have h4 : ∑ l ∈ Finset.range (k + 2), B 0 l z ≤
        ∑ i, pathNormNat e k (sliceDeriv e i z) ^ 2 + pathNormNat e k z ^ 2 := by
      rw [Finset.sum_range_succ']
      refine add_le_add ?_ h3
      simp only [hsucc]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ ↦ h2 _ (hs i)
    have h5 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i ↦ pathNormNat e k (sliceDeriv e i z)) fun i _ ↦ h0 k _
    have h6 : 0 ≤ ∑ i, pathNormNat e k (sliceDeriv e i z) := Finset.sum_nonneg fun i _ ↦ h0 k _
    refine (sq_le_sq₀ (h0 _ _) (add_nonneg (add_nonneg (h0 _ _) (h0 _ _)) h6)).1 ?_
    nlinarith [mul_nonneg (h0 k z) (h0 k (timeDeriv 1 z)), mul_nonneg (h0 k z) h6,
      mul_nonneg (h0 k (timeDeriv 1 z)) h6]

omit [CompactSpace Y] in
/-- The volume of the cylinder. -/
theorem frameVolume_cylinderFrame [SecondCountableTopology Y] :
    frameVolume (cylinderFrame e) = Measure.prod volume (frameVolume e) := by
  let T : InstantonKnot.MetricFrame (𝓡 3) Y 3 :=
    { frame := e
      Index := Unit
      countable_index := inferInstance
      source := fun _ ↦ univ
      isOpen_source := fun _ ↦ isOpen_univ
      exists_mem_source := fun _ ↦ ⟨(), mem_univ _⟩
      turn := fun _ _ ↦ 1
      turn_mem := fun _ _ ↦ one_mem _
      measurable_turn := fun _ _ _ ↦ measurable_const
      isLocalFrameOn := fun _ ↦ by simpa [Matrix.one_apply] using he }
  exact T.volume_cylinder

/-- The norm in square mean over `[0, 1] × Y` of a continuous function. -/
theorem eLpNorm_eq_cylinderIntegral [T2Space Y] {V : Type*} [NormedAddCommGroup V] {f : ℝ × Y → V}
    (hf : Continuous f) :
    eLpNorm f 2 ((frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ univ)) =
      ENNReal.ofReal √(cylinderIntegral e fun p ↦ ‖f p‖ ^ 2) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hμ : (frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ univ) =
      (volume.restrict (Icc (0 : ℝ) 1)).prod (frameVolume e) := by
    rw [frameVolume_cylinderFrame he, ← Measure.prod_restrict, Measure.restrict_univ]
  have hm : MemLp f 2 ((volume.restrict (Icc (0 : ℝ) 1)).prod (frameVolume e)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    rw [← hμ]
    exact (ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).2 (ae_of_all _ hC)
  rw [hμ, hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_div]
  rw [integral_prod _ hm.integrable_norm_pow']
  rfl

/-- The norm of order zero of a path is comparable with it. -/
theorem pathNormNat_zero_le (hz : IsSmoothFamily z) :
    √(cylinderIntegral e fun p ↦ ‖cylinderField z p‖ ^ 2) ≤ pathNormNat e 0 z ∧
      pathNormNat e 0 z ≤ 2 * √(cylinderIntegral e fun p ↦ ‖cylinderField z p‖ ^ 2) := by
  have hf : Continuous fun p ↦ ‖cylinderField z p‖ ^ 2 :=
    (contMDiff_cylinderField hz).continuous.norm.pow 2
  have hd := continuous_fieldDensity he hz 0
  have h1 : pathNormNat e 0 z ^ 2 = cylinderIntegral e (fieldDensity e 0 z) := by
    have h : timeDeriv 0 z = z := by
      funext t
      simp [timeDeriv]
    simp [pathNormNat_sq he hz, h]
  have hp (p : ℝ × Y) : fieldDensity e 0 z p = ‖(z p.1).2 p.2‖ ^ 2 + ∑ i, ‖(z p.1).1 p.2 i‖ ^ 2 :=
    rfl
  have h2 (p : ℝ × Y) : ‖cylinderField z p‖ ^ 2 ≤ fieldDensity e 0 z p := by
    have h0 := fieldDensity_nonneg (e := e) 0 z p
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 (?_ : _ ≤ √(fieldDensity e 0 z p))
      |>.trans_eq (Real.sq_sqrt h0)
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦
      Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_⟩
    · exact (Finset.single_le_sum (f := fun i ↦ ‖(z p.1).1 p.2 i‖ ^ 2) (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have h3 (p : ℝ × Y) : fieldDensity e 0 z p ≤ 4 * ‖cylinderField z p‖ ^ 2 := by
    have h4 : ‖(z p.1).2 p.2‖ ^ 2 ≤ ‖cylinderField z p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (cylinderField z p)) 2
    have h5 (i : Fin 3) : ‖(z p.1).1 p.2 i‖ ^ 2 ≤ ‖cylinderField z p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm ((z p.1).1 p.2) i).trans (norm_fst_le (cylinderField z p))) 2
    rw [hp, Fin.sum_univ_three]
    linarith [h5 0, h5 1, h5 2]
  have h0 : 0 ≤ pathNormNat e 0 z := Real.sqrt_nonneg _
  constructor
  · refine (Real.sqrt_le_left h0).2 ?_
    rw [h1]
    exact cylinderIntegral_mono he hf hd h2
  · refine (sq_le_sq₀ h0 (by positivity)).1 ?_
    rw [h1, mul_pow, Real.sq_sqrt (cylinderIntegral_nonneg fun p ↦ sq_nonneg _)]
    refine (cylinderIntegral_mono he hd (hf.const_smul (4 : ℝ)) h3).trans_eq ?_
    simp [cylinderIntegral, integral_const_mul]
    norm_num

/-- **The norms of paths of fields** over `[0, 1] × Y`, taken along the time and the slices and
along the frame of the cylinder, bound each other. -/
theorem exists_pathNormNat_le [T2Space Y] (k : ℕ) :
    ∃ C : ℝ≥0, ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z →
      ENNReal.ofReal (pathNormNat e k z) ≤
        C * sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (cylinderField z) ∧
      sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (cylinderField z) ≤
        C * ENNReal.ofReal (pathNormNat e k z) := by
  induction k with
  | zero =>
    refine ⟨2, fun z hz ↦ ?_⟩
    obtain ⟨h1, h2⟩ := pathNormNat_zero_le he hz
    rw [sobolevSize_zero, eLpNorm_eq_cylinderIntegral he (contMDiff_cylinderField hz).continuous]
    refine ⟨(ENNReal.ofReal_le_ofReal h2).trans_eq ?_, (ENNReal.ofReal_le_ofReal h1).trans ?_⟩
    · rw [ENNReal.ofReal_mul zero_le_two]
      simp
    · exact le_mul_of_one_le_left zero_le (by norm_num)
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨5 * C, fun z hz ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := pathNormNat_succ_le he hz k
    have ht := hC _ (isSmoothFamily_timeDeriv hz 1)
    have hs (i : Fin 3) := hC _ (isSmoothFamily_sliceDeriv he hz i)
    have hS : sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) (k + 1) (cylinderField z) =
        sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (cylinderField z) +
          (sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (cylinderField (timeDeriv 1 z)) +
            ∑ i, sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k
              (cylinderField (sliceDeriv e i z))) := by
      rw [sobolevSize_succ, Fin.sum_univ_succ, cylinderField_timeDeriv (e := e) hz]
      simp only [cylinderField_sliceDeriv hz]
    have h0 (w : ℝ → MonopoleFloer.Field Y) : 0 ≤ pathNormNat e k w := Real.sqrt_nonneg _
    have h5 : ENNReal.ofReal (pathNormNat e k z + pathNormNat e k (timeDeriv 1 z) +
        ∑ i, pathNormNat e k (sliceDeriv e i z)) = ENNReal.ofReal (pathNormNat e k z) +
          (ENNReal.ofReal (pathNormNat e k (timeDeriv 1 z)) +
            ∑ i, ENNReal.ofReal (pathNormNat e k (sliceDeriv e i z))) := by
      rw [ENNReal.ofReal_add (add_nonneg (h0 _) (h0 _)) (Finset.sum_nonneg fun i _ ↦ h0 _),
        ENNReal.ofReal_add (h0 _) (h0 _), ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 _, add_assoc]
    rw [hS, ENNReal.coe_mul]
    constructor
    · refine (ENNReal.ofReal_le_ofReal h4).trans ?_
      rw [h5]
      refine le_trans ?_ (mul_le_mul' (le_mul_of_one_le_left zero_le
        (by norm_num : (1 : ℝ≥0∞) ≤ ((5 : ℝ≥0) : ℝ≥0∞))) le_rfl)
      rw [mul_add, mul_add, Finset.mul_sum]
      exact add_le_add (hC z hz).1 (add_le_add ht.1 (Finset.sum_le_sum fun i _ ↦ (hs i).1))
    · set N := ENNReal.ofReal (pathNormNat e (k + 1) z)
      have h6 {w : ℝ → MonopoleFloer.Field Y} (hw : pathNormNat e k w ≤ pathNormNat e (k + 1) z) :
          C * ENNReal.ofReal (pathNormNat e k w) ≤ C * N :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw)
      refine (add_le_add ((hC z hz).2.trans (h6 h1)) (add_le_add (ht.2.trans (h6 h2))
        (Finset.sum_le_sum fun i _ ↦ (hs i).2.trans (h6 (h3 i))))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      push_cast
      ring

end FurtherProofs.MonopoleKnot
