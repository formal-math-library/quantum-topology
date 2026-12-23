/-
Means over the slices of a flat cylinder over a torus.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Periodic
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy

/-!
# Means over flat tori

The slices of the slab of four-space with times in `J` are covered by the boxes with sides `ℓ`.  The
mean over such a box of a function which is periodic for the lattice is the mean over the torus.

## Main definitions

* `FurtherProofs.PropertyP.torusPoint ℓ`: the coordinates of the cylinder.
* `FurtherProofs.PropertyP.sliceMean ℓ f t`: the mean of `f` over the slice at time `t`.

## Main results

* `FurtherProofs.PropertyP.hasDerivAt_sliceMean`: the derivative of a mean.
* `FurtherProofs.PropertyP.sliceMean_pd_succ`: derivatives along the slices have mean zero.
* `FurtherProofs.PropertyP.sliceMean_integral_translate`: means of averages over segments.
-/

open scoped ContDiff Topology
open Set MeasureTheory Gauge.CurvatureEstimates EllipticTorus

noncomputable section

namespace FurtherProofs.PropertyP

/-- The point of four-space with time `t` and coordinates `y` on the torus with sides `ℓ`. -/
def torusPoint (ℓ : Fin 3 → ℝ) : ℝ × (Fin 3 → ℝ) →L[ℝ] Space 4 :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).smulRight (basisVec 0) +
    ∑ i, ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).smulRight
      (ℓ i • basisVec i.succ)

variable {ℓ : Fin 3 → ℝ} {J : Set ℝ}

/-- The time of a point. -/
theorem torusPoint_apply_zero (p : ℝ × (Fin 3 → ℝ)) : torusPoint ℓ p 0 = p.1 := by
  simp [torusPoint]

/-- The coordinates of a point in space. -/
theorem torusPoint_apply_succ (p : ℝ × (Fin 3 → ℝ)) (i : Fin 3) :
    torusPoint ℓ p i.succ = ℓ i * p.2 i := by
  simp [torusPoint, Pi.single_apply, mul_comm]

/-- The direction of time. -/
theorem torusPoint_time : torusPoint ℓ (1, 0) = basisVec 0 := by
  simp [torusPoint]

/-- The directions of the sides of the torus. -/
theorem torusPoint_single (hℓ : ∀ i, 0 < ℓ i) (i : Fin 3) :
    torusPoint ℓ (0, Pi.single i (ℓ i)⁻¹) = basisVec i.succ := by
  simp only [torusPoint, add_apply, FunLike.coe_sum, Finset.sum_apply]
  simp [Pi.single_apply, smul_smul, (hℓ i).ne']

/-- A point lies in the slab if its time does. -/
theorem torusPoint_mem_slab {p : ℝ × (Fin 3 → ℝ)} : torusPoint ℓ p ∈ slab J ↔ p.1 ∈ J := by
  rw [slab, mem_ofPred_eq, torusPoint_apply_zero]

/-- The mean of a function over the slice at time `t`. -/
def sliceMean (ℓ : Fin 3 → ℝ) (f : Space 4 → ℝ) (t : ℝ) : ℝ :=
  ∫ y in unitCube (Fin 3), f (torusPoint ℓ (t, y))

variable {f g : Space 4 → ℝ} {t : ℝ}

/-- The restriction of a continuous function to a slice. -/
theorem continuous_slice (hf : ContinuousOn f (slab J)) (ht : t ∈ J) :
    Continuous fun y => f (torusPoint ℓ (t, y)) :=
  hf.comp_continuous (by fun_prop) fun _ => torusPoint_mem_slab.2 ht

/-- Means are monotone. -/
theorem sliceMean_mono (hf : Continuous fun y => f (torusPoint ℓ (t, y)))
    (hg : Continuous fun y => g (torusPoint ℓ (t, y))) (h : ∀ x : Space 4, x 0 = t → f x ≤ g x) :
    sliceMean ℓ f t ≤ sliceMean ℓ g t :=
  setIntegral_mono (integrableOn_unitCube hf) (integrableOn_unitCube hg) fun _ =>
    h _ (torusPoint_apply_zero _)

/-- The mean of a multiple. -/
theorem sliceMean_const_mul (c : ℝ) : sliceMean ℓ (fun x => c * f x) t = c * sliceMean ℓ f t :=
  integral_const_mul _ _

/-- The mean of a sum. -/
theorem sliceMean_add (hf : Continuous fun y => f (torusPoint ℓ (t, y)))
    (hg : Continuous fun y => g (torusPoint ℓ (t, y))) :
    sliceMean ℓ (fun x => f x + g x) t = sliceMean ℓ f t + sliceMean ℓ g t :=
  integral_add (integrableOn_unitCube hf) (integrableOn_unitCube hg)

/-- The mean of a non-negative function is non-negative. -/
theorem sliceMean_nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ sliceMean ℓ f t :=
  integral_nonneg fun _ => hf _

/-- The mean of a finite sum. -/
theorem sliceMean_sum {κ : Type*} (K : Finset κ) {f : κ → Space 4 → ℝ}
    (hf : ∀ k ∈ K, Continuous fun y => f k (torusPoint ℓ (t, y))) :
    sliceMean ℓ (fun x => ∑ k ∈ K, f k x) t = ∑ k ∈ K, sliceMean ℓ (f k) t :=
  integral_finsetSum K fun k hk => integrableOn_unitCube (hf k hk)

/-- **The derivative of a mean** is the mean of the derivative. -/
theorem hasDerivAt_sliceMean (hJ : IsOpen J) (hf : ContDiffOn ℝ ∞ f (slab J)) (ht : t ∈ J) :
    HasDerivAt (sliceMean ℓ f) (sliceMean ℓ (pd 0 f) t) t := by
  have hS := isOpen_slab hJ
  have hf' : ContinuousOn (pd 0 f) (slab J) := (contDiffOn_pd hS hf 0).continuousOn
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds ht)
  have hK : IsCompact (torusPoint ℓ '' (Metric.closedBall t ε ×ˢ Icc (0 : Fin 3 → ℝ) 1)) :=
    ((isCompact_closedBall t ε).prod isCompact_Icc).image (torusPoint ℓ).continuous
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf'.mono (by
    rintro _ ⟨p, hp, rfl⟩
    exact torusPoint_mem_slab.2 (hball hp.1)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (F' := fun τ y => pd 0 f (torusPoint ℓ (τ, y))) (Metric.closedBall_mem_nhds t hε)
    (Filter.eventually_of_mem (hJ.mem_nhds ht) fun τ hτ =>
      (continuous_slice hf.continuousOn hτ).aestronglyMeasurable)
    (integrableOn_unitCube (continuous_slice hf.continuousOn ht))
    (continuous_slice hf' ht).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_unitCube).mono fun y hy τ hτ =>
      hM _ ⟨(τ, y), ⟨hτ, unitCube_subset_Icc hy⟩, rfl⟩)
    (integrableOn_const (by simp [volume_unitCube]))
    (Filter.Eventually.of_forall fun y τ hτ => ?_)).2
  have h1 : HasDerivAt (fun τ : ℝ => torusPoint ℓ (τ, y)) (basisVec 0) τ := by
    have h2 : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : Fin 3 → ℝ)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)
    have h3 := (torusPoint ℓ).hasFDerivAt.comp_hasDerivAt τ h2
    rwa [torusPoint_time] at h3
  exact (differentiableAt_of_contDiffOn hS hf
    (torusPoint_mem_slab.2 (hball hτ))).hasFDerivAt.comp_hasDerivAt τ h1

/-- Functions which are periodic for the lattice of the torus. -/
def IsSlicePeriodic (ℓ : Fin 3 → ℝ) (J : Set ℝ) {W : Type*} (f : Space 4 → W) : Prop :=
  ∀ x ∈ slab J, ∀ n : Fin 3 → ℤ, f (x + torusPoint ℓ (0, fun i => n i)) = f x

/-- The restriction of a periodic function to a slice is periodic. -/
theorem IsSlicePeriodic.isPeriodic {W : Type*} {f : Space 4 → W} (hf : IsSlicePeriodic ℓ J f)
    (ht : t ∈ J) : IsPeriodic fun y => f (torusPoint ℓ (t, y)) := fun y n => by
  refine Eq.trans (congrArg f ?_) (hf (torusPoint ℓ (t, y)) (torusPoint_mem_slab.2 ht) n)
  rw [← map_add]
  simp

/-- **Means do not change under translations of the slices.** -/
theorem sliceMean_translate (hf : IsSlicePeriodic ℓ J f) (ht : t ∈ J) (v : Fin 3 → ℝ) :
    sliceMean ℓ (fun x => f (x + torusPoint ℓ (0, v))) t = sliceMean ℓ f t := by
  rw [sliceMean, sliceMean, ← integral_translate (hf.isPeriodic ht) v]
  simp only [← map_add, Prod.mk_add_mk, add_zero]

/-- The vectors along the slices in the coordinates of the torus. -/
theorem exists_torusPoint_eq (hℓ : ∀ i, 0 < ℓ i) {v : Space 4} (hv : v 0 = 0) :
    ∃ w : Fin 3 → ℝ, torusPoint ℓ (0, w) = v := by
  refine ⟨fun i => v i.succ / ℓ i, ?_⟩
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [torusPoint_apply_zero, hv]
  · rw [torusPoint_apply_succ, mul_div_cancel₀ _ (hℓ i).ne']

/-- The mean of the averages over segments of a fixed length and direction. -/
theorem sliceMean_integral_translate (hℓ : ∀ i, 0 < ℓ i) (hf : ContinuousOn f (slab J))
    (hp : IsSlicePeriodic ℓ J f) (ht : t ∈ J) {v : Space 4} (hv : v 0 = 0) :
    sliceMean ℓ (fun x => ∫ τ in (0 : ℝ)..1, f (x + τ • v)) t = sliceMean ℓ f t := by
  obtain ⟨w, rfl⟩ := exists_torusPoint_eq hℓ hv
  have hc : Continuous fun p : ℝ × (Fin 3 → ℝ) =>
      f (torusPoint ℓ (t, p.2) + p.1 • torusPoint ℓ (0, w)) :=
    hf.comp_continuous (by fun_prop) fun p =>
      add_smul_mem_slab (torusPoint_apply_zero _) (torusPoint_mem_slab.2 ht) _
  have h1 : Integrable (Function.uncurry fun (τ : ℝ) (y : Fin 3 → ℝ) =>
      f (torusPoint ℓ (t, y) + τ • torusPoint ℓ (0, w)))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict (unitCube (Fin 3)))) := by
    rw [Measure.prod_restrict, uIoc_of_le (zero_le_one' ℝ)]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self unitCube_subset_Icc)
  rw [sliceMean, ← intervalIntegral_integral_swap h1]
  have h2 : ∀ τ : ℝ, ∫ y in unitCube (Fin 3), f (torusPoint ℓ (t, y) + τ • torusPoint ℓ (0, w)) =
      sliceMean ℓ f t := fun τ => by
    rw [← sliceMean_translate hp ht (τ • w), sliceMean, ← map_smul]
    simp
  simp [h2]

/-- **Derivatives along the slices have mean zero.** -/
theorem sliceMean_pd_succ (hJ : IsOpen J) (hℓ : ∀ i, 0 < ℓ i) (hf : ContDiffOn ℝ ∞ f (slab J))
    (hp : IsSlicePeriodic ℓ J f) (ht : t ∈ J) (i : Fin 3) : sliceMean ℓ (pd i.succ f) t = 0 := by
  have hS := isOpen_slab hJ
  have h1 : ContDiff ℝ ∞ fun y => f (torusPoint ℓ (t, y)) := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    exact (hf.contDiffAt (hS.mem_nhds (torusPoint_mem_slab.2 ht))).comp y
      ((torusPoint ℓ).contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have h2 := integral_fderiv_apply_eq_zero (E := ℂ)
    (g := fun y => (f (torusPoint ℓ (t, y)) : ℂ)) ((hp.isPeriodic ht).comp _)
    ((Complex.ofRealCLM.contDiff.comp h1).of_le (by exact_mod_cast le_top))
    (Pi.single i (ℓ i)⁻¹)
  have h3 : ∀ y, fderiv ℝ (fun y => (f (torusPoint ℓ (t, y)) : ℂ)) y (Pi.single i (ℓ i)⁻¹) =
      ((pd i.succ f (torusPoint ℓ (t, y)) : ℝ) : ℂ) := fun y => by
    have h4 : HasFDerivAt (fun y : Fin 3 → ℝ => torusPoint ℓ (t, y))
        ((torusPoint ℓ).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))) y :=
      (torusPoint ℓ).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
    have h5 := Complex.ofRealCLM.hasFDerivAt.comp y ((differentiableAt_of_contDiffOn hS hf
      (torusPoint_mem_slab.2 ht)).hasFDerivAt.comp y h4)
    have h6 : (fun y => (f (torusPoint ℓ (t, y)) : ℂ)) =
      Complex.ofRealCLM ∘ f ∘ fun y => torusPoint ℓ (t, y) := rfl
    rw [h6, h5.fderiv]
    simp [pd, torusPoint_single hℓ]
  simp only [h3, integral_complex_ofReal] at h2
  exact_mod_cast h2

end FurtherProofs.PropertyP
