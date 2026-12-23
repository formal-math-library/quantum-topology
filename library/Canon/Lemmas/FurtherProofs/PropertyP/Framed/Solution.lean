/-
Energy, charge and solutions of the perturbed equation of anti-self-duality on a twisted framed
four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Solutions, energy and charge

The energy of a connection is the integral of the square of its curvature, and its charge is the
second Chern number of the bundle on the covering, relative to the ends.  The energy is the norm
of the self-dual part plus a multiple of the charge.  Both are invariant under gauge
transformations.

## Main definitions

* `FurtherProofs.PropertyP.energyDensity he A`, `FurtherProofs.PropertyP.chargeDensity he A`.
* `FurtherProofs.PropertyP.charge he A`: the charge.
* `FurtherProofs.PropertyP.IsSolution he P A`: the connections of finite energy with
  `F⁺ + P A = 0`.
* `FurtherProofs.PropertyP.IsGaugeEquivalent e q A B`: equivalence under gauge transformations.

## Main results

* `FurtherProofs.PropertyP.energyDensity_eq`: energy and charge.
* `FurtherProofs.PropertyP.IsSolution.integral_energyDensity`: the energy of a solution.
* `FurtherProofs.PropertyP.IsSolution.gaugeTransform`,
  `FurtherProofs.PropertyP.charge_gaugeTransform`: gauge invariance.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The values of a gauge transformation are not zero. -/
theorem ne_zero_of_mem_gaugeGroup {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) (x : M) : u x ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hu.2.1 x])

/-- The inverse of a gauge transformation. -/
theorem inv_mem_gaugeGroup {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) :
    (fun x => (u x)⁻¹) ∈ gaugeGroup I q := by
  refine ⟨fun x => ?_, fun x => by simp [hu.2.1 x], fun g x => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ Inv.inv (u x) := by
      simpa [Ring.inverse_eq_inv'] using
        contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) (ne_zero_of_mem_gaugeGroup hu x))
    exact h1.comp_contMDiffAt (hu.1 x)
  · have h := hu.2.2 g x
    have h0 := ne_zero_of_mem_gaugeGroup hu x
    have h1 := ne_zero_of_mem_gaugeGroup hu (g • x)
    rw [inv_mul_eq_iff_eq_mul₀ h1, ← mul_assoc, h, mul_assoc, mul_inv_cancel₀ h0, mul_one]

variable (e q) in
/-- The form `B` is a transform of the form `A` by a gauge transformation of determinant one. -/
def IsGaugeEquivalent (A B : ι → M → ℍ[ℝ]) : Prop :=
  ∃ u ∈ gaugeGroup I q, gaugeTransform e u A = B

theorem IsGaugeEquivalent.refl (A : ι → M → ℍ[ℝ]) : IsGaugeEquivalent e q A A :=
  ⟨1, (gaugeGroup I q).one_mem, gaugeTransform_one A⟩

theorem IsGaugeEquivalent.symm {A B : ι → M → ℍ[ℝ]} (h : IsGaugeEquivalent e q A B) :
    IsGaugeEquivalent e q B A := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨_, inv_mem_gaugeGroup hu, ?_⟩
  rw [← gaugeTransform_mul (hu.1.mdifferentiable (by simp))
    ((inv_mem_gaugeGroup hu).1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hu)]
  have h1 : (u * fun x => (u x)⁻¹) = 1 :=
    funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x)
  rw [h1, gaugeTransform_one]

theorem IsGaugeEquivalent.trans {A B C : ι → M → ℍ[ℝ]} (h : IsGaugeEquivalent e q A B)
    (h' : IsGaugeEquivalent e q B C) : IsGaugeEquivalent e q A C := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨u * v, (gaugeGroup I q).mul_mem hu hv, gaugeTransform_mul
    (hu.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hu) A⟩

end Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])

/-- The square of the curvature at a point. -/
def energyDensity (x : M) : ℝ :=
  ∑ i : Fin 3, (‖curvature he A 0 i.succ x‖ ^ 2 +
    ‖curvature he A (i + 1).succ (i + 2).succ x‖ ^ 2)

/-- The density of the second Chern number, up to a factor: minus the pairing of the components of
the curvature on complementary planes. -/
def chargeDensity (x : M) : ℝ :=
  -∑ i : Fin 3, inner ℝ (curvature he A 0 i.succ x) (curvature he A (i + 1).succ (i + 2).succ x)

theorem energyDensity_nonneg (x : M) : 0 ≤ energyDensity he A x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- **The energy is the norm of the self-dual part plus twice the charge.** -/
theorem energyDensity_eq (x : M) : energyDensity he A x =
    ∑ i, ‖selfDualCurvature he A i x‖ ^ 2 + 2 * chargeDensity he A x := by
  simp only [energyDensity, chargeDensity, selfDualCurvature, selfDual, norm_add_sq_real,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem abs_chargeDensity_le (x : M) : |chargeDensity he A x| ≤ energyDensity he A x := by
  rw [chargeDensity, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ a ^ 2 + b ^ 2 := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b), mul_nonneg ha hb]
  exact (abs_real_inner_le_norm _ _).trans (h _ _ (norm_nonneg _) (norm_nonneg _))

variable {he A}

/-- Conjugation by a unit quaternion preserves pairings. -/
theorem inner_conj {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (v w : ℍ[ℝ]) :
    inner ℝ (u⁻¹ * v * u) (u⁻¹ * w * u) = inner ℝ v w := by
  have h : ∀ z : ℍ[ℝ], ‖u⁻¹ * z * u‖ = ‖z‖ := fun z => by simp [hu]
  have h1 := norm_add_sq_real (u⁻¹ * v * u) (u⁻¹ * w * u)
  rw [← add_mul, ← mul_add, h, h, h, norm_add_sq_real] at h1
  linarith

section Group

variable [CompleteSpace E] (hA : IsConnection I q A) (h : IsTwist e q)

include hA h

/-- The group preserves the energy density of a connection. -/
theorem IsConnection.energyDensity_smul (g : G) (x : M) :
    energyDensity he A (g • x) = energyDensity he A x := by
  simp [energyDensity, hA.isTwisted_curvature h _ _ g x, h.norm_eq_one g]

/-- The group preserves the charge density of a connection. -/
theorem IsConnection.chargeDensity_smul (g : G) (x : M) :
    chargeDensity he A (g • x) = chargeDensity he A x := by
  have h1 : ∀ v w : ℍ[ℝ], inner ℝ (q g * v * (q g)⁻¹) (q g * w * (q g)⁻¹) = inner ℝ v w :=
    fun v w => by simpa using inner_conj (u := (q g)⁻¹) (by simp [h.norm_eq_one g]) v w
  simp only [chargeDensity, hA.isTwisted_curvature h _ _ g x, h1]

end Group

variable [FiniteDimensional ℝ E]

section Invariance

variable [BoundarylessManifold I M] {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q)
  (hA : IsConnection I q A)

include hu hA

/-- The energy density is gauge invariant. -/
theorem energyDensity_gaugeTransform (x : M) :
    energyDensity he (gaugeTransform e u A) x = energyDensity he A x := by
  simp [energyDensity, curvature_gaugeTransform he hu.1 (ne_zero_of_mem_gaugeGroup hu)
    (fun i => (hA i).1), hu.2.1 x]

/-- The charge density is gauge invariant. -/
theorem chargeDensity_gaugeTransform (x : M) :
    chargeDensity he (gaugeTransform e u A) x = chargeDensity he A x := by
  simp only [chargeDensity, curvature_gaugeTransform he hu.1 (ne_zero_of_mem_gaugeGroup hu)
    (fun i => (hA i).1), inner_conj (hu.2.1 x)]

end Invariance

/-- The curvature of a smooth form is smooth. -/
theorem contMDiff_curvature {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j : ι) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (curvature he A i j) := by
  have hd : ∀ k l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e k (A l)) := fun k l =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) (hA l)
  have hm : ∀ k l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => A k x * A l x := fun k l =>
    contDiff_mul.comp_contMDiff ((hA k).prodMk_space (hA l))
  exact (((hd i j).sub (hd j i)).sub (ContMDiff.sum fun k _ =>
    (contMDiff_structureFunction he i j k).smul (hA k))).add ((hm i j).sub (hm j i))

theorem IsConnection.continuous_energyDensity (hA : IsConnection I q A) :
    Continuous (energyDensity he A) := by
  have h := fun i j => (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
  exact continuous_finsetSum _ fun i _ => ((h _ _).norm.pow 2).add ((h _ _).norm.pow 2)

theorem IsConnection.continuous_chargeDensity (hA : IsConnection I q A) :
    Continuous (chargeDensity he A) := by
  have h := fun i j => (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
  exact (continuous_finsetSum _ fun i _ => (h _ _).inner (h _ _)).neg

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (he A) in
/-- The charge of a connection: the second Chern number of the bundle on the covering, relative to
the ends.  It is positive for anti-self-dual connections. -/
def charge : ℝ :=
  (2 * Real.pi ^ 2)⁻¹ * ∫ x, chargeDensity he A x ∂frameVolume e

variable (he) in
/-- The connection `A` has finite energy and solves the equation `F⁺ + P A = 0`. -/
structure IsSolution (P : Perturbation (I := I) e q) (A : Fin 4 → M → ℍ[ℝ]) : Prop where
  isConnection : IsConnection I q A
  selfDualCurvature_add (i : Fin 3) (x : M) : selfDualCurvature he A i x + P.toFun A i x = 0
  integrable : Integrable (energyDensity he A) (frameVolume e)

variable {P : Perturbation (I := I) e q}

namespace IsSolution

variable (hA : IsSolution he P A)

include hA

theorem integrable_chargeDensity : Integrable (chargeDensity he A) (frameVolume e) :=
  hA.integrable.mono' hA.isConnection.continuous_chargeDensity.aestronglyMeasurable
    (ae_of_all _ fun x => abs_chargeDensity_le he A x)

/-- **The energy of a solution**: its charge and the norm of the perturbation. -/
theorem integral_energyDensity : ∫ x, energyDensity he A x ∂frameVolume e =
    4 * Real.pi ^ 2 * charge he A + ∫ x, ∑ i, ‖P.toFun A i x‖ ^ 2 ∂frameVolume e := by
  have h : ∀ x, energyDensity he A x = ∑ i, ‖P.toFun A i x‖ ^ 2 + 2 * chargeDensity he A x :=
    fun x => by
      rw [energyDensity_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), norm_neg]
  have hc := hA.integrable_chargeDensity.const_mul 2
  have hp : Integrable (fun x => ∑ i, ‖P.toFun A i x‖ ^ 2) (frameVolume e) := by
    refine (hA.integrable.sub hc).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, h x, add_sub_cancel_right]
  rw [integral_congr_ae (ae_of_all _ h), integral_add hp hc, integral_const_mul, charge]
  field_simp
  ring

end IsSolution

variable [BoundarylessManifold I M] {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q)

include hu

/-- The charge is gauge invariant. -/
theorem charge_gaugeTransform (hA : IsConnection I q A) :
    charge he (gaugeTransform e u A) = charge he A := by
  simp only [charge, chargeDensity_gaugeTransform hu hA]

/-- **Transforms of solutions are solutions.** -/
theorem IsSolution.gaugeTransform (h : IsTwist e q) (hA : IsSolution he P A) :
    IsSolution he P (gaugeTransform e u A) where
  isConnection := hA.isConnection.gaugeTransform h he hu
  selfDualCurvature_add i x := by
    rw [selfDualCurvature_gaugeTransform he hu.1 (ne_zero_of_mem_gaugeGroup hu)
      (fun i => (hA.isConnection i).1), P.gaugeTransform i x hA.isConnection hu, ← add_mul,
      ← mul_add, hA.selfDualCurvature_add, mul_zero, zero_mul]
  integrable := hA.integrable.congr (ae_of_all _ fun x =>
    (energyDensity_gaugeTransform hu hA.isConnection x).symm)

end FurtherProofs.PropertyP
