/-
The curvature of a connection over the plane is a tensor.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Plane
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The curvature of a connection over the plane

The commutator of the two covariant derivatives of a connection in a family of function spaces over
the plane depends, at a point, only on the value of the family of vectors at this point, and
linearly.  If every vector is a value of a family on which the commutator is a multiple of the
family, then the multiple is the same for all.

## Main definition and results

* `FurtherNotions.ProjectiveFlatness.planeCurvature`: the commutator of the covariant derivatives.
* `FurtherNotions.ProjectiveFlatness.exists_planeCurvature_eq`: it is a linear map on the fibre.
* `FurtherNotions.ProjectiveFlatness.eq_smul_of_forall_exists`: when it is one scalar on the fibre.
-/

open Set Topology FurtherTheory.Faithful
open scoped ContDiff

noncomputable section

namespace FurtherNotions.ProjectiveFlatness

variable {X : Type*}

/-- The commutator of the two covariant derivatives of a family of functions over the plane. -/
def planeCurvature (A₁ A₂ : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (S : ℝ × ℝ → X → ℂ) (z : ℝ × ℝ) :
    X → ℂ :=
  planeDeriv A₁ (1, 0) (planeDeriv A₂ (0, 1) S) z -
    planeDeriv A₂ (0, 1) (planeDeriv A₁ (1, 0) S) z

variable {A : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {v : ℝ × ℝ}

/-- The covariant derivative near a point depends on the family near the point only. -/
theorem planeDeriv_congr {S S' : ℝ × ℝ → X → ℂ} {z₀ : ℝ × ℝ} (h : S =ᶠ[𝓝 z₀] S') :
    planeDeriv A v S =ᶠ[𝓝 z₀] planeDeriv A v S' :=
  h.eventuallyEq_nhds.mono fun z hz => funext fun x => by
    rw [planeDeriv, planeDeriv, hz.eq_of_nhds,
      Filter.EventuallyEq.fderiv_eq (hz.mono fun z hz => congrFun hz x)]

/-- The rule of Leibniz for the covariant derivative of a multiple of a family. -/
theorem planeDeriv_smul {w : ℝ × ℝ → ℂ} {f : ℝ × ℝ → X → ℂ} (hw : Differentiable ℝ w)
    (hf : ∀ x, Differentiable ℝ fun z => f z x) :
    planeDeriv A v (fun z => w z • f z) =
      (fun z => fderiv ℝ w z v • f z) + fun z => w z • planeDeriv A v f z := by
  funext z x
  have h := ((hw z).hasFDerivAt.mul (hf x z).hasFDerivAt).fderiv
  have e : fderiv ℝ (fun z => (w z • f z) x) z v =
      w z * fderiv ℝ (fun z => f z x) z v + f z x * fderiv ℝ w z v := by
    rw [show (fun z => (w z • f z) x) = w * fun z => f z x from rfl, h]
    simp
  change fderiv ℝ (fun z => (w z • f z) x) z v - A z (w z • f z) x = fderiv ℝ w z v * f z x +
    w z * (fderiv ℝ (fun z => f z x) z v - A z (f z) x)
  rw [e, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The covariant derivative of a sum of two families. -/
theorem planeDeriv_add {f f' : ℝ × ℝ → X → ℂ} (hf : ∀ x, Differentiable ℝ fun z => f z x)
    (hf' : ∀ x, Differentiable ℝ fun z => f' z x) :
    planeDeriv A v (f + f') = planeDeriv A v f + planeDeriv A v f' := by
  funext z x
  have h := ((hf x z).hasFDerivAt.add (hf' x z).hasFDerivAt).fderiv
  have e : fderiv ℝ (fun z => (f + f') z x) z v =
      fderiv ℝ (fun z => f z x) z v + fderiv ℝ (fun z => f' z x) z v := by
    rw [show (fun z => (f + f') z x) = (fun z => f z x) + fun z => f' z x from rfl, h]
    simp
  change fderiv ℝ (fun z => (f + f') z x) z v - A z (f z + f' z) x =
    fderiv ℝ (fun z => f z x) z v - A z (f z) x + (fderiv ℝ (fun z => f' z x) z v - A z (f' z) x)
  rw [e, map_add, Pi.add_apply]
  ring

/-- The covariant derivative of a finite sum of families. -/
theorem planeDeriv_sum {ι : Type*} (t : Finset ι) {f : ι → ℝ × ℝ → X → ℂ}
    (hf : ∀ i x, Differentiable ℝ fun z => f i z x) :
    planeDeriv A v (∑ i ∈ t, f i) = ∑ i ∈ t, planeDeriv A v (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    funext z x
    simp [planeDeriv]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, planeDeriv_add (hf i) fun x => ?_, ih]
    simpa only [Finset.sum_apply] using Differentiable.fun_sum fun i _ => hf i x

/-- The curvature near a point depends on the family near the point only. -/
theorem planeCurvature_congr {A₁ A₂ : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {S S' : ℝ × ℝ → X → ℂ}
    {z₀ : ℝ × ℝ} (h : S =ᶠ[𝓝 z₀] S') : planeCurvature A₁ A₂ S z₀ = planeCurvature A₁ A₂ S' z₀ :=
  congrArg₂ (· - ·) (planeDeriv_congr (planeDeriv_congr h)).eq_of_nhds
    (planeDeriv_congr (planeDeriv_congr h)).eq_of_nhds

/-- The derivatives of a smooth function of the plane along two vectors commute. -/
theorem fderiv_fderiv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ × ℝ → F}
    (hw : ContDiff ℝ ∞ w) (v v' z : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ w z v) z v' = fderiv ℝ (fun z => fderiv ℝ w z v') z v := by
  have hd := ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have h : ∀ v v', fderiv ℝ (fun z => fderiv ℝ w z v) z v' = fderiv ℝ (fderiv ℝ w) z v' v :=
    fun v v' => by
      rw [(hd.clm_apply (hasFDerivAt_const v z)).fderiv]
      simp
  rw [h, h]
  exact (hw.contDiffAt.isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq v' v

variable {A₁ A₂ : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)}

/-- The curvature commutes with the products with functions. -/
theorem planeCurvature_smul {w : ℝ × ℝ → ℂ} {f : ℝ × ℝ → X → ℂ} (hw : ContDiff ℝ ∞ w)
    (hf : ∀ x, Differentiable ℝ fun z => f z x)
    (h₁ : ∀ x, Differentiable ℝ fun z => planeDeriv A₁ (1, 0) f z x)
    (h₂ : ∀ x, Differentiable ℝ fun z => planeDeriv A₂ (0, 1) f z x) (z : ℝ × ℝ) :
    planeCurvature A₁ A₂ (fun z => w z • f z) z = w z • planeCurvature A₁ A₂ f z := by
  have hd : Differentiable ℝ w := hw.differentiable (by simp)
  have hd' : ∀ v, Differentiable ℝ fun z => fderiv ℝ w z v := fun v =>
    ((hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have e : ∀ {A A' : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {v v' : ℝ × ℝ},
      (∀ x, Differentiable ℝ fun z => planeDeriv A v f z x) →
      planeDeriv A' v' (planeDeriv A v fun z => w z • f z) z =
        fderiv ℝ (fun z => fderiv ℝ w z v) z v' • f z + fderiv ℝ w z v • planeDeriv A' v' f z +
          (fderiv ℝ w z v' • planeDeriv A v f z + w z • planeDeriv A' v' (planeDeriv A v f) z) := by
    intro A A' v v' h
    rw [planeDeriv_smul hd hf, planeDeriv_add (f := fun z => fderiv ℝ w z v • f z)
      (f' := fun z => w z • planeDeriv A v f z) (fun x => (hd' v).mul (hf x))
      fun x => hd.mul (h x), planeDeriv_smul (hd' v) hf, planeDeriv_smul hd h]
    rfl
  rw [planeCurvature, e h₂, e h₁, fderiv_fderiv_comm hw (0, 1) (1, 0), planeCurvature, smul_sub]
  abel

/-- The curvature of a finite sum of families. -/
theorem planeCurvature_sum {ι : Type*} [Fintype ι] {f : ι → ℝ × ℝ → X → ℂ}
    (hf : ∀ i x, Differentiable ℝ fun z => f i z x)
    (h₁ : ∀ i x, Differentiable ℝ fun z => planeDeriv A₁ (1, 0) (f i) z x)
    (h₂ : ∀ i x, Differentiable ℝ fun z => planeDeriv A₂ (0, 1) (f i) z x) (z : ℝ × ℝ) :
    planeCurvature A₁ A₂ (∑ i, f i) z = ∑ i, planeCurvature A₁ A₂ (f i) z := by
  simp only [planeCurvature, planeDeriv_sum _ hf, planeDeriv_sum _ h₁, planeDeriv_sum _ h₂,
    Finset.sum_apply, Finset.sum_sub_distrib]

variable {Sm : (ℝ × ℝ → X → ℂ) → Prop} {W : ℝ × ℝ → Submodule ℂ (X → ℂ)}

/-- **The curvature is a tensor**: at a point it is a linear map on the values of the families. -/
theorem exists_planeCurvature_eq (H : IsPlaneConnection Sm W A₁ A₂) (z₀ : ℝ × ℝ) :
    ∃ Φ : (X → ℂ) →ₗ[ℂ] (X → ℂ), ∀ S, Sm S → (∀ z, S z ∈ W z) →
      planeCurvature A₁ A₂ S z₀ = Φ (S z₀) := by
  obtain ⟨ι, _, f, x, m, hf, hfW, hm, hK⟩ := exists_generators H.contDiff H.frames
    (isCompact_closedBall z₀ 1)
  have hd : ∀ {S}, Sm S → ∀ x, Differentiable ℝ fun z => S z x := fun hS x =>
    (H.contDiff _ hS x).differentiable (by simp)
  have h₁ : ∀ {S}, Sm S → (∀ z, S z ∈ W z) → ∀ x,
      ContDiff ℝ ∞ fun z => planeDeriv A₁ (1, 0) S z x := fun hS hSW x =>
    ((((H.contDiff _ hS x).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (H.contDiff₁ _ hS hSW x))
  have h₂ : ∀ {S}, Sm S → (∀ z, S z ∈ W z) → ∀ x,
      ContDiff ℝ ∞ fun z => planeDeriv A₂ (0, 1) S z x := fun hS hSW x =>
    ((((H.contDiff _ hS x).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (H.contDiff₂ _ hS hSW x))
  refine ⟨∑ i, (∑ j, m i j z₀ • (LinearMap.proj (x j) : (X → ℂ) →ₗ[ℂ] ℂ)).smulRight
    (planeCurvature A₁ A₂ (f i) z₀), fun S hS hSW => ?_⟩
  have hw : ∀ i, ContDiff ℝ ∞ fun z => ∑ j, m i j z * S z (x j) := fun i =>
    ContDiff.sum fun j _ => (hm i j).mul (H.contDiff _ hS _)
  have he : S =ᶠ[𝓝 z₀] ∑ i, fun z => (∑ j, m i j z * S z (x j)) • f i z :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds z₀ one_pos) fun z hz => by
      rw [Finset.sum_apply]
      exact hK z hz _ (hSW z)
  have hSm : ∀ i, Sm fun z => (∑ j, m i j z * S z (x j)) • f i z := fun i => by
    simpa using H.sum_smul Unit (fun _ => fun z => ∑ j, m i j z * S z (x j)) (fun _ => f i)
      (fun _ => hw i) (fun _ => hf i) fun _ => hfW i
  have hW' : ∀ i z, (∑ j, m i j z * S z (x j)) • f i z ∈ W z := fun i z =>
    Submodule.smul_mem _ _ (hfW i z)
  rw [planeCurvature_congr he, planeCurvature_sum (fun i => hd (hSm i))
    (fun i x => (h₁ (hSm i) (hW' i) x).differentiable (by simp))
    (fun i x => (h₂ (hSm i) (hW' i) x).differentiable (by simp)), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [planeCurvature_smul (hw i) (hd (hf i))
    (fun x => (h₁ (hf i) (hfW i) x).differentiable (by simp))
    (fun x => (h₂ (hf i) (hfW i) x).differentiable (by simp))]
  simp

/-- A linear map that multiplies every vector of a space of functions by a number multiplies all of
them by the same. -/
theorem eq_smul_of_forall_exists {Φ : (X → ℂ) →ₗ[ℂ] (X → ℂ)} {V : Submodule ℂ (X → ℂ)}
    (h : ∀ s ∈ V, s ≠ 0 → ∃ r : ℂ, Φ s = r • s) {t : X → ℂ} (ht : t ∈ V) (ht0 : t ≠ 0) {r : ℂ}
    (hr : Φ t = r • t) {s : X → ℂ} (hs : s ∈ V) : Φ s = r • s := by
  by_cases hst : ∃ a : ℂ, s = a • t
  · obtain ⟨a, rfl⟩ := hst
    rw [map_smul, hr, smul_comm]
  · have hs0 : s ≠ 0 := fun h0 => hst ⟨0, by rw [h0, zero_smul]⟩
    have hst0 : s + t ≠ 0 := fun h0 => hst ⟨-1, by rw [neg_one_smul, eq_neg_of_add_eq_zero_left h0]⟩
    obtain ⟨a, ha⟩ := h s hs hs0
    obtain ⟨b, hb⟩ := h (s + t) (add_mem hs ht) hst0
    rw [map_add, ha, hr] at hb
    have h1 : (a - b) • s = (b - r) • t := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, hb, smul_add, add_comm]
    have h2 : a = b := by
      by_contra hab
      exact hst ⟨(a - b)⁻¹ * (b - r), by
        rw [mul_smul, ← h1, inv_smul_smul₀ (sub_ne_zero.2 hab)]⟩
    have h3 : b = r := by
      rw [h2, sub_self, zero_smul] at h1
      exact sub_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_right ht0)
    rw [ha, h2, h3]

end FurtherNotions.ProjectiveFlatness

end
