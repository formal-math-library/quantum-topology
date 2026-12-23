/-
Frames that a connection over the plane moves by numbers.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Plane
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Parallel frames

If a connection over the plane multiplies all members of a frame with one number in each direction,
the two covariant derivatives commute up to a number.

## Main result

* `LaszloRoute.exists_planeDeriv_sub_eq`
-/

noncomputable section

open Filter Topology
open scoped ContDiff
open FurtherTheory.Faithful

namespace LaszloRoute

variable {X : Type*} {d : ℕ} {e : Fin d → ℝ × ℝ → X → ℂ} {S : ℝ × ℝ → X → ℂ} {z : ℝ × ℝ}

/-- The covariant derivative of a combination of functions. -/
theorem planeDeriv_sum {A : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {v : ℝ × ℝ} {f : Fin d → ℝ × ℝ → ℂ}
    (hS : ∀ᶠ z in 𝓝 z, S z = ∑ i, f i z • e i z) (hf : ∀ i, DifferentiableAt ℝ (f i) z)
    (he : ∀ i x, DifferentiableAt ℝ (fun z => e i z x) z) :
    planeDeriv A v S z =
      ∑ i, (fderiv ℝ (f i) z v • e i z + f i z • planeDeriv A v (e i) z) := by
  funext x
  have h1 : (fun z => S z x) =ᶠ[𝓝 z] fun z => ∑ i, f i z * e i z x := by
    filter_upwards [hS] with z hz
    simp [hz]
  have h2 : HasFDerivAt (fun z => ∑ i, f i z * e i z x) _ z :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hf i).hasFDerivAt.mul (he i x).hasFDerivAt
  rw [planeDeriv, h1.fderiv_eq, h2.fderiv, hS.self_of_nhds]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    planeDeriv, sum_apply, add_apply, smul_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The covariant derivatives commute up to a number** on the combinations of a frame of which
all members are multiplied with one number in each direction. -/
theorem exists_planeDeriv_sub_eq {A₁ A₂ : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {f : Fin d → ℝ × ℝ → ℂ}
    (he : ∀ i x, ContDiff ℝ ∞ fun z => e i z x) (hi : LinearIndependent ℂ fun i => e i z)
    (hA₁ : ∀ i x, ContDiffAt ℝ ∞ (fun z => A₁ z (e i z) x) z)
    (hA₂ : ∀ i x, ContDiffAt ℝ ∞ (fun z => A₂ z (e i z) x) z)
    (h₁ : ∀ᶠ z in 𝓝 z, ∃ a : ℂ, ∀ i, planeDeriv A₁ (1, 0) (e i) z = a • e i z)
    (h₂ : ∀ᶠ z in 𝓝 z, ∃ a : ℂ, ∀ i, planeDeriv A₂ (0, 1) (e i) z = a • e i z)
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) z) (hS : ∀ᶠ z in 𝓝 z, S z = ∑ i, f i z • e i z) :
    ∃ r : ℂ, planeDeriv A₁ (1, 0) (planeDeriv A₂ (0, 1) S) z -
      planeDeriv A₂ (0, 1) (planeDeriv A₁ (1, 0) S) z = r • S z := by
  -- the numbers are smooth
  have key : ∀ (A : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (v : ℝ × ℝ),
      (∀ i x, ContDiffAt ℝ ∞ (fun z => A z (e i z) x) z) →
      (∀ᶠ z in 𝓝 z, ∃ a : ℂ, ∀ i, planeDeriv A v (e i) z = a • e i z) →
        ∃ a : ℝ × ℝ → ℂ, ContDiffAt ℝ ∞ a z ∧
          ∀ᶠ z in 𝓝 z, ∀ i, planeDeriv A v (e i) z = a z • e i z := by
    intro A v hA h
    rcases isEmpty_or_nonempty (Fin d) with hd | ⟨⟨i⟩⟩
    · exact ⟨0, contDiffAt_const, .of_forall fun z i => isEmptyElim i⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 (hi.ne_zero i)
      have hx' : ∀ᶠ z in 𝓝 z, e i z x ≠ 0 := (he i x).continuous.continuousAt.eventually_ne hx
      refine ⟨fun z => planeDeriv A v (e i) z x * (e i z x)⁻¹, ?_, ?_⟩
      · have h1 : ContDiff ℝ ∞ fun z => fderiv ℝ (fun z => e i z x) z v :=
          ((he i x).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        exact (h1.contDiffAt.sub (hA i x)).mul ((he i x).contDiffAt.inv hx)
      · filter_upwards [h, hx'] with z ⟨a, ha⟩ hz j
        rw [ha j, ha i, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ hz]
  obtain ⟨a, ha, hae⟩ := key A₁ (1, 0) hA₁ h₁
  obtain ⟨b, hb, hbe⟩ := key A₂ (0, 1) hA₂ h₂
  have hed : ∀ i x z, DifferentiableAt ℝ (fun z => e i z x) z := fun i x =>
    (he i x).differentiable (by simp)
  -- the derivative of a combination
  have step : ∀ (A : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (v : ℝ × ℝ) (a : ℝ × ℝ → ℂ)
      (f : Fin d → ℝ × ℝ → ℂ) (S : ℝ × ℝ → X → ℂ), (∀ i, ContDiffAt ℝ ∞ (f i) z) →
      (∀ᶠ z in 𝓝 z, ∀ i, planeDeriv A v (e i) z = a z • e i z) →
      (∀ᶠ z in 𝓝 z, S z = ∑ i, f i z • e i z) →
        ∀ᶠ z in 𝓝 z, planeDeriv A v S z =
          ∑ i, (fderiv ℝ (f i) z v + a z * f i z) • e i z := by
    intro A v a f S hf hae hS
    have h1 : ∀ᶠ z in 𝓝 z, ∀ i, DifferentiableAt ℝ (f i) z := eventually_all.2 fun i =>
      (((hf i).of_le (m := 1) (by simp)).eventually (by simp)).mono fun z h =>
        h.differentiableAt (by simp)
    filter_upwards [h1, hae, hS.eventually_nhds] with z hz hz' hSz
    rw [planeDeriv_sum hSz hz fun i x => hed i x z]
    exact Finset.sum_congr rfl fun i _ => by rw [hz', add_smul, smul_smul, mul_comm]
  have hfd : ∀ (f : ℝ × ℝ → ℂ) (v : ℝ × ℝ), ContDiffAt ℝ ∞ f z →
      ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z v) z := fun f v hf =>
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h3 := step A₂ (0, 1) b f S hf hbe hS
  have h4 := step A₁ (1, 0) a f S hf hae hS
  have h5 := (step A₁ (1, 0) a _ _ (fun i => (hfd (f i) _ (hf i)).add (hb.mul (hf i))) hae
    h3).self_of_nhds
  have h6 := (step A₂ (0, 1) b _ _ (fun i => (hfd (f i) _ (hf i)).add (ha.mul (hf i))) hbe
    h4).self_of_nhds
  refine ⟨fderiv ℝ b z (1, 0) - fderiv ℝ a z (0, 1), ?_⟩
  rw [h5, h6, hS.self_of_nhds, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul, smul_smul]
  congr 1
  have hfi := (hf i).differentiableAt (by simp)
  have had := ha.differentiableAt (by simp)
  have hbd := hb.differentiableAt (by simp)
  have h7 : ∀ v, DifferentiableAt ℝ (fun z => fderiv ℝ (f i) z v) z := fun v =>
    (hfd (f i) v (hf i)).differentiableAt (by simp)
  have h8 : ∀ v w, fderiv ℝ (fun z => fderiv ℝ (f i) z v) z w = fderiv ℝ (fderiv ℝ (f i)) z w v :=
    fun v w => by
      have h9 : DifferentiableAt ℝ (fderiv ℝ (f i)) z :=
        ((hf i).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      rw [fderiv_clm_apply h9 (differentiableAt_const v)]
      simp
  rw [fderiv_fun_add (h7 _) (hbd.fun_mul hfi), fderiv_fun_add (h7 _) (had.fun_mul hfi),
    fderiv_fun_mul hbd hfi, fderiv_fun_mul had hfi]
  have h9 := (((hf i).of_le (m := 2) (by decide)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  simp only [add_apply, smul_apply, smul_eq_mul, h8, h9]
  ring

end LaszloRoute

end
