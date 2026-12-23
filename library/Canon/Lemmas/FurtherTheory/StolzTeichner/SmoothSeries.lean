import Canon.Lemmas.FloerApplications.Taubes.PeriodicFields
import Canon.Lemmas.FurtherTheory.StolzTeichner.SmoothConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Series of powers

The series of the powers of a smooth function of absolute value one with rapidly decreasing
coefficients converges with all derivatives.

## Main results

* `FurtherTheory.exists_tendstoSmooth_sum_zpow`: the convergence.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory

variable {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} (u : (smoothFunctions V)ˣ)

theorem partialDeriv_zpow (i : Fin p) (k : ℤ) : partialDeriv i (u ^ k).val =
    (k : ℂ) • (u⁻¹.val * partialDeriv i u.val * (u ^ k).val) := by
  let D : (smoothFunctions V)ˣ →* Multiplicative (smoothFunctions V) :=
    MonoidHom.mk' (fun v => .ofAdd (v⁻¹.val * partialDeriv i v.val)) fun v w => by
      rw [← ofAdd_add, Units.val_mul, partialDeriv_mul, mul_inv, Units.val_mul]
      congr 1
      linear_combination (partialDeriv i v.val * v⁻¹.val) * w.inv_mul +
        (partialDeriv i w.val * w⁻¹.val) * v.inv_mul
  have h : (u ^ k)⁻¹.val * partialDeriv i (u ^ k).val = k • (u⁻¹.val * partialDeriv i u.val) :=
    congrArg Multiplicative.toAdd (map_zpow D u k)
  rw [← one_mul (partialDeriv i (u ^ k).val), ← (u ^ k).mul_inv, mul_assoc, h,
    Int.cast_smul_eq_zsmul, mul_smul_comm, mul_comm]

/-- The derivatives of the powers are combinations of powers with polynomial coefficients. -/
theorem derivative_zpow_mem_span (w : List (Fin p)) :
    (fun k : ℤ => derivative w (u ^ k).val) ∈ Submodule.span ℂ
      (range fun (a : ℕ × smoothFunctions V) (k : ℤ) => (k : ℂ) ^ a.1 • (a.2 * (u ^ k).val)) := by
  induction w with
  | nil => exact Submodule.subset_span ⟨(0, 1), funext fun k => by simp [derivative]⟩
  | cons i w ih =>
    have h : ∀ x ∈ Submodule.span ℂ (range fun (a : ℕ × smoothFunctions V) (k : ℤ) =>
        (k : ℂ) ^ a.1 • (a.2 * (u ^ k).val)), (fun k => partialDeriv i (x k)) ∈ Submodule.span ℂ
          (range fun (a : ℕ × smoothFunctions V) (k : ℤ) =>
            (k : ℂ) ^ a.1 • (a.2 * (u ^ k).val)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨j, g⟩, rfl⟩ := hx
        have e : (fun k : ℤ => partialDeriv i ((k : ℂ) ^ j • (g * (u ^ k).val))) =
            (fun k : ℤ => (k : ℂ) ^ j • (partialDeriv i g * (u ^ k).val)) + fun k : ℤ =>
              (k : ℂ) ^ (j + 1) • (g * (u⁻¹.val * partialDeriv i u.val) * (u ^ k).val) :=
          funext fun k => by
          rw [Pi.add_apply, map_smul, partialDeriv_mul, partialDeriv_zpow, mul_smul_comm, smul_add,
            smul_smul, pow_succ, mul_assoc g]
        rw [e]
        exact add_mem (Submodule.subset_span ⟨(j, _), rfl⟩)
          (Submodule.subset_span ⟨(j + 1, _), rfl⟩)
      | zero =>
        simp only [Pi.zero_apply, map_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        simp only [Pi.add_apply, map_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        simp only [Pi.smul_apply, map_smul]
        exact Submodule.smul_mem _ c hx
    simpa only [derivative_cons] using h _ ih

theorem zpow_apply (k : ℤ) (y : V) : (u ^ k).val.1 y = u.val.1 y ^ k := by
  let φ : smoothFunctions V →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : V => ℂ) y).comp (Subalgebra.val _)
  exact (congrArg Units.val (map_zpow (Units.map (φ : smoothFunctions V →* ℂ)) u k)).trans
    (Units.val_zpow_eq_zpow_val _ _)

variable {u} {c : ℤ → ℂ}
  (hc : ∀ m : ℕ, ∃ C : ℝ, ∀ k : ℤ, (1 + |(k : ℝ)|) ^ m * ‖c k‖ ≤ C) (hu : ∀ y, ‖u.val.1 y‖ = 1)

include hc hu

theorem summable_smul_of_mem_span {x : ℤ → smoothFunctions V} (hx : x ∈ Submodule.span ℂ
    (range fun (a : ℕ × smoothFunctions V) (k : ℤ) => (k : ℂ) ^ a.1 • (a.2 * (u ^ k).val))) :
    Summable fun k => toContinuousMap (c k • x k) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, g⟩, rfl⟩ := hx
    refine ContinuousMap.summable_of_locally_summable_norm fun K => ?_
    obtain ⟨C, hC⟩ := hc (j + 2)
    let N := ‖(toContinuousMap g).restrict (K : Set V)‖
    have hC₀ : 0 ≤ C := le_trans (by positivity) (hC 0)
    refine (FarFloer.Taubes.summable_inv_one_add_sq.mul_left (C * N)).of_nonneg_of_le
      (fun k => norm_nonneg _) fun k => (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
    have hy : ‖g.1 y.1‖ ≤ N := ContinuousMap.norm_coe_le_norm ((toContinuousMap g).restrict K) y
    have hk : ‖(k : ℂ)‖ ≤ 1 + |(k : ℝ)| := by
      rw [Complex.norm_intCast]
      exact le_add_of_nonneg_left zero_le_one
    calc ‖c k * ((k : ℂ) ^ j * (g.1 y.1 * (u ^ k).val.1 y.1))‖
        = ‖(k : ℂ)‖ ^ j * ‖c k‖ * ‖g.1 y.1‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, zpow_apply, norm_zpow, hu, one_zpow]
          ring
      _ ≤ (1 + |(k : ℝ)|) ^ j * ‖c k‖ * N := by gcongr
      _ = (1 + |(k : ℝ)|) ^ (j + 2) * ‖c k‖ * N * ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
          field_simp
          ring
      _ ≤ C * N * ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
          gcongr
          exact hC k
  | zero =>
    simp only [Pi.zero_apply, smul_zero, map_zero]
    exact summable_zero
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, smul_add, map_add]
    exact hx.add hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_comm _ a, map_smul _ a]
    exact hx.const_smul a

/-- The series of the powers of a smooth function of absolute value one with rapidly decreasing
coefficients converges with all derivatives. -/
theorem exists_tendstoSmooth_sum_zpow : ∃ f : smoothFunctions V,
    TendstoSmooth (fun s : Finset ℤ => ∑ k ∈ s, c k • (u ^ k).val) atTop f ∧
      ∀ y, HasSum (fun k => c k * u.val.1 y ^ k) (f.1 y) := by
  have h : ∀ w, Tendsto (fun s : Finset ℤ => toContinuousMap (derivative w
      (∑ k ∈ s, c k • (u ^ k).val))) atTop (𝓝 (∑' k, toContinuousMap
        (c k • derivative w (u ^ k).val))) := fun w => by
    simp only [map_sum, map_smul (derivative w)]
    exact (summable_smul_of_mem_span hc hu (derivative_zpow_mem_span u w)).hasSum
  obtain ⟨f, hf⟩ := exists_tendstoSmooth h
  refine ⟨f, fun w => (hf w).symm ▸ h w, fun y => ?_⟩
  have h₁ := ((continuous_eval_const (F := C(V, ℂ)) y).tendsto _).comp (h [])
  rw [← hf []] at h₁
  refine h₁.congr fun s => ?_
  change (∑ k ∈ s, c k • (u ^ k).val).1 y = ∑ k ∈ s, _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (c k * ·) (zpow_apply u k y)

end FurtherTheory

end
