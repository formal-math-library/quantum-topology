/-
Weak solutions of evolution equations which decay late and grow slowly early.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GapPaths

/-!
# Solutions which grow slowly

A weak solution of an evolution equation decays late like the right hand side, and early it grows
less than every exponential if the right hand side does.

## Main results

* `SpectralFlow.RegularOperator.exists_isBigO_of_gap`: the late end.
* `SpectralFlow.RegularOperator.exists_mem_weightedBounded`: both ends.
-/

open Asymptotics Filter Module Set UniformSpace
open FarTopology.InstantonClosed.Cylinder FurtherProofs.InstantonKnot
open scoped RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {a b : ℝ} {x : ℝ → X}
  (hx : x ∈ weightedBounded (weightExponent a b))

include hx

/-- The early growth of a weighted path. -/
theorem isBigO_atBot_of_mem_weightedBounded {c : ℝ} (hac : a ≤ c) :
    x =O[atBot] fun t => Real.exp (-c * t) := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := mem_weightedBounded_weightExponent_iff.1 hx
  refine .of_bound |C| ((eventually_le_atBot 0).mono fun t ht => (hC t ht).trans ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (abs_nonneg C)

/-- The late decay of a weighted path. -/
theorem isBigO_atTop_of_mem_weightedBounded : x =O[atTop] fun t => Real.exp (-b * t) := by
  obtain ⟨-, -, C, hC⟩ := mem_weightedBounded_weightExponent_iff.1 hx
  exact .of_bound C ((eventually_ge_atTop 0).mono fun t ht => by simpa using hC t ht)

end FurtherProofs.InstantonKnot

namespace SpectralFlow.RegularOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q' : End ℝ S}
  {B₀ B₁ : Completion S →L[ℝ] Completion S} (hT : RegularOperator T)

include hT

/-- **Late**, solutions decay faster than an exponential with the right hand side, if the limit of
the operators has no eigenvalue with this real part. -/
theorem exists_isBigO_of_gap {B : ℝ → Completion S →L[ℝ] Completion S} {δ r : ℝ}
    {f x : ℝ → Completion S} (hQ' : ∀ v : S, ContinuousLinearMap.adjoint B₁ v = Q' v)
    (hgap : ∀ τ x y, IsWeakEigenvector (-T + Q') δ τ x y → x = 0 ∧ y = 0)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x) (hB : Continuous B) (hf : Continuous f)
    (hx : Continuous x) (hB₁ : Tendsto B atTop (𝓝 B₁))
    (hx' : x =O[atTop] fun t => Real.exp (-δ * t)) (hr : δ < r)
    (hf' : f =O[atTop] fun t => Real.exp (-r * t)) :
    ∃ r' > δ, r' ≤ r ∧ x =O[atTop] fun t => Real.exp (-r' * t) := by
  obtain ⟨γ, hγ, h⟩ := hT.exists_isBigO_atTop (B₀ := B₁ - δ • ContinuousLinearMap.id ℝ _)
    (Q' := Q' - δ • LinearMap.id) (fun x v => by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub, Completion.coe_smul,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ← hQ',
        ContinuousLinearMap.adjoint_inner_right])
    fun τ x y h => hgap τ x y fun v => by
      have h1 := h v
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Completion.coe_add, Completion.coe_sub, Completion.coe_smul,
        inner_add_right, inner_sub_right, real_inner_smul_right] at h1 ⊢
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  set κ := min (r - δ) γ
  have hκ : 0 < κ := lt_min (sub_pos.2 hr) hγ
  have he (c : ℝ) {g : ℝ → Completion S} {a : ℝ} (hg : g =O[atTop] fun t => Real.exp (a * t)) :
      (fun t => Real.exp (c * t) • g t) =O[atTop] fun t => Real.exp ((c + a) * t) := by
    simpa only [smul_eq_mul, ← Real.exp_add, ← add_mul] using
      (isBigO_refl (fun t => Real.exp (c * t)) atTop).smul hg
  have hle {a b : ℝ} (hab : a ≤ b) :
      (fun t => Real.exp (a * t)) =O[atTop] fun t => Real.exp (b * t) :=
    IsBigO.of_bound 1 ((eventually_ge_atTop 0).mono fun t ht => by
      simpa using mul_le_mul_of_nonneg_right hab ht)
  have hc : Continuous fun t => Real.exp (δ * t) := by fun_prop
  have h1 := he (-δ) (h (hw.expSmul (φ := fun t => δ * t) (d := fun _ => δ) fun t => by
      simpa using (hasDerivAt_id t).const_mul δ) (hB.sub continuous_const) (hc.smul hf)
    (hc.smul hx) (hB₁.sub tendsto_const_nhds) ((he δ hx').trans (hle (by linarith))) κ
    (min_le_right _ _) ((he δ hf').trans (hle (by linarith [min_le_left (r - δ) γ]))) (κ / 2)
    (half_lt_self hκ))
  refine ⟨δ + κ / 2, by linarith, by linarith [min_le_left (r - δ) γ], ?_⟩
  refine (h1.congr_right fun t => by ring_nf).congr_left fun t => ?_
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Weak solutions** decay late and grow slowly early if their right hand sides do. -/
theorem exists_mem_weightedBounded (B₀ : Completion S →L[ℝ] Completion S) : ∃ η₀ > 0,
    ∀ ⦃B : ℝ → Completion S →L[ℝ] Completion S⦄ ⦃B₁ : Completion S →L[ℝ] Completion S⦄
      ⦃Q' : End ℝ S⦄ ⦃δ : ℝ⦄, Continuous B → Tendsto B atBot (𝓝 B₀) → Tendsto B atTop (𝓝 B₁) →
      (∀ v : S, ContinuousLinearMap.adjoint B₁ v = Q' v) →
      (∀ τ x y, IsWeakEigenvector (-T + Q') δ τ x y → x = 0 ∧ y = 0) →
      ∀ ⦃f x : ℝ → Completion S⦄, IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x →
      ∀ r > δ, (∀ ε > 0, f ∈ weightedBounded (weightExponent ε r)) →
      ∀ η ≤ η₀, x ∈ weightedBounded (weightExponent η δ) →
      ∃ r' > δ, r' ≤ r ∧ ∀ ε > 0, x ∈ weightedBounded (weightExponent ε r') := by
  obtain ⟨η₀, hη₀, h⟩ := hT.exists_isBigO_atBot B₀
  refine ⟨η₀, hη₀, fun B B₁ Q' δ hB hB₀ hB₁ hQ' hgap f x hw r hr hf η hη hx => ?_⟩
  obtain ⟨r', hr', hrr', h1⟩ := hT.exists_isBigO_of_gap hQ' hgap hw hB (hf 1 one_pos).1 hx.1 hB₁
    (isBigO_atTop_of_mem_weightedBounded hx) hr (isBigO_atTop_of_mem_weightedBounded (hf 1 one_pos))
  exact ⟨r', hr', hrr', fun ε hε => mem_weightedBounded_of_isBigO hx.1 (h hw hB (hf 1 one_pos).1
    hx.1 hB₀ (fun ε hε => isBigO_atBot_of_mem_weightedBounded (hf ε hε) le_rfl)
      (isBigO_atBot_of_mem_weightedBounded hx hη) ε hε) h1⟩

end SpectralFlow.RegularOperator
