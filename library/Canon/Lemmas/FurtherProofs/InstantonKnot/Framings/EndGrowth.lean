/-
The growth of weak solutions on the ends of a cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathGrowth

/-!
# Weak solutions far out

Let `v` be a weak solution of `v' - T v + B(t) v = f` for a regular operator `T` and bounded
operators `B(t)` which converge on an end of the line; they need not be symmetric.  Early, a
solution that grows at most like a small exponential grows less than every exponential if `f` does.
Late, it decays exponentially if `f` does and the limit has no imaginary eigenvalue.  A solution
that decays exponentially decays as fast as `f`, up to a small rate, for every limit.

## Main results

* `SpectralFlow.RegularOperator.exists_isBigO_atBot`: the early end.
* `SpectralFlow.RegularOperator.exists_isBigO_atTop`: the late end.
* `SpectralFlow.RegularOperator.exists_isBigO_atTop_of_decay`: solutions which decay.
-/

open Asymptotics Filter Module Set UniformSpace
open FarTopology.InstantonClosed.Cylinder FurtherProofs.InstantonKnot
open scoped RealInnerProductSpace Topology

noncomputable section

namespace SpectralFlow.RegularOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q' : End ℝ S}
  {B₀ : Completion S →L[ℝ] Completion S} (hT : RegularOperator T)
include hT

protected theorem neg : RegularOperator (-T) where
  isSymmetric u v := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT.isSymmetric]
  exists_cauchySeq_subseq C u h h' := hT.exists_cauchySeq_subseq C u h fun n => by
    simpa using h' n
  exists_tendsto μ u h h' := hT.exists_tendsto (-μ) u h fun v => by
    rw [← neg_zero]
    refine (h' v).neg.congr fun n => ?_
    rw [← inner_neg_right, LinearMap.neg_apply, neg_sub, sub_neg_eq_add, neg_smul, sub_neg_eq_add,
      add_comm]

omit hT in
private theorem coe_eigenbasis {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {e : ι → S}
    {lam : ι → ℝ} (hb : ∀ k, (e k : Completion S) = b k) (he : ∀ k, (-T) (e k) = lam k • e k)
    (k : ι) : (-(toCompletion ∘ₗ T)) (e k) = lam k • b k := by
  rw [← hb, ← Completion.coe_smul, ← he, LinearMap.neg_apply, LinearMap.neg_apply,
    Completion.coe_neg]
  rfl

/-- **Early**, slow solutions are as slow as the right hand side. -/
theorem exists_isBigO_atBot (B₀ : Completion S →L[ℝ] Completion S) :
    ∃ γ > 0, ∀ ⦃B : ℝ → Completion S →L[ℝ] Completion S⦄ ⦃f v : ℝ → Completion S⦄,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f v → Continuous B → Continuous f →
      Continuous v → Tendsto B atBot (𝓝 B₀) →
      (∀ η > 0, f =O[atBot] fun t => Real.exp (-η * t)) →
      (v =O[atBot] fun t => Real.exp (-γ * t)) →
      ∀ η > 0, v =O[atBot] fun t => Real.exp (-η * t) := by
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT.neg
  have := countable_of_eigenvalues hfin
  obtain ⟨γ, hγ, h⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B₀
  refine ⟨γ / 2, half_pos hγ, fun B f v hs hB hf hv hB₀ hf₀ hv₁ η hη => ?_⟩
  have hη' : 0 < min (η / 2) γ := lt_min (half_pos hη) hγ
  obtain ⟨c, hc, h1⟩ := exists_isClear (b := b) hfin (isCompact_Icc (a := min (η / 2) γ) (b := γ))
    fun m hm ω => h m ω (hη'.trans_le hm.1).ne' (by
      rw [abs_of_pos (hη'.trans_le hm.1)]
      exact hm.2)
  exact isBigO_exp_atBot hb (coe_eigenbasis hb he) hc h1 hs hf hv hB hB₀ (hf₀ _ hη') hv₁
    (half_lt_self hγ) ((min_le_left _ _).trans_lt (half_lt_self hη))

/-- **Late**, solutions decay with the right hand side if the limit has no imaginary eigenvalue. -/
theorem exists_isBigO_atTop
    (hB₀ : ∀ (x : Completion S) (v : S), ⟪B₀ x, (v : Completion S)⟫ = ⟪x, (Q' v : Completion S)⟫)
    (h0 : ∀ ω x y, IsWeakEigenvector (-T + Q') 0 ω x y → x = 0 ∧ y = 0) :
    ∃ γ > 0, ∀ ⦃B : ℝ → Completion S →L[ℝ] Completion S⦄ ⦃f v : ℝ → Completion S⦄,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f v → Continuous B → Continuous f →
      Continuous v → Tendsto B atTop (𝓝 B₀) → (v =O[atTop] fun t => Real.exp (γ * t)) →
      ∀ δ ≤ γ, (f =O[atTop] fun t => Real.exp (-δ * t)) →
      ∀ δ' < δ, v =O[atTop] fun t => Real.exp (-δ' * t) := by
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT.neg
  have := countable_of_eigenvalues hfin
  have hB₀' (u : S) : ContinuousLinearMap.adjoint B₀ (u : Completion S) = Q' u :=
    ext_inner_left ℝ fun x => by rw [ContinuousLinearMap.adjoint_inner_right, hB₀]
  obtain ⟨γ, hγ, h⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B₀
  obtain ⟨c, hc, h1⟩ := exists_isClear (b := b) hfin (B := B₀) (isCompact_Icc (a := -γ) (b := γ))
    fun m hm ω => by
      obtain rfl | hm0 := eq_or_ne m 0
      · rintro ⟨x, y, p, q, hxy, h2⟩
        exact hxy (h0 ω x y ((isWeakEigenvector_iff hb he hB₀' hT.neg.isSymmetric).2 ⟨p, q, h2⟩))
      · exact h m ω hm0 (abs_le.2 hm)
  refine ⟨γ / 2, half_pos hγ, fun B f v hs hB hf hv hB₀ hv₁ δ hδ hf₀ δ' hδ' => ?_⟩
  exact isBigO_exp_atTop hb (coe_eigenbasis hb he) (μ₀ := δ) (μ₁ := -γ) (μ := -(γ / 2)) hc
    (fun m hm => h1 m ⟨hm.1, by linarith [hm.2]⟩) hs hf hv hB hB₀ hf₀ (by simpa using hv₁)
      (by linarith) hδ'

/-- **Late**, a solution which decays exponentially decays with the right hand side, up to a small
rate.  There are no eigenvalues with a small real part other than zero. -/
theorem exists_isBigO_atTop_of_decay
    (hB₀ : ∀ u : S, ContinuousLinearMap.adjoint B₀ (u : Completion S) = Q' u) :
    ∃ γ > 0, (∀ m ω x y, m ≠ 0 → |m| ≤ γ → IsWeakEigenvector (-T + Q') m ω x y → x = 0 ∧ y = 0) ∧
      ∀ ⦃B : ℝ → Completion S →L[ℝ] Completion S⦄ ⦃f v : ℝ → Completion S⦄,
        IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f v → Continuous B → Continuous f →
        Continuous v → Tendsto B atTop (𝓝 B₀) →
        ∀ r > 0, (v =O[atTop] fun t => Real.exp (-r * t)) →
        ∀ δ ≤ γ, (f =O[atTop] fun t => Real.exp (-δ * t)) →
        ∀ δ' < δ, v =O[atTop] fun t => Real.exp (-δ' * t) := by
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT.neg
  have := countable_of_eigenvalues hfin
  obtain ⟨γ, hγ, h⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B₀
  refine ⟨γ, hγ, fun m ω x y hm hmγ hxy => by_contra fun h0 => h m ω hm hmγ ?_,
    fun B f v hs hB hf hv hB₁ r hr hv₁ δ hδ hf₀ δ' hδ' => ?_⟩
  · obtain ⟨p, q, h1⟩ := (isWeakEigenvector_iff hb he hB₀ hT.neg.isSymmetric).1 hxy
    exact ⟨x, y, p, q, h0, h1⟩
  · obtain ⟨c, hc, h1⟩ := exists_isClear (b := b) hfin (B := B₀)
      (isCompact_Icc (a := r / 2) (b := δ)) fun m hm ω => by
        have h0 : 0 < m := (half_pos hr).trans_le hm.1
        exact h m ω h0.ne' ((abs_of_pos h0).trans_le (hm.2.trans hδ))
    exact isBigO_exp_atTop hb (coe_eigenbasis hb he) hc h1 hs hf hv hB hB₁ hf₀ hv₁
      (half_lt_self hr) hδ'

end SpectralFlow.RegularOperator
