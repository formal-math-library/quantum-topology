/-
Bounded weak solutions on a cylinder decay at both ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndGrowth

/-!
# Bounded weak solutions decay

Let `v` be a bounded weak solution of `v' - T v + B(t) v = f` for a regular operator `T` and
bounded operators `B(t)` with limits `Q` and `Q'` at the two ends of the line.  If `Q - T` and
`Q' - T` are regular without kernel, then they have no imaginary eigenvalues either, and `v` decays
exponentially at both ends if `f` does.

## Main results

* `FurtherProofs.InstantonKnot.exists_mem_weightedBounded_of_isWeak`: the decay.
-/

open Filter Module Set UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator)
open scoped BoundedContinuousFunction RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q Q' : End ℝ S}
  {C C' : Completion S →L[ℝ] Completion S}

/-- A regular operator without kernel has no imaginary eigenvalue. -/
private theorem eq_zero_of_isWeakEigenvector (hT : RegularOperator T) (h0 : ∀ u, T u = 0 → u = 0)
    {ω : ℝ} {x y : Completion S} (h : IsWeakEigenvector T 0 ω x y) : x = 0 ∧ y = 0 := by
  obtain ⟨ι, b, e, lam, hb, he, -⟩ := exists_eigenBasis hT
  have hlam k : lam k ≠ 0 := fun hk => by
    have h1 : e k = 0 := h0 _ (by rw [he, hk, zero_smul])
    have h2 := b.orthonormal.ne_zero k
    rw [← hb, h1] at h2
    exact h2 Completion.coe_zero
  have key k : ⟪x, b k⟫ = 0 ∧ ⟪y, b k⟫ = 0 := by
    have h1 := h (e k)
    rw [he, Completion.coe_smul, hb, inner_smul_right, inner_smul_right] at h1
    have h3 : 0 < lam k ^ 2 + ω ^ 2 := by
      have := hlam k
      positivity
    refine ⟨(mul_eq_zero.1 ?_).resolve_left h3.ne', (mul_eq_zero.1 ?_).resolve_left h3.ne'⟩
    · linear_combination lam k * h1.1 - ω * h1.2
    · linear_combination lam k * h1.2 + ω * h1.1
  constructor <;> refine b.repr.map_eq_zero_iff.1 (lp.ext (funext fun k => ?_))
  · rw [b.repr_apply_apply, real_inner_comm]
    exact (key k).1
  · rw [b.repr_apply_apply, real_inner_comm]
    exact (key k).2

/-- Late, bounded solutions decay if the right hand side does. -/
private theorem exists_norm_le_exp (hT : RegularOperator T)
    {B : ℝ → Completion S →L[ℝ] Completion S} (hBc : Continuous B) (hB : Tendsto B atTop (𝓝 C))
    (hC : ∀ u : S, C u = (Q u : S)) (hQ : RegularOperator (Q - T))
    (h0 : ∀ u, (Q - T) u = 0 → u = 0) {δ D K : ℝ} (hδ : 0 < δ) {f x : ℝ → Completion S}
    (hfc : Continuous f) (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ D * Real.exp (-δ * t)) (hxc : Continuous x)
    (hx : ∀ t, ‖x t‖ ≤ K) (h : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x) :
    ∃ ε ∈ Ioc 0 δ, ∃ D', ∀ t, 0 ≤ t → ‖x t‖ ≤ D' * Real.exp (-ε * t) := by
  have hsymm (x : Completion S) (v : S) :
      ⟪C x, (v : Completion S)⟫ = ⟪x, (Q v : Completion S)⟫ := by
    refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    have h1 := hQ.isSymmetric u v
    rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
      hT.isSymmetric] at h1
    rw [hC, Completion.inner_coe, Completion.inner_coe]
    linarith
  obtain ⟨γ, hγ, h1⟩ := hT.exists_isBigO_atTop hsymm fun ω x y hxy =>
    eq_zero_of_isWeakEigenvector hQ h0 (neg_add_eq_sub T Q ▸ hxy)
  have hm : 0 < min δ γ := lt_min hδ hγ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hx 0)
  have hx1 : x =O[atTop] fun t => Real.exp (γ * t) := by
    refine .of_bound K (eventually_atTop.2 ⟨0, fun t ht => (hx t).trans ?_⟩)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_right hK (Real.one_le_exp (by positivity))
  have hf1 : f =O[atTop] fun t => Real.exp (-min δ γ * t) := by
    refine .of_bound |D| (eventually_atTop.2 ⟨0, fun t ht => (hf t ht).trans ?_⟩)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exacts [le_abs_self D, min_le_left _ _]
  obtain ⟨c, hc⟩ := (h1 h hBc hfc hxc hB hx1 (min δ γ) (min_le_right _ _) hf1 (min δ γ / 2)
    (half_lt_self hm)).bound
  obtain ⟨R, hR⟩ := eventually_atTop.1 hc
  refine ⟨min δ γ / 2, ⟨half_pos hm, (half_le_self hm.le).trans (min_le_left _ _)⟩,
    |c| + K * Real.exp (min δ γ / 2 * |R|), fun t ht => ?_⟩
  rcases le_total R t with h3 | h3
  · refine (hR t h3).trans ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact (le_abs_self c).trans (le_add_of_nonneg_right (by positivity))
  · have h4 : K ≤ K * Real.exp (min δ γ / 2 * |R|) * Real.exp (-(min δ γ / 2) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right hK (Real.one_le_exp ?_)
      nlinarith [h3.trans (le_abs_self R)]
    refine (hx t).trans (h4.trans ?_)
    gcongr
    exact le_add_of_nonneg_left (abs_nonneg c)

/-- **Bounded solutions decay** at both ends if the right hand side does and the limits of the
equation have no kernel. -/
theorem exists_mem_weightedBounded_of_isWeak {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hT : RegularOperator T) (hB : Tendsto B atBot (𝓝 C)) (hB' : Tendsto B atTop (𝓝 C'))
    (hC : ∀ u : S, C u = (Q u : S)) (hC' : ∀ u : S, C' u = (Q' u : S))
    (hQ : RegularOperator (Q - T)) (hQ' : RegularOperator (Q' - T))
    (h0 : ∀ u, (Q - T) u = 0 → u = 0) (h0' : ∀ u, (Q' - T) u = 0 → u = 0) {δ : ℝ} (hδ : 0 < δ)
    {f x : ℝ → Completion S} (hf : f ∈ weightedBounded (weightExponent (-δ) δ))
    (hx : x ∈ weightedBounded 0) (h : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x) :
    ∃ ε ∈ Ioc 0 δ, x ∈ weightedBounded (weightExponent (-ε) ε) := by
  obtain ⟨hfc, ⟨D, hD⟩, ⟨D', hD'⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hf
  obtain ⟨hxc, K, hK⟩ := hx
  replace hK t : ‖x t‖ ≤ K := by simpa using hK t
  obtain ⟨ε', hε', E', hE'⟩ :=
    exists_norm_le_exp hT B.continuous hB' hC' hQ' h0' hδ hfc hD' hxc hK h
  obtain ⟨ε, hε, E, hE⟩ := exists_norm_le_exp (T := -T) (Q := -Q) (B := fun t => -B (-t)) (C := -C)
    (f := fun t => -f (-t)) (x := fun t => x (-t)) (D := D) (K := K) hT.neg
    (B.continuous.comp continuous_neg).neg (hB.comp tendsto_neg_atTop_atBot).neg
    (fun u => by simp [hC, Completion.coe_neg])
    (by simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using hQ.neg)
    (fun u hu => h0 u (by rw [← neg_eq_zero, ← hu]; simp [sub_eq_add_neg, add_comm])) hδ
    (hfc.comp continuous_neg).neg (fun t ht => by simpa using hD (-t) (neg_nonpos.2 ht))
    (hxc.comp continuous_neg) (fun t => hK (-t)) fun φ t => by
      refine ((h φ (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
      simp
      ring
  refine ⟨min ε ε', ⟨lt_min hε.1 hε'.1, (min_le_left _ _).trans hε.2⟩,
    mem_weightedBounded_weightExponent_iff.2 ⟨hxc, ⟨|E|, fun t ht => ?_⟩, ⟨|E'|, fun t ht => ?_⟩⟩⟩
  · have h1 := hE (-t) (neg_nonneg.2 ht)
    rw [neg_neg] at h1
    refine h1.trans (mul_le_mul (le_abs_self E) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (abs_nonneg E))
    nlinarith [min_le_left ε ε']
  · refine (hE' t ht).trans ?_
    gcongr
    exacts [le_abs_self E', min_le_right _ _]

end FurtherProofs.InstantonKnot
