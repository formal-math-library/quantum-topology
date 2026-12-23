/-
Operators of the form `∂ₜ + T` on paths in a Hilbert space.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PathEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TimeOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# Operators on the line

The equation of anti-self-duality on the product of the line with a three-manifold has the
linearisation `∂ₜ + T`, where `T` is an operator on the forms on the three-manifold, and the adjoint
is `-∂ₜ + T`.  Let `K` be a negative operator and let `ρ` fall from `1` to `-1`.  If `T + K` and
`T - K` are bounded below, then `∂ₜ + T + ρ K` is onto: the identity of the energy has a
good sign for the adjoint.

## Main definitions

* `FurtherProofs.PropertyP.IsLinePath j T u u' v`: a path in the domain of `T`.
* `FurtherProofs.PropertyP.IsLineOperator j T σ i D`: the operator `D` is `σ ∂ₜ + T`.

## Main results

* `FurtherProofs.PropertyP.IsLineOperator.adjoint`: the adjoint operator.
* `FurtherProofs.PropertyP.IsLineOperator.norm_sq_le`: the estimate.
* `FurtherProofs.PropertyP.IsLineOperator.surjective`: the operator is onto.
-/

open scoped Topology RealInnerProductSpace ENNReal ContDiff
open Set MeasureTheory Filter Module
open FarTopology.InstantonClosed (symmOps)

noncomputable section

namespace FurtherProofs.PropertyP

variable {𝓗 X : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {j T : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗} {ρ : ℝ → ℝ}

variable (j T) in
/-- The path `u` with the derivative `u'` and the image `v` under the operator `T`. -/
structure IsLinePath (u u' v : ℝ → 𝓗) : Prop extends IsSymmetricPath u u' v where
  exists_eq (t : ℝ) : ∃ a, j a = u t ∧ T a = v t

variable {𝓔 𝓔' : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔] [NormedAddCommGroup 𝓔']
  [NormedSpace ℝ 𝓔'] {i D : 𝓔 →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)}
  {i' D' : 𝓔' →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)} {σ c : ℝ}

variable (j T) in
/-- The operator `D` is `σ ∂ₜ + T` on a dense set of paths. -/
def IsLineOperator (σ : ℝ) (i D : 𝓔 →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)) : Prop :=
  Dense {x | ∃ u u' v, IsLinePath j T u u' v ∧ i x =ᵐ[volume] u ∧
    D x =ᵐ[volume] fun t => σ • u' t + v t}

/-- **The adjoint operator.** -/
theorem IsLineOperator.adjoint (h : IsLineOperator j T 1 i D) (hi : DenseRange i)
    (hT : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) (hD : IsAdjointPair i D i' D')
    (h' : Dense {y | ∃ u u' v, IsLinePath j T u u' v ∧ i' y =ᵐ[volume] u}) :
    IsLineOperator j T (-1) i' D' := by
  refine h'.mono ?_
  rintro y ⟨w, w', z, hw, hy⟩
  refine ⟨w, w', z, hw, hy, ?_⟩
  have hm : MemLp (fun t => (-1 : ℝ) • w' t + z t) 2 volume :=
    ((hw.continuous_deriv.const_smul _).add hw.continuous_image).memLp_of_hasCompactSupport
      ((hw.hasCompactSupport_deriv.smul_left (f := fun _ => (-1 : ℝ))).add
        hw.hasCompactSupport_image)
  suffices h1 : D' y = hm.toLp by
    rw [h1]
    exact hm.coeFn_toLp
  have h2 : ∀ x, ⟪i x, D' y⟫ = ⟪i x, hm.toLp⟫ := fun x => by
    refine h.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
    rintro x ⟨u, u', v, hu, hx, hx'⟩
    rw [← hD.inner_eq, inner_eq_integral_of_ae_eq hx' hy,
      inner_eq_integral_of_ae_eq hx hm.coeFn_toLp]
    have h3 : ∀ t, HasDerivAt (fun t => ⟪u t, w t⟫) (⟪u t, w' t⟫ + ⟪u' t, w t⟫) t := fun t =>
      (hu.hasDerivAt t).inner ℝ (hw.hasDerivAt t)
    have hcu := hu.continuous
    have hcw := hw.continuous
    have hcu' := hu.continuous_deriv
    have hcw' := hw.continuous_deriv
    have hcv := hu.continuous_image
    have hcz := hw.continuous_image
    have h4 := hw.integrable (f := fun t => ⟪u t, w' t⟫ + ⟪u' t, w t⟫) (by fun_prop)
      fun t h0 h1 _ => by simp [h0, h1]
    have h5 := integral_eq_zero_of_hasDerivAt_of_integrable h3 h4
      (hw.integrable (by fun_prop) fun t h0 _ _ => by simp [h0])
    have h6 := hw.integrable (f := fun t => ⟪u t, (-1 : ℝ) • w' t + z t⟫) (by fun_prop)
      fun t h0 h1 h2 => by simp [h1, h2]
    rw [← add_zero (∫ t, ⟪u t, (-1 : ℝ) • w' t + z t⟫), ← h5, ← integral_add h6 h4]
    refine integral_congr_ae (.of_forall fun t => ?_)
    obtain ⟨a, ha, ha'⟩ := hu.exists_eq t
    obtain ⟨b, hb, hb'⟩ := hw.exists_eq t
    have h7 : ⟪v t, w t⟫ = ⟪u t, z t⟫ := by rw [← ha', ← hb, hT, ha, hb']
    simp only [one_smul, neg_smul, inner_add_left, inner_add_right, inner_neg_right, h7]
    ring
  exact hi.eq_of_inner_right ℝ fun x => h2 x

/-- **The estimate of the paths.** -/
theorem IsLineOperator.norm_sq_le (h : IsLineOperator j T σ i D) (hσ : σ ^ 2 = 1) (hρ : IsTurn ρ)
    (hK : K ∈ symmOps 𝓗) (hc : ∀ a, ‖j a‖ ≤ c * ‖T a + K (j a)‖)
    (hc' : ∀ a, ‖j a‖ ≤ c * ‖T a - K (j a)‖) (x : 𝓔) :
    ‖i x‖ ^ 2 ≤ (104 ^ 2 + 2 * c ^ 2) * (‖D x + timeOperator hρ.memLp K (i x)‖ ^ 2 +
      σ * ⟪timeOperator hρ.memLp_deriv K (i x), i x⟫) := by
  refine h.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro x ⟨u, u', v, hu, hx, hx'⟩
  have h1 : D x + timeOperator hρ.memLp K (i x) =ᵐ[volume]
      fun t => σ • u' t + (v t + ρ t • K (u t)) := by
    filter_upwards [Lp.coeFn_add (D x) (timeOperator hρ.memLp K (i x)), hx',
      coeFn_timeOperator hρ.memLp K hx] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, add_assoc]
  have h2 : ⟪timeOperator hρ.memLp_deriv K (i x), i x⟫ = ∫ t, deriv ρ t * ⟪K (u t), u t⟫ := by
    rw [inner_eq_integral_of_ae_eq (coeFn_timeOperator hρ.memLp_deriv K hx) hx]
    exact integral_congr_ae (.of_forall fun t => real_inner_smul_left _ _ _)
  rw [norm_sq_eq_integral hx, norm_sq_eq_integral h1, h2,
    ← hu.integral_add hK (hρ.contDiff.of_le (by simp)) hσ]
  refine hu.integral_norm_sq_le hρ.contDiff.continuous fun t ht => ?_
  obtain ⟨a, ha, ha'⟩ := hu.exists_eq t
  rw [← ha, ← ha']
  rcases le_abs'.1 ht with h3 | h3
  · rw [hρ.eq_one h3, one_smul]
    exact hc a
  · rw [hρ.eq_neg_one h3, neg_one_smul, ← sub_eq_add_neg]
    exact hc' a

variable [CompleteSpace 𝓗] [CompleteSpace 𝓔]

/-- **The operator with the term `ρ K` is onto**, and its kernel has finite dimension. -/
theorem IsLineOperator.surjective (h : IsLineOperator j T 1 i D)
    (h' : IsLineOperator j T (-1) i' D') (hD : IsAdjointPair i D i' D') (hρ : IsTurn ρ)
    (hK : K ∈ symmOps 𝓗) (hK0 : ∀ x, ⟪K x, x⟫ ≤ 0) (hc : ∀ a, ‖j a‖ ≤ c * ‖T a + K (j a)‖)
    (hc' : ∀ a, ‖j a‖ ≤ c * ‖T a - K (j a)‖) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖i x‖))
    (hi : IsCompactOperator (timeSmul 𝓗 hρ.memLp_deriv ∘L i)) :
    Function.Surjective (D + timeOperator hρ.memLp K ∘L i) ∧
      ContinuousLinearMap.IsFredholm (D + timeOperator hρ.memLp K ∘L i) := by
  set B := timeOperator hρ.memLp K
  set Q := timeOperator hρ.memLp_deriv K ∘L i
  have hQ : IsCompactOperator Q := hi.clm_comp (K.compLpL 2 volume)
  set r := 104 ^ 2 + 2 * c ^ 2
  have hr : 104 ^ 2 ≤ r := le_add_of_nonneg_right (by positivity)
  -- the elliptic estimate
  have h1 : ∀ x, ‖x‖ ≤ |C| * (1 + (‖B‖ + 1) * (2 * r)) * (‖(D + B ∘L i) x‖ + ‖Q x‖) := fun x => by
    have h1 : ‖i x‖ ^ 2 ≤ r * (‖(D + B ∘L i) x‖ ^ 2 + 1 * ⟪Q x, i x⟫) :=
      h.norm_sq_le (one_pow 2) hρ hK hc hc' x
    have h2 := real_inner_le_norm (Q x) (i x)
    have h3 : ‖D x‖ ≤ ‖(D + B ∘L i) x‖ + ‖B‖ * ‖i x‖ := by
      have h3 : D x = (D + B ∘L i) x - B (i x) := (add_sub_cancel_right _ _).symm
      rw [h3]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm _))
    set a := ‖i x‖
    set d := ‖(D + B ∘L i) x‖
    set b := ‖Q x‖
    have ha : 0 ≤ a := norm_nonneg _
    have hd : 0 ≤ d := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have h4 : a ≤ 2 * r * (d + b) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h5 : a ^ 2 ≤ 2 * r * d ^ 2 + r ^ 2 * b ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans (by linarith : 1 ≤ r)),
          sq_nonneg (a - r * b)]
      have h6 : 0 ≤ r ^ 2 * (d * b) := by positivity
      have h7 : 0 ≤ (4 * r ^ 2 - 2 * r) * d ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg d)
      have h8 : 0 ≤ r ^ 2 * b ^ 2 := by positivity
      linarith
    refine (hC x).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    nlinarith [mul_le_mul_of_nonneg_left h4 (norm_nonneg B)]
  obtain ⟨h2, h3⟩ := FloerAnalysis.semiFredholm_of_norm_le (D + B ∘L i) Q hQ h1
  have h4 : (D + B ∘L i).range = ⊤ := by
    have : CompleteSpace (D + B ∘L i).range := h3.completeSpace_coe
    refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
    obtain ⟨y, rfl, hy⟩ := hD.exists_eq w (-B w) fun x => by
      have h4 : ⟪D x + B (i x), w⟫ = 0 := hw _ ⟨x, rfl⟩
      rw [inner_add_left, timeOperator_mem_symmOps hρ.memLp hK, real_inner_comm,
        real_inner_comm (B w)] at h4
      rw [inner_neg_left]
      exact eq_neg_of_add_eq_zero_left h4
    have h4 := h'.norm_sq_le (by norm_num) hρ hK hc hc' y
    have h5 := hρ.inner_timeOperator_nonneg hK0 (i' y)
    rw [hy, neg_add_cancel, norm_zero] at h4
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h4.trans (by nlinarith))
      (sq_nonneg _)))
  refine ⟨LinearMap.range_eq_top.1 h4, FloerAnalysis.isFredholm_of_semiFredholm h2 h3 ?_⟩
  rw [h4]
  infer_instance

end FurtherProofs.PropertyP
