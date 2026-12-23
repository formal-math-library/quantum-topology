/-
The kernel of an operator of the form `∂ₜ + T + ρ K` on paths in a Hilbert space.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.KernelGap
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineOperator
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TurnWeight
import Canon.Lemmas.FurtherProofs.PropertyP.Index.FarBound
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SmallTerm

/-!
# The dimension of the kernel

Let `K` be a small negative operator such that `T + K` has no kernel, and let `ρ` fall from `1` to
`-1`.  Then the operator `∂ₜ + T + ρ K` on the paths is onto, and its kernel has at least the
dimension of the kernel of `T`.  This is clear if `K` is a multiple of the identity, and the index
does not change on the segment from this multiple to `K`.

## Main definitions

* `FurtherProofs.PropertyP.IsSmallNegative κ K`: the operator `K` lies between `-κ` and `0`.

## Main results

* `FurtherProofs.PropertyP.IsLineOperator.surjective_and_finrank_le`: the theorem.
-/

open scoped Topology RealInnerProductSpace ENNReal ContDiff
open Set MeasureTheory Filter Module
open FarTopology.InstantonClosed (symmOps compactResolvent_perturbed
  exists_norm_le_of_orthogonal_ker)
open SpectralFlow (CompactResolvent)

noncomputable section

namespace FurtherProofs.PropertyP

variable {𝓗 X : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {j T : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗} {ρ : ℝ → ℝ} {κ : ℝ}

/-- The operator `K` lies between `-κ` and zero. -/
def IsSmallNegative (κ : ℝ) (K : 𝓗 →L[ℝ] 𝓗) : Prop :=
  K ∈ symmOps 𝓗 ∧ ∀ x, ‖K x‖ ^ 2 ≤ κ * -⟪K x, x⟫

theorem IsSmallNegative.inner_nonpos (hκ : 0 < κ) (hK : IsSmallNegative κ K) (x : 𝓗) :
    ⟪K x, x⟫ ≤ 0 := by
  have h1 := (sq_nonneg _).trans (hK.2 x)
  by_contra! h2
  nlinarith

theorem IsSmallNegative.mono (hK : IsSmallNegative κ K) (hκ : 0 ≤ κ) {κ' : ℝ} (h : κ ≤ κ') :
    IsSmallNegative κ' K := by
  refine ⟨hK.1, fun x => ?_⟩
  have h1 := hK.2 x
  rcases le_or_gt 0 (-⟪K x, x⟫) with h2 | h2
  · exact h1.trans (mul_le_mul_of_nonneg_right h h2)
  · have h3 : K x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (h1.trans (mul_nonpos_of_nonneg_of_nonpos hκ h2.le)) (sq_nonneg _)))
    rw [h3, inner_zero_left, neg_zero] at h2
    exact (lt_irrefl _ h2).elim

/-- The small negative operators and the multiples of the identity. -/
theorem IsSmallNegative.add_smul (hK : IsSmallNegative κ K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSmallNegative κ (s • K + (1 - s) • (-κ • ContinuousLinearMap.id ℝ 𝓗)) := by
  have h1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have h2 := hK.1 x y
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, h2]
  · have h2 := hK.2 x
    have h3 : (s • K + (1 - s) • (-κ • ContinuousLinearMap.id ℝ 𝓗)) x =
        s • K x - ((1 - s) * κ) • x := by
      simp [smul_smul, sub_eq_add_neg]
    rw [h3, norm_sub_sq_real, inner_sub_left, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    have h4 := sq_nonneg ‖K x + κ • x‖
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4
    linarith [mul_nonneg hs.1 (sub_nonneg.2 h2), mul_nonneg (mul_nonneg hs.1 h1) h4]

variable [CompleteSpace 𝓗] {𝓔 𝓔' : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔]
  [CompleteSpace 𝓔] [NormedAddCommGroup 𝓔'] [NormedSpace ℝ 𝓔'] [CompleteSpace 𝓔']
  {i D : 𝓔 →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)} {i' D' : 𝓔' →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)}

/-- **Small negative operators** have no eigenvectors in common with `T`. -/
theorem exists_forall_isSmallNegative [CompleteSpace X] (hT : CompactResolvent j T) :
    ∃ κ > 0, ∀ K : 𝓗 →L[ℝ] 𝓗, IsSmallNegative κ K → ∀ (a : X) (r : ℝ), r ^ 2 = 1 →
      T a = r • K (j a) → T a = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_orthogonal_ker hT
  refine ⟨1 / (2 * (C + 1)), by positivity, fun K hK a r hr ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hT.exists_apply_eq (y := T a) fun v hv => by
    rw [← hT.symm, hv, inner_zero_left]
  have h1 : ⟪T a, j a⟫ = ⟪T a, j b⟫ := by
    rw [← sub_eq_zero, ← inner_sub_right, ← map_sub, hT.symm, map_sub, hb, sub_self,
      inner_zero_right]
  have h2 : |⟪T a, j a⟫| ≤ C * ‖T a‖ ^ 2 := by
    rw [h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h2 := hC b hb'
    rw [hb] at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (T a))]
  have h3 : ‖T a‖ ^ 2 = ‖K (j a)‖ ^ 2 := by
    rw [ha, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr, one_mul]
  have h4 : -⟪K (j a), j a⟫ ≤ |⟪T a, j a⟫| := by
    rw [ha, real_inner_smul_left, abs_mul, (sq_eq_sq₀ (abs_nonneg r) zero_le_one).1 (by
      rw [sq_abs, hr, one_pow]), one_mul]
    exact neg_le_abs _
  have h5 := (hK.2 (j a)).trans (mul_le_mul_of_nonneg_left (h4.trans h2) (by positivity))
  rw [← h3] at h5
  have h6 : 1 / (2 * (C + 1)) * (C * ‖T a‖ ^ 2) ≤ 1 / 2 * ‖T a‖ ^ 2 := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖T a‖]))

/-- **The kernel for a multiple of the identity** contains that of the operator `T`. -/
theorem IsLineOperator.finrank_ker_le (h' : IsLineOperator j T (-1) i' D')
    (hT : CompactResolvent j T) (hD : IsAdjointPair i D i' D') (hρ : IsTurn ρ) (hκ : 0 < κ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖i x‖))
    (hC' : ∀ y, ‖y‖ ≤ C * (‖D' y‖ + ‖i' y‖))
    [FiniteDimensional ℝ (D + timeOperator hρ.memLp (-κ • .id ℝ 𝓗) ∘L i).ker] :
    finrank ℝ T.ker ≤ finrank ℝ (D + timeOperator hρ.memLp (-κ • .id ℝ 𝓗) ∘L i).ker := by
  obtain ⟨E, hE, hE0, hE2⟩ := hρ.exists_hasDerivAt hκ
  have hm : ∀ a : T.ker, MemLp (fun t => E t • j a) 2 volume := fun a =>
    (ContinuousLinearMap.toSpanSingleton ℝ (j a)).comp_memLp' hE2
  let L : T.ker →ₗ[ℝ] Lp 𝓗 2 (volume : Measure ℝ) :=
    { toFun := fun a => (hm a).toLp
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun t => by simp)
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun t => by simp [smul_comm c]) }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (hT.injective ?_)
    obtain ⟨t, h1, h2⟩ := ((hm a).coeFn_toLp.and ((Lp.eq_zero_iff_ae_eq_zero).1 ha)).exists
    rw [Submodule.coe_zero, map_zero]
    exact (smul_eq_zero.1 (h1.symm.trans h2)).resolve_left (hE0 t)
  have h1 : ∀ a, ∃ x ∈ (D + timeOperator hρ.memLp (-κ • .id ℝ 𝓗) ∘L i).ker, i x = L a := fun a => by
    obtain ⟨x, h1, h2⟩ := hD.exists_eq_of_small hC0 hC hC' (b := 0) (b' := 0) (by simp) le_rfl
      (by simp) (by simp) (by simp) (h := L a)
      (k := -timeOperator hρ.memLp (-κ • .id ℝ 𝓗) (L a)) fun y => by
        refine h'.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) y
        rintro y ⟨u, u', v, hu, hy, hy'⟩
        have h3 : L a =ᵐ[volume] fun t => E t • j a := (hm a).coeFn_toLp
        rw [_root_.zero_apply, add_zero, inner_neg_left, inner_eq_integral_of_ae_eq h3 hy',
          inner_eq_integral_of_ae_eq (coeFn_timeOperator hρ.memLp _ h3) hy, ← integral_neg]
        have h4 : ∀ t, HasDerivAt (fun t => ⟪E t • j a, u t⟫)
            (⟪E t • j a, u' t⟫ + ⟪(κ * ρ t * E t) • j a, u t⟫) t := fun t =>
          ((hE t).smul_const (j a)).inner ℝ (hu.hasDerivAt t)
        have hcE : Continuous E := continuous_iff_continuousAt.2 fun t => (hE t).continuousAt
        have hcρ := hρ.contDiff.continuous
        have hcu := hu.continuous
        have hcu' := hu.continuous_deriv
        have hcv := hu.continuous_image
        have h5 := hu.integrable
          (f := fun t => ⟪E t • j a, u' t⟫ + ⟪(κ * ρ t * E t) • j a, u t⟫) (by fun_prop)
            fun t h0 h1 _ => by simp [h0, h1]
        have h6 := integral_eq_zero_of_hasDerivAt_of_integrable h4 h5
          (hu.integrable (by fun_prop) fun t h0 _ _ => by simp [h0])
        have h7 := hu.integrable (f := fun t => ⟪E t • j a, (-1 : ℝ) • u' t + v t⟫) (by fun_prop)
          fun t h0 h1 h2 => by simp [h1, h2]
        rw [← add_zero (∫ t, ⟪E t • j a, (-1 : ℝ) • u' t + v t⟫), ← h6, ← integral_add h7 h5]
        refine integral_congr_ae (.of_forall fun t => ?_)
        obtain ⟨b, hb, hb'⟩ := hu.exists_eq t
        have h8 : ⟪j a, v t⟫ = 0 := by
          rw [← hb', ← hT.symm, show T a = 0 from a.2, inner_zero_left]
        simp only [neg_smul, one_smul, inner_add_right, inner_neg_right, real_inner_smul_left, h8,
          _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_neg_left]
        ring
    refine ⟨x, ?_, h1⟩
    rw [_root_.zero_apply, add_zero] at h2
    show D x + timeOperator hρ.memLp (-κ • .id ℝ 𝓗) (i x) = 0
    rw [h2, h1, neg_add_cancel]
  rw [← LinearMap.finrank_range_of_inj hL]
  refine (Submodule.finrank_mono (t := (D + timeOperator hρ.memLp (-κ • .id ℝ 𝓗) ∘L i).ker.map
    i.toLinearMap) ?_).trans (Submodule.finrank_map_le _ _)
  rintro _ ⟨a, rfl⟩
  obtain ⟨x, hx, hx'⟩ := h1 a
  exact ⟨x, hx, hx'⟩

/-- Operators without kernel are bounded below. -/
theorem exists_forall_norm_le_apply [CompleteSpace X] (hT : CompactResolvent j T)
    (hK : K ∈ symmOps 𝓗) (h1 : ∀ a, T a + K (j a) = 0 → a = 0)
    (h2 : ∀ a, T a - K (j a) = 0 → a = 0) :
    ∃ c, (∀ a, ‖j a‖ ≤ c * ‖T a + K (j a)‖) ∧ ∀ a, ‖j a‖ ≤ c * ‖T a - K (j a)‖ := by
  have h3 : ∀ L ∈ symmOps 𝓗, (∀ a, T a + L (j a) = 0 → a = 0) →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖j a‖ ≤ c * ‖T a + L (j a)‖ := fun L hL h3 => by
    obtain ⟨δ, hδ, h4⟩ := exists_le_norm_of_injective (compactResolvent_perturbed hT hL)
      ((injective_iff_map_eq_zero _).2 h3)
    refine ⟨δ⁻¹, by positivity, fun a => ?_⟩
    rw [← div_eq_inv_mul, le_div_iff₀' hδ]
    exact h4 a
  obtain ⟨c, hc0, hc⟩ := h3 K hK h1
  obtain ⟨c', hc0', hc'⟩ := h3 (-K) (fun x y => by simp [hK x y]) fun a ha => h2 a (by
    rwa [_root_.neg_apply, ← sub_eq_add_neg] at ha)
  refine ⟨c + c', fun a => (hc a).trans ?_, fun a => (hc' a).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · rw [_root_.neg_apply, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **Onto and dimension**: the operator `∂ₜ + T + ρ K` for a small negative operator `K`. -/
theorem IsLineOperator.surjective_and_finrank_le [CompleteSpace X]
    (h : IsLineOperator j T 1 i D) (h' : IsLineOperator j T (-1) i' D') (hT : CompactResolvent j T)
    (hD : IsAdjointPair i D i' D') (hρ : IsTurn ρ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖i x‖)) (hC' : ∀ y, ‖y‖ ≤ C * (‖D' y‖ + ‖i' y‖))
    (hi : IsCompactOperator (timeSmul 𝓗 hρ.memLp_deriv ∘L i)) (hκ : 0 < κ)
    (hκT : ∀ K : 𝓗 →L[ℝ] 𝓗, IsSmallNegative κ K → ∀ (a : X) (r : ℝ), r ^ 2 = 1 →
      T a = r • K (j a) → T a = 0)
    (hK : IsSmallNegative κ K) (hinj : ∀ a, T a + K (j a) = 0 → a = 0) :
    Function.Surjective (D + timeOperator hρ.memLp K ∘L i) ∧
      finrank ℝ T.ker ≤ finrank ℝ (D + timeOperator hρ.memLp K ∘L i).ker := by
  let L : unitInterval → 𝓗 →L[ℝ] 𝓗 := fun s =>
    (s : ℝ) • K + (1 - (s : ℝ)) • (-κ • ContinuousLinearMap.id ℝ 𝓗)
  have hL : ∀ s, IsSmallNegative κ (L s) := fun s => hK.add_smul s.2
  have h0 : ∀ s a, ∀ r : ℝ, r ^ 2 = 1 → T a = r • L s (j a) → a = 0 := fun s a r hr ha => by
    have h1 := hκT (L s) (hL s) a r hr ha
    have h2 : L s (j a) = 0 :=
      (smul_eq_zero.1 (ha.symm.trans h1)).resolve_left fun h => by simp [h] at hr
    have h3 : (s : ℝ) * ⟪K (j a), j a⟫ + (1 - (s : ℝ)) * (-κ * ‖j a‖ ^ 2) = 0 := by
      have h3 : ⟪L s (j a), j a⟫ = 0 := by rw [h2, inner_zero_left]
      simpa only [L, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using h3
    rcases s.2.2.lt_or_eq with hs | hs
    · have h4 := mul_nonneg s.2.1 (neg_nonneg.2 (hK.inner_nonpos hκ (j a)))
      have h5 : 0 < (1 - (s : ℝ)) * κ := mul_pos (sub_pos.2 hs) hκ
      have h6 : ‖j a‖ ^ 2 ≤ 0 := by
        by_contra! h6
        nlinarith [mul_pos h5 h6]
      exact hT.injective ((norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h6 (sq_nonneg _)))).trans (map_zero j).symm)
    · refine hinj a ?_
      simpa [L, hs, h1] using h2
  have h1 : ∀ s, Function.Surjective (D + timeOperator hρ.memLp (L s) ∘L i) ∧
      ContinuousLinearMap.IsFredholm (D + timeOperator hρ.memLp (L s) ∘L i) := fun s => by
    obtain ⟨c, hc, hc'⟩ := exists_forall_norm_le_apply hT (hL s).1
      (fun a ha => h0 s a (-1) (by norm_num) (by rw [neg_one_smul, eq_neg_of_add_eq_zero_left ha]))
      (fun a ha => h0 s a 1 (by norm_num) (by rw [one_smul, sub_eq_zero.1 ha]))
    exact h.surjective h' hD hρ (hL s).1 ((hL s).inner_nonpos hκ) hc hc' hC hi
  have h2 : Continuous fun s => D + timeOperator hρ.memLp (L s) ∘L i := by
    simp only [L, timeOperator_add_smul]
    fun_prop
  have h3 := FloerAnalysis.isFredholm_index_eq_of_preconnected h2
    (fun s => ⟨(h1 s).2.finite_ker, (h1 s).2.isClosed_range⟩) (h1 0).2 1
  have h4 := h3.2
  rw [LinearMap.index_of_surjective (h1 0).1, LinearMap.index_of_surjective (h1 1).1] at h4
  have e0 : L 0 = -κ • ContinuousLinearMap.id ℝ 𝓗 := by simp [L]
  have e1 : L 1 = K := by simp [L]
  have := (h1 0).2.finite_ker
  rw [e0] at h4 this
  rw [e1] at h4
  refine ⟨e1 ▸ (h1 1).1, ?_⟩
  exact (h'.finrank_ker_le hT hD hρ hκ hC0 hC hC').trans_eq (by exact_mod_cast h4.symm)

end FurtherProofs.PropertyP
