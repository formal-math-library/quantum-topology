import Canon.Lemmas.Checks.EnergyLevel
import Canon.Lemmas.LatticeDynamics.TorusStability
import Canon.Lemmas.LinearAlgebra.CommutingIdempotents

/-!
# Spectral bands of perturbed topologically ordered models on tori

A Hamiltonian that is unitarily a scalar plus a nonnegative operator plus a relatively bounded term
plus a remainder has its levels near those of the nonnegative operator, up to the scalar. For
commuting local projectors on a torus with topological order, a perturbation by exponentially
decaying terms is of this form, so that all levels stay near those of the unperturbed model.

* `FurtherTheorems.TopologicalOrder.abs_re_inner_sub_le_of_relBound`: energies and relative bounds.
* `FurtherTheorems.TopologicalOrder.abs_energyLevel_sub_le_of_relBound`: levels and relative bounds.
* `FurtherTheorems.TopologicalOrder.exists_nat_eq_energyLevel`: the levels of a sum of commuting
  projections are natural numbers.
* `FurtherTheorems.TopologicalOrder.exists_torus_energyLevel_near`: all perturbed levels.
-/

open Finset Module Quantum LatticeDynamics
open scoped InnerProductSpace ComplexOrder

namespace FurtherTheorems.TopologicalOrder

/-- If `H` is carried by a unitary `U` to a scalar `e` plus an operator `H₀` plus a term bounded by
`b` times `H₀` plus a remainder of norm at most `δ`, the energy of a state `U y` is near the sum of
`e` and the unperturbed energy of `y`. -/
theorem abs_re_inner_sub_le_of_relBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H H₀ U W R : E →L[ℂ] E} {e b δ : ℝ}
    (hdec : star U * H * U = (e : ℂ) • 1 + H₀ + W + R)
    (hW₁ : -(b • H₀) ≤ W) (hW₂ : W ≤ b • H₀) (hR : ‖R‖ ≤ δ) (y : E) :
    |RCLike.re ⟪H (U y), U y⟫_ℂ - (e * ‖y‖ ^ 2 + RCLike.re ⟪H₀ y, y⟫_ℂ)| ≤
      b * RCLike.re ⟪H₀ y, y⟫_ℂ + δ * ‖y‖ ^ 2 := by
  have h := DFunLike.congr_fun hdec y
  simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self] at h
  have h' : ⟪H (U y), U y⟫_ℂ = ⟪star U (H (U y)), y⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h', h, inner_add_left, inner_add_left, inner_add_left, map_add, map_add, map_add,
    inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  have h₁ := re_inner_le_of_le hW₁ y
  have h₂ := re_inner_le_of_le hW₂ y
  rw [neg_apply, inner_neg_left, map_neg] at h₁
  rw [← Complex.coe_smul, smul_apply, inner_smul_left, Complex.conj_ofReal] at h₁ h₂
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h₁ h₂ ⊢
  have h₃ : |(⟪R y, y⟫_ℂ).re| ≤ δ * ‖y‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((R.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg y))) (norm_nonneg y)
  have h₄ := abs_le.1 h₃
  have h₅ : ((((‖y‖ : ℝ) : ℂ)) ^ 2).re = ‖y‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.coe_algebraMap, h₅]
  exact abs_le.2 ⟨by linarith, by linarith⟩

section

variable {ι : Type*} [Fintype ι] {H H₀ U W R : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- If the energy of each state `U y`, for a unitary `U`, is near the sum of a scalar `e` and the
unperturbed energy of `y`, each level is near the sum of `e` and the same unperturbed level. -/
theorem abs_energyLevel_sub_le_of_relBound (hH : IsSelfAdjoint H) (h₀ : IsSelfAdjoint H₀)
    (hU : U ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) {e b δ : ℝ} (hb₀ : 0 ≤ b)
    (hb : b < 1) (hform : ∀ y, |RCLike.re ⟪H (U y), U y⟫_ℂ -
      (e * ‖y‖ ^ 2 + RCLike.re ⟪H₀ y, y⟫_ℂ)| ≤ b * RCLike.re ⟪H₀ y, y⟫_ℂ + δ * ‖y‖ ^ 2)
    (i : Fin (Fintype.card ι)) :
    |energyLevel H i - (e + energyLevel H₀ i)| ≤ b * energyLevel H₀ i + δ := by
  have hUU : ∀ x, U (star U x) = x := fun x => by
    simpa using DFunLike.congr_fun (Unitary.mul_star_self_of_mem hU) x
  have hUU' : ∀ x, star U (U x) = x := fun x => by
    simpa using DFunLike.congr_fun (Unitary.star_mul_self_of_mem hU) x
  have hnorm : ∀ x, ‖U x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hUU', inner_self_eq_norm_sq]
  have hinj : Function.Injective (U : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :=
    fun a a' h => by
      simpa [hUU'] using congrArg (fun v => (star U : EuclideanSpace ℂ ι →L[ℂ] _) v) h
  have hinj' : Function.Injective ((star U : EuclideanSpace ℂ ι →L[ℂ] _) :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) := fun a a' h => by
    simpa [hUU] using congrArg U h
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨S, hS, h⟩ := (Checks.EnergyLevel.energyLevel_le_iff h₀ i _).1 le_rfl
    rw [sub_le_iff_le_add, Checks.EnergyLevel.energyLevel_le_iff hH]
    refine ⟨S.map (U : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι), ?_, ?_⟩
    · rwa [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj S)]
    · rintro - ⟨y, hy, rfl⟩
      have h₁ := (abs_le.1 (hform y)).2
      have h₂ := mul_le_mul_of_nonneg_left (h y hy) (by linarith : (0 : ℝ) ≤ 1 + b)
      simp only [ContinuousLinearMap.coe_coe, hnorm]
      linarith
  · obtain ⟨S, hS, h⟩ := (Checks.EnergyLevel.energyLevel_le_iff hH i _).1 le_rfl
    have hb' : (0 : ℝ) < 1 - b := by linarith
    have key : energyLevel H₀ i ≤ (energyLevel H i - e + δ) / (1 - b) := by
      rw [Checks.EnergyLevel.energyLevel_le_iff h₀]
      refine ⟨S.map ((star U : EuclideanSpace ℂ ι →L[ℂ] _) :
        EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι), ?_, ?_⟩
      · rwa [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj' S)]
      · rintro - ⟨y, hy, rfl⟩
        have h₁ := (abs_le.1 (hform (star U y))).1
        have h₂ := h y hy
        have h₃ := hnorm (star U y)
        rw [hUU] at h₁ h₃
        rw [h₃] at h₂
        simp only [ContinuousLinearMap.coe_coe]
        rw [div_mul_eq_mul_div, le_div_iff₀ hb']
        linarith
    rw [le_div_iff₀ hb'] at key
    linarith

/-- The levels of a sum of commuting projections are natural numbers. -/
theorem exists_nat_eq_energyLevel {κ : Type*} (s : Finset κ)
    {Q : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hQ : ∀ u, IsStarProjection (Q u))
    (hc : ∀ u v, Commute (Q u) (Q v)) (i : Fin (Fintype.card ι)) :
    ∃ n : ℕ, energyLevel (∑ u ∈ s, Q u) i = n := by
  have h₀ : IsSelfAdjoint (∑ u ∈ s, Q u) :=
    isSelfAdjoint_sum_operator _ fun u _ => (hQ u).isSelfAdjoint
  obtain ⟨n, -, hn⟩ := End.exists_nat_of_hasEigenvalue_sum_idempotent s
    (P := fun u => (Q u : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι))
    (μ := (energyLevel (∑ u ∈ s, Q u) i : ℂ))
    (fun u _ => congrArg ContinuousLinearMap.toLinearMap (hQ u).isIdempotentElem.eq)
    (fun u _ v _ => congrArg ContinuousLinearMap.toLinearMap (hc u v).eq) (by
      rw [energyLevel, dif_pos h₀, ← ContinuousLinearMap.toLinearMap_sum]
      exact h₀.isSymmetric.hasEigenvalue_eigenvalues finrank_euclideanSpace i.rev)
  exact ⟨n, by exact_mod_cast hn⟩

end

/-- **All perturbed levels.** For a perturbation of strength `η` by exponentially decaying terms of
commuting local projectors with topological order, each level of the perturbed model is near the
same level of the unperturbed one, up to a common shift. -/
theorem exists_torus_energyLevel_near (D r : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (B : ℝ) (CE : ℕ → ℝ), 0 ≤ B ∧ ∀ (L d : ℕ) [NeZero L] (Q : (Fin D → ZMod L) →
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)),
      IsCommutingLocalProjectors (torusBall · r) Q →
      localGroundSpace (torusBall · r) Q univ ≠ ⊥ →
      finrank ℂ (localGroundSpace (torusBall · r) Q univ) <
        Fintype.card ((Fin D → ZMod L) → Fin d) →
      ∀ Lstar : ℝ, IsTopologicallyOrdered r Q Lstar (torusBall · r) →
      ∀ M : ℕ, 1 ≤ M → ((2 * (M + 2 * r) + 1 : ℕ) : ℝ) ≤ Lstar →
      ∀ (N : ℕ) (w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) (η : ℝ), 0 ≤ η → η ≤ 1 →
      (∀ u, ∀ n < N, IsSelfAdjoint (w u n) ∧
        w u n ∈ operatorNet _ (fun _ => Fin d) (torusBall u n) ∧
          ‖w u n‖ ≤ η * Real.exp (-(μ * n))) →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ x : ℝ, (∀ j : ℕ, x ≤ (L : ℝ) ^ D * (η * CE j) / (1 + M : ℝ) ^ j) → x ≤ δ) →
      η * B + 2 * δ < 1 / 2 →
      ∀ H, H = (∑ u, Q u) + ∑ u, ∑ n ∈ range N, w u n →
      ∃ e : ℝ, ∀ i, |energyLevel H i - (e + energyLevel (∑ u, Q u) i)| ≤
        η * B * energyLevel (∑ u, Q u) i + δ := by
  obtain ⟨B₁, C₁, hB₁, hbd⟩ := exists_torus_energyLevel_bounds D r hμ
  obtain ⟨B₂, C₂, hB₂, hflow⟩ := exists_flow_decomposition (by positivity : (0 : ℝ) ≤ 2 ^ D) D r
    (4 * r) hμ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max B₁ B₂, fun j => max (C₁ j) (C₂ j), le_max_of_le_left hB₁, ?_⟩
  intro L d _ Q h hne hkn Lstar hT M hM hML N w η hη0 hη1 hw δ hδ0 hδ hsmall H hH
  set G := localGroundSpace (torusBall · r) Q univ with hG
  set k := finrank ℂ G with hk
  set V := ∑ u, ∑ n ∈ range N, w u n with hV
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
  have hVsa : IsSelfAdjoint V := isSelfAdjoint_sum_operator _ fun u _ =>
    isSelfAdjoint_sum_operator _ fun n hn => (hw u n (mem_range.1 hn)).1
  have h₀ : IsSelfAdjoint (∑ u, Q u) :=
    isSelfAdjoint_sum_operator _ fun u _ => (h.isStarProjection u).isSelfAdjoint
  have hδ' : ∀ {C : ℕ → ℝ}, (∀ j, C j ≤ max (C₁ j) (C₂ j)) → ∀ x : ℝ,
      (∀ j : ℕ, x ≤ (L : ℝ) ^ D * (η * C j) / (1 + M : ℝ) ^ j) → x ≤ δ := fun hC x hx =>
    hδ x fun j => (hx j).trans (by gcongr; exact hC j)
  have hηB : ∀ {B : ℝ}, B ≤ max B₁ B₂ → η * B + 2 * δ < 1 / 2 := fun hB =>
    lt_of_le_of_lt (by gcongr) hsmall
  -- the gap along the segment
  set lo : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)) := ⟨k - 1, by omega⟩
  have hsa : ∀ s : ℝ, IsSelfAdjoint ((∑ u, Q u) + (s : ℂ) • V) := fun s =>
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
      (h₀.isSymmetric.add (hVsa.isSymmetric.smul (Complex.conj_ofReal s)))
  have hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
      lo < j → energyLevel ((∑ u, Q u) + (s : ℂ) • V) lo + 1 / 2 ≤
        energyLevel ((∑ u, Q u) + (s : ℂ) • V) j := fun s hs j hj => by
    have h1 := (hbd L d Q h hne hkn Lstar hT M hM hML N (fun u n => (s : ℂ) • w u n) η hη0 hη1
      (fun u n hn => by
        obtain ⟨a₁, a₂, a₃⟩ := hw u n hn
        refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
          (a₁.isSymmetric.smul (Complex.conj_ofReal s)), SMulMemClass.smul_mem _ a₂, ?_⟩
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans a₃)
      δ hδ0 (hδ' fun j => le_max_left _ _) (hηB (le_max_left _ _))
      ((∑ u, Q u) + (s : ℂ) • V) (by simp only [hV, smul_sum]) lo j
      (show k - 1 < k by omega)).2 (show k ≤ j from Nat.le_of_pred_lt hj)
    linarith [hηB (le_max_left B₁ B₂)]
  obtain ⟨hHp, hgap₀⟩ := sum_mul_starProjection_localGroundSpace h
  obtain ⟨e, U, W, R, hU, hd, hW₁, hW₂, -, -, hR⟩ := hflow (torusGeometry D L) rfl rfl
    (isLocalNet_operatorNet _ (fun _ => Fin d)) (operatorNet_univ _ _) h.isStarProjection
    h.commute (fun u => mem_operatorNet_iff_support_subset.2 (h.support_subset u))
    (fun h0 => hne <| by
      rw [← starProjection_localGroundSpace_univ h] at h0
      refine eq_bot_iff.2 fun v hv => ?_
      have h1 := DFunLike.congr_fun h0 v
      rw [Submodule.starProjection_eq_self_iff.2 hv] at h1
      simpa using h1) M hM
    (fun u R hR a ha => exists_compression_of_isTopologicallyOrdered (fun _ => subset_rfl) hT
      (le_trans (Nat.cast_le.2 (by omega)) hML) u ha)
    N w η hη0 hη1 hw (fun s => energyLevel ((∑ u, Q u) + (s : ℂ) • V) lo)
    (Checks.EnergyLevel.continuous_energyLevel h₀ hVsa lo).continuousOn
    (fun s hs => by
      refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hx₁, hx₂⟩ => ?_
      rw [← hV, ← Complex.coe_smul] at hx
      obtain ⟨i, rfl⟩ := exists_eigenvalues_eq_of_mem_spectrum (hsa s).isSymmetric
        finrank_euclideanSpace hx
      have hi : (hsa s).isSymmetric.eigenvalues finrank_euclideanSpace i =
          energyLevel ((∑ u, Q u) + (s : ℂ) • V) i.rev := by
        rw [energyLevel, dif_pos (hsa s), Fin.rev_rev]
      rw [hi] at hx₁ hx₂
      rcases lt_or_ge lo i.rev with hlt | hle
      · exact absurd (hgap s hs _ hlt) (not_le.2 hx₂)
      · refine absurd hx₁ (not_lt.2 ?_)
        rw [energyLevel, dif_pos (hsa s)]
        exact (hsa s).isSymmetric.eigenvalues_antitone _ (Fin.rev_le_rev.2 hle))
    (by
      rw [← starProjection_localGroundSpace_univ h,
        show (∑ u, Q u) + ((0 : ℝ) : ℂ) • V = ∑ u, Q u by ext1 v; simp,
        energyLevel_eq_zero_of_lt_finrank h lo (show k - 1 < k by omega)]
      exact gapProjection_eq_of_one_sub_le h₀ isStarProjection_starProjection hHp hgap₀)
  have hHsa : IsSelfAdjoint H := by
    have := hsa 1
    rwa [Complex.ofReal_one, one_smul, hV, ← hH] at this
  have hR' : ‖R‖ ≤ δ := hδ' (fun j => le_max_right _ _) _ fun j => by simpa [hcard] using hR j
  rw [← hH] at hd
  have hE₀ : ∀ i, 0 ≤ energyLevel (∑ u, Q u) i := fun i => by
    obtain ⟨n, hn⟩ := exists_nat_eq_energyLevel univ h.isStarProjection h.commute i
    rw [hn]
    exact n.cast_nonneg
  refine ⟨e, fun i => (abs_energyLevel_sub_le_of_relBound hHsa h₀ hU (mul_nonneg hη0 hB₂)
    (by linarith [hηB (le_max_right B₁ B₂)])
    (abs_re_inner_sub_le_of_relBound hd hW₁ hW₂ hR') i).trans ?_⟩
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right B₁ B₂) hη0) (hE₀ i)
  linarith

end FurtherTheorems.TopologicalOrder
