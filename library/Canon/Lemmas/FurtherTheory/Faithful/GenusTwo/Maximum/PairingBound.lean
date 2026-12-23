/-
A bound for the pairings of holomorphic forms with cocycles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.DualForm

/-!
# A bound for the pairings of holomorphic forms with cocycles

A cocompact group of Moebius transformations acts on flat unitary bundles.  A holomorphic one-form
with values in the dual of a bundle is paired with the cocycles of the bundle.  The pairing is at
most a constant times the size of the form on a compact set times that of the cocycle on generators
of the group, with one constant for all bundles.

## Main results

* `FurtherTheory.Faithful.exists_isAffineEquivariant_le`: equivariant maps with small derivatives.
-/

open Complex MeasureTheory Set Filter Topology Function
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {c : Γ → V}

/-- A cocycle vanishes at the identity. -/
theorem cocycle_one (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, map_one] at h
  exact left_eq_add.1 h

/-- The values of a cocycle at an element and its inverse have the same length. -/
theorem norm_cocycle_inv (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) (γ : Γ) : ‖c γ⁻¹‖ = ‖c γ‖ := by
  have h := hc γ⁻¹ γ
  rw [inv_mul_cancel, cocycle_one hc] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, norm_neg, LinearIsometryEquiv.norm_map]

/-- The length of a cocycle at an element of the group is bounded by that on generators. -/
theorem exists_norm_cocycle_le {J : Type*} [Fintype J] {a : J → Γ}
    (ha : Subgroup.closure (range a) = ⊤) (γ : Γ) : ∃ N : ℝ, 0 ≤ N ∧
      ∀ (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (c : Γ → V), (∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) →
        ‖c γ‖ ≤ N * ∑ j, ‖c (a j)‖ := by
  have h : γ ∈ Subgroup.closure (range a) := ha ▸ Subgroup.mem_top γ
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨1, zero_le_one, fun R c _ => by
      rw [one_mul]
      exact Finset.single_le_sum (f := fun j => ‖c (a j)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)⟩
  | one => exact ⟨0, le_rfl, fun R c hc => by rw [cocycle_one hc, norm_zero, zero_mul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM, hx⟩ := hx
    obtain ⟨N, hN, hy⟩ := hy
    refine ⟨M + N, add_nonneg hM hN, fun R c hc => ?_⟩
    rw [hc, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hx R c hc) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact hy R c hc
  | inv x _ hx =>
    obtain ⟨N, hN, hx⟩ := hx
    exact ⟨N, hN, fun R c hc => by
      rw [norm_cocycle_inv hc]
      exact hx R c hc⟩

/-- **Equivariant maps with small derivatives**: on a compact set the derivative `∂̄` of some
equivariant map is bounded by finitely many values of the cocycle. -/
theorem exists_isAffineEquivariant_le (h : IsProperCocompact ι) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) : ∃ (S : Finset Γ) (C : ℝ), 0 ≤ C ∧
      ∀ (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (c : Γ → V), (∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) →
        ∃ p, IsAffineEquivariant ι R c p ∧ ContDiffOn ℝ ∞ p upperHalfPlaneSet ∧
          ∀ z ∈ K, ‖dzbar p z‖ ≤ C * ∑ γ ∈ S, ‖c γ‖ := by
  obtain ⟨χ, hχ⟩ := exists_isCutoff h
  have hL := hχ.hasCompactSupport.isCompact
  have hLU := hχ.tsupport_subset
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hLU
  have hχs : ContDiff ℝ ∞ fun w => (χ w : ℂ) := ofRealCLM.contDiff.comp hχ.contDiff
  -- the weights of the derivatives
  let X : Γ → ℂ → ℂ := fun γ z =>
    conj (deriv (moebius (ι γ)) z) * dzbar (fun w => (χ w : ℂ)) (moebius (ι γ) z)
  have hX : ∀ γ, ContinuousOn (X γ) upperHalfPlaneSet := fun γ => by
    have h1 : ContinuousOn (deriv (moebius (ι γ))) upperHalfPlaneSet := fun z hz =>
      ((contDiffAt_moebius_param (a := fun _ : ℝ => ι γ) (q₀ := 0) (fun _ _ => contDiffAt_const)
        hz).2.continuousAt.comp (f := fun w => ((0 : ℝ), w))
          (by fun_prop)).continuousWithinAt
    have h2 : ContinuousOn (dzbar fun w => (χ w : ℂ)) upperHalfPlaneSet :=
      (continuousOn_dz isOpen_upperHalfPlaneSet
        ((hχs.of_le (by norm_num)).contDiffOn)).2
    exact (continuous_conj.comp_continuousOn h1).mul (h2.comp
      (contDiffOn_moebius (ι γ)).continuousOn fun z hz => moebius_mem _ hz)
  choose C hC using fun γ => hK.exists_bound_of_continuousOn ((hX γ).mono hKU)
  refine ⟨S, ∑ γ ∈ S, |C γ|, Finset.sum_nonneg fun γ _ => abs_nonneg _, fun R c hc => ?_⟩
  let Φ : Γ → ℂ → V := fun γ w => χ w • c γ⁻¹
  have hΦ : ∀ γ, ContDiff ℝ ∞ (Φ γ) := fun γ => hχ.contDiff.smul contDiff_const
  have hΦL : ∀ γ, tsupport (Φ γ) ⊆ tsupport χ := fun γ => tsupport_smul_subset_left _ _
  refine ⟨periodize ι Φ, fun δ z hz => ?_, h.contDiffOn_periodize hL hLU le_rfl hΦ hΦL,
    fun z hz => ?_⟩
  · obtain ⟨T, hT⟩ := h.exists_finset (isCompact_singleton (x := z)) (by simpa using hz) hL hLU
    have hfin : ∀ v : Γ → V, (support fun γ => χ (moebius (ι γ) z) • v γ).Finite := fun v =>
      T.finite_toSet.subset fun γ hγ => hT z rfl γ (subset_tsupport _ fun hn => hγ (by simp [hn]))
    have e : ∀ γ, χ (moebius (ι γ) z) • c (γ * δ⁻¹)⁻¹ =
        χ (moebius (ι γ) z) • c δ + χ (moebius (ι γ) z) • R δ (c γ⁻¹) := fun γ => by
      rw [mul_inv_rev, inv_inv, hc, smul_add]
    rw [periodize_moebius _ _ hz]
    refine (finsum_congr e).trans ?_
    rw [finsum_add_distrib (hfin _) (hfin _), hχ.finsum_smul h hz]
    congr 1
    refine Eq.trans (finsum_congr fun γ => ?_) (AddMonoidHom.map_finsum
      (R δ).toLinearEquiv.toLinearMap.toAddMonoidHom (hfin fun γ => c γ⁻¹)).symm
    exact ((R δ).toLinearEquiv.toLinearMap.map_smul_of_tower _ _).symm
  · have e : ∀ γ, conj (deriv (moebius (ι γ)) z) • dzbar (Φ γ) (moebius (ι γ) z) =
        X γ z • c γ⁻¹ := fun γ => by
      have h1 := (dz_clm (ContinuousLinearMap.toSpanSingleton ℂ (c γ⁻¹))
        (hχs.differentiable (by simp) (moebius (ι γ) z))).2
      simp only [ContinuousLinearMap.toSpanSingleton_apply, Complex.coe_smul] at h1
      rw [mul_smul, ← h1]
    rw [(h.dz_periodize hL hLU (fun γ => (hΦ γ).of_le (by norm_num)) hΦL (hKU hz)).2,
      finsum_congr e, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS z hz γ ?_]
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun γ hγ => ?_
      rw [norm_smul, norm_cocycle_inv hc]
      exact mul_le_mul ((hC γ z hz).trans (le_abs_self _))
        (Finset.single_le_sum (f := fun γ => ‖c γ‖) (fun _ _ => norm_nonneg _) hγ)
        (norm_nonneg _) (abs_nonneg _)
    · by_contra hn
      have h1 : moebius (ι γ) z ∉ tsupport fun w => (χ w : ℂ) := fun h2 =>
        hn (closure_mono (fun w hw => by simpa using hw) h2)
      exact hγ (by simp only [X, (dz_of_notMem_tsupport h1).2, mul_zero, zero_smul])

end FurtherTheory.Faithful
