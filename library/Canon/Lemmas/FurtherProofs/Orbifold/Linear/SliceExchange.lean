/-
Spectral flows over two closed orbifolds which have a part in common.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.CutSection
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.ExchangeFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceFlow
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutTwice

/-!
# Excision of spectral flows over orbifolds

Open parts of two closed orbifolds with bundles are identified.  Fibrewise isometries which are the
identity off a compact set in this part, and correspond on it, carry an operator of first order on
each side to another one.  Then the two spectral flows agree.

## Main result

* `FurtherProofs.Orbifold.IsSliceFlow.of_isIdentification`: the flows agree.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold Module
open FarTopology.InstantonClosed (boundedFlow)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] [T2Space X] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I' Y] [CompactSpace Y] [T2Space Y] {n : ℕ}
  {T : MetricFrame I X n} {T' : MetricFrame I' Y n} {j : OpenPartialHomeomorph X Y} {K : Set X}

/-- A cut-off on one closed orbifold. -/
private theorem exists_isSharedCutoff_refl {ψ : X → ℝ} (hψ : IsSmoothFunction I ψ)
    (h1 : ∀ x, |ψ x| ≤ 1) : ∃ δ, T.IsSharedCutoff T (.refl X) δ ψ ψ := by
  obtain ⟨δ, ψ', h⟩ := (MetricBundle.trivial T ℝ).isIdentification_refl.toIsIdentification
    |>.exists_isSharedCutoff hψ (.of_compactSpace _) (subset_univ _) h1
  obtain rfl : ψ' = ψ := funext fun x => h.apply_eq x (mem_univ x)
  exact ⟨δ, h⟩

/-- Cut-offs on two orbifolds and their complements. -/
private theorem exists_cutoffs (h : T.IsIdentification T' j) (hK : IsCompact K)
    (hKj : K ⊆ j.source) : ∃ (δ δ₁ δ₂ : ℝ) (χ ψ : X → ℝ) (χ' ψ' : Y → ℝ),
      T.IsSharedCutoff T' j δ χ χ' ∧ T.IsSharedCutoff T (.refl X) δ₁ ψ ψ ∧
        T'.IsSharedCutoff T' (.refl Y) δ₂ ψ' ψ' ∧ (∀ x, ψ x ^ 2 + χ x ^ 2 = 1) ∧
          (∀ y, ψ' y ^ 2 + χ' y ^ 2 = 1) ∧ (∀ x ∈ j.source, ψ' (j x) = ψ x) ∧
            ∀ x ∈ K, ψ x = 0 := by
  have := locallyCompactSpace_quotient I X
  obtain ⟨L, hL, hKL, hLj⟩ := exists_compact_between hK j.open_source hKj
  obtain ⟨θ, hθ, hθ1, hθ0, h01⟩ := exists_isSmoothFunction_one_nhds I hK.isClosed hKL
  have hs {χ : X → ℝ} (hχ : ∀ x, θ x = 0 → χ x = 0) : tsupport χ ⊆ j.source :=
    (closure_minimal (Function.support_subset_iff'.2 fun x hx => hχ x (hθ0 x hx))
      hL.isClosed).trans hLj
  obtain ⟨_, θ', h'⟩ := h.exists_isSharedCutoff hθ (.of_compactSpace _) (hs fun x hx => hx)
    fun x => abs_le.2 ⟨by linarith [(h01 x).1], (h01 x).2⟩
  have hc : ContDiff ℝ ∞ fun t : ℝ => Real.cos (Real.pi / 2 * t) := by fun_prop
  have hd : ContDiff ℝ ∞ fun t : ℝ => Real.sin (Real.pi / 2 * t) := by fun_prop
  obtain ⟨δ, χ', hχ⟩ := h.exists_isSharedCutoff (χ := fun x => Real.sin (Real.pi / 2 * θ x))
    (hd.contMDiff.comp hθ) (.of_compactSpace _) (hs fun x hx => by simp [hx])
    fun x => Real.abs_sin_le_one _
  obtain ⟨δ₁, h₁⟩ := exists_isSharedCutoff_refl (T := T)
    (ψ := fun x => Real.cos (Real.pi / 2 * θ x)) (hc.contMDiff.comp hθ)
    fun x => Real.abs_cos_le_one _
  obtain ⟨δ₂, h₂⟩ := exists_isSharedCutoff_refl (T := T')
    (ψ := fun y => Real.cos (Real.pi / 2 * θ' y)) (hc.contMDiff.comp h'.contMDiff')
    fun y => Real.abs_cos_le_one _
  have hχ' (y : Y) : χ' y = Real.sin (Real.pi / 2 * θ' y) := by
    by_cases hy : y ∈ j.target
    · rw [← j.right_inv hy, hχ.apply_eq _ (j.map_target hy), h'.apply_eq _ (j.map_target hy)]
    · rw [hχ.symm.eq_zero hy, h'.symm.eq_zero hy, mul_zero, Real.sin_zero]
  refine ⟨δ, δ₁, δ₂, _, _, χ', _, hχ, h₁, h₂, fun x => Real.cos_sq_add_sin_sq _, fun y => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hχ']
    exact Real.cos_sq_add_sin_sq _
  · exact congrArg (fun t => Real.cos (Real.pi / 2 * t)) (h'.apply_eq x hx)
  · have h1 : θ x = 1 := hθ1.self_of_nhdsSet x hx
    simp [h1]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace Y] [BorelSpace Y] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {β : Fin n → V →L[ℝ] V} {D : End ℝ (SmoothSection F)} {D' : End ℝ (SmoothSection F')} {m : ℤ}

/-- **Excision of spectral flows.** -/
theorem IsSliceFlow.of_isIdentification (hF : F.IsIdentification F' j) (hβ : IsParallelSymbol F F β)
    (hβ' : IsParallelSymbol F' F' β) (hd : PropertyP.IsDiracSymbol β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (hL : ∃ L, IsExtension β L D) (h : IsSliceFlow β hβ'.operator D' m) (hK : IsCompact K)
    (hKj : K ⊆ j.source) {J : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F}
    {J' : SmoothSection F' ≃ₗᵢ[ℝ] SmoothSection F'} (hJ : ∀ v, ∀ x ∉ K, J v x = v x)
    (hJ' : ∀ v, ∀ y ∉ j '' K, J' v y = v y)
    (hJJ' : ∀ v v' (c : ℝ), ∀ x ∈ j.source, v' (j x) = c • v x → J' v' (j x) = c • J v x)
    (hJD : ∀ v, D (J v) = J (hβ.operator v)) (hJD' : ∀ v, D' (J' v) = J' (hβ'.operator v)) :
    IsSliceFlow β hβ.operator D m := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨K₀, hK₀⟩ := hβ.exists_isExtension (D := hβ.operator) (C := 0) fun v => by simp
  obtain ⟨K', L', hK', hL', rfl⟩ := h
  refine ⟨K₀, L, hK₀, hL, ?_⟩
  obtain ⟨δ, δ₁, δ₂, χ, ψ, χ', ψ', hχ, hψ, hψ', h1, h1', hj, h0⟩ :=
    exists_cutoffs hF.toIsIdentification hK hKj
  have hT := hβ.compactResolvent hd hs (B := 0) fun f g => by simp
  have hT' := hβ'.compactResolvent hd hs (B := 0) fun f g => by simp
  refine boundedFlow_eq_of_exchange hT hT' (hasCore_jet hT) (hasCore_jet hT')
    SmoothSection.jetValue_jet SmoothSection.jetValue_jet
    (hK₀.mem_symmOps hT (hβ.isSymmetric_operator hs)) (hL.mem_symmOps hT hD)
    (hK'.mem_symmOps hT' (hβ'.isSymmetric_operator hs)) (hL'.mem_symmOps hT' hD')
    hK₀.perturbed_jet hL.perturbed_jet hK'.perturbed_jet hL'.perturbed_jet hJD hJD'
    (P := hψ.cutSection F.isIdentification_refl) (Q := hχ.cutSection hF)
    (Q' := hχ.symm.cutSection hF.symm) (P' := hψ'.cutSection F'.isIdentification_refl)
    (hψ.inner_cutSection F.isIdentification_refl) (hψ'.inner_cutSection F'.isIdentification_refl)
    (hχ.inner_cutSection hF) (fun a => DFunLike.ext _ _ fun x => ?_)
    (fun a => DFunLike.ext _ _ fun y => ?_) (fun a => DFunLike.ext _ _ fun x => ?_)
    (hψ.exists_norm_operator_cutSection_sub_le F.isIdentification_refl hβ hβ)
    (hχ.exists_norm_operator_cutSection_sub_le hF hβ' hβ)
    (hχ.symm.exists_norm_operator_cutSection_sub_le hF.symm hβ hβ')
    (hψ'.exists_norm_operator_cutSection_sub_le F'.isIdentification_refl hβ' hβ')
    (fun v => DFunLike.ext _ _ fun x => ?_) (fun v => DFunLike.ext _ _ fun y => ?_)
    fun v => DFunLike.ext _ _ fun y => ?_
  · refine (congrArg₂ (· + ·) (hψ.cutSection_symm_cutSection_apply F.isIdentification_refl a x)
      (hχ.symm.cutSection_symm_cutSection_apply hF.symm a x)).trans ?_
    rw [← add_smul, h1, one_smul]
  · refine (congrArg₂ (· + ·) (hψ'.cutSection_symm_cutSection_apply F'.isIdentification_refl a y)
      (hχ.cutSection_symm_cutSection_apply hF a y)).trans ?_
    rw [← add_smul, h1', one_smul]
  · show ψ x • χ x • a (j x) = χ x • ψ' (j x) • a (j x)
    by_cases hx : x ∈ j.source
    · rw [hj x hx, smul_comm]
    · rw [hχ.eq_zero hx, zero_smul, zero_smul, smul_zero]
  · show ψ x • J v x = ψ x • v x
    by_cases hx : x ∈ K
    · rw [h0 x hx, zero_smul, zero_smul]
    · rw [hJ v x hx]
  · by_cases hy : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy, j.right_inv hy⟩
      have h2 (w : SmoothSection F) :
          hχ.symm.cutSection hF.symm w (j x) = χ' (j x) • w (j.symm (j x)) := rfl
      rw [hJJ' v _ (χ' (j x)) x hx, h2, j.left_inv hx]
      rw [h2, j.left_inv hx]
    · rw [hJ' _ y fun h => hy (image_subset_iff.2 (fun x hx => j.map_source (hKj hx)) h)]
      show χ' y • v (j.symm y) = χ' y • J v (j.symm y)
      rw [hχ.symm.eq_zero hy, zero_smul, zero_smul]
  · by_cases hy : y ∈ j '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      have h2 : hψ'.cutSection F'.isIdentification_refl v (j x) = 0 := by
        show ψ' (j x) • v (j x) = 0
        rw [hj x (hKj hx), h0 x hx, zero_smul]
      rw [hJJ' 0 _ 0 x (hKj hx) (h2.trans (zero_smul ℝ _).symm), h2, zero_smul]
    · exact hJ' _ y hy

end FurtherProofs.Orbifold
