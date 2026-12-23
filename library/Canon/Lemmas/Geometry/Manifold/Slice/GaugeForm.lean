/-
The two-form of the quotient by a gauge group.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeDescent
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The two-form of a gauge quotient

Let `q : N → M` present `M` as the orbit space of the gauge group `Ω` for an equivariant map
`Ψ : N → V`, and let the form `ε` on `V` have differential `-hol^*χ` and be invariant under `Ω`.
A closed invariant form `α` on `N` for which `α + Ψ^*ε` vanishes on the generating directions of
`Ω` then gives exactly one form `η` on `M` with `q^*η = α + Ψ^*ε`; it is smooth and its
differential is `-Φ^*χ` for the induced map `Φ : M → G`.

## Main results

* `Manifold.IsGaugeQuotient.existsUnique_gaugeForm`: the form.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L] [LieGroup IL ∞ L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*} {Ω : Subgroup L} {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction L N]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {Ψ : N → V} {q : N → M} {Φ : M → G}

namespace IsGaugeQuotient

variable (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ) (h : IsGaugeCover IL IG Ω hol U σ g)
  (hq : ContMDiff I J ∞ q) (hd : ∀ z, Surjective (mfderiv I J q z))
include hQ h hq hd

omit [LieGroup IL ∞ L] in
/-- The induced map is smooth. -/
theorem contMDiff_map : ContMDiff J IG ∞ Φ := by
  intro m
  obtain ⟨z, rfl⟩ := hQ.isOpenQuotientMap.surjective m
  obtain ⟨t, -, hts, htr⟩ := exists_contMDiffAt_section_of_finiteDimensional hq (hd z)
  refine ((h.contMDiff_hol.comp hQ.contMDiff).contMDiffAt.comp (q z)
    hts.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [htr] with y hy
  exact (congrArg Φ hy).symm.trans (hQ.map_apply _)

/-- **The form of the quotient.** -/
theorem existsUnique_gaugeForm
    (hV : ∀ u ∈ Ω, MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) fun a : V => u • a)
    {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace HK G'] [One G'] {ev : L → G'}
    (hev : MDifferentiableAt IL IK ev 1) (hΩ : ∀ u ∈ Ω, ev u = 1)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    {α : (z : N) → TangentSpace I z [⋀^Fin k]→L[ℝ] W} (hα : IsSmoothForm I α)
    (hαd : extDeriv I α = 0) (hαi : ∀ u ∈ Ω, pullback I I (fun z : N => u • z) α = α)
    {ε : (a : V) → TangentSpace 𝓘(ℝ, V) a [⋀^Fin k]→L[ℝ] W}
    (hε : IsSmoothForm 𝓘(ℝ, V) ε)
    {χ : (x : G) → TangentSpace IG x [⋀^Fin (k + 1)]→L[ℝ] W}
    (hεd : extDeriv 𝓘(ℝ, V) ε = -pullback 𝓘(ℝ, V) IG hol χ)
    (hεi : ∀ u ∈ Ω, pullback 𝓘(ℝ, V) 𝓘(ℝ, V) (fun a : V => u • a) ε = ε)
    (hhor : ∀ z (ξ : TangentSpace IL (1 : L)) (v : Fin k → TangentSpace I z),
      mfderiv IL IK ev 1 ξ = 0 →
      (∃ j, v j = mfderiv IL I (fun u : L => u • z) 1 ξ) →
      α z v + pullback I 𝓘(ℝ, V) Ψ ε z v = 0) :
    ∃ η : (m : M) → TangentSpace J m [⋀^Fin k]→L[ℝ] W,
      IsSmoothForm J η ∧ pullback I J q η = α + pullback I 𝓘(ℝ, V) Ψ ε ∧
      extDeriv J η = -pullback J IG Φ χ ∧
      ∀ η', pullback I J q η' = α + pullback I 𝓘(ℝ, V) Ψ ε → η' = η := by
  have hΨ : MDifferentiable I 𝓘(ℝ, V) Ψ := hQ.contMDiff.mdifferentiable (by simp)
  have hu : ∀ u : L, MDifferentiable I I fun z : N => u • z := fun u =>
    (hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hεN : IsSmoothForm I (pullback I 𝓘(ℝ, V) Ψ ε) := hε.pullback hQ.contMDiff
  obtain ⟨η, hη, hηq, huniq⟩ := hQ.existsUnique_pullback_eq h hq hd hev hΩ
    (hα.add hεN) (fun u hu' => by
      rw [pullback_add, hαi u hu', ← pullback_comp hΨ (hu u),
        show Ψ ∘ (fun z : N => u • z) = (fun a : V => u • a) ∘ Ψ from
          funext fun z => hQ.map_smul u hu' z,
        pullback_comp (hV u hu') hΨ, hεi u hu']) hhor
  refine ⟨η, hη, hηq, extDeriv_eq_of_pullback_eq hq hQ.isOpenQuotientMap.surjective hd hη ?_,
    huniq⟩
  have hneg₁ : pullback I J q (-pullback J IG Φ χ) = -pullback I J q (pullback J IG Φ χ) := rfl
  have hneg₂ : pullback I 𝓘(ℝ, V) Ψ (-pullback 𝓘(ℝ, V) IG hol χ) =
      -pullback I 𝓘(ℝ, V) Ψ (pullback 𝓘(ℝ, V) IG hol χ) := rfl
  rw [hηq, extDeriv_add hα hεN, hαd, zero_add, extDeriv_pullback hε hQ.contMDiff, hεd, hneg₁,
    hneg₂, ← pullback_comp (h.contMDiff_hol.mdifferentiable (by simp)) hΨ,
    ← pullback_comp ((hQ.contMDiff_map h hq hd).mdifferentiable (by simp))
      (hq.mdifferentiable (by simp)),
    show Φ ∘ q = hol ∘ Ψ from funext hQ.map_apply]

end IsGaugeQuotient

end Manifold
