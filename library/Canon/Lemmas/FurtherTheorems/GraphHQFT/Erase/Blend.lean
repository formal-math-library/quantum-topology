/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Blending local diffeomorphisms

Two local diffeomorphisms near a compact set, the closure of its interior, that agree on this set
need not agree near it.  There is one that agrees with the first where a smooth function is `1` and
with the second where it is `0`.

## Main results

* `FurtherTheorems.GraphHQFT.exists_blend`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **Blending.**  Two local diffeomorphisms near a compact set `S`, the closure of its interior,
that agree and are injective on `S` blend along any smooth function `χ`: there is a local
diffeomorphism near `S` that agrees with both on `S`, with the first near `S` where `χ = 1` and with
the second where `χ = 0`. -/
theorem exists_blend {f g : E → M} {S : Set E} (hS : IsCompact S) (hS' : S ⊆ closure (interior S))
    (hf : ∀ p ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ f p)
    (hg : ∀ p ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g p) (hfg : EqOn f g S) (hi : InjOn g S)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) : ∃ h : E → M, EqOn h f S ∧
      (∀ p ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ h p) ∧
      (∀ᶠ q in 𝓝ˢ S, χ q = 1 → h q = f q) ∧ ∀ᶠ q in 𝓝ˢ S, χ q = 0 → h q = g q := by
  have : Nonempty E := ⟨0⟩
  -- a neighbourhood on which `g` is injective and a local diffeomorphism
  obtain ⟨T, hT, hTi⟩ := hi.exists_mem_nhdsSet hS
    (fun y hy => (hg y hy).contMDiffAt.continuousAt) fun y hy => by
      obtain ⟨Φ, hyΦ, hΦ⟩ := hg y hy
      exact ⟨Φ.source, Φ.open_source.mem_nhds hyΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  have ho {f : E → M} : IsOpen {y | IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ f y} :=
    isOpen_iff_mem_nhds.2 fun y ⟨Φ, hyΦ, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hyΦ) fun z hz => ⟨Φ, hz, hΦ⟩
  set V : Set E := interior T ∩ {y | IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g y}
  have hV : IsOpen V := isOpen_interior.inter ho
  have hSV : S ⊆ V := fun y hy => ⟨subset_interior_iff_mem_nhdsSet.2 hT hy, hg y hy⟩
  have hVi : InjOn g V := hTi.mono fun y hy => interior_subset hy.1
  have hgV : IsOpen (g '' V) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hV fun y hy => hy.2
  -- the change of coordinates, near `S`
  set Q : E → E := invFunOn g V ∘ f
  set O : Set E := {y | IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ f y} ∩ f ⁻¹' (g '' V)
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    (fun y hy => hy.contMDiffAt.continuousAt.continuousWithinAt) ho hgV
  have hSO : S ⊆ O := fun y hy => ⟨hf y hy, y, hSV hy, (hfg hy).symm⟩
  have hQ : ∀ y ∈ O, ContDiffAt ℝ ∞ Q y := by
    rintro y ⟨hy, z, hz, hzy⟩
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp y ?_ hy.contMDiffAt)
    rw [← hzy]
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hV hVi hz hz.2).contMDiffAt
  have hQS : ∀ y ∈ S, Q y = y := fun y hy =>
    (congrArg _ (hfg hy)).trans (hVi.leftInvOn_invFunOn (hSV hy))
  set R : E → E := fun y => y + χ y • (Q y - y)
  have hR : ∀ y ∈ O, ContDiffAt ℝ ∞ R y := fun y hy =>
    contDiffAt_id.add (hχ.contDiffAt.smul ((hQ y hy).sub contDiffAt_id))
  have hRS : ∀ y ∈ S, R y = y := fun y hy => by simp [R, hQS y hy]
  have hd : ∀ y ∈ S, fderiv ℝ R y = .id ℝ E := fun y hy => by
    have hm : MapsTo (fderiv ℝ R) (interior S) {.id ℝ E} := fun z hz => by
      have h : R =ᶠ[𝓝 z] id := mem_of_superset (isOpen_interior.mem_nhds hz)
        fun q hq => hRS q (interior_subset hq)
      exact h.fderiv_eq.trans fderiv_id
    simpa using ((hR y (hSO hy)).continuousAt_fderiv (by simp)).continuousWithinAt.mem_closure
      (hS' hy) hm
  have hRl : ∀ y ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ R y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (by filter_upwards [hO.mem_nhds (hSO hy)] with z hz using (hR z hz).contMDiffAt)
      (by rw [mfderiv_eq_fderiv, hd y hy]; exact bijective_id)
  refine ⟨g ∘ R, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
  · exact (congrArg g (hRS y hy)).trans (hfg hy).symm
  · exact IsLocalDiffeomorphAt.comp (hf := hRl y hy) (hg := (hRS y hy).symm ▸ hg y hy)
  · filter_upwards [hO.mem_nhdsSet.2 hSO] with q ⟨_, z, hz, hzq⟩ h1
    simp only [comp_apply, R, h1, one_smul, add_sub_cancel]
    exact invFunOn_eq ⟨z, hz, hzq⟩
  · exact Eventually.of_forall fun q h0 => by simp [R, h0]

end FurtherTheorems.GraphHQFT

end
