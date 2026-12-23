/-
Changes between parametrizations of a surface, and the index of the time.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Manifold.Morse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Changes of parametrization of a surface

A smooth map into a surface is, near a point, a positive parametrization of the surface after a
smooth map of the plane.  So whether the time is critical at a point of a surface in `ℝ³ × ℝ`,
whether it is then non-degenerate, and its index there do not depend on the parametrization.

## Main results

* `Knot.IsPositiveChart.exists_eventuallyEq_comp`: the change of parametrization.
* `Knot.IsPositiveChart.isCriticalPoint_iff`,
  `Knot.IsPositiveChart.isNondegenerateCriticalPoint_of`, `Knot.IsPositiveChart.morseIndex_eq`:
  the three properties of a critical point in two parametrizations.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Knot

section Transition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {c c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V V' : Set (ℝ × ℝ)} {φ φ' : ℝ × ℝ → E} {q q' : ℝ × ℝ}

/-- A smooth map of the plane into a surface is near `q'` a smooth map of the plane followed by a
given positive parametrization of the surface through the image of `q'`. -/
theorem IsPositiveChart.exists_eventuallyEq_comp (h : IsPositiveChart S c V φ) (hq : q ∈ V)
    {g : ℝ × ℝ → E} (hg : ContDiffAt ℝ ∞ g q') (hS : ∀ᶠ r in 𝓝 q', g r ∈ S) (hqq : g q' = φ q) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ ψ q' ∧ ψ q' = q ∧ g =ᶠ[𝓝 q'] φ ∘ ψ := by
  set B : E →L[ℝ] ℝ × ℝ := (c (φ q)).1.prod (c (φ q)).2 with hB
  have hφ : ContDiffAt ℝ ∞ φ q := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)
  have hf : ContDiffAt ℝ ∞ (B ∘ φ) q := B.contDiff.contDiffAt.comp q hφ
  have hd : HasFDerivAt (B ∘ φ) (B.comp (fderiv ℝ φ q)) q :=
    B.hasFDerivAt.comp q (h.differentiableAt hq).hasFDerivAt
  have hinj : Function.Injective (B.comp (fderiv ℝ φ q) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hw := h.wedge_pos hq
    have h0 : B (x • fderiv ℝ φ q (1, 0) + y • fderiv ℝ φ q (0, 1)) = 0 := by
      rw [← continuousLinearMap_apply_prodMk]
      exact hxy
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [hB, ContinuousLinearMap.prod_apply, map_add, map_smul, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1 h2
    rw [wedge] at hw
    have hx : x * ((c (φ q)).1 (fderiv ℝ φ q (1, 0)) * (c (φ q)).2 (fderiv ℝ φ q (0, 1)) -
        (c (φ q)).1 (fderiv ℝ φ q (0, 1)) * (c (φ q)).2 (fderiv ℝ φ q (1, 0))) = 0 := by
      linear_combination ((c (φ q)).2 (fderiv ℝ φ q (0, 1))) * h1 -
        ((c (φ q)).1 (fderiv ℝ φ q (0, 1))) * h2
    have hy : y * ((c (φ q)).1 (fderiv ℝ φ q (1, 0)) * (c (φ q)).2 (fderiv ℝ φ q (0, 1)) -
        (c (φ q)).1 (fderiv ℝ φ q (0, 1)) * (c (φ q)).2 (fderiv ℝ φ q (1, 0))) = 0 := by
      linear_combination ((c (φ q)).1 (fderiv ℝ φ q (1, 0))) * h2 -
        ((c (φ q)).2 (fderiv ℝ φ q (1, 0))) * h1
    rw [(mul_eq_zero.1 hx).resolve_right hw.ne', (mul_eq_zero.1 hy).resolve_right hw.ne']
    rfl
  set A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
    with hA
  have hd' : HasFDerivAt (B ∘ φ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := hd
  set e := hf.toOpenPartialHomeomorph (B ∘ φ) hd' (by simp) with he
  have heq : q ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have hgq : B (g q') = e q := by rw [hqq]; rfl
  refine ⟨fun r => e.symm (B (g r)), ?_, ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ e.symm (B (g q')) := by
      rw [hgq]
      exact e.contDiffAt_symm (e.map_source heq) (by rw [e.left_inv heq]; exact hd')
        (by rw [e.left_inv heq]; exact hf)
    exact h1.comp q' (B.contDiff.contDiffAt.comp q' hg)
  · show e.symm (B (g q')) = q
    rw [hgq, e.left_inv heq]
  · obtain ⟨U, hU, hNU⟩ := h.2.2.2.1 (V ∩ e.source) inter_subset_left
      (h.isOpen.inter e.open_source)
    have hqU : φ q ∈ U := (hNU.subset ⟨q, ⟨hq, heq⟩, rfl⟩).2
    filter_upwards [hS, hg.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hqq]; exact hqU))]
      with r hrS hrU
    obtain ⟨s, hs, hsr⟩ := hNU.superset ⟨hrS, hrU⟩
    show g r = φ (e.symm (B (g r)))
    have h1 : B (g r) = e s := by rw [← hsr]; rfl
    rw [h1, e.left_inv hs.2, hsr]

/-- Two positive parametrizations of a surface through one point differ, near it, by a smooth map
of the plane with invertible derivative. -/
theorem IsPositiveChart.exists_transition (h : IsPositiveChart S c V φ)
    (h' : IsPositiveChart S c' V' φ') (hq : q ∈ V) (hq' : q' ∈ V') (hqq : φ' q' = φ q) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ ψ q' ∧ ψ q' = q ∧ φ' =ᶠ[𝓝 q'] φ ∘ ψ ∧
      Function.Bijective (fderiv ℝ ψ q') := by
  obtain ⟨ψ, hψ, hψq, hψφ⟩ := h.exists_eventuallyEq_comp hq
    (h'.contDiffOn.contDiffAt (h'.isOpen.mem_nhds hq'))
    (by filter_upwards [h'.isOpen.mem_nhds hq'] with r hr using h'.mapsTo hr) hqq
  refine ⟨ψ, hψ, hψq, hψφ, ?_⟩
  have hinj : Function.Injective (fderiv ℝ ψ q' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    have h1 : fderiv ℝ φ' q' = (fderiv ℝ φ q).comp (fderiv ℝ ψ q') := by
      rw [hψφ.fderiv_eq, ← hψq]
      exact fderiv_comp q' (hψq ▸ h.differentiableAt hq) (hψ.differentiableAt (by simp))
    have h2 := h'.injective_fderiv hq'
    rw [h1] at h2
    exact Function.Injective.of_comp h2
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end Transition

section Time

variable {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c c' : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {V V' : Set (ℝ × ℝ)} {φ φ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q q' : ℝ × ℝ}

/-- The time is smooth along a parametrization. -/
theorem IsPositiveChart.contDiffAt_time (h : IsPositiveChart S c V φ) (hq : q ∈ V) :
    ContDiffAt ℝ ∞ (fun r => (φ r).2) q :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).snd

/-- Whether the time is critical at a point of a surface does not depend on the
parametrization. -/
theorem IsPositiveChart.isCriticalPoint_iff (h : IsPositiveChart S c V φ)
    (h' : IsPositiveChart S c' V' φ') (hq : q ∈ V) (hq' : q' ∈ V') (hqq : φ' q' = φ q) :
    Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun r => (φ' r).2) q' ↔
      Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q := by
  obtain ⟨ψ, hψ, hψq, hψφ, hbij⟩ := h.exists_transition h' hq hq' hqq
  have hev : (fun r => (φ' r).2) =ᶠ[𝓝 q'] (fun r => (φ r).2) ∘ ψ :=
    hψφ.fun_comp Prod.snd
  have hd := (h.contDiffAt_time hq).differentiableAt (by simp)
  have hd' := (h'.contDiffAt_time hq').differentiableAt (by simp)
  rw [Manifold.isCriticalPoint_iff_fderiv, Manifold.isCriticalPoint_iff_fderiv,
    and_iff_right hd, and_iff_right hd', hev.fderiv_eq,
    fderiv_comp q' (hψq ▸ hd) (hψ.differentiableAt (by simp)), hψq]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, ContinuousLinearMap.zero_comp]⟩
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hbij.2 v
  exact DFunLike.congr_fun h0 u

/-- Whether a critical point of the time on a surface is non-degenerate does not depend on the
parametrization. -/
theorem IsPositiveChart.isNondegenerateCriticalPoint_of (h : IsPositiveChart S c V φ)
    (h' : IsPositiveChart S c' V' φ') (hq : q ∈ V) (hq' : q' ∈ V') (hqq : φ' q' = φ q)
    (hc : Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ' r).2) q' := by
  obtain ⟨ψ, hψ, rfl, hψφ, hbij⟩ := h.exists_transition h' hq hq' hqq
  have hev : (fun r => (φ' r).2) =ᶠ[𝓝 q'] (fun r => (φ r).2) ∘ ψ :=
    hψφ.fun_comp Prod.snd
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv] at hc
  exact Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp
    BoundarylessManifold.isInteriorPoint (hψ.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
    (by rw [mfderiv_eq_fderiv]; exact hbij)
    ((h.contDiffAt_time hq).of_le (WithTop.coe_le_coe.2 le_top)) hc.1.2 hc.2 hev

/-- The index of the time at a critical point of a surface does not depend on the
parametrization. -/
theorem IsPositiveChart.morseIndex_eq (h : IsPositiveChart S c V φ)
    (h' : IsPositiveChart S c' V' φ') (hq : q ∈ V) (hq' : q' ∈ V') (hqq : φ' q' = φ q)
    (hc : Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q) :
    Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ' r).2) q' =
      Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q := by
  obtain ⟨ψ, hψ, rfl, hψφ, hbij⟩ := h.exists_transition h' hq hq' hqq
  have hev : (fun r => (φ' r).2) =ᶠ[𝓝 q'] (fun r => (φ r).2) ∘ ψ :=
    hψφ.fun_comp Prod.snd
  rw [Manifold.morseIndex_of_eventuallyEq_comp BoundarylessManifold.isInteriorPoint
    (hψ.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt (by rw [mfderiv_eq_fderiv]; exact hbij)
    ((h.contDiffAt_time hq).of_le (WithTop.coe_le_coe.2 le_top))
    (Manifold.isCriticalPoint_iff_fderiv.1 hc).2 hev, Manifold.morseIndex_eq_sigNeg_fderiv]

end Time

end Knot
