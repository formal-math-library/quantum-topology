/-
Integrals of closed forms of degree three over boundaries.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Geometry.Manifold.CharacteristicPair
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.ChainStokes
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Closed three-forms on boundaries of chains

A smooth simplex of dimension four is the image of the standard simplex under a smooth map
defined on all of `ℝ⁵`: compose an extension with a cut-off homothety into a convex neighbourhood
of the simplex.  The pull-back of a closed three-form along it is exact by the Poincaré lemma, so
by Stokes' formula in dimension three its integral over the boundary of the simplex is zero.

## Main results

* `Manifold.chainIntegral_chainBoundary_eq_zero`: closed three-forms integrate to zero over
  boundaries.
-/

open Set Metric
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

variable (k : ℕ) in
/-- The standard simplex as a smooth simplex of its affine space. -/
def SmoothSimplex.inclusion : SmoothSimplex 𝓘(ℝ, Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ) k :=
  ⟨Subtype.val, univ, id, isOpen_univ, subset_univ _, contMDiffOn_id, fun _ => rfl⟩

/-- A smooth simplex extends to a smooth map of the whole affine space. -/
theorem SmoothSimplex.exists_eq_map_inclusion {k : ℕ} (σ : SmoothSimplex I M k) :
    ∃ (f : (Fin (k + 1) → ℝ) → M) (hf : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ f),
      σ = (SmoothSimplex.inclusion k).map hf := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_stdSimplex ℝ (Fin (k + 1))).exists_cthickening_subset_open
    hU hsub
  set W := thickening δ (stdSimplex ℝ (Fin (k + 1)))
  have hWc : Convex ℝ W := (convex_stdSimplex ℝ _).thickening δ
  have hSW : stdSimplex ℝ (Fin (k + 1)) ⊆ W := self_subset_thickening hδ _
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, Fin (k + 1) → ℝ) isOpen_thickening.isClosed_compl
    (isCompact_stdSimplex ℝ (Fin (k + 1))).isClosed (disjoint_compl_left_iff_subset.2 hSW)
  set p : Fin (k + 1) → ℝ := Pi.single 0 1
  let h : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ := fun y => p + χ y • (y - p)
  have hh : ∀ y, h y ∈ U := fun y => hδU <| thickening_subset_cthickening _ _ <| by
    by_cases hy : y ∈ W
    · exact hWc.add_smul_sub_mem (hSW (single_mem_stdSimplex ℝ 0)) hy (hχ y)
    · show p + χ y • (y - p) ∈ W
      rw [show χ y = 0 from hχ0 hy, zero_smul, add_zero]
      exact hSW (single_mem_stdSimplex ℝ 0)
  have hhs : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ h :=
    contMDiff_const.add (χ.contMDiff.smul (contMDiff_id.sub contMDiff_const))
  refine ⟨g ∘ h, hg.comp_contMDiff hhs hh, Subtype.ext (funext fun x => ?_)⟩
  show σ.1 x = g (p + χ x.1 • (x.1 - p))
  rw [show χ x.1 = 1 from hχ1 x.2, one_smul, add_sub_cancel]
  exact (hσ x).symm

variable [IsManifold I ∞ M]

/-- **A closed three-form integrates to zero over the boundary of every chain.** -/
theorem chainIntegral_chainBoundary_eq_zero {η : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) (hd : extDeriv I η = 0) (B : SmoothSimplex I M 4 →₀ ℤ) :
    chainIntegral I η (chainBoundary 3 B) = 0 := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ n =>
    rw [← Finsupp.smul_single_one σ n, map_smul, map_smul]
    suffices hz : chainIntegral I η (chainBoundary 3 (Finsupp.single σ 1)) = 0 by
      rw [hz, smul_zero]
    obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_inclusion
    rw [← pushChain_single hf, chainBoundary_pushChain, chainIntegral_pushChain]
    set ξ := pullback 𝓘(ℝ, Fin 5 → ℝ) I f η with hξ
    have hξs : IsSmoothForm 𝓘(ℝ, Fin 5 → ℝ) ξ := hη.pullback hf
    have hξd : ∀ y, _root_.extDeriv ξ y = 0 := fun y => by
      have h := congrFun (extDeriv_pullback (I := 𝓘(ℝ, Fin 5 → ℝ)) hη hf) y
      rw [hd, pullback_zero] at h
      exact (congrFun (extDeriv_self ξ) y).symm.trans h
    obtain ⟨θ, hθ, hθd⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_univ
      (starConvex_univ (0 : Fin 5 → ℝ)) ((isSmoothForm_self_iff ξ).1 hξs).contDiffOn
      fun y _ => hξd y
    have hθs : IsSmoothForm 𝓘(ℝ, Fin 5 → ℝ) (M := Fin 5 → ℝ) θ :=
      (isSmoothForm_self_iff θ).2 (contDiffOn_univ.1 hθ)
    have heq : extDeriv 𝓘(ℝ, Fin 5 → ℝ) (M := Fin 5 → ℝ) θ = ξ := by
      rw [extDeriv_self]
      exact funext fun y => hθd y (mem_univ y)
    rw [← heq, chainIntegral_extDeriv_three hθs, chainBoundary_chainBoundary, map_zero]

end Manifold
