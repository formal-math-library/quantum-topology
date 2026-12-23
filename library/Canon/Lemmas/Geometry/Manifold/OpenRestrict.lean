/-
Smooth chains in an open set of a manifold.
-/
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial

/-!
# Smooth chains in an open set

A smooth chain whose simplices take their values in an open set is the image of a chain of that
open set, which is a cycle when the chain is.

## Main results

* `Manifold.exists_pushChain_subtypeVal_eq`: the chain of the open set.
-/

open TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {W : Opens M} {k : ℕ}

open Classical in
/-- A smooth simplex with values in an open set is a smooth simplex of that set. -/
theorem SmoothSimplex.exists_map_subtypeVal_eq (σ : SmoothSimplex I M k)
    (h : ∀ t, σ.1 t ∈ W) :
    ∃ τ : SmoothSimplex I W k, τ.map (contMDiff_subtype_val (U := W)) = σ := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
  let w : W := ⟨σ.1 (stdSimplex.vertex 0), h _⟩
  let g' : (Fin (k + 1) → ℝ) → W := fun x => if hx : g x ∈ W then ⟨g x, hx⟩ else w
  refine ⟨⟨fun t => ⟨σ.1 t, h t⟩, U ∩ g ⁻¹' W, g',
    hg.continuousOn.isOpen_inter_preimage hU W.2, fun x hx => ⟨hsub hx, ?_⟩, fun x hx => ?_,
    fun t => ?_⟩, rfl⟩
  · show g x ∈ W
    exact hσ ⟨x, hx⟩ ▸ h _
  · rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine ((hg x hx.1).mono Set.inter_subset_left).congr (fun y hy => ?_) ?_
    · exact congrArg Subtype.val (dif_pos (show g y ∈ W from hy.2))
    · exact congrArg Subtype.val (dif_pos (show g x ∈ W from hx.2))
  · exact Subtype.ext ((congrArg Subtype.val (dif_pos (hσ t ▸ h t : g t ∈ W))).trans (hσ t))

/-- **Chains in an open set.** -/
theorem exists_pushChain_subtypeVal_eq [IsManifold I ∞ M] {c : SmoothSimplex I M (k + 1) →₀ ℤ}
    (hc : ∀ σ ∈ c.support, ∀ t, σ.1 t ∈ W) :
    ∃ d : SmoothSimplex I W (k + 1) →₀ ℤ,
      pushChain (contMDiff_subtype_val (U := W)) (k + 1) d = c ∧
        (chainBoundary k c = 0 → chainBoundary k d = 0) := by
  choose τ hτ using fun σ : c.support =>
    SmoothSimplex.exists_map_subtypeVal_eq σ.1 (hc σ.1 σ.2)
  have hd : pushChain (contMDiff_subtype_val (U := W)) (k + 1)
      (∑ σ ∈ c.support.attach, Finsupp.single (τ σ) (c σ.1)) = c := by
    conv_rhs => rw [← c.sum_single, Finsupp.sum, ← Finset.sum_attach c.support]
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [pushChain_single, hτ]
  refine ⟨_, hd, fun hz => ?_⟩
  have h := chainBoundary_pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := W)) k
    (∑ σ ∈ c.support.attach, Finsupp.single (τ σ) (c σ.1))
  rw [hd, hz] at h
  exact Finsupp.mapDomain_injective (fun σ₁ σ₂ e => Subtype.ext (funext fun t => Subtype.ext
    (congrFun (congrArg Subtype.val e) t))) (h.symm.trans Finsupp.mapDomain_zero.symm)

end Manifold

end
