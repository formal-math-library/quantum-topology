/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Lemmas.Geometry.Manifold.LoopGroup.ModelLoops

/-!
# The loop algebra as an algebra of maps

For `s > 1/2` the loop algebra of a Lie group `G` is the Lie algebra of all maps of class `H^s`
from the circle to the Lie algebra of `G`, with the operations of the values.

## Main results

* `LieGroup.LoopAlgebra.exists_equiv_sobolevLoop`
-/

open Module SobolevCircle
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : ℝ}

/-- The values of an element of the loop algebra form a loop of class `H^s` in the vector space. -/
theorem LoopAlgebra.energy_vals_ne_top (hs : 1 / 2 < s) (ξ : LoopAlgebra E s) {f : E → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    energy s (fun x : AddCircle (1 : ℝ) => ((f (Vec.vals hs ξ x) : ℝ) : ℂ)) ≠ ⊤ := by
  let _ : Unique (Fin (finrank ℝ ℝ)) := finrank_self ℝ ▸ inferInstanceAs (Unique (Fin 1))
  have key (x : AddCircle (1 : ℝ)) : f (Vec.vals hs ξ x) =
      Space.toFun hs (Vec.compMap (T := (1 : ℝ)) hs hf.contDiff ξ default) x *
        finBasis ℝ ℝ default := by
    rw [← Vec.coord_vals, Vec.vals_compMap, ← smul_eq_mul]
    exact ((Fintype.sum_unique _).symm.trans (Vec.sum_coord_smul _)).symm
  simpa only [key] using energy_comp_toFun_ne_top hs
    (Vec.compMap (T := (1 : ℝ)) hs hf.contDiff ξ default) (· * finBasis ℝ ℝ default)
      (contDiff_id.mul contDiff_const)

/-- **The loop algebra of `G`** is the Lie algebra of the maps of class `H^s` from the circle to the
Lie algebra of `G`: sums, multiples and brackets are those of the values at each point. -/
theorem LoopAlgebra.exists_equiv_sobolevLoop (G : Type) [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [hs : Fact (1 / 2 < s)] :
    ∃ e : LoopAlgebra E s ≃ SobolevLoop E E s, (∀ ξ η x, e (ξ + η) x = e ξ x + e η x) ∧
      (∀ (c : ℝ) ξ x, e (c • ξ) x = c • e ξ x) ∧
      ∀ ξ η x, e (((LoopAlgebra E s).str G).1.bracket ξ η) x =
        lieBracketCLM 𝓘(ℝ, E) G (e ξ x) (e η x) := by
  refine ⟨⟨fun ξ => ⟨Vec.vals hs.out ξ, fun f hf => energy_vals_ne_top hs.out ξ hf⟩,
    fun γ => γ.comp id contMDiff_id, fun ξ => Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_,
    fun γ => SobolevLoop.ext fun x => ?_⟩, fun ξ η x => ?_, fun c ξ x => ?_, fun ξ η x => ?_⟩
  · exact SobolevLoop.vals_comp hs.out _ _ _ x
  · exact SobolevLoop.vals_comp hs.out _ _ _ x
  · exact DFunLike.congr_fun (map_add (Vec.vals (T := (1 : ℝ)) hs.out) ξ η) x
  · exact DFunLike.congr_fun (map_smul (Vec.vals (T := (1 : ℝ)) hs.out) c ξ) x
  · exact LoopAlgebra.vals_bracket G ξ η x

end LieGroup
