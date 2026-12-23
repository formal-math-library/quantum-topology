/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.HomotopyInvariance.Averaging
import Canon.Lemmas.KTheory.HomotopyInvariance.CocycleMorita
import Canon.Lemmas.KTheory.HomotopyInvariance.UnitaryTransport

/-!
# Twistings pulled back along homotopic maps

The pullbacks of a twisting along the two ends of an equivariant homotopy are Morita equivalent.
The frames are moved along the homotopy, and the average over the compact group turns the operators
that compare this with the action of the group into a cocycle.

## Main results

* `KTheory.CompactOperatorBundle.nonempty_moritaEquivalence_pullback_of_homotopy`: the theorem.
-/

open Set unitInterval

namespace KTheory.CompactOperatorBundle

variable {G B Y H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G Y H P)

/-- **Homotopy invariance of twistings.**  The pullbacks of a twisting along equivariantly homotopic
maps are Morita equivalent. -/
theorem nonempty_moritaEquivalence_pullback_of_homotopy [NormalSpace B] [ParacompactSpace B]
    [LindelofSpace B] [NormalSpace (G × B)] [ParacompactSpace (G × B)] [LindelofSpace (G × B)]
    {f₀ f₁ : EquivariantMap G B Y} (F : f₀.1.Homotopy f₁.1)
    (hF : ∀ (g : G) t b, F (t, g • b) = g • F (t, b)) :
    Nonempty (MoritaEquivalence (τ.pullback f₀) (τ.pullback f₁)) := by
  obtain ⟨S, hS, hS₀, hSp, hSa⟩ := τ.exists_frame_transport F
  obtain ⟨W, hW, hW₀, hWS, hWa⟩ := τ.exists_unitary_transport hF hS hS₀ hSp hSa
  obtain ⟨β, hβ, hβm, hβa⟩ := exists_phase_cocycle (τ.pullback f₀).continuous_smul hW hW₀
    fun g h q t => by
      refine τ.exists_phase_of_act_eq (p := S (q, t)) ?_
      rw [← τ.act_mul, hWS, ← τ.smul_act, hWS, hWS, mul_inv_rev, mul_smul, mul_smul]
  refine nonempty_moritaEquivalence_of_cocycle
    (Φ := fun q => ⟨(q.1.1, S (q, 1)), ((hSp q 1).trans (F.apply_one _)).symm⟩)
    (W := fun z => phase (β z) * W (z, 1)) ?_ (fun _ => rfl) (fun p u => ?_) ?_ (fun g p => ?_)
    hβm fun g p u => ?_
  · exact ((continuous_subtype_val.fst).prodMk
      (hS.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  · exact Subtype.ext (Prod.ext rfl (hSa p u 1))
  · exact (hW.comp (by fun_prop) (mapsTo_univ _ _)).phase_mul hβ.continuousOn
  · refine Subtype.ext (Prod.ext (smul_inv_smul g p.1.1).symm ?_)
    exact (τ.act_phase_mul _ _ _).trans (hWS g p 1)
  · have h := hβa p ((τ.pullback f₀).act p u) u (fun g h t => by
      rw [(τ.pullback f₀).smul_act, hWa]) g
    simp only [h, hWa]
    rw [mul_phase_mul, mul_assoc (phase _)]

end KTheory.CompactOperatorBundle
