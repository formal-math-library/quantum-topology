/-
Sewing elements with the two factors exchanged.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Uniqueness

/-!
# Sewing elements of a label and of its dual

The recursion of sewing elements is symmetric in the two factors, and the energies of the two
factors agree on them.  So exchanging the factors turns sewing elements of the modules of `μ` and
`μ̂` into sewing elements of the modules of `μ̂` and `μ`.

## Main results

* `FurtherNotions.isSewingElements_comm`: exchanged sewing elements are sewing elements.
-/

open CFT CFT.Propagation FarTopology.ConformalBlocks LieAlgebra LieAlgebra.SpecialLinear
open ModularFunctor (LabelSet)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FurtherNotions

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The eigenvalue of `L 0` on a highest vector is the conformal weight. -/
theorem eq_conformalWeight {n K : ℕ} {hN : 2 ≤ n + 2} (b : Propagation.LevelLabel n K) {Δ : ℂ}
    (hv : sugawaraOperator hN (labelEquiv n K b) 0 (slHighestVector hN (labelEquiv n K b)) =
      Δ • slHighestVector hN (labelEquiv n K b)) :
    Δ = (conformalWeight (labelEquiv n K b) : ℂ) :=
  smul_left_injective ℂ (isIntegrableModule_slRep hN b).ne_zero
    (hv.symm.trans (sugawaraOperator_zero_slHighestVector hN _))

/-- For every label there are sewing elements which stay so when the factors are exchanged. -/
theorem exists_isSewingElements_comm (hN : 2 ≤ N)
    (a : FarTopology.ConformalBlocks.LevelLabel hN K) :
    ∃ γ, IsSewingElements hN a.weight (LabelSet.dual a).weight γ ∧
      IsSewingElements hN (LabelSet.dual a).weight a.weight
        fun d => TensorProduct.comm ℂ _ _ (γ d) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, hb⟩ := (labelEquiv n K).surjective a.weight
  have hd : (LabelSet.dual a).weight = labelEquiv n K b.rev :=
    Subtype.ext <| (congrArg dualWeight (congrArg Subtype.val hb)).symm.trans
      (labelEquiv_rev_coe b).symm
  rw [hd, ← hb]
  obtain ⟨γ, z, Δ, hneg, hsew, hz, hz0, -, hsug, henergy, hv, hv'⟩ := exists_sewingElements_sugawara
    (Module.finBasis ℂ (sl (Fin (n + 2)) ℂ)) (fun _ _ => rfl) traceForm_nondegenerate
    (isIntegrableModule_slRep hN b) (isIntegrableModule_slRep hN b.rev) rfl
    (isSmoothModule_slRep hN _) (isSmoothModule_slRep hN _)
  have h0 : γ 0 ≠ 0 := fun h0 => hz0 (topInclusion_injective _ _ (by rw [← hz, h0, map_zero]))
  have hΔ := eq_conformalWeight b hv
  have hΔ' := eq_conformalWeight b.rev hv'
  refine ⟨γ, ⟨hneg, h0, fun d => hΔ ▸ henergy d, fun m d x => hsew m d x⟩, fun d hd => ?_,
    fun h => h0 ((TensorProduct.comm ℂ _ _).injective (h.trans (map_zero _).symm)), fun d => ?_,
    fun m d x => ?_⟩
  · show TensorProduct.comm ℂ _ _ (γ d) = 0
    rw [hneg d hd, map_zero]
  · show LinearMap.rTensor _ _ (TensorProduct.comm ℂ _ _ (γ d)) =
      _ • TensorProduct.comm ℂ _ _ (γ d)
    have h := hsug 0 d
    rw [add_zero, neg_zero, henergy] at h
    rw [LinearMap.rTensor_comm, ← hΔ', ← map_smul, h]
    rfl
  · show LinearMap.rTensor _ _ (TensorProduct.comm ℂ _ _ (γ (d + m))) +
      LinearMap.lTensor _ _ (TensorProduct.comm ℂ _ _ (γ d)) = 0
    have h := hsew (-m) (d + m) x
    rw [neg_neg, add_neg_cancel_right] at h
    rw [LinearMap.rTensor_comm, LinearMap.lTensor_comm, ← map_add]
    exact (congrArg _ ((add_comm _ _).trans h)).trans (map_zero _)

/-- **Sewing elements with the factors exchanged** are sewing elements of the dual label. -/
theorem isSewingElements_comm {a : FarTopology.ConformalBlocks.LevelLabel hN K}
    {γ : ℤ → slModule hN a.weight ⊗[ℂ] slModule hN (LabelSet.dual a).weight}
    (h : IsSewingElements hN a.weight (LabelSet.dual a).weight γ) :
    IsSewingElements hN (LabelSet.dual a).weight a.weight
      fun d => TensorProduct.comm ℂ _ _ (γ d) := by
  obtain ⟨γ₀, h₀, h₀'⟩ := exists_isSewingElements_comm hN a
  obtain ⟨r, hr, e⟩ := h₀.exists_eq_smul h
  have he : (fun d => TensorProduct.comm ℂ _ _ (γ d)) =
      fun d => r • TensorProduct.comm ℂ _ _ (γ₀ d) := funext fun d => by rw [e, map_smul]
  exact he ▸ h₀'.smul hr

end FurtherNotions

end
