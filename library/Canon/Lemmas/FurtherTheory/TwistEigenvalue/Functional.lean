/-
Linear functionals of the space of a surface given by values on gluings.
-/
import Canon.WRT.BandedPoints

/-!
# Values on gluings as linear functionals

The space `V_p` of a surface without banded points divides by the combinations of 3-manifolds which
vanish for every choice of values on the gluings with a test manifold.  So every choice of values
with one test manifold is a linear functional of this space.

## Main results

* `FurtherTheory.TwistEigenvalue.exists_linearMap_mk`: the functional of a choice of values.
* `FurtherTheory.TwistEigenvalue.exists_linearMap_mk_eq`: the functional of given values.
-/

open BordismB WRT WRT.PointStateSpace Function

noncomputable section

namespace FurtherTheory.TwistEigenvalue

variable {p : ℕ} {A : ℂˣ} {S E : ExtendedSurface} [hE : IsEmpty E.surface.carrier]
  (N : ExtendedBordismB S E) {K : Set N.toBordismB.carrier}
  (hK : (BandedPoints.empty S).IsTangle N.toBordismB.inCollar K)
include hK

/-- **Choices of values are linear functionals.**  If `z` chooses for every 3-manifold a value on
the gluing with one test manifold, zero where there is none, then a linear functional of `V_p` sends
the vector of each 3-manifold to its value. -/
theorem exists_linearMap_mk {z : PointFilling (BandedPoints.empty S) → ℂ}
    (hz : ∀ G, G.IsGluedValue p A N K (z G) ∨
      ((¬ ∃ w, G.IsGluedValue p A N K w) ∧ z G = 0)) :
    ∃ ℓ : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ] ℂ, ∀ G, ℓ (mk p A G) = z G := by
  have hle : pointKernel p A (BandedPoints.empty S) ⊔ turnbackSpan (BandedPoints.empty S) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ z) := by
    refine sup_le (fun a ha => ?_) ?_
    · simp only [pointKernel, Submodule.mem_iInf] at ha
      exact ha ⟨E, hE⟩ N ⟨K, hK⟩ ⟨z, hz⟩
    · rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨F, ⟨i, -⟩, rfl⟩
      exact Fin.elim0 i
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination ℂ z) hle, fun G => ?_⟩
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- **Values on gluings as linear functionals.**  If the number `v i` is a value of the 3-manifold
`F i` on a gluing with one test manifold, and the `F i` are distinct, a linear functional of `V_p`
sends the vector of each `F i` to `v i`. -/
theorem exists_linearMap_mk_eq {ι : Type*} {F : ι → PointFilling (BandedPoints.empty S)}
    (hF : Injective F) {v : ι → ℂ} (hv : ∀ i, (F i).IsGluedValue p A N K (v i)) :
    ∃ ℓ : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ] ℂ, ∀ i, ℓ (mk p A (F i)) = v i := by
  classical
  let z : PointFilling (BandedPoints.empty S) → ℂ := extend F v fun G =>
    if h : ∃ w, G.IsGluedValue p A N K w then h.choose else 0
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_mk (p := p) (A := A) N hK (z := z) fun G => by
    by_cases hG : ∃ i, F i = G
    · obtain ⟨i, rfl⟩ := hG
      exact Or.inl (by simpa only [z, hF.extend_apply] using hv i)
    by_cases h : ∃ w, G.IsGluedValue p A N K w
    · exact Or.inl (by simpa only [z, extend_apply' _ _ _ hG, dif_pos h] using h.choose_spec)
    · exact Or.inr ⟨h, by simp only [z, extend_apply' _ _ _ hG, dif_neg h]⟩
  exact ⟨ℓ, fun i => (hℓ _).trans (hF.extend_apply v _ i)⟩

end FurtherTheory.TwistEigenvalue
