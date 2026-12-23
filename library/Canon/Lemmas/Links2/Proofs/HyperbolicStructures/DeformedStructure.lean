/-
The surgery coefficients of the deformations of a complete hyperbolic structure in the two forms.
-/
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.Deformation
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.TruncationEnd

/-!
# Surgery coefficients of deformations

The proofs say that a compact manifold whose interior has a complete hyperbolic structure admits a
deformed structure with given surgery coefficients at its boundary tori.  Then these are official
coefficients of a deformation of the complete structure.  The proofs ask for more: the complex
lengths of the meridians and longitudes are continued from zero along the deformation, and for
coefficients that are coprime integers or `∞` the completion of the structure is the filled
manifold.

## Main result

* `Published2.Links.HyperbolicStructures.exists_mem_deformedCoefficients`
-/

open Canon
open Hyperbolic (CompleteStructure DevelopingPair otherGroup otherGroupEquiv)
open scoped MatrixGroups

namespace Published2.Links.HyperbolicStructures

/-- **Deformed structures have official surgery coefficients.** If a horoball truncation of a
manifold with the complete structure `S` admits a deformed structure with the coefficients `d` in
the sense of the proofs, then these are the coefficients of an official deformation of `S`, for the
meridians and longitudes of its tori. -/
theorem exists_mem_deformedCoefficients {ι M : Type*} [Finite ι] [TopologicalSpace M] {X : Type*}
    [TopologicalSpace X] {S : CompleteStructure X} {e : ι → Torus → M} {g : ι → SL(2, ℂ)}
    {h : ι → ℝ} {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
    (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M,
      MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)).Homotopic
        ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
    {d : ι → OnePoint (ℝ × ℝ)} (hd : AdmitsDeformedStructure e φ d) :
    ∃ m l : ι → S.Γ, (∀ i, IsPeripheralPair e φ i (otherGroupEquiv S.Γ (m i))
      (otherGroupEquiv S.Γ (l i))) ∧ d ∈ HyperbolicDeformation.deformedCoefficients S m l := by
  obtain ⟨F, hF, hends, -⟩ := hd
  choose m l L hL using hends
  have he : ∀ i, otherGroupEquiv S.Γ ((otherGroupEquiv S.Γ).symm (m i)) = m i ∧
      otherGroupEquiv S.Γ ((otherGroupEquiv S.Γ).symm (l i)) = l i := fun i =>
    ⟨(otherGroupEquiv S.Γ).apply_symm_apply _, (otherGroupEquiv S.Γ).apply_symm_apply _⟩
  have hp' : ∀ i, IsPeripheralPair e φ i (otherGroupEquiv S.Γ ((otherGroupEquiv S.Γ).symm (m i)))
      (otherGroupEquiv S.Γ ((otherGroupEquiv S.Γ).symm (l i))) := fun i => by
    rw [(he i).1, (he i).2]
    exact (hL i).1
  refine ⟨fun i => (otherGroupEquiv S.Γ).symm (m i), fun i => (otherGroupEquiv S.Γ).symm (l i), hp',
    fun t => DevelopingPair.ofOther S (F t), (isDeformationOfComplete_iff S _).1 ?_, fun i =>
      ((exists_hasSurgeryCoefficient_iff H φ hφ (hp' i) (F 1) (d i)).1
        ⟨(L i 1).1, (L i 1).2, ?_⟩).1⟩
  · convert hF using 2 with t
    exact (developingPairEquiv S).right_inv (F t)
  · rw [(he i).1, (he i).2]
    exact (hL i).2.2.2

end Published2.Links.HyperbolicStructures
