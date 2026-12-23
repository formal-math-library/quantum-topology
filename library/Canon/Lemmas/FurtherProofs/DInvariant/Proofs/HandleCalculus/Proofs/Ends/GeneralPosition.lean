import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Flow

/-!
# General position on a manifold with standard ends

The changes which bring a standard pseudo-gradient into general position have compact support, so
the changed field is standard and has a flow.  Likewise for a family which is, near each
parameter, standard off one compact set.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.Ends.IsGradient.exists_generic`: general position of
  one field. -/

noncomputable section

open Set Filter Function Module Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.HandleCalculus

open FurtherProofs.DInvariant

open HandleCalculus.GeneralPosition

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends n M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)}

omit [T2Space M] [SigmaCompactSpace M] in
/-- Adding a field with compact support keeps a field standard. -/
theorem IsStdField.add (hX : E.IsStdField X) {R : M → EuclideanSpace ℝ (Fin n)} {K : Set M}
    (hK : IsCompact K) (hR : ∀ x ∉ K, R x = 0) : E.IsStdField fun x => X x + R x := by
  filter_upwards [hX, hK.compl_mem_cocompact] with x h₁ h₂
  rw [h₁, hR x h₂, add_zero]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The critical points of a tame Morse function lie inside a compact set. -/
theorem IsMorse.exists_compact_mem_interior (hf : E.IsMorse f) :
    ∃ K, IsCompact K ∧ ∀ p, IsCriticalPoint (𝓡 n) f p → p ∈ interior K := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨K, hK, hKi⟩ := exists_compact_superset hf.finite_setOf_isCriticalPoint.isCompact
  exact ⟨K, hK, fun p hp => hKi hp⟩

/-- **General position with the field kept near the zeros and near the ends.**  A standard
pseudo-gradient with linear zeros is changed, away from its zeros and from a closed set, to a
standard one none of whose orbits goes from a zero to another one of equal or smaller index. -/
theorem IsGradient.exists_generic (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hlin : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ k, IsLinearZero X p k)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ X' : M → EuclideanSpace ℝ (Fin n), E.IsGradient f X' ∧ EqOn X' X L ∧
      (∀ p, IsCriticalPoint (𝓡 n) f p → ∀ᶠ x in 𝓝 p, X' x = X x) ∧
      (∀ p, X' p = 0 → ∃ k, IsLinearZero X' p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ X' → ∀ x p q i j, IsLinearZero X' p i → IsLinearZero X' q j →
        j ≤ i → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q := by
  obtain ⟨K, hK, hKc⟩ := hf.exists_compact_mem_interior
  obtain ⟨X', hX', heq, hnear, hlin', hno⟩ :=
    exists_isPseudoGradient_generic_of_flows hf.isMorse hf.finite_setOf_isCriticalPoint hX.pseudo
      hlin (L := L ∪ (interior K)ᶜ) (hLc.union isOpen_interior.isClosed_compl)
      (fun p hp h => h.elim (hL p hp) fun h => h (hKc p hp))
      fun R hR hR0 => (hX.std.add hK fun x hx =>
        hR0 x (.inr fun h => hx (interior_subset h))).exists_isFlowOf
          (hX.pseudo.contMDiff_field.add_section hR)
  refine ⟨X', ⟨hX', ?_⟩, fun x hx => heq (.inl hx), hnear, hlin', hno⟩
  filter_upwards [hX.std, hK.compl_mem_cocompact] with x h₁ h₂
  rw [heq (.inr fun h => h₂ (interior_subset h)), h₁]

end Ends

end FurtherProofs.DInvariant.HandleCalculus

end
