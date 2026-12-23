import Canon.Lemmas.Braid.Representative
import Canon.Published2.Clasper.BraidReplacement

/-!
# The replacement of parallel strands by a pure braid

The relation `Published2.Clasper.ReplacesStrands` is stated with inverse images in the standard box,
`Clasper.Link.IsBraidInsertion` with images in the manifold.
-/

namespace Published2.Clasper

open _root_.Clasper Braid
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c n : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- The relation is the insertion of a braid. -/
theorem replacesStrands_iff {γ γ' : Link I M P c} {b : PureBraidGroup n} :
    ReplacesStrands o γ γ' b ↔ γ.IsBraidInsertion o γ' b := by
  constructor
  · rintro ⟨i, hi, ho, hinj, h₁, h₂, h₃, h₄⟩
    refine ⟨_, i, h₂, hi, ho, hinj, ?_, ?_, fun j => ?_, fun j => ?_⟩
    · rw [← h₁, Set.image_inter_preimage, Set.inter_comm]
    · rw [Set.image_inter_preimage, Set.inter_comm]
    · obtain ⟨φ, h₀, h⟩ := h₃ j
      exact ⟨φ, h₀, fun t ht => (h t).resolve_right fun a => ht.elim (· a.2) (· a.1)⟩
    · obtain ⟨φ, h₀, h⟩ := h₄ j
      exact ⟨φ, h₀, fun t ht => (h t).resolve_right fun a => ht.elim (· a.2) (· a.1)⟩
  · rintro ⟨β, i, hβ, hi, ho, hinj, h₁, h₂, h₃, h₄⟩
    have key : ∀ {C : Set M} {X : Set (EuclideanSpace ℝ (Fin 3))}, X ⊆ braidBox n →
        C ∩ i '' braidBox n = i '' X → braidBox n ∩ i ⁻¹' C = X := fun {C X} hX h => by
      refine (hinj.image_eq_image_iff Set.inter_subset_left hX).1 ?_
      rw [Set.image_inter_preimage, Set.inter_comm, h]
    refine ⟨i, hi, ho, hinj, key (isGeometricBraidOf_geometricBraid []).subset_braidBox h₁,
      (key hβ.subset_braidBox h₂).symm ▸ hβ, fun j => ?_, fun j => ?_⟩
    · obtain ⟨φ, h₀, h⟩ := h₃ j
      exact ⟨φ, h₀, fun t => or_iff_not_imp_right.2 fun a => h t (not_and_or.1 fun b => a b.symm)⟩
    · obtain ⟨φ, h₀, h⟩ := h₄ j
      exact ⟨φ, h₀, fun t => or_iff_not_imp_right.2 fun a => h t (not_and_or.1 fun b => a b.symm)⟩

end Published2.Clasper
