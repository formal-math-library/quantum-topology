/-
Admissibility of a pointed Heegaard diagram for a Spin^c structure, in homology and cohomology.
-/
import Canon.Lemmas.Checks.HeegaardFloer.DomainSupport
import Canon.Lemmas.HeegaardFloer.DomainClass.Proofs.FirstChernClass

/-!
# Admissibility and the first Chern class

The two conditions of admissibility of a pointed Heegaard diagram for a `Spin^c` structure `s` of
Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Definition 4.10, with the value `⟨c₁(s), H(D)⟩` of the first Chern class in cohomology on the class
of a periodic domain `D` in homology.

## Main results

* `HeegaardFloer.isWeaklyAdmissible_iff_firstChernClass`: weak admissibility.
* `HeegaardFloer.isStronglyAdmissible_iff_firstChernClass`: strong admissibility.
-/

open AlgebraicTopology Manifold3 Manifold Set SeibergWitten
open scoped ContDiff

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {g : ℕ} {H₁ H₂ : Set M}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β : Fin g → Circle → M} {w : Fin 1 → M}

/-- **Weak admissibility.**  A pointed Heegaard diagram is weakly admissible for the `Spin^c`
structure `s` of a smooth vector field `u` without zeros exactly when every periodic domain `φ ≠ 0`
with `⟨c₁(s), H(φ)⟩ = 0` has both positive and negative coefficients. -/
theorem isWeaklyAdmissible_iff_firstChernClass (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) :
    IsWeaklyAdmissible o H₁ H₂ α β (w 0) (.mk u hu) ↔
      ∀ φ : M → ℤ, (∀ y ∉ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), φ y = 0) →
        IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) {w 0} φ → φ ≠ 0 →
        ∀ c h, IsFirstChernClass o u c → IsDomainClass o H₁ H₂ α β φ h →
          singularCohomologyB.kronecker ℤ M ℤ 2 c h = 0 → (∃ y, 0 < φ y) ∧ ∃ y, φ y < 0 := by
  have hw : range w = {w 0} := range_unique
  rw [Checks.DomainSupport.isWeaklyAdmissible_iff]
  refine forall₄_congr fun φ _ hφ _ => ?_
  rw [hasChernPairing_iff_firstChernClass hD (hw ▸ hφ) hu hus]
  exact ⟨fun H c h hc hh h0 => H ⟨c, h, hc, hh, h0⟩, fun H ⟨c, h, hc, hh, h0⟩ => H c h hc hh h0⟩

/-- **Strong admissibility.**  A pointed Heegaard diagram is strongly admissible for the `Spin^c`
structure `s` of a smooth vector field `u` without zeros exactly when every periodic domain `φ ≠ 0`
with `⟨c₁(s), H(φ)⟩ = 2 n ≥ 0` has a coefficient greater than `n`. -/
theorem isStronglyAdmissible_iff_firstChernClass (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) :
    IsStronglyAdmissible o H₁ H₂ α β (w 0) (.mk u hu) ↔
      ∀ φ : M → ℤ, (∀ y ∉ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), φ y = 0) →
        IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) {w 0} φ → φ ≠ 0 →
        ∀ (n : ℕ) c h, IsFirstChernClass o u c → IsDomainClass o H₁ H₂ α β φ h →
          singularCohomologyB.kronecker ℤ M ℤ 2 c h = 2 * n → ∃ y, n < φ y := by
  have hw : range w = {w 0} := range_unique
  rw [Checks.DomainSupport.isStronglyAdmissible_iff]
  refine forall₄_congr fun φ _ hφ _ => forall_congr' fun n => ?_
  rw [hasChernPairing_iff_firstChernClass hD (hw ▸ hφ) hu hus]
  exact ⟨fun H c h hc hh h0 => H ⟨c, h, hc, hh, h0⟩, fun H ⟨c, h, hc, hh, h0⟩ => H c h hc hh h0⟩

end HeegaardFloer
