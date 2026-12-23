/-
Equivalence of systems of orientations at one base point of each structure.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Unique

/-!
# Equivalence of systems of orientations at base points

Two systems of orientations of a balanced diagram are equivalent as soon as their difference
vanishes on the classes of disks at one base point of each `Spin^c` structure, when classes of disks
join the generators of one structure.

## Main results

* `FurtherNotions.SuturedTransfer.areEquivalentOrientations_iff_of_joined`
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or or' : T.Orientations}

/-- **Base points are enough.** When every generator is joined to one of the base points `B`, two
systems are equivalent exactly when their ratio is one over the classes at the base points. -/
theorem areEquivalentOrientations_iff_of_joined (hd : 0 < D.size) {B : Set D.Generator}
    (hB : ∀ x : D.Generator, ∃ b ∈ B, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (b : D.SymProduct) x)) :
    T.AreEquivalentOrientations or or' ↔ ∀ b ∈ B, ∀ φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (b : D.SymProduct) b, HasSignRatio (x := b) (y := b) or or' φ 1 := by
  obtain ⟨χ, hχ, hmul, -⟩ := exists_ratioCharacter_balanced hd or or'
  refine ⟨fun h b _ φ J r hJ hr f hf => ?_, fun h x φ J r f hJ hr hf => ?_⟩
  · rw [Units.val_one, one_mul, h b φ J r f hJ hr hf]
  · obtain ⟨b, hb, ⟨a⟩⟩ := hB x
    obtain ⟨ψ, -, -⟩ := FarFloer.Signs.exists_inverse b.2 x.2 a
    have key : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (b : D.SymProduct) b, χ (x := b) (y := b) φ = 1 := fun φ =>
      SurfaceFloerData.hasSignRatio_unique (hχ b b φ) (h b hb φ)
    have h1 := key (juxtapose a ψ)
    have h2 := key (juxtapose (juxtapose a φ) ψ)
    rw [hmul] at h1
    rw [hmul, hmul, mul_right_comm, h1, one_mul] at h2
    have := hχ x x φ J r hJ hr f hf
    rw [h2, Units.val_one, one_mul] at this
    exact this.symm

end FurtherNotions.SuturedTransfer

end
