/-
One tower bottom for a diagram with an odd class component.
-/
import Canon.Lemmas.HeegaardFloer.Proofs.EulerDiagram
import Canon.Lemmas.HeegaardFloer.OddInfinity
import Canon.Lemmas.HeegaardFloer.Proofs.InfinitySquare

/-!
# The bottom of the tower modulo two from one odd component

On a diagram of a rational homology sphere the generators joined to one of them by classes of
Whitney disks form a set with no count into it or out of it.  The Euler characteristic makes
them odd in number, so `HF^∞` modulo two has a free class at a generic path and the tower has one
bottom for every grading.

## Main result

* `HeegaardFloer.MinusSquare.holdsForGenericPath_existsUnique_isTowerBottom`.
-/

open scoped Manifold ContDiff Polynomial
open Set FloerAnalysis

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

namespace MinusSquare

omit [CompactSpace Y] in
/-- **One bottom of the tower modulo two**, on a non-empty set of generators that classes of disks
do not leave. -/
theorem holdsForGenericPath_existsUnique_isTowerBottom (I : MinusParity.SystemInputs)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (G : Set D.Generator)
    (hG : ∀ x ∈ G, ∀ y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct)) → y ∈ G)
    (hne : G.Nonempty) :
    D.HoldsForGenericPath fun J => ∀ M : D.Generator → ℤ, D.IsRelativeGrading G M → ∀ a : ℚ,
      ∃! d, IsLevelTowerBottom (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
        (fun x => M x) a d := by
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨W, hW, hcW, S, hS, hdS, hP⟩ :=
    holdsForGenericPath_levelDifferential_comp_self I hY D hg G hG
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨W, hW, hcW, S, hS, hdS, fun J hmem M hM a => ?_⟩
  refine GradedTower.existsUnique_isTowerBottom_of_odd
    (GradedTower.isGradedBy_levelCount _ hM (RationalGrading.gradingIndeterminacy_eq_zero hY D hg G))
    (LinearMap.congr_fun (hP J hmem)) {y : G | Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x₀ : D.SymProduct) (y.1 : D.SymProduct))}
    (fun x y n hne => ?_) ?_ a
  · obtain ⟨φ⟩ : Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) := by
      simp only [levelCount] at hne
      split_ifs at hne with hn
      · exact absurd rfl hne
      by_contra hno
      exact hne (finsum_eq_zero_of_forall_eq_zero fun φ => absurd ⟨φ⟩ hno)
    exact ⟨fun ⟨ψ⟩ => ⟨juxtapose ψ φ⟩,
      fun ⟨ψ⟩ => ⟨juxtapose ψ (exists_inverse_class ha hb hab x.1.2 y.1.2 φ).choose⟩⟩
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    convert CrossingRing.odd_ncard_joined hY D hg x₀ using 2
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun h => ⟨⟨y, hG _ hx₀ y h⟩, h, rfl⟩⟩

end MinusSquare

end HeegaardFloer
