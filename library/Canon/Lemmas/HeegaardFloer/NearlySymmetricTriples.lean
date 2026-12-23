/-
The triples for which nearly symmetric almost complex structures exist.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# Triples with nearly symmetric structures

The complex structure of the symmetric product is `(j, η, V)`-nearly symmetric for all marked
points, Kähler forms `η` and open sets `V` for which this notion is defined.  So some almost complex
structure is nearly symmetric exactly when the marked points are finitely many and off the curves,
`V` is open, contains the diagonal and the tuples with a marked point, and misses the two tori.

## Main results

* `HeegaardFloer.exists_isNearlySymmetric_iff_isOpen`: the triples in the words of the definition.
* `HeegaardFloer.exists_isNearlySymmetric_iff_complexStructure`: for them the complex structure is
  nearly symmetric.
* `HeegaardFloer.AnalyticDiagram.isNearlySymmetric_complexStructure`: the triple of a diagram.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

section Triple

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- If some almost complex structure is nearly symmetric for a triple, then the complex structure
`Sym^d(j)` of the symmetric product is. -/
theorem exists_isNearlySymmetric_iff_complexStructure :
    (∃ J, IsNearlySymmetric a b B V g J) ↔
      IsNearlySymmetric a b B V g (complexStructure (SymmetricProductSpace S d)) :=
  ⟨fun ⟨_, h, _⟩ => ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 g⟩,
    fun h => ⟨_, h⟩⟩

/-- **The triples with nearly symmetric structures**, for a Hermitian metric: finitely many marked
points off the curves, and an open set that contains the diagonal and every tuple with a marked
point, and misses the two tori. -/
theorem exists_isNearlySymmetric_iff_isOpen
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    (∃ J, IsNearlySymmetric a b B V g J) ↔
      (B.Finite ∧ ∀ z ∈ B, ∀ k, z ∉ a k ∧ z ∉ b k) ∧ IsOpen V ∧
        (∀ p : Fin d → S, ¬ p.Injective ∨ (∃ k, p k ∈ B) → SymmetricProductSpace.mk p ∈ V) ∧
          Disjoint V (torus a ∪ torus b) := by
  rw [exists_isNearlySymmetric_iff_complexStructure]
  refine ⟨fun ⟨⟨hB, hd, hV, hD, hm, ht, _⟩, _⟩ => ⟨⟨hB, fun z hz k => ?_⟩, hV, fun p hp => ?_, ht⟩,
    fun ⟨⟨hB, hd⟩, hV, hp, ht⟩ => ?_⟩
  · have h := fun h' => Set.disjoint_left.1 hd hz (Set.mem_iUnion.2 ⟨k, h'⟩)
    exact ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩
  · exact hp.elim (fun h => hD ⟨p, h, rfl⟩) fun h => hm ⟨p, h, rfl⟩
  · have hD : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ p.Injective} ⊆ V :=
      Set.image_subset_iff.2 fun p h => hp p (.inl h)
    refine ⟨⟨hB, Set.disjoint_left.2 fun z hz h => ?_, hV, hD,
      Set.image_subset_iff.2 fun p h => hp p (.inr h), ht, hg⟩,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I hD g⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    exact hk.elim (hd z hz k).1 (hd z hz k).2

end Triple

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The complex structure `Sym^g(j)` is nearly symmetric for the triple of a diagram with analytic
data. -/
theorem AnalyticDiagram.isNearlySymmetric_complexStructure (D : AnalyticDiagram o) :
    IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric
      (complexStructure D.SymProduct) :=
  exists_isNearlySymmetric_iff_complexStructure.1 D.exists_isNearlySymmetric

end HeegaardFloer
