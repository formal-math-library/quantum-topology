import Canon.Lemmas.Goldman.Ergodicity.CommutatorBound
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus

/-!
# The law of the relator of a surface group

For `g ≥ 2` the value of the relator at uniform values of the generators in a compact connected
Lie group falls into a set invariant under the centre with probability at most a constant times
the Haar measure of the set.

## Main results

* `Goldman.lift_freeRelator_eq_commutatorMap`: the relator as a product of commutators.
* `Goldman.exists_measure_lift_freeRelator_preimage_le`: the bound.
-/

open MeasureTheory WittenVolume
open scoped ENNReal NNReal Manifold ContDiff commutatorElement

noncomputable section

namespace Goldman

variable {G : Type*} [Group G] {g : ℕ}

/-- The value of the relator is the product of the commutators of the values of the generators. -/
theorem lift_freeRelator_eq_commutatorMap (x : Fin g ⊕ Fin g → G) :
    FreeGroup.lift x (freeRelator g) =
      commutatorMap g fun j => (x (Sum.inl j), x (Sum.inr j)) := by
  rw [freeRelator, map_commutatorPrefix, commutatorPrefix, List.take_of_length_le (by simp),
    commutatorMap]
  simp [commutatorElement_def]

/-- **The law of the relator modulo the centre.** For `g ≥ 2` the relator falls into a measurable
set `N` invariant under the centre with probability at most a constant times the measure of
`N`. -/
theorem exists_measure_lift_freeRelator_preimage_le (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [T2Space G] [PreconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hg : 2 ≤ g) : ∃ C : ℝ≥0, ∀ N : Set G, MeasurableSet N →
      (∀ z ∈ Subgroup.center G, ∀ x ∈ N, x * z ∈ N) →
        (Measure.pi fun _ : Fin g ⊕ Fin g => μ) {x | FreeGroup.lift x (freeRelator g) ∈ N} ≤
          C * μ N := by
  obtain ⟨C, hC⟩ := LieGroup.exists_measure_commutatorMap_preimage_le E μ hg
  refine ⟨C, fun N hN hsat => le_trans (le_of_eq ?_) (hC N hN hsat)⟩
  have h : MeasurePreserving
      (fun (x : Fin g ⊕ Fin g → G) (j : Fin g) => (x (Sum.inl j), x (Sum.inr j)))
      (Measure.pi fun _ => μ) (pairMeasure μ g) :=
    (measurePreserving_arrowProdEquivProdArrow G G (Fin g) (fun _ => μ) fun _ => μ).symm.comp
      (measurePreserving_sumPiEquivProdPi fun _ : Fin g ⊕ Fin g => μ)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, hι, hinj, -⟩ := LieGroup.exists_injective_unitary_representation E G
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have : SecondCountableTopology G :=
    (hι.isClosedEmbedding hinj).isEmbedding.secondCountableTopology
  rw [← h.measure_preimage ((continuous_commutatorMap g).measurable hN).nullMeasurableSet]
  refine congrArg (Measure.pi fun _ : Fin g ⊕ Fin g => μ) ?_
  ext x
  simp [lift_freeRelator_eq_commutatorMap]

end Goldman

end
