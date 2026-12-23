/-
Nearly symmetric almost complex structures for a smaller open set about the diagonal.
-/
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData
import Canon.Lemmas.SymmetricProduct.Orderings

/-!
# Smaller open sets for nearly symmetric almost complex structures

A `(j, η, V)`-nearly symmetric almost complex structure is the complex structure of the symmetric
product on the open set `V`, which contains the diagonal and misses the tori.  It is nearly
symmetric for every smaller open set about the diagonal, too, and there is one whose closure misses
the tori.  So it is no loss to ask that the closure of `V` misses them, and not only `V`.

## Main results

* `HeegaardFloer.exists_subset_disjoint_closure`
-/

open scoped Manifold ContDiff Topology

open Set

namespace HeegaardFloer

/-- **It is no loss to ask that the closure of `V` misses the tori**, and not only `V`.  Let the set
`V` miss the compact set `T`: the tori of two families of curves or, for polygons, of several ones.
There is an open set `V'` in `V` whose closure misses `T`, such that every `(j, η, V)`-nearly
symmetric structure, for any two families of curves, is `(j, η, V')`-nearly symmetric. -/
theorem exists_subset_disjoint_closure {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {V T : Set (SymmetricProductSpace S d)}
    (hT : IsCompact T) (hVT : Disjoint V T) (B : Set S)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    ∃ V' ⊆ V, IsOpen V' ∧ Disjoint (closure V') T ∧
      ∀ a b J, IsNearlySymmetric a b B V g J → IsNearlySymmetric a b B V' g J := by
  by_cases h : ∃ a b J, IsNearlySymmetric a b B V g J
  swap
  · exact ⟨∅, empty_subset _, isOpen_empty, by simp, fun a b J hJ => (h ⟨a, b, J, hJ⟩).elim⟩
  obtain ⟨-, -, -, ⟨hB, -, hV, hdiag, hmarked, -, -⟩, -⟩ := h
  have hK : IsClosed (SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ∪
      SymmetricProductSpace.mk '' {p | ∃ k, p k ∈ B}) := by
    have h (p : Fin d → S) : ¬ Function.Injective p ↔ ∃ i j, i ≠ j ∧ p i = p j := by
      simp [Function.Injective, and_comm]
    simp only [h, ofPred_exists]
    refine .union (SymmetricProductSpace.isClosedMap_mk _ (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun j => isClosed_const.inter ?_))
      (SymmetricProductSpace.isClosedMap_mk _ (isClosed_iUnion_of_finite fun k => ?_))
    · exact isClosed_eq (continuous_apply i) (continuous_apply j)
    · exact hB.isClosed.preimage (continuous_apply k)
  have hKV := union_subset hdiag hmarked
  have : LocallyCompactSpace (SymmetricProductSpace S d) :=
    ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  obtain ⟨U, hU, hTU, hUK⟩ := hT.exists_isOpen_closure_subset
    (hK.isOpen_compl.mem_nhdsSet.2 (hVT.symm.mono_right hKV).subset_compl_right)
  have hKV' := subset_inter hKV (subset_compl_comm.1 hUK)
  have hV' := hV.inter (isClosed_closure (s := U)).isOpen_compl
  refine ⟨V ∩ (closure U)ᶜ, inter_subset_left, hV', .mono_right hTU (.closure_left
    (disjoint_compl_left.mono inter_subset_right subset_closure) hU), fun a b J hJ => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨-, hBab, -, -, -, hVab, hg⟩, -⟩ := hJ
    exact ⟨hB, hBab, hV', subset_union_left.trans hKV', subset_union_right.trans hKV',
      hVab.mono_left inter_subset_left, hg⟩
  · exact FarFloer.Sutured.isNearlySymmetricPathFor_mono (subset_union_left.trans hKV')
      inter_subset_left hJ.2

end HeegaardFloer
