/-
Unions of links, pairs of a component and a parallel, and linking homomorphisms: the helpers of the
library and the official notions agree.
-/
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.TubePushOff
import Canon.Published3.Knot.ComponentAndParallel
import Canon.Published3.Knot.LinkingHom

/-!
# Pairs of curves of a link

The union of two links, the link formed by one component and the parallel of another one, and the
linking homomorphism of a component are the same in the lemmas on links and in the official notions.

## Main results

* `Published3.Links.LinkPairs.append_eq`: unions of links of a normed space.
* `Published3.Links.LinkPairs.parallelPair_eq`: a component with a parallel.
* `Published3.Links.LinkPairs.componentLinkingHom_eq`: the linking homomorphism of a component.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.LinkPairs

/-- **Unions of links.** The two unions of disjoint links of a normed space are the same link. -/
theorem append_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}
    (L : Knot.Link 𝓘(ℝ, F) F m) (L' : Knot.Link 𝓘(ℝ, F) F n) (h : Disjoint L.carrier L'.carrier)
    (h' : ∀ i j s t, L i s ≠ L' j t) : L.append L' h' = linkUnion L L' h := by
  refine Knot.Link.ext fun k t => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · exact (L.append_castAdd L' h' i t).trans (congrFun (Fin.append_left L L' i) t).symm
  · exact (L.append_natAdd L' h' j t).trans (congrFun (Fin.append_right L L' j) t).symm

/-- **A component and a parallel.** The two links formed by a component of a link and the parallel
of a component are the same. -/
theorem parallelPair_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (i j : Fin n) :
    T.parallelPair i j = componentAndParallel T i j := by
  refine Knot.Link.ext fun k t => ?_
  fin_cases k
  · exact T.parallelPair_zero i j t
  · exact T.parallelPair_one i j t

/-- **Linking homomorphisms.** The two homomorphisms that send the class of a loop in the complement
of a link to its linking number with a component are equal. -/
theorem componentLinkingHom_eq {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (x : L.complement) : L.componentLinkingHom i x = componentLinkingHom L i x := by
  ext1 g
  obtain ⟨γ, ℓ, hγ, hp, hℓ, rfl⟩ := LinkingVector.exists_closedCurve L.complement x g
  have h := (existsUnique_isLinkingHom L x).choose_spec.1 γ ℓ hγ hp hℓ
  refine Multiplicative.toAdd.injective ?_
  refine (LinkingVector.toAdd_componentLinkingHom L x i (hγ.of_le (by exact_mod_cast le_top)) hp
    hℓ).trans ?_
  exact (congrFun (congrArg Multiplicative.toAdd h) i).symm

end Published3.Links.LinkPairs
