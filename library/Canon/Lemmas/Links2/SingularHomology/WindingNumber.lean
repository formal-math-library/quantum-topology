/-
The winding number of a cycle is the local degree of every chain which it bounds.
-/
import Canon.Lemmas.Links2.SingularHomology.LocalDegreeBoundary
import Canon.Published2.SingularHomology.WindingNumber

/-!
# Winding numbers from any bounding chain

The local degree of a chain depends only on its boundary, so the winding number of a cycle can be
computed from any chain with this boundary.

## Main results

* `Published2.SingularHomology.windingNumber_eq`
* `Published2.SingularHomology.mapDegree_boundary`: the same for the degree of a map on a boundary.
-/

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory AlgebraicTopology

variable {n : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}

/-- A chain bounds a relative cycle when it is a boundary and a chain of the subspace. -/
theorem exists_relativeCycles_iff {X : Type} [TopologicalSpace X] {A : Set X}
    {z : singularChain X n} :
    (∃ c : relativeCycles ℤ A (n + 1), singularChainBoundary X (n + 1) c.1 = z) ↔
      (∃ c, singularChainBoundary X (n + 1) c = z) ∧ z ∈ singularChainsIn X A n := by
  constructor
  · rintro ⟨c, hc⟩
    have h := mem_relativeCycles_int.1 c.2
    rw [hc] at h
    exact ⟨⟨c.1, hc⟩, h⟩
  · rintro ⟨⟨c, hc⟩, h⟩
    rw [← hc] at h
    have h1 : c ∈ relativeCycles ℤ A (n + 1) := mem_relativeCycles_int.2 h
    exact ⟨⟨c, h1⟩, hc⟩

/-- The winding number is the local degree of any chain with the given boundary. -/
theorem windingNumber_eq {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (c : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1))
    (hc : singularChainBoundary _ (n + 1) c.1 = z) : windingNumber a z = localDegree a c := by
  have h : ∃ c : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1),
    singularChainBoundary _ (n + 1) c.1 = z := ⟨c, hc⟩
  rw [windingNumber, dif_pos h]
  exact localDegree_eq_of_boundary_eq (h.choose_spec.trans hc.symm)

/-- The winding number is zero when the chain is not a boundary or meets the point. -/
theorem windingNumber_eq_zero {z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n}
    (h : ¬((∃ c, singularChainBoundary _ (n + 1) c = z) ∧ z ∈ singularChainsIn _ {a}ᶜ n)) :
    windingNumber a z = 0 := by
  rw [windingNumber]
  exact dif_neg (mt exists_relativeCycles_iff.1 h)

variable {X : Type} [TopologicalSpace X] (v : C(X, EuclideanSpace ℝ (Fin (n + 1))))

/-- The degree of a map is the winding number of the image of the cycle. -/
theorem mapDegree_eq_windingNumber (z : singularChain X n) :
    mapDegree v z = windingNumber 0 (singularChainPush n v z) :=
  rfl

/-- The degree of a map on a boundary is the local degree at the origin of the image of any chain
with this boundary. -/
theorem mapDegree_boundary {c : singularChain X (n + 1)}
    (hc : singularChainPush (n + 1) v c ∈ relativeCycles ℤ {0}ᶜ (n + 1)) :
    mapDegree v (singularChainBoundary X (n + 1) c) = localDegree 0 ⟨_, hc⟩ :=
  windingNumber_eq _ (singularChainBoundary_singularChainPush (n + 1) v c)

end Published2.SingularHomology

end
