import Canon.Jacobi.Splitting
import Canon.Lemmas.Jacobi.SplitCopiesSide
import Canon.Lemmas.Jacobi.ComposeLaws

/-!
# The splitting map on two diagrams side by side

For two diagrams `D` and `E` on the same set of sites, the splitting map sends the class of the
diagram `D.beside E` on two copies of the sites to `[D] ⊗ [E]`: the splitting map undoes the map
that places two elements of the space of diagrams side by side.

## Main statements

* `Jacobi.TangleDiagram.splitClass_beside`: the value of the splitting map on `D.beside E`.
* `Jacobi.TangleSpace.splitCopies_beside`: the splitting map on two elements side by side.
-/

noncomputable section

namespace Jacobi

open TensorProduct

namespace TangleDiagram

variable {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- The value of the splitting map on two diagrams side by side is the tensor product of their
classes. -/
theorem splitClass_beside (D E : TangleDiagram S) :
    splitClass k κ (D.beside E) = TangleSpace.of k κ D ⊗ₜ[k] TangleSpace.of k κ E := by
  classical
  unfold splitClass
  rw [if_neg fun ⟨_, _, _, _, hl, hl', h⟩ => not_linked_beside D E hl hl' h,
    firstCopy_part_copyColoring_beside, secondCopy_part_copyColoring_beside]

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

/-- The splitting map on the class of a diagram. -/
theorem splitCopies_of (D : TangleDiagram (S ⊕ S)) :
    splitCopies k κ hκ (of k _ D) = splitClass k κ D :=
  lift_of _ _ _ _ _ _ D

/-- The splitting map undoes the placing side by side: it sends two elements of the space of
diagrams placed side by side to their tensor product. -/
theorem splitCopies_beside (a b : TangleSpace k κ) :
    splitCopies k κ hκ (beside k κ κ hκ hκ a b) = a ⊗ₜ[k] b := by
  refine induction_on (P := fun a => splitCopies k κ hκ (beside k κ κ hκ hκ a b) = a ⊗ₜ[k] b) a
    ?_ (fun D => ?_) (fun x y hx hy => ?_) (fun r x hx => ?_)
  · rw [map_zero, LinearMap.zero_apply, map_zero, TensorProduct.zero_tmul]
  · refine induction_on
      (P := fun b => splitCopies k κ hκ (beside k κ κ hκ hκ (of k κ D) b) = of k κ D ⊗ₜ[k] b) b
      ?_ (fun E => ?_) (fun x y hx hy => ?_) (fun r x hx => ?_)
    · rw [map_zero, map_zero, TensorProduct.tmul_zero]
    · rw [beside_of_of, splitCopies_of, splitClass_beside]
    · rw [map_add, map_add, hx, hy, TensorProduct.tmul_add]
    · rw [map_smul, map_smul, hx, TensorProduct.tmul_smul]
  · rw [map_add, LinearMap.add_apply, map_add, hx, hy, TensorProduct.add_tmul]
  · rw [map_smul, LinearMap.smul_apply, map_smul, hx, TensorProduct.smul_tmul']

variable {k κ}

/-- Degrees add when two elements of the space of diagrams are placed side by side. -/
theorem beside_mem_degreePart {i j : ℕ} {a b : TangleSpace k κ}
    (ha : a ∈ degreePart k κ i) (hb : b ∈ degreePart k κ j) :
    beside k κ κ hκ hκ a b ∈ degreePart k (Sum.elim κ κ) (i + j) := by
  refine Submodule.span_induction
    (p := fun a _ => beside k κ κ hκ hκ a b ∈ degreePart k (Sum.elim κ κ) (i + j)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => beside k κ κ hκ hκ (of k κ D) b ∈
        degreePart k (Sum.elim κ κ) (D.degree + j)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨E, rfl, rfl⟩
      rw [beside_of_of]
      have h : (D.beside E).degree = D.degree + E.degree := degree_stack _ _
      rw [← h]
      exact of_mem_degreePart k _ _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ r hx
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hx

/-- Every element of the part of total degree `d` of the tensor square is the image under the
splitting map of an element of degree `d`. -/
theorem tensorDegreePart_le_map_splitCopies (d : ℕ) :
    tensorDegreePart k κ d ≤ (degreePart k (Sum.elim κ κ) d).map (splitCopies k κ hκ) := by
  refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha b hb => ?_
  have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  exact ⟨beside k κ κ hκ hκ a b, hp' ▸ beside_mem_degreePart hκ ha hb,
    splitCopies_beside k κ hκ a b⟩

end TangleSpace

end Jacobi

end
