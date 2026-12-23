/-
The simplices of product cylinders as chains.
-/
import Canon.LatticeConjectures.ProductCylinder

/-!
# The simplices of product cylinders

## Main results

* `LatticeConjectures.isProductCylinder_iff_isChain`: the simplices of a product cylinder are the
  chains of the product of the ordered vertices with `{0, 1}` that lie over simplices.
-/

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- A cylinder, whose vertices are those of its ends and come with the bottom ones first, is the
product cylinder exactly if its simplices are those of the product of ordered simplicial complexes:
the chains of the ordered set of the pairs of a vertex and an end that lie over simplices. -/
theorem isProductCylinder_iff_isChain {Z : T.Cylinder}
    (hZ : ∀ x, (∃ a, Z.bottom a = x) ∨ ∃ a, Z.top a = x) (hlt : ∀ a b, Z.bottom a < Z.top b) :
    IsProductCylinder Z ↔ ∀ s : Finset (Fin T.numVertices × Bool),
      s.image (fun p => cond p.2 (Z.top p.1) (Z.bottom p.1)) ∈ Z.toTriangulationB.faces ↔
        s.image Prod.fst ∈ T.faces ∧ IsChain (· ≤ ·) (s : Set (Fin T.numVertices × Bool)) := by
  let u (a b : Finset (Fin T.numVertices)) := a.image (·, false) ∪ b.image (·, true)
  have h1 (a b) : (u a b).image (fun p => cond p.2 (Z.top p.1) (Z.bottom p.1)) =
      a.map Z.bottom.toEmbedding ∪ b.map Z.top.toEmbedding := by
    ext x
    simp [u, Finset.image_union, Finset.image_image]
  have h2 (a b) : (u a b).image Prod.fst = a ∪ b := by
    ext x
    simp [u]
  have h3 (a b) : IsChain (· ≤ ·) (u a b : Set (Fin T.numVertices × Bool)) ↔
      ∀ x ∈ a, ∀ y ∈ b, x ≤ y := by
    refine ⟨fun h x hx y hy => ?_, fun h => ?_⟩
    · have := h.total (x := (x, false)) (y := (y, true)) (by simp [u, hx]) (by simp [u, hy])
      exact this.elim And.left fun h => (Bool.false_ne_true (h.2 rfl)).elim
    · rintro ⟨x, _ | _⟩ hx ⟨y, _ | _⟩ hy -
      all_goals simp only [u, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Prod.mk.injEq] at hx hy
      all_goals simp_all [Prod.le_def, le_total]
  refine ⟨fun h s => ?_, fun h => ⟨hZ, hlt, fun a b => ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b, s = u a b :=
      ⟨Finset.univ.filter fun x => (x, false) ∈ s, Finset.univ.filter fun x => (x, true) ∈ s, by
        ext ⟨x, _ | _⟩ <;> simp [u]⟩
    rw [h1, h2, h3]
    exact h.2.2 a b
  · rw [← h1, ← h2, ← h3]
    exact h _

end LatticeConjectures
