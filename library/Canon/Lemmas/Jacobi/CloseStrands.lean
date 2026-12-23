import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Closing strands of the skeleton to circles

Joining the two ends of some strands of the skeleton turns them into circles. On the spaces of
Jacobi diagrams this is the map that sends the class of every diagram to the class of the same
diagram.

## Main definitions

* `Jacobi.TangleSpace.closeStrands k κ κ' h`: the map that closes the strands of `κ` that are
  circles of `κ'`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type}

/-- Closing the strands of `κ` that are circles of `κ'`: the linear map that sends the class of
each diagram to the class of the same diagram. -/
def closeStrands (κ κ' : S → SiteKind)
    (h : ∀ s, κ' s = κ s ∨ (κ s = SiteKind.interval ∧ κ' s = SiteKind.circle)) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  lift (fun D => of k κ' D)
    (fun D E hDE => by
      obtain ⟨f, g, hgraph, hlegs⟩ := hDE
      refine of_iso ⟨f, g, hgraph, fun t => ?_⟩
      rcases h t with e | ⟨e, e'⟩
      · rw [e]
        exact hlegs t
      · have h1 := hlegs t
        rw [e] at h1
        rw [e']
        exact h1 ▸ List.IsRotated.refl _)
    (fun D v _ _ hij => of_swapSlots D v hij)
    (fun D _ _ hD hvw => of_ihx D hD hvw)
    (fun D t _ _ _ _ hpq ht hl => by
      refine of_stu D hpq ?_ hl
      rcases h t with e | ⟨-, e'⟩
      · rw [e]
        exact ht
      · exact Or.inr e')
    (fun D t _ ht hℓ => by
      refine of_link D ?_ hℓ
      rcases h t with e | ⟨e, -⟩
      · rw [e]
        exact ht
      · rw [e] at ht
        cases ht)

variable (κ κ' : S → SiteKind)
  (h : ∀ s, κ' s = κ s ∨ (κ s = SiteKind.interval ∧ κ' s = SiteKind.circle))

/-- Closing strands sends the class of a diagram to the class of the same diagram. -/
@[simp]
theorem closeStrands_of (D : TangleDiagram S) :
    closeStrands k κ κ' h (of k κ D) = of k κ' D :=
  lift_of _ _ _ _ _ _ D

/-- Closing strands keeps the degree. -/
theorem closeStrands_mem_degreePart {n : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ n) : closeStrands k κ κ' h x ∈ degreePart k κ' n := by
  have key : degreePart k κ n ≤ (degreePart k κ' n).comap (closeStrands k κ κ' h) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, closeStrands_of]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  exact key hx

end TangleSpace

end Jacobi

end
