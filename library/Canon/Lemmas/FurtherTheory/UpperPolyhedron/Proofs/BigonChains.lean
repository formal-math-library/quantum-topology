/-
The number of complex discs of a connected polyhedron.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.BigonCount

/-!
# Chains of white bigons in connected polyhedra

In a connected polyhedron that is not all white bigons no chain of white bigons closes up.  So the
number of complex discs is found by counting white bigons.

## Main results

* `FurtherTheory.numComplexEdges_mapOfWalk`: the number of complex discs.
-/

open Equiv Equiv.Perm CombinatorialMapB

namespace FurtherTheory

variable {D : Type*} [Finite D] {w f : Perm D}

/-- **The number of complex discs of a connected polyhedron** that is not all white bigons, by the
numbers of classes of ideal edges: ideal edges up to bigons, ideal vertices, and pairs of shaded
faces that meet. -/
theorem numComplexEdges_mapOfWalk (hf : ∀ d, f (f d) = d) (hne : ∀ d, f d ≠ d)
    (hvert : ∀ d, ¬(f * w).SameCycle d (f d))
    (htop : SameCycle.setoid w ⊔ SameCycle.setoid f = ⊤) (hbig : ∃ d, w (w d) ≠ d) :
    numComplexEdges (mapOfWalk w f hf hne) + Nat.card (Quotient (SameCycle.setoid f)) +
        (Set.range fun d => s(Quotient.mk (SameCycle.setoid (f * w)) d,
          Quotient.mk (SameCycle.setoid (f * w)) (f d))).ncard =
      Nat.card (Quotient (SameCycle.setoid (bigonSwap w))) := by
  refine numComplexEdges_add_of_chains hf hne hvert fun d => ?_
  -- a class of bigons would be closed
  by_contra! hno
  set r := SameCycle.setoid f ⊔ SameCycle.setoid (bigonSwap w)
  have hbi : ∀ x, r d x → w (w x) = x := fun x hx => by
    by_contra h
    exact hno x hx (bigonSwap_of_ne h)
  have hw : ∀ x, r d x → r d (w x) := fun x hx => r.trans' hx
    ((le_sup_right : SameCycle.setoid (bigonSwap w) ≤ r) ⟨1, by
      rw [zpow_one, bigonSwap_of_eq (hbi x hx)]⟩)
  have hall : SameCycle.setoid w ⊔ SameCycle.setoid f ≤ Setoid.ker fun x => r d x := by
    refine sup_le (sameCycle_setoid_le_of_step _ _ fun x => propext ⟨hw x, fun h => ?_⟩)
      fun x y h => propext ⟨fun e => r.trans' e ((le_sup_left : SameCycle.setoid f ≤ r) h),
        fun e => r.trans' e ((le_sup_left : SameCycle.setoid f ≤ r) h.symm)⟩
    have := hw _ h
    rwa [w.injective (hbi _ h)] at this
  obtain ⟨x, hx⟩ := hbig
  exact hx (hbi x ((show r d d = r d x from hall (htop ▸ trivial)) ▸ r.refl' d))

end FurtherTheory
