import Canon.Lemmas.SharedLemmasB.JacobiReading.Equivalence
import Canon.Published2.JacobiAugmentation
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams

/-!
# The augmentation of the space of Jacobi diagrams

The proofs define the augmentation on the diagrams with numbered half-edges, officially it is
defined on those with lists of legs. Both take the coefficient of the empty diagram.

## Main result

* `Published2.Links.JacobiReading.augmentation_basedEquiv`: the two linear forms agree.
-/

noncomputable section

open Jacobi SharedLemmasB.JacobiReading

namespace Published2.Links.JacobiReading

variable {X : TangleSkeleton} {Y : Type}

/-- A reading is empty exactly if the diagram has neither vertices nor legs. -/
theorem eq_empty_iff {D : JacobiDiagram X Y} {E : ListedDiagram (Site X Y)} (h : Reads D E) :
    D = .empty X Y ↔ IsEmpty E.V ∧ IsEmpty E.L := by
  obtain ⟨f, hf, hD⟩ := h
  constructor
  · rintro rfl
    exact ⟨⟨fun v => by simpa [JacobiDiagram.empty] using (hD.mem_ends _).2 ⟨.inl (v, 0), rfl⟩⟩,
      ⟨fun l => by simpa [JacobiDiagram.empty] using (hD.mem_ends _).2 ⟨.inr l, rfl⟩⟩⟩
  · rintro ⟨hV, hL⟩
    have h0 (e) : e ∉ D.ends := fun he => by
      obtain ⟨⟨v, -⟩ | l, -⟩ := (hD.mem_ends e).1 he
      exacts [hV.false v, hL.false l]
    exact JacobiDiagram.ext (Finset.eq_empty_of_forall_notMem h0)
      (funext fun e => (D.pair_eq_self e).2 (h0 e))

/-- The **augmentation** of the proofs is the official one. -/
theorem augmentation_basedEquiv (R : Type*) [CommRing R]
    (x : BasedSpace R (Sum.isLeft : Fin X.circles ⊕ Fin X.arcs → Bool) Y) :
    JacobiSpace.augmentation R X Y (basedEquiv X Y R x) =
      JacobiAugmentation.augmentation R Sum.isLeft Y x := by
  classical
  refine LinearMap.congr_fun (f := JacobiSpace.augmentation R X Y ∘ₗ (basedEquiv X Y R).toLinearMap)
    (BasedSpace.hom_ext fun E => ?_) x
  obtain ⟨D, h⟩ := exists_reads E
  have h1 : JacobiSpace.augmentation R X Y (basedEquiv X Y R (BasedSpace.of R _ Y E)) =
      (Finsupp.single D 1 : _ →₀ R) (.empty X Y) := by
    rw [basedEquiv_of h]
    rfl
  refine h1.trans ?_
  rw [JacobiAugmentation.augmentation, BasedSpace.lift_of, Finsupp.single_apply]
  simp only [eq_empty_iff h]

end Published2.Links.JacobiReading
