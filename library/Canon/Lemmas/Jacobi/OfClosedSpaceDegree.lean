/-
The closed Jacobi diagrams among the chord diagrams with support a circle, degree by degree.
-/
import Canon.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Jacobi.SupportSpace

/-!
# Closed Jacobi diagrams as chord diagrams with support a circle

A closed Jacobi diagram is a chord diagram with support a circle, and the relations of closed
diagrams hold among the chord diagrams with that support.

* `Jacobi.SupportSpace.span_relators_le_ker_lift_toSupport`: the linear map that sends a closed
  diagram to its class as a chord diagram with support a circle kills the relations of closed
  diagrams.
* `Jacobi.SupportSpace.liftQ_toSupport_eq`: the map that it induces on the space of closed diagrams
  is `Jacobi.SupportSpace.ofClosedSpace`.
* `Jacobi.SupportSpace.ofClosedSpace_mem_degreePart`,
  `Jacobi.SupportSpace.liftQ_toSupport_mem_degreePart`: this map keeps the degree.
-/

namespace Jacobi

namespace SupportSpace

variable (k : Type*) [CommRing k]

/-- On formal combinations of closed Jacobi diagrams, the linear map that sends a diagram to its
class as a chord diagram with support a circle is the class in the space of closed diagrams
followed by `Jacobi.SupportSpace.ofClosedSpace`. -/
theorem lift_toSupport_eq :
    Finsupp.lift (SupportSpace k (fun _ : Unit => true)) k (TangleDiagram Unit)
        (fun D => of k (fun _ : Unit => true) D.toSupport)
      = (ofClosedSpace k).comp (TangleSpace.mk k (fun _ : Unit => SiteKind.circle)) := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lift_apply,
    Finsupp.sum_single_index (zero_smul k (of k (fun _ : Unit => true) D.toSupport)), one_smul]
  exact (ofClosedSpace_of k D).symm

/-- The relations of closed Jacobi diagrams hold among the chord diagrams with support a circle:
the linear map on formal combinations of closed diagrams that sends a diagram to its class as a
chord diagram with support a circle vanishes on the relations. -/
theorem span_relators_le_ker_lift_toSupport :
    Submodule.span k (TangleSpace.relators k (fun _ : Unit => SiteKind.circle))
      ≤ LinearMap.ker (Finsupp.lift (SupportSpace k (fun _ : Unit => true)) k (TangleDiagram Unit)
          (fun D => of k (fun _ : Unit => true) D.toSupport)) := by
  intro x hx
  rw [LinearMap.mem_ker, lift_toSupport_eq, LinearMap.comp_apply]
  have h0 : TangleSpace.mk k (fun _ : Unit => SiteKind.circle) x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [h0, map_zero]

/-- The map induced on the space of closed Jacobi diagrams by sending a diagram to its class as a
chord diagram with support a circle is `Jacobi.SupportSpace.ofClosedSpace`. -/
theorem liftQ_toSupport_eq :
    (Submodule.span k (TangleSpace.relators k (fun _ : Unit => SiteKind.circle))).liftQ
        (Finsupp.lift (SupportSpace k (fun _ : Unit => true)) k (TangleDiagram Unit)
          (fun D => of k (fun _ : Unit => true) D.toSupport))
        (span_relators_le_ker_lift_toSupport k)
      = ofClosedSpace k := by
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.liftQ_mkQ, lift_toSupport_eq]
  rfl

/-- A closed Jacobi diagram of degree `d`, read as a chord diagram with support a circle, has
degree `d`: the map `Jacobi.SupportSpace.ofClosedSpace` carries the part of degree `d` of the
space of closed diagrams into the part of degree `d` of the space of chord diagrams with support
a circle. -/
theorem ofClosedSpace_mem_degreePart {x : ClosedSpace k} {d : ℕ}
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d) :
    ofClosedSpace k x ∈ degreePart k (fun _ : Unit => true) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl, rfl⟩ := hx
    rw [ofClosedSpace_of]
    exact of_mem_degreePart D.toSupport
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The map induced on the space of closed Jacobi diagrams by sending a diagram to its class as a
chord diagram with support a circle carries the part of degree `d` into the part of degree
`d`. -/
theorem liftQ_toSupport_mem_degreePart {x : ClosedSpace k} {d : ℕ}
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d) :
    (Submodule.span k (TangleSpace.relators k (fun _ : Unit => SiteKind.circle))).liftQ
        (Finsupp.lift (SupportSpace k (fun _ : Unit => true)) k (TangleDiagram Unit)
          (fun D => of k (fun _ : Unit => true) D.toSupport))
        (span_relators_le_ker_lift_toSupport k) x
      ∈ degreePart k (fun _ : Unit => true) d := by
  rw [liftQ_toSupport_eq]
  exact ofClosedSpace_mem_degreePart k hx

end SupportSpace

end Jacobi
