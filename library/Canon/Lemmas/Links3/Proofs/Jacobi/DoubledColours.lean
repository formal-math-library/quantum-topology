/-
The doubling of the colour of open Jacobi diagrams, as a linear change of variables.
-/
import Canon.Lemmas.Jacobi.Parallel.Symmetrization
import Canon.Published3.Jacobi.Substitution

/-!
# Doubling a colour

The proofs on parallels of a strand double the colour of an open Jacobi diagram: every leg gets one
of two colours, in all possible ways.  This is the linear change of variables `x ↦ x₀ + x₁`.

## Main results

* `Published3.Links.DoubledColours.doubledColours_eq_substitute`
-/

open Jacobi TangleSpace

namespace Published3.Links.DoubledColours

/-- **Doubling the colour is the change of variables `x ↦ x₀ + x₁`.** -/
theorem doubledColours_eq_substitute (K : Type*) [Field K] [CharZero K] :
    doubledColours K = Published3.Jacobi.substitute K fun (_ : Unit) (_ : Fin 2) => 1 := by
  refine hom_ext fun D => (doubledColours_of D).trans ?_
  have h : Published3.Jacobi.substitute K (fun (_ : Unit) (_ : Fin 2) => 1) (of K _ D) =
      ∑ i : D.L → Fin 2, (∏ _l : D.L, (1 : K)) • of K _ (Published3.Jacobi.recolour D i) :=
    lift_of ..
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  rw [Finset.prod_const_one, one_smul]
  have hgraph : ∀ x : HalfEdge D.V D.L,
      TangleDiagram.halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) x = x := fun x => by
    rw [TangleDiagram.halfEdgeEquiv_refl]
    rfl
  have hlegs (s : Fin 2) : ((D.legs ()).filter fun l => i l = s).Perm
      ((Published3.Jacobi.recolour D i).legs s) := by
    refine (List.perm_ext_iff_of_nodup ((D.legs_nodup ()).filter _)
      ((Published3.Jacobi.recolour D i).legs_nodup s)).2 fun l => ?_
    obtain ⟨⟨⟩, hl⟩ := D.legs_cover l
    simp [Published3.Jacobi.recolour, hl]
  exact of_iso (TangleDiagram.Iso.of_pair (Equiv.refl D.V) (Equiv.refl D.L)
    (fun x => (congrArg D.graph.pair (hgraph x)).trans (hgraph _).symm)
    fun s => (hlegs s).trans (.of_eq (List.map_id _).symm))

end Published3.Links.DoubledColours
