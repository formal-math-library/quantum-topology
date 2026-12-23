/-
The space of trivalent graphs of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Jacobi.Trivalent

/-!
# The space of trivalent graphs

The algebra `Canon.FiniteType.TrivalentSpace R` of the proofs, of the vertex-oriented trivalent
graphs modulo AS and IHX, is the official algebra `Jacobi.Space R Empty` of the uni-trivalent graphs
without legs.

## Main statements

* `Published2.Links.Jacobi.trivalentSpaceEquiv`: the isomorphism of algebras.
* `Published2.Links.Jacobi.trivalentSpaceEquiv_mk`: it takes each graph to the same graph.
* `Published2.Links.Jacobi.map_degreePart_trivalentSpaceEquiv`: it takes the part of degree `n` of
  the proofs to the official one.
-/

noncomputable section

open Jacobi Canon.FiniteType

namespace Published2.Links.Jacobi

variable (R : Type) [CommRing R]

/-- **Trivalent graphs.**  The algebra of trivalent graphs of the proofs is the official one, of the
uni-trivalent graphs without legs. -/
def trivalentSpaceEquiv : TrivalentSpace R ≃ₐ[R] Space R Empty :=
  (Space.trivalentEquiv R).symm

/-- The graphs of the proofs have numbered vertices and half-edges at them.  The graph with the
half-edges and the edges of `D` is sent to the class of `D`. -/
theorem trivalentSpaceEquiv_mk {V : Type} [Fintype V] (D : Diagram V Empty) :
    trivalentSpaceEquiv R (JacobiModule.mk D.toLegged.toDiagram trivial) = D.cls R :=
  (AlgEquiv.symm_apply_eq _).2 (Space.trivalentEquiv_cls_eq_mk R D).symm

/-- **The part of degree `n`**, spanned by the graphs with `2 n` vertices, is the same. -/
theorem map_degreePart_trivalentSpaceEquiv (n : ℕ) :
    (JacobiModule.degreePart R _ n).map (trivalentSpaceEquiv R).toLinearMap =
      Space.degreePart R n := by
  rw [← Space.map_degreePart, ← Submodule.map_comp]
  refine (congrArg (Submodule.map · _) (LinearMap.ext fun x => ?_)).trans (Submodule.map_id _)
  exact (Space.trivalentEquiv R).symm_apply_apply x

end Published2.Links.Jacobi
