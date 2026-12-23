import Canon.Bridge.Proofs.Jacobi.Trivalent
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExpStrut
import Canon.Lemmas.Jacobi.ConnSum
import Canon.Lemmas.Jacobi.Triangle

/-!
# Disjoint union of trivalent graphs

Some proofs use the space of trivalent graphs modulo AS and IHX with its disjoint union. The
official space of Jacobi diagrams has coloured legs. For the empty set of colours it is the space of
trivalent graphs, and the disjoint unions agree.
-/

noncomputable section

namespace Published3.Links.TrivalentUnion

open Jacobi FiniteTypeFoundations
open Canon.FiniteType (TrivalentSpace JacobiModule)

variable {R : Type} [CommRing R]

/-- The classes of the graphs without legs, read as graphs whose legs have colours in the empty
set. -/
def noColours : Space R Empty ≃ₗ[R] DiagramSpace R Empty :=
  LinearEquiv.ofLinearMap (DiagramSpace.ofSpace R Empty.elim)
    (DiagramSpace.lift
      (fun L _ _ col => haveI : IsEmpty L := ⟨fun l => (col l).elim⟩
        Space.relabelLegs R (Equiv.equivOfIsEmpty L Empty))
      fun L L' _ _ _ _ e col x => by
        rw [Space.relabelLegs_relabelLegs]
        exact congrArg (fun f => Space.relabelLegs R f x) (Equiv.ext fun l => (col (e l)).elim))
    (DiagramSpace.hom_ext fun n L _ _ G col => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, DiagramSpace.lift_of,
        DiagramSpace.ofSpace_relabelLegs, DiagramSpace.ofSpace_cls]
      exact congrArg (DiagramSpace.of R G) (funext fun l => (col l).elim))
    (Space.hom_ext fun n G => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, DiagramSpace.ofSpace_of, DiagramSpace.lift_of,
        Diagram.cls_fin]
      exact (congrArg (fun f => Space.relabelLegs R f (Space.of R n G))
        (Equiv.ext fun l : Empty => l.elim)).trans (Space.relabelLegs_refl _))

/-- The space of trivalent graphs of the proofs is the official space of Jacobi diagrams without
legs. -/
def official : TrivalentSpace R ≃ₗ[R] DiagramSpace R Empty :=
  (Space.trivalentLinearEquiv R).symm ≪≫ₗ noColours

/-- The isomorphism of the two spaces carries a trivalent graph to the same graph. -/
theorem official_mk {V : Type} [Fintype V] (D : Diagram V Empty) :
    official (JacobiModule.mk D.toLegged.toDiagram trivial : TrivalentSpace R) =
      DiagramSpace.of R D Empty.elim := by
  rw [← Space.trivalentEquiv_cls_eq_mk]
  exact (congrArg noColours ((Space.trivalentLinearEquiv R).symm_apply_apply (D.cls R))).trans
    (DiagramSpace.ofSpace_cls _ D)

/-- **Disjoint union.** The isomorphism of the two spaces of trivalent graphs carries the disjoint
union of the proofs to the official one. -/
theorem disjointUnion_agreement (x y : TrivalentSpace R) :
    official (TrivalentSpace.disjointUnion x y) =
      DiagramSpace.mulHom R Empty (official x) (official y) := by
  obtain ⟨a, rfl⟩ := (Space.trivalentLinearEquiv R).surjective x
  obtain ⟨b, rfl⟩ := (Space.trivalentLinearEquiv R).surjective y
  have h : ∀ c, official (Space.trivalentLinearEquiv R c) = noColours c := fun c =>
    congrArg noColours ((Space.trivalentLinearEquiv R).symm_apply_apply c)
  rw [← TrivalentSpace.mul_def, ← Space.trivalentLinearEquiv_mul, h, h, h]
  show DiagramSpace.ofSpace R _ (a * b) = DiagramSpace.ofSpace R _ a * DiagramSpace.ofSpace R _ b
  rw [Space.mul_def, Space.mulHom, LinearMap.compr₂_apply, DiagramSpace.ofSpace_relabelLegs,
    ← DiagramSpace.ofSpace_union]
  exact congrArg (fun c => DiagramSpace.ofSpace R c _) (funext fun l => by
    rcases l with l | l <;> exact l.elim)

end Published3.Links.TrivalentUnion
