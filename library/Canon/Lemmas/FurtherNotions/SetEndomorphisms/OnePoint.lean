/-
Algebras in a join-semilattice at one point.
-/
import Canon.InfinityCat.AltSlice
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.InfinityCat.InertDegenerate

/-!
# Algebras in a join-semilattice at one point

One object over the pointed finite set with one point besides the base point, and the algebras over
it in a join-semilattice.

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.onePoint`: the object.
* `FurtherNotions.SetEndomorphisms.elementAlgebra a`: an element as an algebra over it.
* `FurtherNotions.SetEndomorphisms.isCoCartesianEdge_slice`: a map of two variables is constant along
  the arrows out of the object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat ChainFactorization

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- One object over the pointed finite set with one point besides the base point. -/
abbrev onePoint : (Δ[0] : SSet.{u}) ⟶ NFin.{u} :=
  SSet.const (nerveEquiv.symm (FinPtd.of 1))

/-- There is at most one map to one object. -/
theorem subsingleton_hom (A : SSet.{u}) : Subsingleton (A ⟶ Δ[0]) :=
  ⟨stdSimplex.isTerminalObj₀.hom_ext⟩

/-- The identity is the only arrow out of the object. -/
theorem subsingleton_slice (X : (Δ[0] : SSet.{u}) _⦋0⦌) (n) :
    Subsingleton ((altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ Δ[0])).obj n) :=
  ⟨fun _ _ => Subtype.ext (Prod.ext ((subsingleton_hom _).elim _ _) ((subsingleton_hom _).elim _ _))⟩

variable {L : Type u} [SemilatticeSup L]

/-- An element of a join-semilattice as an algebra over one object. -/
abbrev elementAlgebra (a : L) : (Δ[0] : SSet.{u}) ⟶ nerve (JoinFam L) :=
  SSet.const (nerveEquiv.symm ⟨1, fun _ => a⟩)

/-- An element is an algebra over one object. -/
theorem isOperadMap_elementAlgebra (a : L) :
    IsOperadMap onePoint.{u} (JoinFam.proj L) (elementAlgebra a) := by
  have : Quasicategory (nerve (JoinFam L)) := inferInstance
  have h : Subsingleton ((Δ[0] : SSet.{u}) _⦋1⦌) :=
    have := subsingleton_hom.{u} Δ[1]
    SSet.yonedaEquiv.symm.injective.subsingleton
  refine ⟨?_, fun e _ => ?_⟩
  · exact (const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  · rw [h.elim e ((Δ[0] : SSet.{u}).σ 0 ((Δ[0] : SSet.{u}).δ 0 e)), σ_naturality_apply]
    exact isInertEdgeOver_σ_zero _ _

/-- A map of two variables to the families of a join-semilattice is constant along the arrows out of
the object. -/
theorem isCoCartesianEdge_slice {C : SSet.{u}} {X : (Δ[0] : SSet.{u}) _⦋0⦌}
    (F : C ⊗ altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ⟶ nerve (JoinFam L)) (w : C _⦋0⦌)
    (l) : IsCoCartesianEdge (JoinFam.proj L) (F.app (op ⦋1⦌) (C.σ 0 w, l)) := by
  have h : F.app (op ⦋1⦌) (C.σ 0 w, l) =
      (nerve (JoinFam L)).σ 0 (F.app (op ⦋0⦌) (w, (altSlice _).δ 0 l)) :=
    (congrArg (fun l => F.app (op ⦋1⦌) (C.σ 0 w, l)) ((subsingleton_slice X _).elim _ _)).trans
      (σ_naturality_apply F 0 (w, (altSlice _).δ 0 l))
  exact h ▸ (isInertEdgeOver_σ_zero (JoinFam.proj L) _).2

end FurtherNotions.SetEndomorphisms

end
