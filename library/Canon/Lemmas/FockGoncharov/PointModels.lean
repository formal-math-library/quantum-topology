/-
Framed local systems without punctures on spaces with at most one point.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Mathlib.Topology.Path

/-!
# Framed local systems on a point and on the empty space

## Main statements

* `FockGoncharov.isIsomorphic_of_isEmpty`: on the empty space all systems are isomorphic.
* `FockGoncharov.transport_eq_one_of_subsingleton`: on a point every transport is trivial.
-/

open CategoryTheory Filter Topology Matrix
open scoped MatrixGroups

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M]

/-- On the empty space any two systems are isomorphic. -/
theorem isIsomorphic_of_isEmpty [IsEmpty M] {P : Finset M} (L L' : FramedLocalSystem K m P) :
    L.IsIsomorphic L' :=
  ⟨1, fun x => isEmptyElim x.1, fun p => isEmptyElim p.1⟩

/-- On the empty space every family of matrices gives every system. -/
theorem isGivenByMatrices_of_isEmpty [IsEmpty M] {P : Finset M} (L : FramedLocalSystem K m P)
    (A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) K)
    (B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) K) : L.IsGivenByMatrices A B :=
  ⟨fun a => isEmptyElim a.1, fun p => isEmptyElim p.1⟩

/-- Over a point every transport is trivial. -/
theorem transport_eq_one_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X]
    {G : Type*} [Group G] (ρ : FundamentalGroupoid X ⥤ SingleObj G) {x y : X} (γ : Path x y) :
    transport ρ γ = 1 := by
  obtain rfl : x = y := Subsingleton.elim x y
  rw [show γ = Path.refl x from Path.ext (funext fun t => Subsingleton.elim _ _)]
  exact ρ.map_id _

/-- Without punctures, any change of trivialisation is an automorphism of a system on a point
when it is constant. -/
theorem isIsomorphism_of_subsingleton [Subsingleton M]
    (L L' : FramedLocalSystem K m (∅ : Finset M)) (g : PGL(m, K)) :
    L.IsIsomorphism L' fun _ => g :=
  ⟨fun x y γ => by simp [transport_eq_one_of_subsingleton],
    fun p => absurd p.2 (Finset.notMem_empty _)⟩

end FockGoncharov
