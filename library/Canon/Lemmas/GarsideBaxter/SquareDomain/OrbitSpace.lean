import Canon.Coxeter.ArtinOrbitSpace

/-!
# The orbit space of a set of pairs

The orbit space as the quotient of the set: the class of a point, equality of classes, maps out
of the quotient and its topology.

* `GarsideBaxter.orbitClass`, `GarsideBaxter.orbitLift`: the projection and maps out of it.
* `GarsideBaxter.isQuotientMap_orbitClass`: the projection is a quotient map.
-/

open Topology

namespace GarsideBaxter

variable {W : Type*} [Group W] {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {ρ : Representation ℝ W E} {Y : Set (E × E)}

/-- The orbit of a point of the set. -/
def orbitClass (p : Y) : ρ.DiagonalOrbitSpace Y :=
  Quotient.mk _ p

/-- Points carried to one another have one orbit. -/
theorem orbitClass_eq {p q : Y} (w : W) (h : (ρ w p.1.1, ρ w p.1.2) = q.1) :
    orbitClass (ρ := ρ) p = orbitClass q :=
  Quotient.sound ⟨w, h⟩

/-- Every orbit is that of a point. -/
theorem surjective_orbitClass : Function.Surjective (orbitClass (ρ := ρ) (Y := Y)) :=
  Quotient.mk_surjective

/-- A function that is constant on orbits, as a function of the orbit. -/
def orbitLift {α : Sort*} (f : Y → α)
    (hf : ∀ p q : Y, ∀ w : W, (ρ w p.1.1, ρ w p.1.2) = q.1 → f p = f q) :
    ρ.DiagonalOrbitSpace Y → α :=
  Quotient.lift f fun p q ⟨w, h⟩ => hf p q w h

/-- The value of a lifted function at an orbit. -/
@[simp]
theorem orbitLift_orbitClass {α : Sort*} (f : Y → α)
    (hf : ∀ p q : Y, ∀ w : W, (ρ w p.1.1, ρ w p.1.2) = q.1 → f p = f q)
    (p : Y) : orbitLift f hf (orbitClass p) = f p :=
  rfl

/-- The orbit space has the quotient topology of the set. -/
theorem isQuotientMap_orbitClass : IsQuotientMap (orbitClass (ρ := ρ) (Y := Y)) :=
  isQuotientMap_quotient_mk'

end GarsideBaxter
