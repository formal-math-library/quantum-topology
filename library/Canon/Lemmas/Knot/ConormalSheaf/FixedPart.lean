/-
Lemmas only: the invariants of one element of a group, with the action of another.
-/
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Invariants of a meridian

Let the elements `μ` and `l` of a group commute.  In each representation `l` acts on the invariants
of `μ`.

## Main definition

* `Knot.ConormalSheaf.fixedPart`: the invariants of `μ`, as a representation of `ℤ`.
-/

open CategoryTheory

noncomputable section

namespace Knot.ConormalSheaf

variable {k : Type} [CommRing k] {G : Type} [Group G] {μ l : G}

/-- The invariants of `μ`, on which the generator of `ℤ` acts by `l`. -/
def fixedRepresentation {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (h : Commute μ l) :
    Representation k (Multiplicative ℤ) (LinearMap.eqLocus (ρ μ) (LinearMap.id (R := k))) :=
  Representation.subrepresentation (ρ.comp (zpowersHom G l) : Representation k (Multiplicative ℤ) V)
    _ fun n v hv => by
      change ρ μ (ρ _ v) = ρ _ v
      have h1 : Commute μ (zpowersHom G l n) := h.zpow_right n.toAdd
      rw [← Module.End.mul_apply, ← map_mul, h1.eq, map_mul, Module.End.mul_apply]
      exact congrArg _ hv

@[simp]
theorem coe_fixedRepresentation {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (h : Commute μ l) (n : Multiplicative ℤ)
    (v : LinearMap.eqLocus (ρ μ) (LinearMap.id (R := k))) :
    (fixedRepresentation ρ h n v : V) = ρ (l ^ n.toAdd) v :=
  rfl

variable (k) in
/-- **The invariants of `μ`**, on which the generator of `ℤ` acts by `l`. -/
def fixedPart (h : Commute μ l) : Rep.{0} k G ⥤ Rep.{0} k (Multiplicative ℤ) where
  obj V := Rep.of (fixedRepresentation V.ρ h)
  map {V W} f := Rep.ofHom ⟨f.hom.toLinearMap.restrict fun v hv => by
    change W.ρ μ (f.hom v) = f.hom v
    rw [← Rep.hom_comm_apply]
    exact congrArg _ hv, fun n => by
      ext v
      exact Rep.hom_comm_apply f (l ^ n.toAdd) v⟩

end Knot.ConormalSheaf
