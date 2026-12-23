/-
The homology of the map induced by one endomorphism on the homology of another, in terms of
submodules of the module itself.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Iterated homology of two endomorphisms

Let `D` and `E` be endomorphisms of a module `V` and let `P₀`, `P` be submodules, thought of as
two consecutive graded pieces for `E`.  When `E` maps the cycles and the boundaries of `D` to
cycles and boundaries, it induces a map on the homology of `D`; the homology of that map at the
piece `P`, the classes from `P` killed by it modulo the images of the classes from `P₀`, is a
quotient of two submodules of `V` itself, which are defined here without any hypothesis.

## Main definitions

* `iterCycles D E P`: the cycles of `D` in `P` that `E` maps to boundaries of `D`.
* `iterBoundaries D E P₀ P`: the boundaries of `D` in `P` and the images under `E` of the cycles
  of `D` in `P₀`.
* `iterHomology D E P₀ P`: the quotient.
-/

universe u v

variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V] [Module R V]

/-- The elements of `P` that are cycles of `D` and whose image under `E` is a boundary of `D`:
they represent the classes in the homology of `D`, coming from `P`, that the map induced by `E`
kills. -/
def iterCycles (D E : V →ₗ[R] V) (P : Submodule R V) : Submodule R V :=
  P ⊓ LinearMap.ker D ⊓ (LinearMap.range D).comap E

/-- The boundaries of `D` that lie in `P` together with the images under `E` of the cycles of
`D` that lie in `P₀`: they represent the classes, in the part of the homology of `D` coming from
`P`, that are images under the map induced by `E` of classes coming from `P₀`. -/
def iterBoundaries (D E : V →ₗ[R] V) (P₀ P : Submodule R V) : Submodule R V :=
  (LinearMap.range D ⊓ P) ⊔ (P₀ ⊓ LinearMap.ker D).map E

/-- The homology, at the piece `P`, of the map that `E` induces on the homology of `D`: the
classes coming from `P` that it kills, modulo the images of the classes coming from `P₀`. -/
abbrev iterHomology (D E : V →ₗ[R] V) (P₀ P : Submodule R V) : Type v :=
  ↥(iterCycles D E P) ⧸ (iterBoundaries D E P₀ P).submoduleOf (iterCycles D E P)

/-- An element lies in `iterCycles D E P` exactly when it lies in `P`, is killed by `D` and is
mapped by `E` to an element of the image of `D`. -/
theorem mem_iterCycles {D E : V →ₗ[R] V} {P : Submodule R V} {z : V} :
    z ∈ iterCycles D E P ↔ z ∈ P ∧ D z = 0 ∧ ∃ y, D y = E z := by
  simp [iterCycles, and_assoc]

/-- An element lies in `iterBoundaries D E P₀ P` exactly when it is the sum of an element `D u`
of `P` and of the image under `E` of an element of `P₀` killed by `D`. -/
theorem mem_iterBoundaries {D E : V →ₗ[R] V} {P₀ P : Submodule R V} {z : V} :
    z ∈ iterBoundaries D E P₀ P ↔
      ∃ u v, D u ∈ P ∧ v ∈ P₀ ∧ D v = 0 ∧ z = D u + E v := by
  rw [iterBoundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨⟨u, rfl⟩, hu⟩, _, ⟨v, ⟨hv, hDv⟩, rfl⟩, rfl⟩
    exact ⟨u, v, hu, hv, hDv, rfl⟩
  · rintro ⟨u, v, hu, hv, hDv, rfl⟩
    exact ⟨D u, ⟨⟨u, rfl⟩, hu⟩, E v, ⟨v, ⟨hv, hDv⟩, rfl⟩, rfl⟩
