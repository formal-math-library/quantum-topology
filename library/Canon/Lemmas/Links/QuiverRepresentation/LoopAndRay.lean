/-
Representations of the quiver with one loop and of an infinite ray.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Combinatorics.Quiver.SingleObj

/-!
# Representations of a loop and of a ray

A representation of a quiver is a functor from its category of paths to a category of modules.

* `Published.QuiverRepresentation.loopRep V φ`: the representation of the quiver with one vertex
  and one loop that is given by an endomorphism `φ` of a module `V`.
* `Published.QuiverRepresentation.rayRep`: the representation of the quiver `0 → 1 → 2 → ⋯` with
  the rational numbers at every vertex and the identity at every arrow.
-/

namespace Published.QuiverRepresentation

open CategoryTheory

/-! ### One loop -/

section Loop

variable {k : Type*} [Ring k]

/-- The representation of the quiver with one vertex and one loop that is given by an endomorphism
`φ` of a module `V`. -/
def loopRep (V : Type*) [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) :
    Paths (Quiver.SingleObj Unit) ⥤ ModuleCat k :=
  Paths.lift { obj := fun _ => ModuleCat.of k V, map := fun _ => ModuleCat.ofHom φ }

/-- A path of `n` arrows acts on the representation given by `φ` by the power `φ ^ n`. -/
theorem loopRep_map {V : Type*} [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
    {a b : Quiver.SingleObj Unit} (p : Quiver.Path a b) :
    (loopRep V φ).map p = ModuleCat.ofHom (φ ^ p.length) := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    refine (Paths.lift_cons _ p f).trans ?_
    rw [Quiver.Path.length_cons, pow_succ']
    exact congrArg (· ≫ ModuleCat.ofHom φ) ih

/-- The quiver with one loop has a path of every length. -/
theorem exists_loop_path (n : ℕ) :
    ∃ p : Quiver.Path (Quiver.SingleObj.star Unit) (Quiver.SingleObj.star Unit), p.length = n := by
  induction n with
  | zero => exact ⟨Quiver.Path.nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p.cons (), congrArg (· + 1) hp⟩

end Loop

/-! ### An infinite ray -/

/-- The vertices `0, 1, 2, …` of an infinite ray. -/
structure Ray where
  /-- The number of the vertex. -/
  index : ℕ

/-- The ray as a quiver: it has one arrow from every vertex to the next one. -/
instance : Quiver Ray :=
  ⟨fun a b => PLift (b.index = a.index + 1)⟩

/-- A path of the ray leads from a vertex `a` to the vertex `a + n`, where `n` is its length. -/
theorem Ray.index_eq {a b : Ray} (p : Quiver.Path a b) : b.index = a.index + p.length := by
  induction p with
  | nil => rfl
  | cons p f ih => rw [f.down, ih, Quiver.Path.length_cons, add_assoc]

/-- The representation of the ray with the rational numbers at every vertex and the identity at
every arrow. -/
def rayRep : Paths Ray ⥤ ModuleCat ℚ :=
  Paths.lift { obj := fun _ => ModuleCat.of ℚ ℚ, map := fun _ => 𝟙 _ }

/-- The ray has a path of every length, and it acts by the identity. -/
theorem exists_ray_path (n : ℕ) : ∃ p : Quiver.Path (Ray.mk 0) (Ray.mk n),
    p.length = n ∧ rayRep.map p = 𝟙 (ModuleCat.of ℚ ℚ) := by
  induction n with
  | zero => exact ⟨Quiver.Path.nil, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, h1⟩ := ih
    exact ⟨p.cons ⟨rfl⟩, congrArg (· + 1) hp,
      (Paths.lift_cons _ p _).trans ((Category.comp_id _).trans h1)⟩

end Published.QuiverRepresentation
