/-
A representation of the integers and an element of their group algebra.
-/
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.Int

/-!
# The powers of two as a representation of the integers

The integers, written multiplicatively, are a discrete group, and the Hecke algebra of the trivial
subgroup is the group algebra. It acts on the rational numbers such that the generator doubles.

## Main definitions

* `Published2.HeckeAction.doubling`: the representation.
* `Published2.HeckeAction.trivialSubgroup`: the trivial subgroup as an open subgroup.
* `Published2.HeckeAction.generator`: the characteristic function of the generator.
-/

namespace Published2.HeckeAction

/-- The representation of the integers on the rational numbers in which `n` acts by `2 ^ n`. -/
noncomputable def doubling : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun n := ((2 : ℚ) ^ n.toAdd) • (1 : Module.End ℚ ℚ)
  map_one' := by simp
  map_mul' m n := by
    rw [toAdd_mul, zpow_add₀ two_ne_zero, smul_mul_smul_comm, one_mul]

/-- The trivial subgroup of the integers, which is open. -/
def trivialSubgroup : OpenSubgroup (Multiplicative ℤ) :=
  ⟨⊥, isOpen_discrete _⟩

/-- The characteristic function of the generator, as an element of the Hecke algebra. -/
noncomputable def generator :
    (trivialSubgroup : Subgroup (Multiplicative ℤ)).sphericalHeckeAlgebra ℚ :=
  ⟨Pi.single (Multiplicative.ofAdd 1) 1,
    ⟨HasCompactSupport.intro isCompact_singleton fun _ h => Pi.single_eq_of_ne h _,
      trivialSubgroup, trivialSubgroup.isOpen, fun g a ha => by
        rw [Subgroup.mem_bot.1 (show a ∈ (⊥ : Subgroup _) from ha), mul_one]⟩,
    fun a ha g => by rw [Subgroup.mem_bot.1 (show a ∈ (⊥ : Subgroup _) from ha), one_mul],
    fun a ha g => by rw [Subgroup.mem_bot.1 (show a ∈ (⊥ : Subgroup _) from ha), mul_one]⟩

/-- The trivial subgroup fixes every number. -/
theorem mem_invariants (q : ℚ) : q ∈ Representation.invariants
    (doubling.comp (trivialSubgroup : Subgroup (Multiplicative ℤ)).subtype) := fun a => by
  have ha : (a : Multiplicative ℤ) = 1 := Subgroup.mem_bot.1 a.2
  change doubling (a : Multiplicative ℤ) q = q
  rw [ha, map_one, Module.End.one_apply]

end Published2.HeckeAction
