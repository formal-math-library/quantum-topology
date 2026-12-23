import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Ring

/-!
# The integral Heisenberg group and the coordinates on its lower central series

The group of integral triples with `(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b')`,
whose second term below the commutator subgroup is trivial.
-/

namespace Group.LowerCentralGraded.Witnesses

open scoped commutatorElement

/-- The integral Heisenberg group. -/
@[ext] structure Heisenberg where
  /-- The first coordinate. -/
  a : ℤ
  /-- The second coordinate. -/
  b : ℤ
  /-- The central coordinate. -/
  c : ℤ

instance : Mul Heisenberg := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩

instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩

instance : Inv Heisenberg := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

/-- The product in coordinates. -/
@[simp] theorem mul_def (x y : Heisenberg) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

/-- The identity in coordinates. -/
@[simp] theorem one_def : (1 : Heisenberg) = ⟨0, 0, 0⟩ := rfl

/-- The inverse in coordinates. -/
@[simp] theorem inv_def (x : Heisenberg) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

instance : Group Heisenberg where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp

/-- The generator `(1, 0, 0)`. -/
def X : Heisenberg := ⟨1, 0, 0⟩

/-- The generator `(0, 1, 0)`. -/
def Y : Heisenberg := ⟨0, 1, 0⟩

/-- The commutator subgroup lies in the centre. -/
theorem coords_eq_zero {g : Heisenberg} (hg : g ∈ (⊤ : Subgroup Heisenberg).lowerCentralSeries 1) :
    g.a = 0 ∧ g.b = 0 := by
  let K : Subgroup Heisenberg :=
    { carrier := {g | g.a = 0 ∧ g.b = 0}
      mul_mem' := fun {x y} hx hy => by simp_all
      one_mem' := by simp
      inv_mem' := fun {x} hx => by simp_all }
  have h : ⁅(⊤ : Subgroup Heisenberg), (⊤ : Subgroup Heisenberg)⁆ ≤ K :=
    Subgroup.commutator_le.2 fun x _ y _ => by
      constructor <;> simp [commutatorElement_def]
  exact h hg

/-- The second term after the commutator subgroup is trivial. -/
theorem series_two_eq_bot : (⊤ : Subgroup Heisenberg).lowerCentralSeries 2 = ⊥ := by
  rw [eq_bot_iff]
  refine Subgroup.commutator_le.2 fun x hx y _ => ?_
  obtain ⟨ha, hb⟩ := coords_eq_zero hx
  rw [Subgroup.mem_bot]
  ext <;> simp [commutatorElement_def, ha, hb]

/-- The first coordinate, with rational values. -/
def firstHom : ↥((⊤ : Subgroup Heisenberg).lowerCentralSeries 0) →* Multiplicative ℚ :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (g.1.a : ℚ)) fun g h => by
    change Multiplicative.ofAdd ((g.1 * h.1).a : ℚ) = _
    simp [← ofAdd_add, Int.cast_add]

/-- The first coordinate vanishes on the commutator subgroup. -/
theorem firstHom_eq_one {g : ↥((⊤ : Subgroup Heisenberg).lowerCentralSeries 0)}
    (hg : (g : Heisenberg) ∈ (⊤ : Subgroup Heisenberg).lowerCentralSeries 1) :
    firstHom g = 1 := by
  change Multiplicative.ofAdd (g.1.a : ℚ) = 1
  rw [(coords_eq_zero hg).1, Int.cast_zero, ofAdd_zero]

/-- The central coordinate on the commutator subgroup, with rational values. -/
def centralHom : ↥((⊤ : Subgroup Heisenberg).lowerCentralSeries 1) →* Multiplicative ℚ :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (g.1.c : ℚ)) fun g h => by
    change Multiplicative.ofAdd ((g.1 * h.1).c : ℚ) = _
    simp [← ofAdd_add, Int.cast_add, (coords_eq_zero g.2).1]

/-- The central coordinate vanishes on the following term. -/
theorem centralHom_eq_one {g : ↥((⊤ : Subgroup Heisenberg).lowerCentralSeries 1)}
    (hg : (g : Heisenberg) ∈ (⊤ : Subgroup Heisenberg).lowerCentralSeries 2) :
    centralHom g = 1 := by
  have h : (g : Heisenberg) = 1 := by rwa [series_two_eq_bot, Subgroup.mem_bot] at hg
  change Multiplicative.ofAdd (g.1.c : ℚ) = 1
  rw [h]
  simp

end Group.LowerCentralGraded.Witnesses
