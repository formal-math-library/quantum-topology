/-
The Lie superalgebra `gl(1|1)` over a field, in coordinates.
-/
import Canon.Lemmas.LieSuper.Supertrace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Lie superalgebra `gl(1|1)` over a field

The Lie superalgebra `gl(1|1)` has a basis of two even vectors `E`, `N` and two odd vectors
`ψ⁺`, `ψ⁻` with `[N, ψ⁺] = ψ⁺`, `[N, ψ⁻] = -ψ⁻`, `[ψ⁺, ψ⁻] = E` and `E` central.  Here it is the
space `Fin 4 → k` with the coordinates of a vector in the order `E`, `N`, `ψ⁺`, `ψ⁻`.

* `LieSuper.Duflo.gl11 k`: the Lie superalgebra.
* `gl11_supertrace`: the supertrace of an endomorphism in these coordinates.
-/

namespace LieSuper

namespace Duflo

variable (k : Type*) [Field k]

/-- The bracket of `gl(1|1)` in the coordinates `E`, `N`, `ψ⁺`, `ψ⁻`. -/
def gl11Bracket : (Fin 4 → k) →ₗ[k] (Fin 4 → k) →ₗ[k] (Fin 4 → k) :=
  LinearMap.mk₂ k
    (fun x y => ![x 2 * y 3 + x 3 * y 2, 0, x 1 * y 2 - x 2 * y 1, x 3 * y 1 - x 1 * y 3])
    (fun x x' y => by
      ext a; fin_cases a <;> simp <;> ring)
    (fun c x y => by
      ext a; fin_cases a <;> simp <;> ring)
    (fun x y y' => by
      ext a; fin_cases a <;> simp <;> ring)
    (fun c x y => by
      ext a; fin_cases a <;> simp <;> ring)

/-- The even part of `gl(1|1)`: the vectors without `ψ⁺` and `ψ⁻` component. -/
def gl11Even : Submodule k (Fin 4 → k) where
  carrier := {x | x 2 = 0 ∧ x 3 = 0}
  add_mem' := by
    rintro x y ⟨hx2, hx3⟩ ⟨hy2, hy3⟩
    exact ⟨by simp [hx2, hy2], by simp [hx3, hy3]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨hx2, hx3⟩
    exact ⟨by simp [hx2], by simp [hx3]⟩

/-- The odd part of `gl(1|1)`: the vectors without `E` and `N` component. -/
def gl11Odd : Submodule k (Fin 4 → k) where
  carrier := {x | x 0 = 0 ∧ x 1 = 0}
  add_mem' := by
    rintro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    exact ⟨by simp [hx0, hy0], by simp [hx1, hy1]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨hx0, hx1⟩
    exact ⟨by simp [hx0], by simp [hx1]⟩

variable {k}

/-- A vector is even if and only if its `ψ⁺` and `ψ⁻` components vanish. -/
theorem mem_gl11Even {x : Fin 4 → k} : x ∈ gl11Even k ↔ x 2 = 0 ∧ x 3 = 0 :=
  Iff.rfl

/-- A vector is odd if and only if its `E` and `N` components vanish. -/
theorem mem_gl11Odd {x : Fin 4 → k} : x ∈ gl11Odd k ↔ x 0 = 0 ∧ x 1 = 0 :=
  Iff.rfl

variable (k)

/-- The even and the odd part of `gl(1|1)` are complementary. -/
theorem isCompl_gl11Even_gl11Odd : IsCompl (gl11Even k) (gl11Odd k) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨h2, h3⟩ ⟨h0, h1⟩
    ext a
    fin_cases a <;> assumption
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = ![x 0, x 1, 0, 0] + ![0, 0, x 2, x 3] := by
      ext a
      fin_cases a <;> simp
    rw [hx]
    exact Submodule.add_mem_sup ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- The Lie superalgebra `gl(1|1)` over a field `k`, on the space `Fin 4 → k` with the
coordinates of a vector in the order `E`, `N`, `ψ⁺`, `ψ⁻`: the vectors `E`, `N` are even, the
vectors `ψ⁺`, `ψ⁻` are odd, and `[N, ψ⁺] = ψ⁺`, `[N, ψ⁻] = -ψ⁻`, `[ψ⁺, ψ⁻] = E`, with `E`
central and `[ψ⁺, ψ⁺] = [ψ⁻, ψ⁻] = 0`. -/
def gl11 : LieSuperalgebraB k (Fin 4 → k) where
  part := fun i => if i = 0 then gl11Even k else gl11Odd k
  isCompl := by
    rw [if_pos rfl, if_neg (by decide)]
    exact isCompl_gl11Even_gl11Odd k
  bracket := gl11Bracket k
  bracket_mem := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      simp only [if_pos, if_neg, show (1 : ZMod 2) ≠ 0 by decide, not_false_eq_true,
        show ((1 : ZMod 2) + 1) = 0 by decide, add_zero, zero_add, mem_gl11Even, mem_gl11Odd]
        at hx hy ⊢ <;>
      obtain ⟨hx1, hx2⟩ := hx <;> obtain ⟨hy1, hy2⟩ := hy <;>
      simp [gl11Bracket, hx1, hx2, hy1, hy2]
  bracket_skew := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      simp only [if_pos, if_neg, show (1 : ZMod 2) ≠ 0 by decide, not_false_eq_true,
        mem_gl11Even, mem_gl11Odd] at hx hy <;>
      obtain ⟨hx1, hx2⟩ := hx <;> obtain ⟨hy1, hy2⟩ := hy <;>
      ext a <;> fin_cases a <;>
      simp [gl11Bracket, hx1, hx2, hy1, hy2, ZMod.val_one] <;> ring
  jacobi := by
    intro i j l x y z hx hy hz
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one l with rfl | rfl <;>
      simp only [if_pos, if_neg, show (1 : ZMod 2) ≠ 0 by decide, not_false_eq_true,
        mem_gl11Even, mem_gl11Odd] at hx hy hz <;>
      obtain ⟨hx1, hx2⟩ := hx <;> obtain ⟨hy1, hy2⟩ := hy <;> obtain ⟨hz1, hz2⟩ := hz <;>
      ext a <;> fin_cases a <;>
      simp [gl11Bracket, hx1, hx2, hy1, hy2, hz1, hz2, ZMod.val_one] <;> ring

variable {k}

/-- The bracket of `gl(1|1)` in coordinates. -/
theorem gl11_bracket_apply (x y : Fin 4 → k) :
    (gl11 k).bracket x y =
      ![x 2 * y 3 + x 3 * y 2, 0, x 1 * y 2 - x 2 * y 1, x 3 * y 1 - x 1 * y 3] :=
  rfl

/-- The even elements of `gl(1|1)` are the vectors without `ψ⁺` and `ψ⁻` component. -/
theorem mem_gl11_part_zero {x : Fin 4 → k} : x ∈ (gl11 k).part 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  change x ∈ (if (0 : ZMod 2) = 0 then gl11Even k else gl11Odd k) ↔ _
  rw [if_pos rfl]
  rfl

/-- The odd elements of `gl(1|1)` are the vectors without `E` and `N` component. -/
theorem mem_gl11_part_one {x : Fin 4 → k} : x ∈ (gl11 k).part 1 ↔ x 0 = 0 ∧ x 1 = 0 := by
  change x ∈ (if (1 : ZMod 2) = 0 then gl11Even k else gl11Odd k) ↔ _
  rw [if_neg (by decide)]
  rfl

variable (k)

/-- The central even basis vector `E` of `gl(1|1)`. -/
def gl11E : Fin 4 → k := ![1, 0, 0, 0]

/-- The even basis vector `N` of `gl(1|1)`. -/
def gl11N : Fin 4 → k := ![0, 1, 0, 0]

/-- The odd basis vector `ψ⁺` of `gl(1|1)`. -/
def gl11P : Fin 4 → k := ![0, 0, 1, 0]

/-- The odd basis vector `ψ⁻` of `gl(1|1)`. -/
def gl11Q : Fin 4 → k := ![0, 0, 0, 1]

/-- The vector `E` is even. -/
theorem gl11E_mem : gl11E k ∈ (gl11 k).part 0 :=
  mem_gl11_part_zero.2 ⟨rfl, rfl⟩

/-- The vector `N` is even. -/
theorem gl11N_mem : gl11N k ∈ (gl11 k).part 0 :=
  mem_gl11_part_zero.2 ⟨rfl, rfl⟩

/-- The vector `ψ⁺` is odd. -/
theorem gl11P_mem : gl11P k ∈ (gl11 k).part 1 :=
  mem_gl11_part_one.2 ⟨rfl, rfl⟩

/-- The vector `ψ⁻` is odd. -/
theorem gl11Q_mem : gl11Q k ∈ (gl11 k).part 1 :=
  mem_gl11_part_one.2 ⟨rfl, rfl⟩

variable {k}

/-- A vector of `gl(1|1)` in terms of the basis `E`, `N`, `ψ⁺`, `ψ⁻`. -/
theorem gl11_eq_sum (x : Fin 4 → k) :
    x = x 0 • gl11E k + x 1 • gl11N k + x 2 • gl11P k + x 3 • gl11Q k := by
  ext a
  fin_cases a <;> simp [gl11E, gl11N, gl11P, gl11Q]

/-- The supertrace of an endomorphism of `gl(1|1)`: the sum of the diagonal entries at `E` and
`N` minus the sum of the diagonal entries at `ψ⁺` and `ψ⁻`. -/
theorem gl11_supertrace (X : Module.End k (Fin 4 → k)) :
    (gl11 k).supertrace X =
      X (gl11E k) 0 + X (gl11N k) 1 - X (gl11P k) 2 - X (gl11Q k) 3 := by
  have hb : ∀ a : Fin 4, Pi.basisFun k (Fin 4) a ∈ (gl11 k).part (![0, 0, 1, 1] a) := by
    intro a
    fin_cases a
    · exact mem_gl11_part_zero.2 ⟨by simp, by simp⟩
    · exact mem_gl11_part_zero.2 ⟨by simp, by simp⟩
    · exact mem_gl11_part_one.2 ⟨by simp, by simp⟩
    · exact mem_gl11_part_one.2 ⟨by simp, by simp⟩
  have hE : gl11E k = Pi.single 0 1 := by ext a; fin_cases a <;> simp [gl11E]
  have hN : gl11N k = Pi.single 1 1 := by ext a; fin_cases a <;> simp [gl11N]
  have hP : gl11P k = Pi.single 2 1 := by ext a; fin_cases a <;> simp [gl11P]
  have hQ : gl11Q k = Pi.single 3 1 := by ext a; fin_cases a <;> simp [gl11Q]
  rw [LieSuper.supertrace_eq_matrix_supertrace (gl11 k).part (gl11 k).isCompl
    (Pi.basisFun k (Fin 4)) ![0, 0, 1, 1] hb, Matrix.supertrace_apply, Fin.sum_univ_four, hE, hN,
    hP, hQ]
  simp [ZMod.val_one]
  ring

end Duflo

end LieSuper
