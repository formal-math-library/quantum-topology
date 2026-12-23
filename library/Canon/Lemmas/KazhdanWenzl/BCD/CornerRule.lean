/-
The simple summands of the levels of a tower with a walk rule, by one idempotent for each vertex.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.WalkRule
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Corners of a tower along a walk rule

Let `T` be a tower and `Γ` a walk rule with the same parameters. A corner rule chooses at each
level, for each vertex that occurs at the level, an idempotent with one-dimensional corner, no
two of which are linked, such that tensoring with one strand splits the idempotent of a vertex
into those of its neighbours, each once and with the eigenvalue of the step, and such that a cup
over a cap carries the idempotent of a vertex two levels up to the one of the same vertex.

* `TubaWenzl.WalkRule.AtLevel`: the vertices that occur at a level.
* `TubaWenzl.Tower.CornerRule`: the corner rules.
* `TubaWenzl.Tower.CornerRule.one_mem_span`: the idempotents of a level generate its unit ideal.
-/

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k}

namespace WalkRule

variable (Γ : WalkRule P)

/-- A vertex occurs at the level `n`: its degree is at most `n` and has the parity of `n`. -/
def AtLevel (n : ℕ) (a : Γ.V) : Prop :=
  Γ.deg a ≤ n ∧ Γ.deg a % 2 = n % 2

variable {Γ}

/-- A vertex occurs at its degree. -/
theorem atLevel_deg (a : Γ.V) : Γ.AtLevel (Γ.deg a) a :=
  ⟨le_rfl, rfl⟩

/-- The root occurs at the bottom level. -/
theorem atLevel_root : Γ.AtLevel 0 Γ.root := by
  simp [AtLevel, Γ.deg_root]

/-- Only the root occurs at the bottom level. -/
theorem AtLevel.eq_root {a : Γ.V} (h : Γ.AtLevel 0 a) : a = Γ.root :=
  Γ.eq_root_of_deg (Nat.le_zero.1 h.1)

/-- A vertex occurs again two levels up. -/
theorem AtLevel.add_two {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) : Γ.AtLevel (n + 2) a :=
  ⟨by have := h.1; omega, by have := h.2; omega⟩

/-- A neighbour of a vertex of a level occurs at the next level. -/
theorem AtLevel.succ {n : ℕ} {a b : Γ.V} (h : Γ.AtLevel n a) (hb : b ∈ Γ.nbr a) :
    Γ.AtLevel (n + 1) b := by
  obtain ⟨h1, h2⟩ := h
  rcases Γ.deg_nbr hb with h' | h' <;> exact ⟨by omega, by omega⟩

end WalkRule

variable {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra k (A n)]

namespace Tower

/-- An idempotent for each vertex at each level where it occurs, with the corners, the
branching and the return by a cup over a cap of the simple summands of a tower that follows the
walk rule. -/
structure CornerRule (T : Tower P A) (Γ : WalkRule P) where
  /-- The idempotent of a vertex at a level. -/
  unit : ∀ n, Γ.V → A n
  mul_self : ∀ {n a}, Γ.AtLevel n a → unit n a * unit n a = unit n a
  ne_zero : ∀ {n a}, Γ.AtLevel n a → unit n a ≠ 0
  /-- The corner of an idempotent is a line. -/
  corner : ∀ {n a}, Γ.AtLevel n a → ∀ c, ∃ l : k, unit n a * c * unit n a = l • unit n a
  /-- The idempotents of different vertices are not linked. -/
  corner_ne : ∀ {n a b}, Γ.AtLevel n a → Γ.AtLevel n b → a ≠ b →
    ∀ c, unit n a * c * unit n b = 0
  unit_root : unit 0 Γ.root = 1
  /-- One more strand splits an idempotent into those of the neighbours. -/
  step : ∀ {n a}, Γ.AtLevel n a → ∃ u v : Γ.V → A (n + 1),
    (∀ b ∈ Γ.nbr a, v b * u b = unit (n + 1) b ∧ T.incl n (unit n a) * u b = u b ∧
        unit (n + 1) b * v b = v b ∧ T.jm n * u b = Γ.val a b • u b) ∧
      ∑ b ∈ Γ.nbr a, u b * v b = T.incl n (unit n a)
  /-- Below a cup over a cap the vertex is the same two levels up. -/
  back : ∀ {n a}, Γ.AtLevel n a → ∃ u v : A (n + 2), v * u = unit (n + 2) a ∧
    u * v = P.d⁻¹ • (T.e n * T.incl (n + 1) (T.incl n (unit n a)))

namespace CornerRule

variable {T : Tower P A} {Γ : WalkRule P} (K : T.CornerRule Γ)

/-- The idempotents of a level generate it as an ideal. -/
theorem one_mem_span (n : ℕ) :
    (1 : A n) ∈ Submodule.span k
      {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * K.unit n a * z} := by
  induction n with
  | zero =>
    exact Submodule.subset_span
      ⟨Γ.root, WalkRule.atLevel_root, 1, 1, by rw [K.unit_root, one_mul, one_mul]⟩
  | succ n ih =>
    have h := Submodule.mem_map_of_mem (f := (T.incl n).toLinearMap) ih
    rw [AlgHom.toLinearMap_apply, map_one, Submodule.map_span] at h
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨_, ⟨a, ha, y, z, rfl⟩, rfl⟩
    obtain ⟨u, v, huv, hsum⟩ := K.step ha
    simp only [AlgHom.toLinearMap_apply, map_mul, ← hsum, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun b hb => Submodule.subset_span ?_
    refine ⟨b, ha.succ hb, T.incl n y * u b, v b * T.incl n z, ?_⟩
    conv_lhs => rw [← (huv b hb).2.2.1]
    simp only [mul_assoc]

end CornerRule

end Tower

end TubaWenzl
