/-
Idempotents of the vertices at one level of a tower, and their branching to the next level.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CornerRule
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.GenStep

/-!
# Idempotents of one level of a tower along a walk rule

The induction behind the corner rule of a generated nondegenerate tower carries two consecutive
levels: an idempotent for each vertex of a level, with the trace and the generating function of
the vertex, and the branching from a level to the next one.

## Main definitions

* `TubaWenzl.Tower.Corners`: the idempotents of one level.
* `TubaWenzl.Tower.Branching`: the branching between two levels.
-/

open Filter

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)]

namespace Tower

/-- An idempotent for each vertex of the level `n`, with a line as its corner, unlinked to the
others, generating the level as an ideal, with the weight of the vertex as its trace and on which
the expectation of the resolvent of `jm n` acts by the generating function of the vertex. -/
structure Corners (T : Tower P A) (Γ : WalkRule P) (n : ℕ) where
  /-- The idempotent of a vertex. -/
  unit : Γ.V → A n
  mul_self : ∀ {a}, Γ.AtLevel n a → unit a * unit a = unit a
  /-- The corner of an idempotent is a line. -/
  corner : ∀ {a}, Γ.AtLevel n a → ∀ c, ∃ l : k, unit a * c * unit a = l • unit a
  /-- Different vertices are not linked. -/
  corner_ne : ∀ {a b}, Γ.AtLevel n a → Γ.AtLevel n b → a ≠ b → ∀ c, unit a * c * unit b = 0
  /-- The idempotents generate the unit ideal. -/
  one_mem : (1 : A n) ∈ Submodule.span k
    {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * unit a * z}
  /-- The trace of an idempotent is the weight of the vertex. -/
  trace_unit : ∀ {a}, Γ.AtLevel n a → T.trace n (unit a) = algebraMap k (A 0) (Γ.D a)
  /-- The expectation of the resolvent acts by the generating function. -/
  cond_gen : ∀ {a}, Γ.AtLevel n a → ∀ᶠ u : k in cofinite, ∀ R : A (n + 1),
    R * (u • 1 - T.jm n) = 1 → (u • 1 - T.jm n) * R = 1 →
      T.cond n R * unit a = Γ.gen a u • unit a

/-- One more strand splits the idempotent of a vertex into those of its neighbours. -/
structure Branching {T : Tower P A} {Γ : WalkRule P} {n : ℕ} (C : T.Corners Γ n)
    (C' : T.Corners Γ (n + 1)) where
  /-- The element from the next level. -/
  u : Γ.V → Γ.V → A (n + 1)
  /-- The element to the next level. -/
  v : Γ.V → Γ.V → A (n + 1)
  v_mul_u : ∀ {a b}, Γ.AtLevel n a → b ∈ Γ.nbr a → v a b * u a b = C'.unit b
  incl_mul_u : ∀ {a b}, Γ.AtLevel n a → b ∈ Γ.nbr a → T.incl n (C.unit a) * u a b = u a b
  u_mul_unit : ∀ {a b}, Γ.AtLevel n a → b ∈ Γ.nbr a → u a b * C'.unit b = u a b
  unit_mul_v : ∀ {a b}, Γ.AtLevel n a → b ∈ Γ.nbr a → C'.unit b * v a b = v a b
  v_mul_incl : ∀ {a b}, Γ.AtLevel n a → b ∈ Γ.nbr a → v a b * T.incl n (C.unit a) = v a b
  jm_mul_u : ∀ {a b}, Γ.AtLevel n a → b ∈ Γ.nbr a → T.jm n * u a b = Γ.val a b • u a b
  v_mul_jm : ∀ {a b}, Γ.AtLevel n a → b ∈ Γ.nbr a → v a b * T.jm n = Γ.val a b • v a b
  sum_mul : ∀ {a}, Γ.AtLevel n a → ∑ b ∈ Γ.nbr a, u a b * v a b = T.incl n (C.unit a)

namespace Corners

variable {T : Tower P A} {Γ : WalkRule P} {n : ℕ} (C : T.Corners Γ n)

/-- An idempotent of a vertex is not zero. -/
theorem unit_ne_zero (hnd : T.IsNondegenerate) {a : Γ.V} (h : Γ.AtLevel n a) :
    C.unit a ≠ 0 := fun e => by
  have e' := C.trace_unit h
  rw [e, map_zero, eq_comm, map_eq_zero_iff _ hnd.1.injective] at e'
  exact Γ.D_ne a e'

/-- An element of the corner of a vertex, by its trace. -/
theorem eq_smul_of_trace (hnd : T.IsNondegenerate) {a : Γ.V} (h : Γ.AtLevel n a) {x : A n}
    (hx : C.unit a * x * C.unit a = x) {t : k}
    (ht : T.trace n x = algebraMap k (A 0) t) : x = (t / Γ.D a) • C.unit a := by
  obtain ⟨l, hl⟩ := C.corner h x
  rw [hx] at hl
  rw [hl, map_smul, C.trace_unit h, Algebra.smul_def, ← map_mul] at ht
  rw [hl, eq_div_iff (Γ.D_ne a) |>.2 (hnd.1.injective ht)]

end Corners

namespace Branching

variable {T : Tower P A} {Γ : WalkRule P} {n : ℕ} {C : T.Corners Γ n}
  {C' : T.Corners Γ (n + 1)} (B : Branching C C')

/-- An element under a vertex on the right and under a vertex one level up on the left. -/
theorem exists_eq_smul_u {ν a : Γ.V} (hν : Γ.AtLevel n ν) (ha : Γ.AtLevel (n + 1) a)
    (w : A (n + 1)) :
    (a ∈ Γ.nbr ν → ∃ l : k, T.incl n (C.unit ν) * w * C'.unit a = l • B.u ν a) ∧
      (a ∉ Γ.nbr ν → T.incl n (C.unit ν) * w * C'.unit a = 0) := by
  have e : T.incl n (C.unit ν) * w * C'.unit a =
      ∑ b ∈ Γ.nbr ν, B.u ν b * (C'.unit b * (B.v ν b * w) * C'.unit a) := by
    rw [← B.sum_mul hν, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    nth_rw 1 [← B.unit_mul_v hν hb]
    simp only [mul_assoc]
  constructor
  · intro hb
    obtain ⟨l, hl⟩ := C'.corner ha (B.v ν a * w)
    refine ⟨l, ?_⟩
    rw [e, Finset.sum_eq_single_of_mem a hb fun b hb' hne => by
      rw [C'.corner_ne (hν.succ hb') ha hne, mul_zero], hl, mul_smul_comm, B.u_mul_unit hν hb]
  · intro hb
    rw [e]
    refine Finset.sum_eq_zero fun b hb' => ?_
    rw [C'.corner_ne (hν.succ hb') ha fun e' : b = a => hb (e' ▸ hb'), mul_zero]

/-- The same on the other side. -/
theorem exists_eq_smul_v {ν a : Γ.V} (hν : Γ.AtLevel n ν) (ha : Γ.AtLevel (n + 1) a)
    (w : A (n + 1)) :
    (a ∈ Γ.nbr ν → ∃ l : k, C'.unit a * w * T.incl n (C.unit ν) = l • B.v ν a) ∧
      (a ∉ Γ.nbr ν → C'.unit a * w * T.incl n (C.unit ν) = 0) := by
  have e : C'.unit a * w * T.incl n (C.unit ν) =
      ∑ b ∈ Γ.nbr ν, (C'.unit a * (w * B.u ν b) * C'.unit b) * B.v ν b := by
    rw [← B.sum_mul hν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    nth_rw 1 [← B.u_mul_unit hν hb]
    simp only [mul_assoc]
  constructor
  · intro hb
    obtain ⟨l, hl⟩ := C'.corner ha (w * B.u ν a)
    refine ⟨l, ?_⟩
    rw [e, Finset.sum_eq_single_of_mem a hb fun b hb' hne => by
      rw [C'.corner_ne ha (hν.succ hb') hne.symm, zero_mul], hl, smul_mul_assoc,
      B.unit_mul_v hν hb]
  · intro hb
    rw [e]
    refine Finset.sum_eq_zero fun b hb' => ?_
    rw [C'.corner_ne ha (hν.succ hb') (fun e' : a = b => hb (e' ▸ hb')), zero_mul]

end Branching

end Tower

end TubaWenzl
