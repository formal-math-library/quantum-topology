import Canon.Lemmas.Hecke.PermBraid
import Canon.Skein.Hecke.MarkovTrace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The Young quasi-idempotent of the hook `(2, 1, 1)`

The product `F G` of the row symmetriser and the column antisymmetriser of the hook with rows of
two, one and one cells, in the Hecke algebra on four strands, squares to the quantum hook number
`[4][2]` times itself (`youngQuasiIdempotent_hook211_mul_self`), and it is not zero where
`[2] ≠ 0` (`youngQuasiIdempotent_hook211_ne_zero`).

* `hook_mul_self` is the law in any algebra with three generators `s`, `t`, `u` that satisfy the
  braid relations and a quadratic relation with the roots `l` and `m`: the element
  `(s − l) · t u A (t u)⁻¹`, where `A` is the antisymmetriser of `s` and `t`, squares to
  `(m − l)² (m² + l²)` times itself.  The proof goes through the antisymmetriser on all four
  strands, on which the symmetriser `s − l` vanishes.
* `youngRowSymmetrizer_hook211`, `youngColumnAntisymmetrizer_hook211` and `hookNumber_hook211`
  evaluate the three parts of the Young idempotent at the hook: the column reading lists the
  points `0, 2, 3, 1`, its positive braid is `σ₂ σ₃`, and the hook lengths are `4, 1, 2, 1`.
* `rep` is the representation of the Hecke algebra given by units of an algebra that satisfy the
  relations; `matS`, `matT`, `matU` are the generators on the module of dimension four induced
  from the character `l` of the first two generators, on which the hook element is seen not to
  vanish (`hook_mul_mul`).
-/

open Finset YoungDiagram

namespace HeckeAlgebra.Hook211

section Abstract

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {l m : k} {s t u : A}

/-- The antisymmetriser on three strands, up to a scalar: for generators `s`, `t` whose quadratic
relation has the roots `l` and `m` it is `m³ − m² (s + t) + m (s t + t s) − s t s`, on which `s`
and `t` act by `l` from either side. -/
def anti3 (m : k) (s t : A) : A :=
  m ^ 3 • (1 : A) - m ^ 2 • s - m ^ 2 • t + m • (s * t) + m • (t * s) - s * (t * s)

/-- The generators `s` and `t` act by `l` on the antisymmetriser of three strands, from the left
and from the right. -/
theorem mul_anti3 (hs : s * s = (l + m) • s - (l * m) • 1)
    (ht : t * t = (l + m) • t - (l * m) • 1) (hst : t * (s * t) = s * (t * s)) :
    (s * anti3 m s t = l • anti3 m s t ∧ t * anti3 m s t = l • anti3 m s t) ∧
      anti3 m s t * s = l • anti3 m s t ∧ anti3 m s t * t = l • anti3 m s t := by
  have hs' : ∀ z, s * (s * z) = (l + m) • (s * z) - (l * m) • z := fun z => by
    rw [← mul_assoc, hs, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have ht' : ∀ z, t * (t * z) = (l + m) • (t * z) - (l * m) • z := fun z => by
    rw [← mul_assoc, ht, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hst' : ∀ z, t * (s * (t * z)) = s * (t * (s * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc t, hst, mul_assoc, mul_assoc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  · simp only [anti3, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      one_mul, mul_assoc, smul_add, smul_sub, smul_smul, hs, ht, hst, hs', ht', hst']
    module

/-- An element on which `s` and `t` act by `l` from the right is multiplied by
`(m − l) (m² − m l + l²)` by the antisymmetriser of three strands. -/
theorem mul_anti3_of_mul {Z : A} (hZs : Z * s = l • Z) (hZt : Z * t = l • Z) :
    Z * anti3 m s t = ((m - l) * (m ^ 2 - m * l + l ^ 2)) • Z := by
  have hZs' : ∀ z, Z * (s * z) = l • (Z * z) := fun z => by
    rw [← mul_assoc, hZs, smul_mul_assoc]
  have hZt' : ∀ z, Z * (t * z) = l • (Z * z) := fun z => by
    rw [← mul_assoc, hZt, smul_mul_assoc]
  simp only [anti3, mul_add, mul_sub, mul_smul_comm, mul_one, smul_smul, hZs, hZt, hZs', hZt']
  module

/-- The antisymmetriser on four strands from the one on three: if `s` and `t` act by `l` on `Z`
from the left, then `s`, `t` and `u` act by `l` on `(m³ − m² u + m t u − s t u) Z`. -/
theorem mul_coset_mul {Z : A} (hs : s * s = (l + m) • s - (l * m) • 1)
    (ht : t * t = (l + m) • t - (l * m) • 1) (hu : u * u = (l + m) • u - (l * m) • 1)
    (hst : t * (s * t) = s * (t * s)) (htu : u * (t * u) = t * (u * t)) (hsu : u * s = s * u)
    (hsZ : s * Z = l • Z) (htZ : t * Z = l • Z) :
    s * ((m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z) =
        l • ((m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z) ∧
      t * ((m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z) =
        l • ((m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z) ∧
      u * ((m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z) =
        l • ((m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z) := by
  have hs' : ∀ z, s * (s * z) = (l + m) • (s * z) - (l * m) • z := fun z => by
    rw [← mul_assoc, hs, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have ht' : ∀ z, t * (t * z) = (l + m) • (t * z) - (l * m) • z := fun z => by
    rw [← mul_assoc, ht, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hu' : ∀ z, u * (u * z) = (l + m) • (u * z) - (l * m) • z := fun z => by
    rw [← mul_assoc, hu, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hst' : ∀ z, t * (s * (t * z)) = s * (t * (s * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc t, hst, mul_assoc, mul_assoc]
  have htu' : ∀ z, u * (t * (u * z)) = t * (u * (t * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc u, htu, mul_assoc, mul_assoc]
  have hsu' : ∀ z, u * (s * z) = s * (u * z) := fun z => by
    rw [← mul_assoc, hsu, mul_assoc]
  have hsuZ : s * (u * Z) = l • (u * Z) := by rw [← hsu', hsZ, mul_smul_comm]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_assoc, smul_add, smul_sub, smul_smul, hs', ht', hu', hst', htu', hsu', hsZ, htZ, hsuZ]
    module

/-- The antisymmetriser of three strands, the fourth generator and an element `Z` on which `s`
acts by `l`: the product is `(m − l) (m³ Z − (m³ − m² u + m t u − s t u) Z)`. -/
theorem anti3_mul_mul {Z : A} (hsu : u * s = s * u) (hsZ : s * Z = l • Z) :
    anti3 m s t * (u * Z) = (m - l) • (m ^ 3 • Z -
      (m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z) := by
  have hsuZ : s * (u * Z) = l • (u * Z) := by
    rw [← mul_assoc, ← hsu, mul_assoc, hsZ, mul_smul_comm]
  simp only [anti3, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc,
    smul_add, smul_sub, smul_smul, hsuZ]
  module

/-- Conjugation by `t u` carries `s` to the conjugate of `u` by `s t`. -/
theorem conj_braid (hst : t * (s * t) = s * (t * s)) (htu : u * (t * u) = t * (u * t))
    (hsu : u * s = s * u) : s * (t * u) * (s * t) = t * u * (s * t) * u := by
  have hst' : ∀ z, t * (s * (t * z)) = s * (t * (s * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc t, hst, mul_assoc, mul_assoc]
  have hsu' : ∀ z, u * (s * z) = s * (u * z) := fun z => by
    rw [← mul_assoc, hsu, mul_assoc]
  simp only [mul_assoc, hsu', htu, hst']

/-- The quasi-idempotent law of the hook with a row of two and a column of three cells, in any
algebra with generators `s`, `t`, `u` that satisfy the braid relations and the quadratic relation
with the roots `l ≠ 0` and `m`: the symmetriser `s − l` of the first two strands times the
antisymmetriser of three strands conjugated by `t u` squares to `(m − l)² (m² + l²)` times
itself. -/
theorem hook_mul_self (hl : l ≠ 0) (hs : s * s = (l + m) • s - (l * m) • 1)
    (ht : t * t = (l + m) • t - (l * m) • 1) (hu : u * u = (l + m) • u - (l * m) • 1)
    (hst : t * (s * t) = s * (t * s)) (htu : u * (t * u) = t * (u * t)) (hsu : u * s = s * u)
    {W Wi : A} (hW : W = t * u) (h2 : Wi * W = 1) :
    (s - l • 1) * (W * anti3 m s t * Wi) * ((s - l • 1) * (W * anti3 m s t * Wi)) =
      ((m - l) ^ 2 * (m ^ 2 + l ^ 2)) • ((s - l • 1) * (W * anti3 m s t * Wi)) := by
  obtain ⟨⟨hsZ, htZ⟩, hZs, hZt⟩ := mul_anti3 (m := m) hs ht hst
  have hZZ := mul_anti3_of_mul (m := m) hZs hZt
  obtain ⟨hsX, htX, huX⟩ := mul_coset_mul hs ht hu hst htu hsu hsZ htZ
  have hZuZ := anti3_mul_mul (t := t) (m := m) hsu hsZ
  generalize anti3 m s t = Z at *
  generalize (m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z = X at *
  have key : (l ^ 2) • (Wi * (s * (W * Z))) = s * (t * (u * Z)) :=
    calc (l ^ 2) • (Wi * (s * (W * Z))) = Wi * (s * (W * (s * (t * Z)))) := by
          rw [htZ, mul_smul_comm, hsZ, smul_smul, mul_smul_comm, mul_smul_comm, mul_smul_comm,
            pow_two]
      _ = Wi * (s * (t * u) * (s * t) * Z) := by rw [hW]; simp only [mul_assoc]
      _ = Wi * W * (s * (t * (u * Z))) := by
          rw [conj_braid hst htu hsu, hW]; simp only [mul_assoc]
      _ = s * (t * (u * Z)) := by rw [h2, one_mul]
  have key' : Wi * (s * (W * Z)) = (l ^ 2)⁻¹ • (s * (t * (u * Z))) := by
    rw [← key, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hl), one_smul]
  have mid : Z * (Wi * ((s - l • 1) * (W * Z))) =
      ((m - l) ^ 2 * (m ^ 2 + l ^ 2)) • Z - (m - l) • X := by
    have e1 : Z * (s * (t * (u * Z))) = (l ^ 2) • (Z * (u * Z)) := by
      rw [← mul_assoc, hZs, smul_mul_assoc, ← mul_assoc, hZt, smul_mul_assoc, smul_smul, pow_two]
    rw [sub_mul, mul_sub, mul_sub, key', mul_smul_comm, e1, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hl), one_smul, hZuZ, smul_mul_assoc, one_mul,
      mul_smul_comm, ← mul_assoc Wi, h2, one_mul, mul_smul_comm, hZZ]
    module
  have kill : (s - l • 1) * (W * X) = 0 := by
    rw [hW, mul_assoc, huX, mul_smul_comm, htX, smul_smul, mul_smul_comm, sub_mul, hsX,
      smul_mul_assoc, one_mul, sub_self, smul_zero]
  calc (s - l • 1) * (W * Z * Wi) * ((s - l • 1) * (W * Z * Wi))
      = (s - l • 1) * (W * (Z * (Wi * ((s - l • 1) * (W * Z))) * Wi)) := by
        simp only [mul_assoc]
    _ = ((m - l) ^ 2 * (m ^ 2 + l ^ 2)) • ((s - l • 1) * (W * Z * Wi)) -
          (m - l) • ((s - l • 1) * (W * X) * Wi) := by
        rw [mid]
        simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    _ = _ := by rw [kill, zero_mul, smul_zero, sub_zero]

/-- The hook element detects an element `Z` on which `s` and `t` act by `l`: the symmetriser
times the antisymmetriser conjugated to the right, applied to `u Z`, is `(m − l) m³` times
`(s − l) t u Z`. -/
theorem hook_mul_mul {Z : A} (hs : s * s = (l + m) • s - (l * m) • 1)
    (ht : t * t = (l + m) • t - (l * m) • 1) (hu : u * u = (l + m) • u - (l * m) • 1)
    (hst : t * (s * t) = s * (t * s)) (htu : u * (t * u) = t * (u * t)) (hsu : u * s = s * u)
    (hsZ : s * Z = l • Z) (htZ : t * Z = l • Z) :
    (s - l • 1) * (t * u * anti3 m s t) * (u * Z) =
      ((m - l) * m ^ 3) • ((s - l • 1) * (t * (u * Z))) := by
  obtain ⟨hsX, htX, huX⟩ := mul_coset_mul hs ht hu hst htu hsu hsZ htZ
  have hZuZ := anti3_mul_mul (t := t) (m := m) hsu hsZ
  generalize (m ^ 3 • (1 : A) - m ^ 2 • u + m • (t * u) - s * (t * u)) * Z = X at *
  have kill : (s - l • 1) * (t * (u * X)) = 0 := by
    rw [huX, mul_smul_comm, htX, smul_smul, mul_smul_comm, sub_mul, hsX, smul_mul_assoc, one_mul,
      sub_self, smul_zero]
  have e : (s - l • 1) * (t * u * (m ^ 3 • Z - X)) = m ^ 3 • ((s - l • 1) * (t * (u * Z))) := by
    rw [mul_sub, mul_sub, mul_assoc t u X, kill, sub_zero, mul_smul_comm, mul_smul_comm, mul_assoc]
  rw [mul_assoc, mul_assoc (t * u), hZuZ, mul_smul_comm, mul_smul_comm, e, smul_smul]

/-- An algebra homomorphism carries the antisymmetriser of three strands to the antisymmetriser
of the images. -/
theorem map_anti3 {B : Type*} [Ring B] [Algebra k B] (ρ : A →ₐ[k] B) (m : k) (s t : A) :
    ρ (anti3 m s t) = anti3 m (ρ s) (ρ t) := by
  simp only [anti3, map_sub, map_add, map_smul, map_mul, map_one]

/-- A root of a quadratic relation with invertible constant term is a unit. -/
def unitOfQuadratic (g : A) (hlm : l * m ≠ 0) (hg : g * g = (l + m) • g - (l * m) • 1) : Aˣ where
  val := g
  inv := (-(l * m))⁻¹ • (g - (l + m) • 1)
  val_inv := by
    rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, hg, sub_sub_cancel_left, ← neg_smul,
      smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hlm), one_smul]
  inv_val := by
    rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, hg, sub_sub_cancel_left, ← neg_smul,
      smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hlm), one_smul]

/-- The skein form `X g − X⁻¹ g⁻¹ = z` of a quadratic relation with the roots `l` and `m`, where
`X² = −(l m)⁻¹` and `z = X (l + m)`. -/
theorem unitOfQuadratic_rel (g : A) (hlm : l * m ≠ 0) (hg : g * g = (l + m) • g - (l * m) • 1)
    {X z : k} (h1 : X⁻¹ * (-(l * m))⁻¹ = X) (h2 : X * (l + m) = z) :
    X • (unitOfQuadratic g hlm hg : A) - X⁻¹ • ((unitOfQuadratic g hlm hg)⁻¹ : Aˣ) =
      algebraMap k A z := by
  show X • g - X⁻¹ • ((-(l * m))⁻¹ • (g - (l + m) • 1)) = _
  rw [smul_smul, h1, Algebra.algebraMap_eq_smul_one, ← h2]
  module

end Abstract

section Matrices

variable {k : Type*} [Field k] (l m : k)

/-- The first generator on the module induced from the character `l` of the first two
generators, in the basis `v, u v, t u v, s t u v`. -/
def matS : Matrix (Fin 4) (Fin 4) k :=
  !![l, 0, 0, 0; 0, l, 0, 0; 0, 0, 0, -(l * m); 0, 0, 1, l + m]

/-- The second generator on the induced module. -/
def matT : Matrix (Fin 4) (Fin 4) k :=
  !![l, 0, 0, 0; 0, 0, -(l * m), 0; 0, 1, l + m, 0; 0, 0, 0, l]

/-- The third generator on the induced module. -/
def matU : Matrix (Fin 4) (Fin 4) k :=
  !![0, -(l * m), 0, 0; 1, l + m, 0, 0; 0, 0, l, 0; 0, 0, 0, l]

/-- The projection to the generating vector `v` of the induced module. -/
def matZ : Matrix (Fin 4) (Fin 4) k :=
  !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem matS_mul_self : matS l m * matS l m = (l + m) • matS l m - (l * m) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem matT_mul_self : matT l m * matT l m = (l + m) • matT l m - (l * m) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matT, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem matU_mul_self : matU l m * matU l m = (l + m) • matU l m - (l * m) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matU, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem matT_matS_matT :
    matT l m * (matS l m * matT l m) = matS l m * (matT l m * matS l m) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [matS, matT, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem matU_matT_matU :
    matU l m * (matT l m * matU l m) = matT l m * (matU l m * matT l m) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [matU, matT, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem matU_matS : matU l m * matS l m = matS l m * matU l m := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [matS, matU, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem matS_matZ : matS l m * matZ = l • (matZ : Matrix (Fin 4) (Fin 4) k) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matS, matZ, Matrix.mul_apply, Fin.sum_univ_four]

theorem matT_matZ : matT l m * matZ = l • (matZ : Matrix (Fin 4) (Fin 4) k) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matT, matZ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The vector `(s − l) t u v = s t u v − l t u v` of the induced module is not zero: its last
coordinate is `1`. -/
theorem matS_sub_mul_apply :
    ((matS l m - l • 1) * (matT l m * (matU l m * matZ)) : Matrix (Fin 4) (Fin 4) k) 3 0 = 1 := by
  simp [matS, matT, matU, matZ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The three generators on the induced module, by their number. -/
def matGen (i : ℕ) : Matrix (Fin 4) (Fin 4) k :=
  if i = 0 then matS l m else if i = 1 then matT l m else matU l m

theorem matGen_mul_self (i : ℕ) :
    matGen l m i * matGen l m i = (l + m) • matGen l m i - (l * m) • 1 := by
  unfold matGen
  split_ifs
  exacts [matS_mul_self l m, matT_mul_self l m, matU_mul_self l m]

end Matrices

/-- The hook with rows of two, one and one cells. -/
def hook211 : YoungDiagram := ofRowLens [2, 1, 1] (by decide)

/-- The four cells of the hook `(2, 1, 1)`. -/
theorem hook211_cells : hook211.cells = {(0, 0), (0, 1), (1, 0), (2, 0)} := by decide

/-- The hook `(2, 1, 1)` has four cells. -/
theorem card_hook211 : hook211.cells.card = 4 := by rw [hook211_cells]; rfl

/-- Membership in the hook `(2, 1, 1)`. -/
theorem mem_hook211 (c : ℕ × ℕ) :
    c ∈ hook211 ↔ c ∈ ({(0, 0), (0, 1), (1, 0), (2, 0)} : Finset (ℕ × ℕ)) := by
  rw [← mem_cells, hook211_cells]

/-- A row of a Young diagram has length `j` when the cell `j` of the row is the first one
outside the diagram. -/
theorem rowLen_eq {μ : YoungDiagram} {i j : ℕ} (h1 : (i, j) ∉ μ) (h2 : ∀ j' < j, (i, j') ∈ μ) :
    μ.rowLen i = j :=
  le_antisymm (not_lt.1 fun h => h1 (mem_iff_lt_rowLen.2 h))
    (le_of_not_gt fun h => absurd (mem_iff_lt_rowLen.1 (h2 _ h)) (lt_irrefl _))

/-- A column of a Young diagram has length `i` when the cell `i` of the column is the first one
outside the diagram. -/
theorem colLen_eq {μ : YoungDiagram} {i j : ℕ} (h1 : (i, j) ∉ μ) (h2 : ∀ i' < i, (i', j) ∈ μ) :
    μ.colLen j = i :=
  le_antisymm (not_lt.1 fun h => h1 (mem_iff_lt_colLen.2 h))
    (le_of_not_gt fun h => absurd (mem_iff_lt_colLen.1 (h2 _ h)) (lt_irrefl _))

/-- The rows of the hook `(2, 1, 1)` have two, one and one cells. -/
theorem rowLen_hook211 :
    hook211.rowLen 0 = 2 ∧ hook211.rowLen 1 = 1 ∧ hook211.rowLen 2 = 1 := by
  refine ⟨rowLen_eq ?_ fun j hj => ?_, rowLen_eq ?_ fun j hj => ?_,
      rowLen_eq ?_ fun j hj => ?_⟩ <;>
    rw [mem_hook211] <;> first | decide | (interval_cases j <;> decide)

/-- The first two columns of the hook `(2, 1, 1)` have three cells and one cell. -/
theorem colLen_hook211 : hook211.colLen 0 = 3 ∧ hook211.colLen 1 = 1 := by
  refine ⟨colLen_eq ?_ fun j hj => ?_, colLen_eq ?_ fun j hj => ?_⟩ <;>
    rw [mem_hook211] <;> first | decide | (interval_cases j <;> decide)

/-- The cells of the hook `(2, 1, 1)` in row reading order. -/
def cellAt : Fin 4 → ℕ × ℕ := ![(0, 0), (0, 1), (1, 0), (2, 0)]

/-- The row reading of the hook `(2, 1, 1)` lists the cells `(0,0), (0,1), (1,0), (2,0)`. -/
theorem readingCell_hook211 (a : Fin hook211.cells.card) :
    readingCell hook211 a = cellAt (Fin.cast card_hook211 a) := by
  have hfs : ∀ a : Fin hook211.cells.card,
      toLex (cellAt (Fin.cast card_hook211 a)) ∈ hook211.cells.map toLex.toEmbedding := fun a =>
    Finset.mem_map_of_mem _ (by
      generalize Fin.cast card_hook211 a = b
      rw [hook211_cells]
      revert b
      decide)
  have hmono : StrictMono fun a : Fin hook211.cells.card =>
      toLex (cellAt (Fin.cast card_hook211 a)) :=
    (Fin.strictMono_iff_lt_succ.2 (by decide) : StrictMono fun b : Fin 4 => toLex (cellAt b)).comp
      (Fin.cast_strictMono card_hook211)
  have h := congrFun (Finset.orderEmbOfFin_unique (card_map _) hfs hmono) a
  rw [readingCell, Finset.coe_orderIsoOfFin_apply, ← h]
  rfl

/-- The permutations in the Young idempotent of the hook `(2, 1, 1)`, for any four points read
as its cells: the row group is `{1, (0 1)}`, the column reading is the permutation of the word
`σ₂ σ₃`, the column group read through it is the symmetric group of the points `0, 1, 2`, and
the words listed are of least length. -/
theorem perms_hook211 (n : ℕ) (hn : n = 4) (rc : Fin n → ℕ × ℕ)
    (hrc : ∀ a, rc a = cellAt (Fin.cast hn a)) (i j l : Fin (n - 1)) (hi : i.1 = 0)
    (hj : j.1 = 1) (hl : l.1 = 2) :
    (univ.filter fun π : Equiv.Perm (Fin n) => ∀ a, (rc (π a)).1 = (rc a).1) =
        ([[], [i]].map wordPerm).toFinset ∧
      Tuple.sort (fun a => toLex (rc a).swap) = wordPerm [j, l] ∧
      (univ.filter fun π : Equiv.Perm (Fin n) =>
          ∀ c, (rc (wordPerm [j, l] (π c))).2 = (rc (wordPerm [j, l] c)).2) =
        ([[], [i], [j], [i, j], [j, i], [i, j, i]].map wordPerm).toFinset ∧
      ([[], [i], [j], [i, j], [j, i], [i, j, i]].map (wordPerm (n := n))).Nodup ∧
      ∀ w ∈ [[], [i], [j], [i, j], [j, i], [i, j, i], [j, l]],
        Garside.Perm.invCount (wordPerm w) = w.length := by
  subst hn
  obtain rfl : rc = cellAt := funext fun a => by rw [hrc a]; rfl
  obtain rfl : i = ⟨0, by decide⟩ := Fin.ext hi
  obtain rfl : j = ⟨1, by decide⟩ := Fin.ext hj
  obtain rfl : l = ⟨2, by decide⟩ := Fin.ext hl
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  exact (Tuple.eq_sort_iff.2 ⟨Fin.monotone_iff_le_succ.2 (by decide), by decide⟩).symm

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- The quantum hook number of the hook `(2, 1, 1)` is `[4][2]`: the hook lengths of its cells
are `4, 1, 2, 1`. -/
theorem hookNumber_hook211 :
    hookNumber x N hook211 = quantumInt x N 4 * quantumInt x N 2 := by
  obtain ⟨r0, r1, r2⟩ := rowLen_hook211
  obtain ⟨c0, c1⟩ := colLen_hook211
  rw [hookNumber, hook211_cells, prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  simp [r0, r1, r2, c0, c1, quantumInt]

/-- For the hook `(2, 1, 1)`, `F = x^(-N) (1 + x^(N+1) σ₁)`: the symmetriser of the first row on
the points `0` and `1`; the other rows have one cell. -/
theorem youngRowSymmetrizer_hook211 (i : Fin (hook211.cells.card - 1)) (hi : i.1 = 0) :
    youngRowSymmetrizer x N hook211 =
      ((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N _ i) := by
  have hc := card_hook211
  obtain ⟨hrow, -, -, hnd, hred⟩ := perms_hook211 _ hc (readingCell hook211) readingCell_hook211
    i ⟨1, by omega⟩ ⟨2, by omega⟩ hi rfl rfl
  obtain ⟨r0, r1, r2⟩ := rowLen_hook211
  obtain ⟨c0, -⟩ := colLen_hook211
  rw [youngRowSymmetrizer, hrow]
  simp only [pow_mul]
  rw [sum_wordPerm x N _
    (hnd.sublist ((List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).map _))
    fun w hw => hred w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto)]
  simp [c0, r0, r1, r2, Finset.sum_range_succ]

/-- For the hook `(2, 1, 1)`, `G = σ₂ σ₃ · x^(3N) Σ_π (−x^(1−N))^ℓ(π) T_π · (σ₂ σ₃)⁻¹`, the sum
over the six permutations of the points `0, 1, 2`: the column reading lists the points
`0, 2, 3, 1`, its positive braid is `σ₂ σ₃`, and the first column has three cells. -/
theorem youngColumnAntisymmetrizer_hook211 (i j l : Fin (hook211.cells.card - 1)) (hi : i.1 = 0)
    (hj : j.1 = 1) (hl : l.1 = 2) :
    youngColumnAntisymmetrizer x N hook211 =
      generator x N _ j * generator x N _ l *
        ((x : k) ^ (N * 3) • (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N _ i +
          (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N _ j +
          (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ 2 • (generator x N _ i * generator x N _ j) +
          (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ 2 • (generator x N _ j * generator x N _ i) +
          (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ 3 •
            (generator x N _ i * (generator x N _ j * generator x N _ i)))) *
        Ring.inverse (generator x N _ j * generator x N _ l) := by
  have hc := card_hook211
  obtain ⟨-, hσ, hcol, hnd, hred⟩ := perms_hook211 _ hc (readingCell hook211) readingCell_hook211
    i j l hi hj hl
  obtain ⟨r0, -, -⟩ := rowLen_hook211
  obtain ⟨c0, c1⟩ := colLen_hook211
  have hσ' : columnReading hook211 = wordPerm [j, l] := hσ
  have hW : permBraid x N _ (wordPerm [j, l]) = generator x N _ j * generator x N _ l := by
    rw [permBraid_eq_prod x N rfl (by rw [permLength_eq_invCount, hred _ (by simp)])]
    simp
  rw [youngColumnAntisymmetrizer, hσ', hcol, sum_wordPerm x N _ hnd fun w hw => hred w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto), hW]
  simp [c0, c1, r0, Finset.sum_range_succ, add_assoc]

/-- `[4] = x^(3N) + x^N + x^(-N) + x^(-3N)`. -/
theorem quantumInt_four : quantumInt x N 4 =
    ((x : k) ^ N) ^ 3 + (x : k) ^ N + ((x : k) ^ N)⁻¹ + (((x : k) ^ N) ^ 3)⁻¹ := by
  have h3 : (x : k) ^ ((N : ℤ) * 3) = ((x : k) ^ N) ^ 3 := by
    rw [zpow_mul, zpow_natCast, zpow_ofNat]
  simp [quantumInt, Finset.sum_range_succ, h3]

/-- `[2] = x^N + x^(-N)`. -/
theorem quantumInt_two : quantumInt x N 2 = (x : k) ^ N + ((x : k) ^ N)⁻¹ := by
  simp [quantumInt, Finset.sum_range_succ]

/-- The root `−x⁻¹ x^(-N)` of the quadratic relation of the generators, their eigenvalue on the
antisymmetrisers. -/
def rootL : k := -((x : k)⁻¹ * ((x : k) ^ N)⁻¹)

/-- The root `x⁻¹ x^N` of the quadratic relation of the generators, their eigenvalue on the
symmetrisers. -/
def rootM : k := (x : k)⁻¹ * (x : k) ^ N

theorem rootL_mul_rootM_ne_zero : rootL x N * rootM x N ≠ 0 :=
  mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (inv_ne_zero x.ne_zero)
    (inv_ne_zero (pow_ne_zero _ x.ne_zero)))) (mul_ne_zero (inv_ne_zero x.ne_zero)
      (pow_ne_zero _ x.ne_zero))

/-- The quadratic relation of the generators by its roots. -/
theorem generator_mul_self_roots {n : ℕ} (g : Fin (n - 1)) :
    generator x N n g * generator x N n g =
      (rootL x N + rootM x N) • generator x N n g - (rootL x N * rootM x N) • 1 := by
  have hX : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hX
  rw [generator_mul_self, Units.val_inv_eq_inv_val, rootL, rootM]
  match_scalars <;> field_simp
  ring

/-- The Young quasi-idempotent of the hook `(2, 1, 1)` by the roots `l`, `m` of the quadratic
relation: `F G = x⁴ (σ₁ − l) · σ₂ σ₃ A (σ₂ σ₃)⁻¹` with the antisymmetriser
`A = m³ − m² (σ₁ + σ₂) + m (σ₁ σ₂ + σ₂ σ₁) − σ₁ σ₂ σ₁` of the first three strands. -/
theorem youngQuasiIdempotent_hook211_eq (i j l : Fin (hook211.cells.card - 1)) (hi : i.1 = 0)
    (hj : j.1 = 1) (hl : l.1 = 2) :
    youngQuasiIdempotent x N hook211 = ((x : k) ^ 4) •
      ((generator x N _ i - rootL x N • 1) * (generator x N _ j * generator x N _ l *
        anti3 (rootM x N) (generator x N _ i) (generator x N _ j) *
          Ring.inverse (generator x N _ j * generator x N _ l))) := by
  have hX : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hX
  have hz : ((x ^ (1 - (N : ℤ)) : kˣ) : k) = (x : k) * ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ hX, zpow_one, zpow_natCast, div_eq_mul_inv]
  have hz' : ((x ^ (-(N : ℤ)) : kˣ) : k) = ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  rw [youngQuasiIdempotent, youngRowSymmetrizer_hook211 x N i hi,
    youngColumnAntisymmetrizer_hook211 x N i j l hi hj hl, hz, hz']
  have h1 : ((x : k) ^ N)⁻¹ • (1 + (x : k) ^ (N + 1) • generator x N _ i) =
      (x : k) • (generator x N _ i - rootL x N • 1) := by
    rw [pow_succ, rootL]
    match_scalars <;> field_simp
  have h2 : (x : k) ^ (N * 3) • (1 + (-((x : k) * ((x : k) ^ N)⁻¹)) • generator x N _ i +
        (-((x : k) * ((x : k) ^ N)⁻¹)) • generator x N _ j +
        (-((x : k) * ((x : k) ^ N)⁻¹)) ^ 2 • (generator x N _ i * generator x N _ j) +
        (-((x : k) * ((x : k) ^ N)⁻¹)) ^ 2 • (generator x N _ j * generator x N _ i) +
        (-((x : k) * ((x : k) ^ N)⁻¹)) ^ 3 •
          (generator x N _ i * (generator x N _ j * generator x N _ i))) =
      (x : k) ^ 3 • anti3 (rootM x N) (generator x N _ i) (generator x N _ j) := by
    rw [anti3, pow_mul, rootM]
    match_scalars <;> field_simp
  rw [h1, h2]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- The braid relations of the three generators of the Hecke algebra on four strands. -/
theorem generator_relations (i j l : Fin (hook211.cells.card - 1)) (hi : i.1 = 0) (hj : j.1 = 1)
    (hl : l.1 = 2) :
    generator x N _ j * (generator x N _ i * generator x N _ j) =
        generator x N _ i * (generator x N _ j * generator x N _ i) ∧
      generator x N _ l * (generator x N _ j * generator x N _ l) =
        generator x N _ j * (generator x N _ l * generator x N _ j) ∧
      generator x N _ l * generator x N _ i = generator x N _ i * generator x N _ l := by
  refine ⟨?_, ?_, ((BraidGroup.sigma_commute_of_lt i l (by omega)).map ofBraid).eq.symm⟩
  · rw [← mul_assoc, ← mul_assoc]
    exact (generator_braid x N i j (by omega)).symm
  · rw [← mul_assoc, ← mul_assoc]
    exact (generator_braid x N j l (by omega)).symm

/-- The source's law `ỹ² = [hl] ỹ` at the hook `(2, 1, 1)`: the product `F G` of the row
symmetriser and the column antisymmetriser squares to the quantum hook number `[4][2]` times
itself. -/
theorem youngQuasiIdempotent_hook211_mul_self :
    youngQuasiIdempotent x N hook211 * youngQuasiIdempotent x N hook211 =
      hookNumber x N hook211 • youngQuasiIdempotent x N hook211 := by
  have hc := card_hook211
  obtain ⟨i, hi⟩ : ∃ i : Fin (hook211.cells.card - 1), i.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (hook211.cells.card - 1), j.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin (hook211.cells.card - 1), l.1 = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hX : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hX
  obtain ⟨hst, htu, hsu⟩ := generator_relations x N i j l hi hj hl
  have hinv : Ring.inverse (generator x N _ j * generator x N _ l) *
      (generator x N _ j * generator x N _ l) = 1 :=
    Ring.inverse_mul_cancel _ ((isUnit_generator x N j).mul (isUnit_generator x N l))
  have key := hook_mul_self (left_ne_zero_of_mul (rootL_mul_rootM_ne_zero x N))
    (generator_mul_self_roots x N i) (generator_mul_self_roots x N j)
    (generator_mul_self_roots x N l) hst htu hsu rfl hinv
  rw [youngQuasiIdempotent_hook211_eq x N i j l hi hj hl, smul_mul_smul_comm, key,
    hookNumber_hook211, smul_smul, smul_smul, quantumInt_four, quantumInt_two, rootL, rootM]
  congr 1
  field_simp
  ring

/-- The homomorphism from the braid group to a group that sends the generators to elements
satisfying the far commutations and the braid relations. -/
noncomputable def braidRep {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (BraidGroup.lift_braidRelation_eq_one f hc hb)

theorem braidRep_sigma {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) : braidRep f hc hb (BraidGroup.sigma i) = f i :=
  PresentedGroup.toGroup.of _

/-- The representation of the Hecke algebra given by units of an algebra that satisfy the far
commutations, the braid relations and the relation `x g − x⁻¹ g⁻¹ = x ^ N − x ^ (-N)`. -/
noncomputable def rep {n : ℕ} {B : Type*} [Ring B] [Algebra k B] (f : Fin (n - 1) → Bˣ)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (hq : ∀ i, (x : k) • (f i : B) - (x : k)⁻¹ • ((f i)⁻¹ : Bˣ) =
      algebraMap k B ((x : k) ^ N - ((x : k) ^ N)⁻¹)) :
    SlNParam x N n →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k B (BraidGroup n)
    ((Units.coeHom B).comp (braidRep f hc hb)), by
      rintro _ _ ⟨i⟩
      rw [map_sub, map_smul, map_smul, AlgHom.commutes, MonoidAlgebra.lift_of,
        MonoidAlgebra.lift_of, MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv,
        braidRep_sigma, inv_inv, Units.val_inv_eq_inv_val]
      exact hq i⟩

/-- The representation sends the generators to the given units. -/
theorem rep_generator {n : ℕ} {B : Type*} [Ring B] [Algebra k B] (f : Fin (n - 1) → Bˣ)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (hq : ∀ i, (x : k) • (f i : B) - (x : k)⁻¹ • ((f i)⁻¹ : Bˣ) =
      algebraMap k B ((x : k) ^ N - ((x : k) ^ N)⁻¹)) (i : Fin (n - 1)) :
    rep x N f hc hb hq (generator x N n i) = f i := by
  show rep x N f hc hb hq (RingQuot.mkAlgHom k _ (MonoidAlgebra.single (BraidGroup.sigma i) 1)) = _
  refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans ?_
  rw [MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, braidRep_sigma]
  rfl

/-- The representation of dimension four of the Hecke algebra on four strands induced from the
character `σᵢ ↦ −x⁻¹ x^(-N)` of the first two generators: the three generators go to `matS`,
`matT` and `matU`. -/
theorem exists_rep_hook211 (i j l : Fin (hook211.cells.card - 1)) (hi : i.1 = 0) (hj : j.1 = 1)
    (hl : l.1 = 2) :
    ∃ ρ : SlNParam x N hook211.cells.card →ₐ[k] Matrix (Fin 4) (Fin 4) k,
      ρ (generator x N _ i) = matS (rootL x N) (rootM x N) ∧
      ρ (generator x N _ j) = matT (rootL x N) (rootM x N) ∧
      ρ (generator x N _ l) = matU (rootL x N) (rootM x N) := by
  have hc := card_hook211
  have hX : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hX
  have hlm := rootL_mul_rootM_ne_zero x N
  have hf : ∀ a b : Fin (hook211.cells.card - 1),
      unitOfQuadratic _ hlm (matGen_mul_self (rootL x N) (rootM x N) a.1) *
        unitOfQuadratic _ hlm (matGen_mul_self (rootL x N) (rootM x N) b.1) =
      unitOfQuadratic _ hlm (matGen_mul_self (rootL x N) (rootM x N) b.1) *
        unitOfQuadratic _ hlm (matGen_mul_self (rootL x N) (rootM x N) a.1) ↔
      matGen (rootL x N) (rootM x N) a.1 * matGen (rootL x N) (rootM x N) b.1 =
        matGen (rootL x N) (rootM x N) b.1 * matGen (rootL x N) (rootM x N) a.1 :=
    fun a b => Units.ext_iff
  refine ⟨rep x N (fun a => unitOfQuadratic _ hlm (matGen_mul_self (rootL x N) (rootM x N) a.1))
    (fun a b hab => (hf a b).2 ?_) (fun a b hab => Units.ext ?_)
    (fun a => unitOfQuadratic_rel _ hlm _ ?_ ?_), ?_, ?_, ?_⟩
  · have ha : a.1 = 0 := by omega
    have hb : b.1 = 2 := by omega
    rw [ha, hb]
    exact (matU_matS _ _).symm
  · show matGen _ _ a.1 * matGen _ _ b.1 * matGen _ _ a.1 =
      matGen _ _ b.1 * matGen _ _ a.1 * matGen _ _ b.1
    rcases Nat.eq_zero_or_pos a.1 with ha | ha
    · have hb : b.1 = 1 := by omega
      rw [ha, hb, mul_assoc, mul_assoc]
      exact (matT_matS_matT _ _).symm
    · have ha : a.1 = 1 := by omega
      have hb : b.1 = 2 := by omega
      rw [ha, hb, mul_assoc, mul_assoc]
      exact (matU_matT_matU _ _).symm
  · rw [rootL, rootM]
    field_simp
  · rw [rootL, rootM]
    field_simp
    ring
  · rw [rep_generator]
    show matGen _ _ i.1 = _
    rw [hi]
    rfl
  · rw [rep_generator]
    show matGen _ _ j.1 = _
    rw [hj]
    rfl
  · rw [rep_generator]
    show matGen _ _ l.1 = _
    rw [hl]
    rfl

/-- Where `[2] ≠ 0`, the Young quasi-idempotent of the hook `(2, 1, 1)` is not zero: it acts
by a non-zero operator on the module of dimension four induced from the character
`σᵢ ↦ −x⁻¹ x^(-N)` of the first two generators. -/
theorem youngQuasiIdempotent_hook211_ne_zero (h2 : quantumInt x N 2 ≠ 0) :
    youngQuasiIdempotent x N hook211 ≠ 0 := by
  intro h0
  have hc := card_hook211
  obtain ⟨i, hi⟩ : ∃ i : Fin (hook211.cells.card - 1), i.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (hook211.cells.card - 1), j.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin (hook211.cells.card - 1), l.1 = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hX : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hX
  have hinv : Ring.inverse (generator x N _ j * generator x N _ l) *
      (generator x N _ j * generator x N _ l) = 1 :=
    Ring.inverse_mul_cancel _ ((isUnit_generator x N j).mul (isUnit_generator x N l))
  have h1 : (generator x N _ i - rootL x N • 1) * (generator x N _ j * generator x N _ l *
      anti3 (rootM x N) (generator x N _ i) (generator x N _ j)) = 0 := by
    have h := youngQuasiIdempotent_hook211_eq x N i j l hi hj hl
    rw [h0] at h
    have h' := (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 4 hX)
    have h'' := congrArg (· * (generator x N _ j * generator x N _ l)) h'
    simp only [zero_mul, mul_assoc, hinv, mul_one] at h''
    rw [← h'']
    simp only [mul_assoc]
  obtain ⟨ρ, hρi, hρj, hρl⟩ := exists_rep_hook211 x N i j l hi hj hl
  have h3 := congrArg ρ h1
  rw [map_mul, map_sub, map_smul, map_one, map_mul, map_mul, map_anti3, hρi, hρj, hρl,
    map_zero] at h3
  have h4 := hook_mul_mul (matS_mul_self _ _) (matT_mul_self _ _) (matU_mul_self _ _)
    (matT_matS_matT _ _) (matU_matT_matU _ _) (matU_matS _ _) (matS_matZ (rootL x N) (rootM x N))
    (matT_matZ (rootL x N) (rootM x N))
  rw [h3, zero_mul] at h4
  have h5 := congrFun (congrFun h4 3) 0
  rw [Matrix.smul_apply, matS_sub_mul_apply, Matrix.zero_apply, smul_eq_mul, mul_one] at h5
  rcases mul_eq_zero.1 h5.symm with h | h
  · apply h2
    rw [quantumInt_two]
    rw [rootL, rootM] at h
    field_simp at h
    field_simp
    linear_combination h
  · exact right_ne_zero_of_mul (rootL_mul_rootM_ne_zero x N) (pow_eq_zero_iff (by norm_num) |>.1 h)

end HeckeAlgebra.Hook211
