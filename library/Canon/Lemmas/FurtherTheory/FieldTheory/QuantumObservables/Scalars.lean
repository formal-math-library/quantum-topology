/-
The prefactorization algebra of scalars.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The prefactorization algebra of scalars

Every open has the ring of scalars in degree zero and nothing in the other degrees; extensions are
identities and products are those of the ring.

## Main definitions

* `FurtherTheory.QuantumObservables.degreeZero`: the scalars of a degree.
* `FurtherTheory.QuantumObservables.scalars`: the algebra.
-/

universe u w

open CategoryTheory TopologicalSpace

namespace FurtherTheory.QuantumObservables

/-- The scalars of degree `p`: all of them for `p = 0`, else zero. -/
def degreeZero (R : Type u) [CommRing R] (p : ℤ) : Submodule R R :=
  if p = 0 then ⊤ else ⊥

variable {R : Type u} [CommRing R]

theorem mem_degreeZero {p : ℤ} {x : R} : x ∈ degreeZero R p ↔ p = 0 ∨ x = 0 := by
  unfold degreeZero
  split_ifs with h <;> simp [h]

theorem mul_mem_degreeZero {p q r : ℤ} (hr : p + q = r) {x y : R} (hx : x ∈ degreeZero R p)
    (hy : y ∈ degreeZero R q) : x * y ∈ degreeZero R r := by
  rw [mem_degreeZero] at *
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

variable (R) in
/-- The prefactorization algebra of scalars. -/
noncomputable def scalars (X : Type w) [TopologicalSpace X] :
    PrefactorizationAlgebra.{u} R X where
  obj _ := { X := fun p => ModuleCat.of R (degreeZero R p), d := fun _ _ => 0 }
  extend _ := 𝟙 _
  extend_refl _ := rfl
  extend_trans _ _ := Category.comp_id _
  mul {_ _ _} _ _ _ {p q r} hr :=
    LinearMap.mk₂ R
      (fun (a : degreeZero R p) (b : degreeZero R q) =>
        (⟨a.1 * b.1, mul_mem_degreeZero hr a.2 b.2⟩ : degreeZero R r))
      (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
      (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))
  one := ⟨1, mem_degreeZero.2 (Or.inl rfl)⟩
  d_mul := by intros; simp; rfl
  extend_mul := by intros; rfl
  mul_extend := by intros; rfl
  mul_comm := by
    intro U V W hU hV h p q r hr a b
    apply Subtype.ext
    rcases mem_degreeZero.1 a.2 with rfl | ha
    · simp [mul_comm]
    · simp [ha]
  mul_assoc := by intros; exact Subtype.ext (mul_assoc _ _ _)
  one_mul := by intros; exact Subtype.ext (one_mul _)

end FurtherTheory.QuantumObservables
