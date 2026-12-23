/-
Type D structures over the torus algebra as modules over its idempotents.
-/
import Canon.BorderedFloer.TypeD
import Canon.Lemmas.BorderedFloer.TypeDModule

/-!
# Type D structures over the torus algebra as modules

A type D structure over the torus algebra `A` is a vector space `V` split by the two idempotents
with a map `δ : V → A ⊗ V` over them for which `a ⊗ x ↦ a δ(x)` is a differential on `A ⊗ V`.  In a
basis adapted to the splitting it is a matrix over `A` with square zero.

## Main result

* `FurtherNotions.BorderedFloer.exists_typeD_iff_differential`
-/

open scoped TensorProduct
open BorderedFloer TorusAlgebra

namespace FurtherNotions.BorderedFloer

/-- The torus algebra with its two idempotents and differential zero. -/
private def torusGround : GroundedDGA TorusAlgebra (ZMod 2) where
  d := 0
  d_d _ := rfl
  d_mul _ _ := by simp
  ι := ι
  ι_mul_ι := by decide +kernel
  sum_ι := by decide +kernel
  d_ι _ := rfl
  ι_ne_zero := by decide +kernel

/-- The ring spanned by the two idempotents. -/
abbrev IdempotentRing := ZMod 2 → ZMod 2

variable {V : Type*} [AddCommGroup V] [Module IdempotentRing V] [Finite V]
  [Module IdempotentRing TorusAlgebra] [SMulCommClass IdempotentRing TorusAlgebra TorusAlgebra]

/-- **Type D structures over the torus algebra as modules.**  The map `a ⊗ x ↦ a δ(x)` of `A ⊗ V`
is a differential exactly when the matrix of `δ`, in a basis of elements that each lie in one
idempotent, is a type D structure.  The ring of the idempotents acts on `A` from the right. -/
theorem exists_typeD_iff_differential
    (hA : ∀ (r : IdempotentRing) (a : TorusAlgebra), r • a = a * ∑ i, r i • ι i)
    (δ : V →+ TorusAlgebra ⊗[IdempotentRing] V)
    (hδ : ∀ (r : IdempotentRing) x, δ (r • x) = (∑ i, r i • ι i) • δ x) :
    (∃ d : TorusAlgebra ⊗[IdempotentRing] V →+ TorusAlgebra ⊗[IdempotentRing] V,
        (∀ a x, d (a ⊗ₜ x) = a • δ x) ∧ ∀ t, d (d t) = 0) ↔
      ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (N : TypeD G) (b : G → V),
        (∀ x, ∃! s : Finset G, x = ∑ y ∈ s, b y) ∧
          (∀ y, (Pi.single (N.idem y) 1 : IdempotentRing) • b y = b y) ∧
            ∀ y, δ (b y) = ∑ z, N.δ y z ⊗ₜ b z := by
  have key := exists_typeDStructure_iff_structureEquation torusGround hA δ hδ
  have hd (a : TorusAlgebra) (x : V) : a • δ x + torusGround.d a ⊗ₜ x = a • δ x :=
    (congrArg (a • δ x + ·) (TensorProduct.zero_tmul _ x)).trans (add_zero _)
  constructor
  · rintro ⟨d, h, hdd⟩
    obtain ⟨P, b, hb, hι, hδb⟩ := key.1 ⟨d, fun a x => (h a x).trans (hd a x).symm, fun x => by
      rw [← one_smul TorusAlgebra (δ x), ← h, hdd]⟩
    refine ⟨P.Gen, inferInstance, inferInstance, ⟨P.idem, P.δ, P.idem_mul_δ_mul_idem, ?_⟩, b, hb,
      hι, hδb⟩
    have hP : P.δ.map torusGround.d = 0 := rfl
    rw [← P.relation, hP, add_zero]
  · rintro ⟨G, _, _, N, b, hb, hι, hδb⟩
    obtain ⟨m, hm, hmδ⟩ := key.2 ⟨⟨G, N.idem, N.δ, N.idem_mul_δ_mul_idem, by
      have hN : N.δ.map torusGround.d = 0 := rfl
      rw [hN, add_zero, N.δ_mul_δ]⟩, b, hb, hι, hδb⟩
    have h a x : m (a ⊗ₜ x) = a • δ x := (hm a x).trans (hd a x)
    have hsmul (a : TorusAlgebra) (t : TorusAlgebra ⊗[IdempotentRing] V) :
        m (a • t) = a • m t := by
      induction t with
      | zero => simp
      | add t t' e e' => rw [smul_add, map_add, e, e', map_add, smul_add]
      | tmul a' x => rw [TensorProduct.smul_tmul', h, h, smul_smul, smul_eq_mul]
    refine ⟨m, h, fun t => ?_⟩
    induction t with
    | zero => simp
    | add t t' e e' => rw [map_add, map_add, e, e', add_zero]
    | tmul a x => rw [h, hsmul, hmδ, smul_zero]

end FurtherNotions.BorderedFloer
