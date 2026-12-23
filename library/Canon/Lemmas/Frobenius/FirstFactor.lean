import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.Prod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The first factor of `ℚ × ℚ`

The field `ℚ` as an algebra over the product ring `ℚ × ℚ` through the first projection. As a
module over `ℚ × ℚ` it is finitely generated and projective, a direct summand of `ℚ × ℚ`, and
it is not free, as it is killed by `(0, 1)`. Every linear map from it to `ℚ × ℚ` is a multiple
of the inclusion `x ↦ (x, 0)`.
-/

/-- The field `ℚ`, with `ℚ × ℚ` acting through the first projection. -/
def FirstFactor : Type := ℚ

namespace FirstFactor

instance : Field FirstFactor := inferInstanceAs (Field ℚ)

instance : Module (ℚ × ℚ) FirstFactor := Module.compHom ℚ (RingHom.fst ℚ ℚ)

/-- An element of `ℚ × ℚ` acts by multiplication by its first coordinate. -/
theorem smul_def (b : ℚ × ℚ) (x : FirstFactor) : b • x = (show FirstFactor from b.1) * x :=
  rfl

instance : IsScalarTower (ℚ × ℚ) FirstFactor FirstFactor :=
  ⟨fun b x y => mul_assoc (show FirstFactor from b.1) x y⟩

/-- The inclusion `x ↦ (x, 0)` of the first factor, a linear map over `ℚ × ℚ`. -/
def incl : FirstFactor →ₗ[ℚ × ℚ] ℚ × ℚ where
  toFun x := ((show ℚ from x), 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' b _ := Prod.ext rfl (mul_zero b.2).symm

/-- The value of the inclusion. -/
theorem incl_apply (x : FirstFactor) : incl x = ((show ℚ from x), 0) :=
  rfl

/-- The first projection, a linear map over `ℚ × ℚ`. -/
def proj : ℚ × ℚ →ₗ[ℚ × ℚ] FirstFactor where
  toFun b := b.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first factor is a direct summand of `ℚ × ℚ`. -/
theorem proj_comp_incl : proj ∘ₗ incl = LinearMap.id :=
  rfl

/-- The first factor is a projective module over `ℚ × ℚ`. -/
theorem projective : Module.Projective (ℚ × ℚ) FirstFactor :=
  Module.Projective.of_split incl proj proj_comp_incl

/-- The first factor is a finitely generated module over `ℚ × ℚ`. -/
theorem finite : Module.Finite (ℚ × ℚ) FirstFactor :=
  Module.Finite.of_surjective proj fun x => ⟨((show ℚ from x), 0), rfl⟩

/-- The first factor is not a free module over `ℚ × ℚ`: it is not zero and `(0, 1)` kills
it. -/
theorem not_free : ¬ Module.Free (ℚ × ℚ) FirstFactor := by
  intro h
  obtain ⟨⟨ι, b⟩⟩ := h.exists_basis
  have hι : Nonempty ι := by
    by_contra hne
    have : IsEmpty ι := not_nonempty_iff.1 hne
    exact one_ne_zero (b.repr.injective (Subsingleton.elim (b.repr 1) (b.repr 0)))
  obtain ⟨i⟩ := hι
  have h0 : ((0, 1) : ℚ × ℚ) • b i = 0 := by
    rw [smul_def]
    exact zero_mul _
  have h1 := congrArg (fun v => b.repr v i) h0
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at h1
  exact one_ne_zero (congrArg Prod.snd h1)

/-- A linear map from the first factor to `ℚ × ℚ` is the inclusion after a multiplication. -/
theorem exists_incl_mul_eq (f : FirstFactor →ₗ[ℚ × ℚ] ℚ × ℚ) :
    ∃ a : FirstFactor, ∀ a', incl (a' * a) = f a' := by
  have h2 : ∀ a', (f a').2 = 0 := fun a' => by
    have h := congrArg Prod.snd (f.map_smul ((0, 1) : ℚ × ℚ) a')
    have h0 : ((0, 1) : ℚ × ℚ) • a' = 0 := by
      rw [smul_def]
      exact zero_mul _
    rw [h0, map_zero] at h
    simpa using h.symm
  refine ⟨(f 1).1, fun a' => Prod.ext ?_ (h2 a').symm⟩
  have h := congrArg Prod.fst (f.map_smul ((show ℚ from a'), (0 : ℚ)) 1)
  have h1 : (((show ℚ from a'), (0 : ℚ)) : ℚ × ℚ) • (1 : FirstFactor) = a' := by
    rw [smul_def]
    exact mul_one _
  rw [h1] at h
  rw [h]
  rfl

/-- The inclusion detects the first factor: `x ↦ (x, 0)` is injective. -/
theorem incl_injective : Function.Injective incl :=
  fun _ _ h => congrArg Prod.fst h

end FirstFactor
