/-
The sides of the standard circles in the free group of the surface with one hole.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The sides of the standard circles

Cutting along the standard circles leaves a planar surface whose group is free on the two sides
`a i` and `b i a i⁻¹ b i⁻¹` of each circle, in this order.  Their product is the surface word and
they are free in the group of the surface.

## Main results

* `FloerTheory.AbsoluteGrading.sideHom_prod`: the product of the sides is the surface word.
* `FloerTheory.AbsoluteGrading.sideHom_injective`: the sides are free.
-/

open FreeGroup hiding map_mul map_inv map_one
open Surface.Johnson (genA genB)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- The first side of a circle. -/
def sideA (i : Fin g) : Fin (g * 2) := finProdFinEquiv (i, 0)

/-- The second side of a circle. -/
def sideB (i : Fin g) : Fin (g * 2) := finProdFinEquiv (i, 1)

/-- The word of a side. -/
def sideWord (k : Fin (g * 2)) : FreeGroup (Fin g ⊕ Fin g) :=
  if (finProdFinEquiv.symm k).2 = 0 then genA (finProdFinEquiv.symm k).1
  else genB (finProdFinEquiv.symm k).1 * (genA (finProdFinEquiv.symm k).1)⁻¹ *
    (genB (finProdFinEquiv.symm k).1)⁻¹

@[simp] theorem sideWord_sideA (i : Fin g) : sideWord (sideA i) = genA i := by
  simp [sideWord, sideA]

@[simp] theorem sideWord_sideB (i : Fin g) :
    sideWord (sideB i) = genB i * (genA i)⁻¹ * (genB i)⁻¹ := by
  simp [sideWord, sideB]

/-- Every side is the first or the second side of one circle. -/
theorem exists_eq_sideA_or_sideB (k : Fin (g * 2)) : ∃ i, k = sideA i ∨ k = sideB i := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  exact ⟨i, (by fin_cases j <;> simp [sideA, sideB])⟩

theorem symm_sideA (i : Fin g) : finProdFinEquiv.symm (sideA i) = (i, 0) :=
  Equiv.symm_apply_apply _ _

theorem symm_sideB (i : Fin g) : finProdFinEquiv.symm (sideB i) = (i, 1) :=
  Equiv.symm_apply_apply _ _

theorem sideA_ne_sideB (i j : Fin g) : sideA i ≠ sideB j := by
  simp [sideA, sideB]

theorem sideA_injective : Function.Injective (sideA (g := g)) := fun i j h => by
  simpa [sideA] using h

theorem sideB_injective : Function.Injective (sideB (g := g)) := fun i j h => by
  simpa [sideB] using h

variable (g) in
/-- The substitution of the words of the sides. -/
def sideHom : FreeGroup (Fin (g * 2)) →* FreeGroup (Fin g ⊕ Fin g) := FreeGroup.lift sideWord

@[simp] theorem sideHom_of (k : Fin (g * 2)) : sideHom g (of k) = sideWord k := lift_apply_of ..

/-- **The product of the sides is the surface word.** -/
theorem sideHom_prod :
    sideHom g (List.ofFn fun k => of k).prod = Surface.surfaceRelator g := by
  rw [map_list_prod, List.map_ofFn, List.ofFn_mul, List.prod_flatten, List.map_ofFn,
    Surface.surfaceRelator]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have h0 : (⟨i.val * 2 + (0 : Fin 2).val, by omega⟩ : Fin (g * 2)) = sideA i :=
    Fin.ext (by simp [sideA, mul_comm])
  have h1 : (⟨i.val * 2 + (1 : Fin 2).val, by omega⟩ : Fin (g * 2)) = sideB i :=
    Fin.ext (by simp [sideB]; ring)
  simp only [Function.comp_apply, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
    List.prod_cons, List.prod_nil, mul_one, h0, h1, sideHom_of, sideWord_sideA, sideWord_sideB,
    genA, genB]
  group

/-- The levels of the first generators, moved up by one level. -/
private def levelShift : Multiplicative ℤ →* MulAut (FreeGroup (Fin g × ℤ)) :=
  zpowersHom _ (freeGroupCongr ((Equiv.refl (Fin g)).prodCongr (Equiv.addRight (1 : ℤ))))

/-- **The sides are free.** -/
theorem sideHom_injective : Function.Injective (sideHom g) := by
  let ψ : FreeGroup (Fin g ⊕ Fin g) →*
      SemidirectProduct (FreeGroup (Fin g × ℤ)) (Multiplicative ℤ) levelShift :=
    FreeGroup.lift (Sum.elim (fun i => .inl (of (i, 0))) fun _ => .inr (Multiplicative.ofAdd 1))
  let θ : FreeGroup (Fin (g * 2)) →* FreeGroup (Fin g × ℤ) := FreeGroup.lift fun k =>
    if (finProdFinEquiv.symm k).2 = 0 then of ((finProdFinEquiv.symm k).1, 0)
    else (of ((finProdFinEquiv.symm k).1, 1))⁻¹
  let ρ : FreeGroup (Fin g × ℤ) →* FreeGroup (Fin (g * 2)) := FreeGroup.lift fun p =>
    if p.2 = 0 then of (sideA p.1) else (of (sideB p.1))⁻¹
  have hcomp : ψ.comp (sideHom g) = SemidirectProduct.inl.comp θ := by
    refine ext_hom _ _ fun k => ?_
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
    · simp only [MonoidHom.comp_apply, sideHom_of, sideWord_sideA, ψ, θ, genA, lift_apply_of,
        Sum.elim_inl, symm_sideA, if_true]
    · simp only [MonoidHom.comp_apply, sideHom_of, sideWord_sideB, ψ, θ, genA, genB, map_mul,
        map_inv, lift_apply_of, Sum.elim_inl, Sum.elim_inr, symm_sideB,
        if_neg (by decide : (1 : Fin 2) ≠ 0)]
      rw [← map_inv SemidirectProduct.inl, ← map_inv SemidirectProduct.inl,
        ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut]
      simp [levelShift]
  have hretr : ρ.comp θ = MonoidHom.id _ := by
    refine ext_hom _ _ fun k => ?_
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
      simp only [ρ, θ, MonoidHom.comp_apply, MonoidHom.id_apply, lift_apply_of, symm_sideA,
        symm_sideB, if_true, map_inv, one_ne_zero, if_false,
        inv_inv]
  refine Function.Injective.of_comp (f := ψ) ?_
  rw [← MonoidHom.coe_comp, hcomp, MonoidHom.coe_comp]
  exact SemidirectProduct.inl_injective.comp
    (Function.LeftInverse.injective (g := ρ) fun x => DFunLike.congr_fun hretr x)

end FloerTheory.AbsoluteGrading
