/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.FreeCharacter
import Canon.Lemmas.FurtherProofs.BundlePicard.PoleWords

/-!
# Free words on which all characters are trivial

A character of the free words without pole is one at the words in letters without pole, and at the
words in polynomials in a function with expansion `t⁻¹`.

## Main results

* `HopfAlgebra.CellDatum.IsFreeCharacter.eq_one_of_mem_closure`
* `HopfAlgebra.CellDatum.IsFreeCharacter.map_aeval_eq_one`
-/

noncomputable section

open HopfAlgebra TensorProduct Polynomial
open AlgebraicGeometry (ArcGroup LoopGroup)
open LaurentSeries

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y}

section Maps

variable {A B C : Type} [AddCommGroup A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

/-- Products of images of letters. -/
theorem freePoint_map {A' : Type} [AddCommGroup A'] (f : A →+ B) (h : A' →+ A)
    (x : FreeGroup (ι × A')) :
    D.freePoint f (FreeGroup.map (Prod.map id h) x) = D.freePoint (f.comp h) x :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((D.freePoint f).comp (FreeGroup.map (Prod.map id h)))
    (D.freePoint (f.comp h)) fun p => by
      rw [MonoidHom.comp_apply, FreeGroup.map.of, freePoint_of, freePoint_of]
      rfl) x

/-- Images of products of letters. -/
theorem pointsMap_freePoint (φ : B →ₐ[ℂ] C) (f : A →+ B) (x : FreeGroup (ι × A)) :
    pointsMap ℂ H φ (D.freePoint f x) = D.freePoint ((φ : B →+ C).comp f) x :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((pointsMap ℂ H φ).comp (D.freePoint f))
    (D.freePoint ((φ : B →+ C).comp f)) fun p => by
      rw [MonoidHom.comp_apply, freePoint_of, freePoint_of, map_x]
      rfl) x

end Maps

variable {A : Type} [CommRing A] [Algebra ℂ A] {e : A →ₐ[ℂ] LaurentSeries ℂ}

/-- The value of a letter of a family. -/
theorem evalFree_of (y : ℂ) (i : ι) (b : ℂ[X] ⊗[ℂ] A) :
    evalFree y (.of (i, b)) = .of (i, evalParam A (aeval y) b) :=
  FreeGroup.map.of ..

/-- The values of constant families. -/
theorem evalFree_map (y : ℂ) (x : FreeGroup (ι × A)) :
    evalFree y (FreeGroup.map (Prod.map id ((1 : ℂ[X]) ⊗ₜ[ℂ] ·)) x) = x := by
  have h1 : evalParam A (aeval y) ∘ ((1 : ℂ[X]) ⊗ₜ[ℂ] ·) = id := funext fun a => by
    rw [Function.comp_apply, evalParam_tmul, map_one, one_smul, id]
  rw [evalFree, FreeGroup.map.comp, Prod.map_comp_map, h1, Function.id_comp, Prod.map_id,
    FreeGroup.map.id]

/-- A letter without pole. -/
theorem of_mem_freeRegular {i : ι} {a : A} (ha : e a ∈ degreeGE 0) :
    .of (i, a) ∈ D.freeRegular e := by
  refine Subgroup.mem_comap.2 ?_
  rw [freePoint_of]
  exact D.loopRoot_le_range le_rfl (D.x_mem_loopRoot ha)

/-- The images of words whose letters have images without pole. -/
theorem map_mem_closure {B : Type} {f : B → A} (h : ∀ (_ : ι) b, e (f b) ∈ degreeGE 0)
    (q : FreeGroup (ι × B)) : FreeGroup.map (Prod.map id f) q ∈ Subgroup.closure
      {x : FreeGroup (ι × A) | ∃ i a, e a ∈ degreeGE 0 ∧ .of (i, a) = x} := by
  rw [FreeGroup.map_eq_lift]
  refine FreeGroup.range_lift_le ?_ (MonoidHom.mem_range.2 ⟨q, rfl⟩)
  rintro _ ⟨p, rfl⟩
  exact Subgroup.subset_closure ⟨p.1, f p.2, h p.1 p.2, rfl⟩

/-- A polynomial in `t⁻¹` without pole is constant. -/
theorem eq_C_of_aeval_mem {q : ℂ[X]}
    (h : aeval (HahnSeries.single (-1) 1 : LaurentSeries ℂ) q ∈ degreeGE 0) :
    q = C (q.coeff 0) := by
  have key (q : ℂ[X]) (n : ℕ) :
      (aeval (HahnSeries.single (-1) 1 : LaurentSeries ℂ) q).coeff (-n) = q.coeff n := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
    | monomial m a =>
      rw [aeval_monomial, HahnSeries.single_pow, one_pow, LaurentSeries.algebraMap_apply,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_monomial, nsmul_eq_mul, mul_neg_one]
      rcases eq_or_ne m n with rfl | h
      · simp
      · rw [if_neg h, HahnSeries.coeff_single_of_ne (by omega), smul_zero]
  refine Polynomial.ext fun n => ?_
  rw [coeff_C]
  split_ifs with hn
  · rw [hn]
  · rw [← key]
    exact h _ (by omega)

namespace IsFreeCharacter

variable {ψ : FreeGroup (ι × A) → ℂˣ} (hψ : D.IsFreeCharacter e ψ)
include hψ

/-- The value at one. -/
theorem map_one : ψ 1 = 1 := by
  have h := hψ.map_mul (one_mem _) (one_mem _)
  rw [one_mul] at h
  exact (mul_eq_left.1 h.symm)

/-- The value at an inverse. -/
theorem map_inv {x : FreeGroup (ι × A)} (hx : x ∈ D.freeRegular e) : ψ x⁻¹ = (ψ x)⁻¹ := by
  have h := hψ.map_mul (inv_mem hx) hx
  rw [inv_mul_cancel, hψ.map_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The value at a letter without pole. -/
theorem map_of {i : ι} {a : A} (ha : e a ∈ degreeGE 0) : ψ (.of (i, a)) = 1 := by
  have h := hψ.eq_of_family (W := .of (i, (Polynomial.X : ℂ[X]) ⊗ₜ a)) (fun y => ?_) 1 0
  · simp only [evalFree_of, evalParam_tmul, aeval_X, one_smul, zero_smul, hψ.map_zero] at h
    exact h
  · rw [evalFree_of, evalParam_tmul]
    exact of_mem_freeRegular (algHom_smul_mem_degreeGE _ ha)

/-- **The value at a word in letters without pole.** -/
theorem eq_one_of_mem_closure {x : FreeGroup (ι × A)} (hx : x ∈ Subgroup.closure
    {x : FreeGroup (ι × A) | ∃ i a, e a ∈ degreeGE 0 ∧ .of (i, a) = x}) :
    x ∈ D.freeRegular e ∧ ψ x = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, a, ha, rfl⟩ := hx
    exact ⟨of_mem_freeRegular ha, hψ.map_of ha⟩
  | one => exact ⟨one_mem _, hψ.map_one⟩
  | mul x y _ _ hx hy =>
    exact ⟨mul_mem hx.1 hy.1, by rw [hψ.map_mul hx.1 hy.1, hx.2, hy.2, mul_one]⟩
  | inv x _ hx => exact ⟨inv_mem hx.1, by rw [hψ.map_inv hx.1, hx.2, inv_one]⟩

/-- **The value at a word in polynomials in `t⁻¹`.** -/
theorem map_aeval_eq_one {p : A} (hp : e p = HahnSeries.single (-1) 1)
    {q : FreeGroup (ι × ℂ[X])} (hq : FreeGroup.map (Prod.map id (aeval p)) q ∈ D.freeRegular e) :
    ψ (FreeGroup.map (Prod.map id (aeval p)) q) = 1 := by
  let W : FreeGroup (ι × ℂ[X] ⊗[ℂ] A) :=
    FreeGroup.map (Prod.map id (aeval ((Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] p))) q
  have hW (y : ℂ) : evalFree y W = FreeGroup.map (Prod.map id (aeval (y • p))) q := by
    have h1 : (evalParam A (aeval y)).comp (aeval ((Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] p)) =
        aeval (y • p) := Polynomial.algHom_ext (by simp [evalParam])
    rw [evalFree, FreeGroup.map.comp, Prod.map_comp_map, ← h1]
    rfl
  have hr (y : ℂ) (q : FreeGroup (ι × ℂ[X])) :
      D.freePoint (e : A →+ LaurentSeries ℂ) (FreeGroup.map (Prod.map id (aeval (y • p))) q) =
        pointsMap ℂ H (e.comp (aeval (y • p))) (D.freePoint (AddMonoidHom.id _) q) := by
    rw [pointsMap_freePoint]
    exact freePoint_map _ ((aeval (y • p) : ℂ[X] →ₐ[ℂ] A) : ℂ[X] →+ A) q
  have h1 := hψ.eq_of_family (W := W) (fun y => ?_) 1 0
  · rw [hW, hW, one_smul, zero_smul] at h1
    refine h1.trans (hψ.eq_one_of_mem_closure (map_mem_closure (fun i b => ?_) q)).2
    rw [← coeff_zero_eq_aeval_zero', AlgHom.commutes]
    exact algebraMap_mem_degreeGE _
  · rw [hW]
    refine Subgroup.mem_comap.2 ?_
    have h2 := Subgroup.mem_comap.1 hq
    rw [← one_smul ℂ p, hr] at h2
    rw [hr]
    refine AlgebraicGeometry.mem_range_toLoopGroup (s := Set.univ) (by simp) fun a _ => ?_
    have h3 := CellDatum.toAlgHom_mem_degreeGE h2 a
    rw [Points.toAlgHom_pointsMap, AlgHom.comp_apply, AlgHom.comp_apply, one_smul,
      ← aeval_algHom_apply, hp] at h3
    rw [Points.toAlgHom_pointsMap, AlgHom.comp_apply, eq_C_of_aeval_mem h3, ← algebraMap_eq,
      AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ _

end IsFreeCharacter

end HopfAlgebra.CellDatum
