/-
Three-cocycles with values in the circle.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Classes of circle-valued 3-cocycles

A function `c : G → G → G → Circle` with the multiplicative cocycle identity is a cocycle of the
trivial representation on the circle, written additively, and two that differ by the coboundary of
a function of two variables have the same class in cohomology.

## Main results

* `groupCohomology.d_circleThree_eq_zero`: the cocycle condition.
* `groupCohomology.π_circleThree_eq`: cohomologous cocycles have the same class.
-/

open CategoryTheory

namespace groupCohomology

variable {G : Type} [Group G] {c c' : G → G → G → Circle}

/-- A function satisfying the cocycle identity is annihilated by the differential. -/
theorem d_circleThree_eq_zero
    (hc : ∀ g h k f, c (g * h) k f * c g h (k * f) = c g h k * c g (h * k) f * c h k f) :
    inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3
      (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) = 0 := by
  funext g
  show Additive.ofMul (c (g 1) (g 2) (g 3)) + ∑ j : Fin 4, (-1 : ℤ) ^ ((j : ℕ) + 1) •
    Additive.ofMul (c (Fin.contractNth j (· * ·) g 0) (Fin.contractNth j (· * ·) g 1)
      (Fin.contractNth j (· * ·) g 2)) = 0
  rw [Fin.sum_univ_four]
  simp only [Fin.contractNth]
  norm_num
  apply Additive.toMul.injective
  simp only [toMul_add, toMul_neg, toMul_ofMul, toMul_zero]
  have h := hc (g 0) (g 1) (g 2) (g 3)
  simp only [show (Fin.succ 2 : Fin 4) = 3 from rfl, show (Fin.castSucc 2 : Fin 4) = 2 from rfl]
  rw [← mul_inv_eq_one.2 h.symm, mul_inv_rev]
  ac_rfl

/-- Two cocycles differing by a differential have the same class. -/
theorem π_cocyclesMk_eq_of_add {k H : Type} [CommRing k] [Group H] {A : Rep.{0} k H} {n : ℕ}
    {f f' : (Fin (n + 1) → H) → A} (b : (Fin n → H) → A)
    (hf : inhomogeneousCochains.d A (n + 1) f = 0) (hf' : inhomogeneousCochains.d A (n + 1) f' = 0)
    (h : f' = f + inhomogeneousCochains.d A n b) :
    π A (n + 1) (cocyclesMk f' hf') = π A (n + 1) (cocyclesMk f hf) := by
  have key : cocyclesMk f' hf' = cocyclesMk f hf + toCocycles A n (n + 1) b := by
    refine (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance ?_
    rw [map_add, iCocycles_mk, iCocycles_mk, h]
    congr 1
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, inhomogeneousCochains.d_def]
  have e := HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1)
  have e' : π A (n + 1) (toCocycles A n (n + 1) b) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) b
  rw [key, map_add, e', add_zero]

/-- Cohomologous cocycles have the same class. -/
theorem π_circleThree_eq (a : G → G → Circle)
    (hca : ∀ g h k, c' g h k = c g h k * (a g h * a (g * h) k) / (a h k * a g (h * k)))
    (hc : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3
      (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) = 0)
    (hc' : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3
      (fun x : Fin 3 → G => Additive.ofMul (c' (x 0) (x 1) (x 2))) = 0) :
    π (Rep.trivial ℤ G (Additive Circle)) 3
        (cocyclesMk (fun x : Fin 3 → G => Additive.ofMul (c' (x 0) (x 1) (x 2))) hc') =
      π (Rep.trivial ℤ G (Additive Circle)) 3
        (cocyclesMk (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) hc) := by
  refine π_cocyclesMk_eq_of_add
    (fun x : Fin 2 → G => Additive.ofMul ((a (x 0) (x 1))⁻¹ : Circle)) hc hc' ?_
  funext g
  show Additive.ofMul (c' (g 0) (g 1) (g 2)) = Additive.ofMul (c (g 0) (g 1) (g 2)) +
    (Additive.ofMul (a (g 1) (g 2))⁻¹ + ∑ j : Fin 3, (-1 : ℤ) ^ ((j : ℕ) + 1) •
      Additive.ofMul (a (Fin.contractNth j (· * ·) g 0) (Fin.contractNth j (· * ·) g 1))⁻¹)
  rw [Fin.sum_univ_three]
  simp only [Fin.contractNth]
  norm_num
  apply Additive.toMul.injective
  simp only [toMul_add, toMul_neg, toMul_ofMul]
  rw [hca, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end groupCohomology
