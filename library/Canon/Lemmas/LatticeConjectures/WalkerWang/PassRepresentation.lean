/-
Passages in theories of representations.
-/
import Canon.Lemmas.FusionTheory.Tetrahedral
import Canon.Lemmas.LatticeConjectures.Modular.PassPoint

/-!
# Passages in theories of representations

When the moving end of a string passes the waiting junction in a theory of monomial
representations, the two strings change places as the factors of a product do. So the coefficient
is a contraction of the coefficients of the four splittings, in which no F-symbol occurs.

## Main results

* `FusionTheory.MonomialFamily.passCoeff_braiding`: the coefficient of a passage.
* `FusionTheory.Tetrahedral.passMatrix_character`: for the tetrahedral group, whose F-symbols are
  not real, one of them is the conjugate of a third root of unity, divided by `√3`.
-/

namespace FusionTheory

open LatticeConjectures

namespace MonomialFamily

variable {M : Type*} [Fintype M] [DecidableEq M] {D : MonomialFamily M}

/-- A right tree is the sum of the left trees with the conjugates of the F-symbols as
coefficients. -/
theorem split_split_right {a b c u : M} (r : Σ f, D.V a f u × D.V b c f) (v : D.I u → ℂ) :
    (fun i => D.split r.2.2 (D.split r.2.1 v i)) =
      ∑ l : Σ e, D.V a b e × D.V e c u,
        star (D.F a b c u l r) • D.split l.2.1 (D.split l.2.2 v) := by
  simp only [split_split, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, star_F_mul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- In a passage the two strings change places as the factors of a product. -/
theorem passCoeff_braiding {s U X W X' : M} (ψ : D.V s X U) (ψ₀ : D.V s X W) (ψ' : D.V s W X')
    (ψ₀' : D.V s U X') :
    passCoeff D.braiding true ψ ψ₀ ψ' ψ₀' =
      ∑ j, ∑ g, star (D.E ψ' j g (D.base X')) * ∑ i, ∑ x, star (D.E ψ₀ i x g) *
        ∑ f, D.E ψ j x f * D.E ψ₀' i f (D.base X') := by
  let v : D.I X' → ℂ := Pi.single (D.base X') 1
  have hv : v (D.base X') = 1 := Pi.single_eq_same _ _
  let L : (D.I s → D.I s → D.I X → ℂ) →ₗ[ℂ] (D.I X' → ℂ) :=
    D.fuse ψ' ∘ₗ (D.fuse ψ₀).compLeft _ ∘ₗ swap
  have h (e) (ξ : D.V s s e) (η : D.V e X X') : L (D.split ξ (D.split η v)) (D.base X') =
      ∑ ξ' : D.V s s e, D.R s s e ξ ξ' * D.F s s X X' ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩ := by
    simp only [L, LinearMap.comp_apply, swap_split_fun, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ξ' _ => congrArg _ ?_
    refine (congrFun (fuse_fuse_split_split ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩ v) _).trans ?_
    rw [Pi.smul_apply, hv, smul_eq_mul, mul_one]
  have hL : L (fun i => D.split ψ (D.split ψ₀' v i)) (D.base X') =
      ∑ j, ∑ g, star (D.E ψ' j g (D.base X')) * ∑ i, ∑ x, star (D.E ψ₀ i x g) *
        ∑ f, D.E ψ j x f * D.E ψ₀' i f (D.base X') := by
    simp [L, v, fuse, split, swap, Pi.single_apply]
  rw [← hL]
  refine Eq.trans ?_ (congrFun (congrArg L (split_split_right ⟨U, ψ₀', ψ⟩ v)) (D.base X')).symm
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma,
    Fintype.sum_prod_type, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  rfl

end MonomialFamily

namespace Tetrahedral

/-- A passage of a string with the three-dimensional representation from a segment with a character
to one with the three-dimensional representation. -/
theorem passMatrix_character :
    passMatrix family.theory family.braiding none false true
        (⟨none, none, none, true⟩, ⟨none, some 1, none, ()⟩)
        (⟨none, none, some 1, ()⟩, ⟨none, none, none, true⟩) =
      (ZMod.toCircle (-1 : ZMod 3) : ℂ) / √3 := by
  refine (Modular.passMatrix_forward (B := family.braiding) true (s := none) (U := some 1)
    (X := none) (W := none) (X' := none) () true true ()).trans ?_
  refine (MonomialFamily.passCoeff_braiding (D := family) (s := none) (U := some 1)
    (X := none) (W := none) (X' := none) () true true ()).trans ?_
  change ∑ j : ZMod 3, ∑ g : ZMod 3, star (if j = 0 + 1 ∧ g = 0 + 2 then (1 : ℂ) else 0) *
    ∑ i : ZMod 3, ∑ x : ZMod 3, star (if i = g + 1 ∧ x = g + 2 then (1 : ℂ) else 0) *
      ∑ _f : Unit, (if j = x then (ZMod.toCircle (-(1 * j)) : ℂ) / √3 else 0) *
        (if i = 0 then (ZMod.toCircle ((1 : ZMod 3) * 0) : ℂ) else 0) = _
  rw [Fintype.sum_eq_single (1 : ZMod 3) fun j hj => by simp [hj],
    Fintype.sum_eq_single (2 : ZMod 3) fun g hg => by simp [hg],
    Fintype.sum_eq_single (0 : ZMod 3) fun i hi => by simp [hi],
    Fintype.sum_eq_single (1 : ZMod 3) fun x hx => by simp [hx.symm]]
  simp [show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide]

end Tetrahedral

end FusionTheory
