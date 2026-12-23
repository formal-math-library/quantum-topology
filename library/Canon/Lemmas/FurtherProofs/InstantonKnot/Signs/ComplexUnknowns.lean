/-
The signs of complex linear operators with complex unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders

/-!
# Complex unknowns and equations

A complex linear operator stays complex linear if pairs of further real unknowns and equations are
added which are complex unknowns and equations. So its complex sign is one.

## Main results

* `FurtherProofs.InstantonKnot.borderedBy_comp_pairI`: the operator is complex linear.
* `FurtherProofs.InstantonKnot.complexSigns_borderedBy`: its sign.
-/

open FarFloer.Taubes

namespace FurtherProofs.InstantonKnot

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
private abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

private theorem part_divNat_modNat {k : ℕ} (i : Fin (k * 2)) : part i.divNat i.modNat = i :=
  finProdFinEquiv.apply_symm_apply i

private theorem sum_part {β : Type*} [AddCommMonoid β] {k : ℕ} (f : Fin (k * 2) → β) :
    ∑ i, f i = ∑ a, (f (part a 0) + f (part a 1)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {T : E →L[ℝ] F} {k l : ℕ}
  {ψ : Fin (k * 2) → F} {w : Fin (l * 2) → E →L[ℝ] ℝ} (hJ : J ∘L J = -.id ℝ E)
  (hJ' : J' ∘L J' = -.id ℝ F) (hT : T ∘L J = J' ∘L T) (hψ : ∀ a, ψ (part a 1) = J' (ψ (part a 0)))
  (hw : ∀ a, w (part a 0) = w (part a 1) ∘L J)

include hJ hJ' hT hψ hw

/-- Complex linear operators stay complex linear with complex unknowns and equations. -/
theorem borderedBy_comp_pairI : borderedBy T ψ w 0 ∘L J.prodMap (pairI (k * 2)) =
    J'.prodMap (pairI (l * 2)) ∘L borderedBy T ψ w 0 := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (funext fun j => ?_)
  · change T (J x.1) + ∑ i, pairI (k * 2) x.2 i • ψ i = J' (T x.1 + ∑ i, x.2 i • ψ i)
    rw [map_add, map_sum, sum_part, sum_part]
    refine congrArg₂ (· + ·) (DFunLike.congr_fun hT x.1) (Finset.sum_congr rfl fun a _ => ?_)
    have h : J' (J' (ψ (part a 0))) = -ψ (part a 0) := DFunLike.congr_fun hJ' _
    rw [pairI_part_zero, pairI_part_one, map_smul, map_smul, hψ, h]
    module
  · have h (x : E × (Fin (k * 2) → ℝ)) (j) : (borderedBy T ψ w 0 x).2 j = w j x.1 := by
      simp [borderedBy_apply]
    change (borderedBy T ψ w 0 (J x.1, pairI (k * 2) x.2)).2 j =
      pairI (l * 2) (borderedBy T ψ w 0 x).2 j
    have h1 : J (J x.1) = -x.1 := DFunLike.congr_fun hJ x.1
    rw [← part_divNat_modNat j]
    rcases Fin.exists_fin_two.1 ⟨j.modNat, rfl⟩ with hj | hj <;> rw [hj]
    · rw [pairI_part_zero, h, h, hw, ContinuousLinearMap.comp_apply, h1, map_neg]
    · rw [pairI_part_one, h, h, hw, ContinuousLinearMap.comp_apply]

/-- **Complex linear operators** with complex unknowns and equations have the sign one. -/
theorem complexSigns_borderedBy [CompleteSpace E] [CompleteSpace F]
    (i : (borderedBy T ψ w 0).IsInvertible) : complexSigns J J' (borderedBy T ψ w 0) = 1 := by
  refine complexOrientation_sign_eq_one hJ hJ' (D := fun _ : Unit => T) (fun _ => ?_)
    (even_two.mul_left k) (even_two.mul_left l) i (borderedBy_comp_pairI hJ hJ' hT hψ hw) ()
  rw [PropertyP.IsAlmostComplex, hT, sub_self]
  exact zero_mem _

end FurtherProofs.InstantonKnot
