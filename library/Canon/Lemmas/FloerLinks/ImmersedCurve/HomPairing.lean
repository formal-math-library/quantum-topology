/-
Intersection Floer homology as transport of homomorphisms of local systems.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Contragredient
import Mathlib.Data.Matrix.Basis

/-!
# Bigons acting on homomorphisms of local systems

A crossing of a curve with the local system `V` and one with `W` carries the matrices from `V` to
`W`, and a bigon transports such a matrix by the transports along its two sides, `f ↦ B * f * A⁻¹`.
Here it is shown that `BorderedFloer.bigonMatrix` is this transport once the first system is
replaced by its contragredient, so that the complex on `V ⊗ W` is the complex on `Hom(V*, W)`, and
that the complex with both systems contragredient is the one on `Hom(V, W*)`.  The two complexes
have homology of one dimension by
`BorderedFloer.CurvePairing.finrank_floerHomology_contragredient`.

## Main statements

* `FloerLinks.bigonMatrix_eq_hom_transport`: the complex on `Hom(V*, W)`.
* `FloerLinks.bigonMatrix_contragredient_eq_hom_transport`: the complex on `Hom(V, W*)`.
-/

noncomputable section

open Matrix BorderedFloer BorderedFloer.CurvePairing

namespace FloerLinks

/-- The contragredient of the contragredient local system is the local system. -/
theorem monodromy_contragredient_contragredient (c : DecoratedCurve) :
    (contragredient (contragredient c)).monodromy = c.monodromy :=
  Units.ext (Matrix.transpose_transpose _)

/-- An entry of a matrix transported on both sides, started at an elementary matrix. -/
theorem mul_single_mul_transpose_apply {m n : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (a i : Fin m) (b j : Fin n) :
    (B * Matrix.single a b (1 : ZMod 2) * Aᵀ) i j = B i a * A j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b (fun k _ hk => by
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]) (by simp),
    Matrix.mul_single_apply_same, mul_one, Matrix.transpose_apply]

/-- The coefficient of a crossing with `e` in the differential of a crossing with `f` sums, over
bigons, the entry of `B * f * A⁻¹`, where `B` is the transport of the second local system and `A`
that of the contragredient of the first: the complex on the tensor product is the one on
`Hom(V*, W)`. -/
theorem bigonMatrix_eq_hom_transport (c c' : DecoratedCurve)
    (x y : intersectionParameters c.curve c'.curve × (Fin c'.rank × Fin c.rank)) :
    open Classical in bigonMatrix c c' x y = ∑ᶠ n : ℤ × ℤ,
      if IsBigon c.curve c'.curve (x.1 : ℝ × ℝ).1 ((y.1 : ℝ × ℝ).1 + n.1) (x.1 : ℝ × ℝ).2
          ((y.1 : ℝ × ℝ).2 + n.2) then
        ((c'.monodromy ^ n.2 : GL (Fin c'.rank) (ZMod 2)).1 * Matrix.single x.2.1 x.2.2 (1 : ZMod 2) *
          (((contragredient c).monodromy ^ n.1)⁻¹ : GL (Fin c.rank) (ZMod 2)).1) y.2.1 y.2.2
      else 0 := by
  classical
  unfold bigonMatrix
  refine finsum_congr fun n => if_congr Iff.rfl ?_ rfl
  rw [← _root_.zpow_neg, zpow_transposeUnit_inv, neg_neg, mul_single_mul_transpose_apply]

/-- With both local systems contragredient the complex is the one on `Hom(V, W*)`: a bigon sends
`f` to `B * f * A⁻¹` with `B` the transport of the contragredient of the second local system and
`A` that of the first. -/
theorem bigonMatrix_contragredient_eq_hom_transport (c c' : DecoratedCurve)
    (x y : intersectionParameters c.curve c'.curve × (Fin c'.rank × Fin c.rank)) :
    open Classical in bigonMatrix (contragredient c) (contragredient c') x y = ∑ᶠ n : ℤ × ℤ,
      if IsBigon c.curve c'.curve (x.1 : ℝ × ℝ).1 ((y.1 : ℝ × ℝ).1 + n.1) (x.1 : ℝ × ℝ).2
          ((y.1 : ℝ × ℝ).2 + n.2) then
        (((contragredient c').monodromy ^ n.2 : GL (Fin c'.rank) (ZMod 2)).1 *
          Matrix.single x.2.1 x.2.2 (1 : ZMod 2) *
          ((c.monodromy ^ n.1)⁻¹ : GL (Fin c.rank) (ZMod 2)).1) y.2.1 y.2.2
      else 0 := by
  classical
  rw [bigonMatrix_eq_hom_transport (contragredient c) (contragredient c') x y,
    monodromy_contragredient_contragredient]

end FloerLinks
