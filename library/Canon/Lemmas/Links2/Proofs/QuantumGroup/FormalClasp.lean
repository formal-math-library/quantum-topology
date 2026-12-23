/-
The clasp element of the quantum group over formal power series of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalHopf
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRMatrix
import Canon.QuantumGroup.UhClasp
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspForm

/-!
# The clasp element of the quantum group over formal power series

The clasp element `(S ⊗ id) (R₂₁ R)` of the proofs is the official clasp element of
`QuantumGroup.UhB` at `v = e^{h/2}`, under the isomorphism `Published2.Links.FormalUh.square` of
completed tensor squares.

## Main statements

* `Published2.Links.FormalUh.square_completedTensorComm`,
  `Published2.Links.FormalUh.square_antipode_first`: the exchange of the factors and the antipode in
  the first factor.
* `Published2.Links.FormalUh.square_claspElement`: the clasp element.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

section Ext

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- Scalars as constant series. -/
theorem C_smul_tensorPower {n : ℕ} (c : k) (z : TensorPower a d n) :
    (PowerSeries.C c : k⟦X⟧) • z = c • z := by
  obtain ⟨u, rfl⟩ := tensorMk_surjective z
  rw [smul_tensorMk, ← map_smul, Algebra.smul_def]
  simp [scalarSeries, PowerSeries.algebraMap_apply]

/-- A linear map on the completed tensor square that agrees on products of symbols in the two
factors with a map of series agrees with it on the class of every series. -/
theorem apply_tensorMk_eq (F : TensorPower a d 2 →ₗ[k⟦X⟧] TensorPower a d 2)
    (G : PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₗ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (hG : ∀ u, G (X * u) = X * G u)
    (h : ∀ x y : Free I k,
      F (tensorMk a d (Canon.legSeries 0 (PowerSeries.C x) * Canon.legSeries 1 (PowerSeries.C y))) =
      tensorMk a d (G (Canon.legSeries 0 (PowerSeries.C x) * Canon.legSeries 1 (PowerSeries.C y))))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    F (tensorMk a d u) = tensorMk a d (G u) := by
  have hC : ∀ b : ⨂[k] _ : Fin 2, Free I k,
      F (tensorMk a d (PowerSeries.C b)) = tensorMk a d (G (PowerSeries.C b)) := fun b => by
    induction b using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [← smul_constant, map_smul (tensorMk a d), ← C_smul_tensorPower, map_smul F, map_smul G,
        map_smul (tensorMk a d), C_tprod_two, h, C_smul_tensorPower]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hpow : ∀ (n : ℕ) u, G (X ^ n * u) = X ^ n * G u := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro u; rw [pow_succ', mul_assoc, hG, ih, mul_assoc]
  refine sub_eq_zero.1 (tensorPower_separated _ fun N => ?_)
  obtain ⟨v, hv⟩ := Hadic.exists_sub_trunc_eq u N
  have e1 := congrArg (fun u => F (tensorMk a d u)) hv
  have e2 := congrArg (fun u => tensorMk a d (G u)) hv
  simp only [map_sub, map_sum, hpow, ← X_pow_smul_tensorMk, map_smul, hC] at e1 e2
  exact ⟨F (tensorMk a d v) - tensorMk a d (G v), by
    rw [smul_sub, ← e1, ← e2, sub_sub_sub_cancel_right]⟩

end Ext

section Clasp

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i)

/-- Two symbols as an element of the official square. -/
theorem square_symm_legs (x y : PowerSeries (Free I k)) :
    (square hd).symm (tensorMk C.toOther.a d (Canon.legSeries 0 x * Canon.legSeries 1 y)) =
      Hadic.tmul k (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d x))
        (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d y)) := by
  rw [AlgEquiv.symm_apply_eq, square_tmul, legHom_equiv, legHom_equiv, tensorLeg_mk, tensorLeg_mk,
    map_mul]

/-- The exchange of the factors. -/
theorem square_completedTensorComm (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    square hd (Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
        ((square hd).symm (tensorMk C.toOther.a d u))) =
      tensorMk C.toOther.a d (Canon.HAdic.flip u) := by
  refine apply_tensorMk_eq ((square hd).toLinearMap ∘ₗ
      (Hadic.completedTensorComm k (UhB k C (halfParameter k))
        (UhB k C (halfParameter k))).toLinearMap ∘ₗ (square hd).symm.toLinearMap)
    (Canon.HAdic.flip (k := k) (A := Free I k)).toLinearMap (fun u => ?_) (fun x y => ?_) u
  · simp only [AlgHom.toLinearMap_apply]
    rw [map_mul, Canon.HAdic.flip, mapAlgHom_X]
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
      square_symm_legs, Hadic.completedTensorComm_tmul]
    rw [← square_symm_legs hd, AlgEquiv.apply_symm_apply, flip_legSeries]

/-- The antipode in the first factor. -/
theorem square_antipode_first
    (hsym : ∀ i j, (d i : k) * (C.toOther.a i j : k) = (d j : k) * (C.toOther.a j i : k))
    (hoff : ∀ i j, i ≠ j → C.toOther.a i j ≤ 0)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    square hd (Hadic.completionLinearMap k (TensorProduct.map
        (UhB.antipode k C (halfParameter k)) LinearMap.id)
          ((square hd).symm (tensorMk C.toOther.a d u))) =
      tensorMk C.toOther.a d (antipodeFirst d u) := by
  refine apply_tensorMk_eq ((square hd).toLinearMap ∘ₗ
      (Hadic.completionLinearMap k (TensorProduct.map
        (UhB.antipode k C (halfParameter k)) LinearMap.id)) ∘ₗ (square hd).symm.toLinearMap)
    (antipodeFirstMap d) (fun u => ?_) (fun x y => ?_) u
  · simp only [antipodeFirstMap, Canon.HAdic.applyOpAt_apply, AlgHom.comp_apply]
    rw [map_mul, show Canon.HAdic.leg13 (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) = X from
      mapAlgHom_X _, cubeLeft_X_mul]
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, square_symm_legs,
      Hadic.completionLinearMap_map_tmul, LinearMap.id_apply, antipodeFirstMap_apply,
      antipodeFirst_legs]
    rw [← equiv_antipodeHom hd hsym hoff, unop_antipodeHom_mk, ← square_symm_legs hd,
      AlgEquiv.apply_symm_apply]

/-- The clasp elements agree. -/
theorem square_claspElement [Fintype I] [DecidableEq I] {w : List I}
    (h : IsStandardData C.toOther d w) (hC : C.IsFiniteType) (hw : C.IsLongestWord w) :
    square hd (UhB.claspElement k C hC ⟨w, hw⟩) = h.claspElement := by
  have hR := square_universalRMatrix hd h hC hw
  rw [← AlgEquiv.eq_symm_apply] at hR
  have e : Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
        (UhB.universalRMatrix k C hC ⟨w, hw⟩) * UhB.universalRMatrix k C hC ⟨w, hw⟩ =
      (square hd).symm (tensorMk C.toOther.a d
        (Canon.HAdic.flip (rMatrixSeries C.toOther d w h) * rMatrixSeries C.toOther d w h)) := by
    refine (square hd).injective ?_
    rw [map_mul, hR, square_completedTensorComm, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, map_mul]
  rw [UhB.claspElement, Hadic.claspElement, e]
  exact square_antipode_first hd h.symmetric (fun _ _ hij => C.toOther.a_nonpos hij) _

end Clasp

end Published2.Links.FormalUh
