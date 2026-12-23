/-
The root vectors of the quantum group over formal power series of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalPowers
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChange
import Canon.Lemmas.QuantumGroup.UhBraid.Transfer
import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.BaseChange
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.PBW

/-!
# The root vectors of the quantum group over formal power series

The root vectors of a word are defined by Lusztig's symmetries on symbols, by the proofs with the
symbols `H i` and officially with symbols for `K i` and its inverse.  Over a field the symmetries of
the proofs are the braid operators of `QuantumGroup.UhB` under the isomorphism
`Published2.Links.FormalUh.equiv`, so the root vectors agree.  A change of coefficients from the
rational numbers gives this over every commutative `ℚ`-algebra.

## Main statements

* `Published2.Links.FormalUh.equiv_extend_braidSymmetry`: the symmetries are the braid operators.
* `Published2.Links.FormalUh.equiv_rootVector`: the root vectors agree.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB dividedPowerB)
open QuantumGroup.UhB (halfParameter)

variable {I : Type*}

section Ring

variable {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i)

include hd in
/-- The inverse quantum factorials agree. -/
theorem invFactorial_eq (i : I) (n : ℕ) :
    invFactorial d i n =
      Ring.inverse (QuantumGroup.qFactorial (UhB.q k (halfParameter k) ^ C.d i) n) := by
  rw [invFactorial, QuantumGroup.otherQFactorial_eq, q_pow_eq hd]

/-- A divided power. -/
theorem dividedPowerB_equiv (i : I) (x : Canon.FormalQuantumGroup C.toOther.a d) (n : ℕ) :
    dividedPowerB (UhB.q k (halfParameter k) ^ C.d i) (equiv hd x) n =
      equiv hd (invFactorial d i n • x ^ n) := by
  rw [map_smul, map_pow, invFactorial_eq hd]
  rfl

end Ring

section Field

variable {k : Type*} [Field k] [Algebra ℚ k]

variable (k) in
/-- The parameter `1 / 2` has a non-zero constant coefficient. -/
theorem constantCoeff_halfParameter_ne_zero : constantCoeff (halfParameter k) ≠ 0 := by
  rw [halfParameter, constantCoeff_C]
  exact ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)).ne_zero

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i)

/-- The symmetry of a letter is the braid operator of the letter. -/
theorem equiv_extend_braidSymmetry (hC : C.IsFiniteType) (i : I) (u : PowerSeries (Free I k)) :
    equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
        (Canon.HAdic.extend (braidSymmetry C.toOther.a d i) u)) =
      UhB.braidHom k C (halfParameter k) hC (constantCoeff_halfParameter_ne_zero k) i
        (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)) := by
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((equiv hd).toRingHom.comp ((Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom.comp
      (Canon.HAdic.extend (braidSymmetry C.toOther.a d i)).toRingHom))
    ((UhB.braidHom k C (halfParameter k) hC
        (constantCoeff_halfParameter_ne_zero k) i).toRingHom.comp
      ((equiv hd).toRingHom.comp (Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom))
      ?_ ?_ fun x => ?_)) u
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← mul_one (X : PowerSeries (Free I k)), Canon.HAdic.extend_X_mul, map_one, mul_one, mk_X]
    change equiv hd ((X : k⟦X⟧) • 1) = _
    rw [map_smul, map_one]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mk_X]
    change UhB.braidHom k C (halfParameter k) hC _ i (equiv hd ((X : k⟦X⟧) • 1)) = _
    rw [map_smul, map_one, map_smul, map_one]
  · change equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
        (Canon.HAdic.extend (braidSymmetry C.toOther.a d i) (PowerSeries.C x))) =
      UhB.braidHom k C (halfParameter k) hC (constantCoeff_halfParameter_ne_zero k) i
        (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C x)))
    rw [Canon.HAdic.extend_apply_C]
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [mk_C_algebraMap, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
      rw [IsScalarTower.algebraMap_apply k k⟦X⟧ (Canon.FormalQuantumGroup C.toOther.a d),
        AlgEquiv.commutes, AlgHom.commutes]
      rfl
    | grade1 x =>
      rcases x with j | j | j
      · change equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
          (braidSymmetry C.toOther.a d i (freeH j))) = UhB.braidHom k C (halfParameter k) hC _ i
            (equiv hd (H C.toOther.a d j))
        rw [(braidSymmetry_generators C.toOther.a d i j).1, equiv_H, UhB.braidHom_H]
        simp only [Int.cast_smul_eq_zsmul, map_sub, map_zsmul]
        rw [← equiv_H hd, ← equiv_H hd]
        rfl
      · change equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
          (braidSymmetry C.toOther.a d i (freeE j))) = UhB.braidHom k C (halfParameter k) hC _ i
            (equiv hd (E C.toOther.a d j))
        rw [(braidSymmetry_generators C.toOther.a d i j).2.1, equiv_E]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, UhB.braidHom_E_self, map_neg, map_mul, map_neg, map_mul, equiv_K hd]
          rw [← equiv_F hd]
          rfl
        · rw [if_neg hji, UhB.braidHom_E_of_ne hC _ hji, map_sum, map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mk_scalarSeries_mul, map_smul]
          rw [← equiv_E hd, ← equiv_E hd, dividedPowerB_equiv hd, dividedPowerB_equiv hd]
          simp only [map_smul, map_mul, map_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
            q_pow_eq hd, CartanDatum.toOther_a, E]
          congr 1
          ring
      · change equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
          (braidSymmetry C.toOther.a d i (freeF j))) = UhB.braidHom k C (halfParameter k) hC _ i
            (equiv hd (F C.toOther.a d j))
        rw [(braidSymmetry_generators C.toOther.a d i j).2.2, equiv_F]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, UhB.braidHom_F_self, map_neg, map_mul, map_neg, map_mul, equiv_K_inv hd]
          rw [← equiv_E hd]
          rfl
        · rw [if_neg hji, UhB.braidHom_F_of_ne hC _ hji, map_sum, map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mk_scalarSeries_mul, map_smul]
          rw [← equiv_F hd, ← equiv_F hd, dividedPowerB_equiv hd, dividedPowerB_equiv hd]
          simp only [map_smul, map_mul, map_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
            q_pow_eq hd, CartanDatum.toOther_a, F]
          congr 1
          ring
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The composite symmetry of a word is the composite braid operator. -/
theorem equiv_braidWord (hC : C.IsFiniteType) (w : List I) (x : Free I k) :
    equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (braidWord C.toOther.a d w x)) =
      w.foldr (fun i y =>
          UhB.braidHom k C (halfParameter k) hC (constantCoeff_halfParameter_ne_zero k) i y)
        (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C x))) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, ← equiv_extend_braidSymmetry hd hC]
    rfl

end Field

section BaseChange

variable {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d₀ : I → ℚˣ} {d : I → kˣ}
  (hd₀ : ∀ i, (d₀ i : ℚ) = C.d i) (hd : ∀ i, (d i : k) = C.d i)

/-- The parameter `1 / 2` over the rational numbers goes to the parameter `1 / 2`. -/
theorem scalarHom_halfParameter :
    PowerSeries.C (1 : k) * UhB.scalarHom (algebraMap ℚ k) 1 (halfParameter ℚ) =
      halfParameter k := by
  rw [halfParameter, halfParameter, UhB.scalarHom_C, map_one, one_mul]
  simp

/-- The isomorphism is compatible with a change of coefficients. -/
theorem equiv_mk_freeChange
    (Θ : UhB ℚ C (halfParameter ℚ) →+* UhB k C (halfParameter k))
    (hΘ : ∀ (r : ℚ⟦X⟧) u, Θ (r • u) = UhB.scalarHom (algebraMap ℚ k) 1 r • Θ u)
    (hE : ∀ i, Θ (UhB.E ℚ C (halfParameter ℚ) i) = UhB.E k C (halfParameter k) i)
    (hF : ∀ i, Θ (UhB.F ℚ C (halfParameter ℚ) i) = UhB.F k C (halfParameter k) i)
    (hH : ∀ i, Θ (UhB.H ℚ C (halfParameter ℚ) i) = UhB.H k C (halfParameter k) i)
    (u : PowerSeries (Free I ℚ)) :
    equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
        (PowerSeries.map (freeChange I (algebraMap ℚ k)) u)) =
      Θ (equiv hd₀ (Canon.FormalQuantumGroup.mk C.toOther.a d₀ u)) := by
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((equiv hd).toRingHom.comp ((Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom.comp
      (PowerSeries.map (freeChange I (algebraMap ℚ k)))))
    (Θ.comp ((equiv hd₀).toRingHom.comp (Canon.FormalQuantumGroup.mk C.toOther.a d₀).toRingHom))
      ?_ ?_ fun x => ?_)) u
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.map_X,
      mk_X]
    change equiv hd ((X : k⟦X⟧) • 1) = _
    rw [map_smul, map_one]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mk_X]
    change Θ (equiv hd₀ ((X : ℚ⟦X⟧) • 1)) = _
    rw [map_smul, map_one, hΘ, map_one, UhB.scalarHom_X, map_one, one_mul]
  · change equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
        (PowerSeries.map (freeChange I (algebraMap ℚ k)) (PowerSeries.C x))) =
      Θ (equiv hd₀ (Canon.FormalQuantumGroup.mk C.toOther.a d₀ (PowerSeries.C x)))
    rw [PowerSeries.map_C]
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      have e := hΘ (PowerSeries.C c) 1
      rw [← Algebra.algebraMap_eq_smul_one, map_one, UhB.scalarHom_C,
        ← Algebra.algebraMap_eq_smul_one] at e
      rw [freeChange_algebraMap, mk_C_algebraMap, mk_C_algebraMap, AlgEquiv.commutes,
        AlgEquiv.commutes, e]
    | grade1 x =>
      rw [freeChange_ι]
      rcases x with j | j | j
      · exact (equiv_H hd j).trans ((hH j).symm.trans (congrArg Θ (equiv_H hd₀ j).symm))
      · exact (equiv_E hd j).trans ((hE j).symm.trans (congrArg Θ (equiv_E hd₀ j).symm))
      · exact (equiv_F hd j).trans ((hF j).symm.trans (congrArg Θ (equiv_F hd₀ j).symm))
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

section RootVector

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (w : List I) (r : Fin w.length)
include hC

/-- The root vectors of both kinds agree. -/
theorem equiv_rootVector :
    equiv hd (rootVectorE C.toOther.a d w r) = UhB.posRootVector k C (halfParameter k) w r ∧
      equiv hd (rootVectorF C.toOther.a d w r) = UhB.negRootVector k C (halfParameter k) w r := by
  let d₀ : I → ℚˣ := fun i => Units.mk0 (C.d i : ℚ) (Nat.cast_ne_zero.2 (C.d_pos i).ne')
  have hd₀ : ∀ i, (d₀ i : ℚ) = C.d i := fun i => rfl
  have hf : ∀ i, algebraMap ℚ k (d₀ i : ℚ) = d i := fun i => by rw [hd₀, hd, map_natCast]
  have ht := scalarHom_halfParameter (k := k)
  obtain ⟨Θ, hΘ, hE, hF, hH⟩ := UhB.exists_ringHom_semilinear_of_eq (algebraMap ℚ k)
    isUnit_one C (halfParameter ℚ) ht
  have hK := UhB.map_K_of_semilinear (algebraMap ℚ k) isUnit_one C (halfParameter ℚ) ht Θ hΘ hH
  have hK' := UhB.map_K_inv_of_semilinear (algebraMap ℚ k) isUnit_one C (halfParameter ℚ) ht Θ
    hΘ hH
  have e := fun x => equiv_mk_freeChange hd₀ hd Θ hΘ hE hF hH
    (braidWord C.toOther.a d₀ (w.take r) x)
  simp only [change_braidWord hf, equiv_braidWord hd₀ hC] at e
  have hu := fun i n => UhB.isUnit_qFactorial_q_pow ℚ (halfParameter ℚ) (C.d i) n
  constructor
  · have e' := UhB.posRootVector_eq_foldr_braidHom hC (constantCoeff_halfParameter_ne_zero ℚ) w r
    rw [← equiv_E hd₀] at e'
    have e'' := (e (freeE (w.get r))).trans (congrArg Θ e'.symm)
    rw [UhB.posRootVector, QuantumGroup.map_rootVectorE_of_semilinear _ Θ hΘ _ C hu,
      UhB.units_map_scalarHom_q, ht, freeChange_freeE] at e''
    simp only [hE, hF, hK, hK'] at e''
    exact e''
  · have e' := UhB.negRootVector_eq_foldr_braidHom hC (constantCoeff_halfParameter_ne_zero ℚ) w r
    rw [← equiv_F hd₀] at e'
    have e'' := (e (freeF (w.get r))).trans (congrArg Θ e'.symm)
    rw [UhB.negRootVector, QuantumGroup.map_rootVectorF_of_semilinear _ Θ hΘ _ C hu,
      UhB.units_map_scalarHom_q, ht, freeChange_freeF] at e''
    simp only [hE, hF, hK, hK'] at e''
    exact e''

end RootVector

end BaseChange

end Published2.Links.FormalUh
