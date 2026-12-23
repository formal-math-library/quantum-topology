/-
The Hopf structure of the quantum group over formal power series of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalPowers
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeDescent

/-!
# The Hopf structure of the quantum group over formal power series

The isomorphism `Published2.Links.FormalUh.equiv` between the quantum group
`Canon.FormalQuantumGroup` of the proofs and the official `QuantumGroup.UhB` at `v = e^{h/2}`
carries the coproduct, the counit and the antipode of the proofs, given on series over a free
algebra, to the official ones.

## Main statements

* `Published2.Links.FormalUh.equiv_antipodeHom`: the antipodes.
* `Published2.Links.FormalUh.square_comul_equiv_mk`: the coproducts.
* `Published2.Links.FormalUh.counit_equiv_mk`: the counits.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ} {C : CartanDatum I}
  (hd : ∀ i, (d i : k) = C.d i)

/-- The antipodes agree. -/
theorem equiv_antipodeHom
    (hsym : ∀ i j, (d i : k) * (C.toOther.a i j : k) = (d j : k) * (C.toOther.a j i : k))
    (hoff : ∀ i j, i ≠ j → C.toOther.a i j ≤ 0)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    equiv hd (antipodeHom hsym hoff x).unop = UhB.antipode k C (halfParameter k) (equiv hd x) := by
  let F : UhB k C (halfParameter k) →ₐ[k⟦X⟧] (UhB k C (halfParameter k))ᵐᵒᵖ :=
    (AlgHom.op (equiv hd).toAlgHom).comp ((antipodeHom hsym hoff).comp (equiv hd).symm.toAlgHom)
  have hF : ∀ y, (F (equiv hd y)).unop = equiv hd (antipodeHom hsym hoff y).unop := fun y => by
    change equiv hd (antipodeHom hsym hoff ((equiv hd).symm (equiv hd y))).unop = _
    rw [AlgEquiv.symm_apply_apply]
  have hS : ∀ y, (UhB.antipodeHom k C (halfParameter k) y).unop =
    UhB.antipode k C (halfParameter k) y := fun _ => rfl
  have e : F = UhB.antipodeHom k C (halfParameter k) := by
    refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    all_goals refine MulOpposite.unop_injective ?_
    · rw [hS, UhB.antipode_E, ← equiv_E hd, hF, antipodeHom_E, map_neg, map_mul, equiv_K_inv]
    · rw [hS, UhB.antipode_F, ← equiv_F hd, hF, antipodeHom_F, map_neg, map_mul, equiv_K]
    · rw [hS, UhB.antipode_H, ← equiv_H hd, hF, antipodeHom_H, map_neg]
  rw [← hF, e, hS]

/-- The coproducts agree: the coproduct of the class of a series is the class of its
comultiplication. -/
theorem square_comul_equiv_mk (u : PowerSeries (Free I k)) :
    square hd (UhB.comul k C (halfParameter k)
        (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u))) =
      tensorMk C.toOther.a d (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d) u) := by
  have := isAdicComplete_tensorPower (a := C.toOther.a) (d := d) (n := 2)
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((square hd).toRingHom.comp ((UhB.comul k C (halfParameter k)).toRingHom.comp
      ((equiv hd).toRingHom.comp (Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom)))
    ((tensorMk C.toOther.a d).toRingHom.comp
      (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d)).toRingHom) ?_ ?_ fun x => ?_)) u
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mk_X]
    change square hd (UhB.comul k C (halfParameter k) (equiv hd ((X : k⟦X⟧) • 1))) = _
    rw [map_smul, map_one, map_smul, map_one, map_smul, map_one]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← mul_one (X : PowerSeries (Free I k)), Canon.HAdic.extend_X_mul, map_one, mul_one,
      tensorMk_X]
  · change square hd (UhB.comul k C (halfParameter k)
      (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C x)))) =
        tensorMk C.toOther.a d (Canon.HAdic.extend (Canon.FormalQuantumGroup.comul d)
          (PowerSeries.C x))
    rw [Canon.HAdic.extend_apply_C]
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [mk_C_algebraMap, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
      change tensorMk C.toOther.a d (scalarSeries (PowerSeries.C c)) = _
      rw [scalarSeries, PowerSeries.map_C, PowerSeries.algebraMap_apply]
    | grade1 x =>
      rcases x with i | i | i
      · change square hd (UhB.comul k C (halfParameter k) (equiv hd (H C.toOther.a d i))) = _
        rw [equiv_H, UhB.comul_H, map_add, square_tmul, square_tmul, map_one, map_one, one_mul,
          mul_one, ← equiv_H hd, legHom_equiv, legHom_equiv, H, tensorLeg_mk, tensorLeg_mk]
        simp [Canon.FormalQuantumGroup.comul]
      · change square hd (UhB.comul k C (halfParameter k) (equiv hd (E C.toOther.a d i))) = _
        rw [equiv_E, UhB.comul_E, map_add, square_tmul, square_tmul, map_one, mul_one,
          ← equiv_E hd, ← equiv_K hd, legHom_equiv, legHom_equiv, legHom_equiv, E, tensorLeg_mk,
          tensorLeg_mk, tensorLeg_mk]
        simp [Canon.FormalQuantumGroup.comul]
      · change square hd (UhB.comul k C (halfParameter k) (equiv hd (F C.toOther.a d i))) = _
        rw [equiv_F, UhB.comul_F, map_add, square_tmul, square_tmul, map_one, one_mul,
          ← equiv_F hd, ← equiv_K_inv hd, legHom_equiv, legHom_equiv, legHom_equiv, F, tensorLeg_mk,
          tensorLeg_mk, tensorLeg_mk]
        simp [Canon.FormalQuantumGroup.comul]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The counits agree: the counit of the class of a series is its image coefficient by
coefficient under the counit of the free algebra. -/
theorem counit_equiv_mk (u : PowerSeries (Free I k)) :
    UhB.counit k C (halfParameter k) (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)) =
      PowerSeries.map (Canon.FormalQuantumGroup.counit I k).toRingHom u := by
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((UhB.counit k C (halfParameter k)).toRingHom.comp
      ((equiv hd).toRingHom.comp (Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom))
    (PowerSeries.map (Canon.FormalQuantumGroup.counit I k).toRingHom) ?_ ?_ fun x => ?_)) u
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mk_X]
    change UhB.counit k C (halfParameter k) (equiv hd ((X : k⟦X⟧) • 1)) = _
    rw [map_smul, map_one, map_smul, map_one, smul_eq_mul, mul_one]
  · rw [PowerSeries.map_X, smul_eq_mul, mul_one]
  · change UhB.counit k C (halfParameter k)
      (equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C x))) =
        PowerSeries.map (Canon.FormalQuantumGroup.counit I k).toRingHom (PowerSeries.C x)
    rw [PowerSeries.map_C]
    change _ = PowerSeries.C (Canon.FormalQuantumGroup.counit I k x)
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [mk_C_algebraMap, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
      rfl
    | grade1 x =>
      rcases x with i | i | i
      · change UhB.counit k C (halfParameter k) (equiv hd (H C.toOther.a d i)) = _
        rw [equiv_H, UhB.counit_H]
        simp [Canon.FormalQuantumGroup.counit]
      · change UhB.counit k C (halfParameter k) (equiv hd (E C.toOther.a d i)) = _
        rw [equiv_E, UhB.counit_E]
        simp [Canon.FormalQuantumGroup.counit]
      · change UhB.counit k C (halfParameter k) (equiv hd (F C.toOther.a d i)) = _
        rw [equiv_F, UhB.counit_F]
        simp [Canon.FormalQuantumGroup.counit]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

end Published2.Links.FormalUh
