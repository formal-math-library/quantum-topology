import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalParameter
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Other.Proofs.Lemmas.Algebra.Adic.Parameter
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalAction
import Canon.Published2.UhUniversal

/-!
# Actions of the quantum group on finite free modules

The proofs on the Drinfeld-Kohno theorem extend a homomorphism `φ` from the free algebra on the
symbols `H i`, `E i`, `F i` to a finite free algebra `B` over `k⟦X⟧` to power series. If the
extension kills the relators, it gives a homomorphism from the quantum group over formal power
series. Then the values of the symbols satisfy the official Drinfeld-Jimbo relations with the same
parameters, and the homomorphism is the official one of the universal property.

## Main statements

* `Published2.Links.FormalUh.satisfiesRelations`: the relations.
* `Published2.Links.FormalUh.lift_equiv`: the homomorphisms.
-/

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (genHom genHom_algebraMap genHom_ι preEval preEval_X)

namespace Published2.Links.FormalUh

variable {I : Type*} {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

section Relations

open QuantumGroup.UhB

/-- Elements of a complete algebra satisfy the official relations if the evaluation at them kills
the relators. -/
theorem satisfiesRelations_of_preEval [Algebra ℚ k] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    {C : CartanDatum I} {t : k⟦X⟧} {e f h : I → B}
    (hr : ∀ r ∈ relators k t C, preEval k e f h r = 0) :
    UhUniversal.SatisfiesRelations C t e f h := by
  let ψ := QuantumGroup.UhB.lift k C t e f h hr
  have key : UhUniversal.SatisfiesRelations C t (fun i => ψ (E k C t i)) (fun i => ψ (F k C t i))
      fun i => ψ (H k C t i) :=
    { h_mul_h := fun i j => by rw [← map_mul, H_mul_H, map_mul]
      h_e := fun i j => by rw [← map_mul, ← map_mul, ← map_sub, H_mul_E_sub, map_zsmul]
      h_f := fun i j => by rw [← map_mul, ← map_mul, ← map_sub, H_mul_F_sub, map_neg, map_zsmul]
      e_f := fun i => by rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_cartan]
      e_f_of_ne := fun i j hij => by rw [← map_mul, E_mul_F_of_ne k C t hij, map_mul]
      serre_e := fun i j hij => by rw [← QuantumGroup.map_qSerre, qSerre_E k C t hij, map_zero]
      serre_f := fun i j hij => by rw [← QuantumGroup.map_qSerre, qSerre_F k C t hij, map_zero] }
  simpa only [ψ, lift_E, lift_F, lift_H] using key

end Relations

/-- A finite free algebra over `k⟦X⟧` is complete. -/
theorem isAdicComplete_of_free [Module.Free k⟦X⟧ B] [Module.Finite k⟦X⟧ B] :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B :=
  Canon.isAdicComplete_of_basis (Module.Free.chooseBasis k⟦X⟧ B)

attribute [local instance] isAdicComplete_of_free

variable [Algebra k B] [IsScalarTower k k⟦X⟧ B] (φ : Free I k →ₐ[k] B)

/-- The values of the free algebra. -/
theorem genHom_symbols (a : Free I k) : genHom k (fun i => φ (freeE i)) (fun i => φ (freeF i))
    (fun i => φ (freeH i)) (symbols I k a) = φ a := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgEquiv.commutes, AlgHom.commutes, genHom_algebraMap,
      IsScalarTower.algebraMap_apply k k⟦X⟧ B]
    rfl
  | grade1 x =>
    rcases x with i | i | i
    · exact (congrArg _ (symbols_freeH i)).trans (genHom_ι _ _ _ _)
    · exact (congrArg _ (symbols_freeE i)).trans (genHom_ι _ _ _ _)
    · exact (congrArg _ (symbols_freeF i)).trans (genHom_ι _ _ _ _)
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

variable [Module.Free k⟦X⟧ B] [Module.Finite k⟦X⟧ B]

/-- A homomorphism of rings that takes `X` to `X` and constants to their values is the extension of
the proofs. -/
theorem eq_adicEval {A : Type*} [Ring A] [Algebra k A] {φ : A →ₐ[k] B} {P : PowerSeries A →+* B}
    (hC : ∀ a, P (PowerSeries.C a) = φ a) (hX : P X = (X : k⟦X⟧) • 1) :
    P = (Canon.adicEval φ : PowerSeries A →+* B) :=
  congrArg (fun Φ : PowerSeries A →ₐ[k] B => (Φ : PowerSeries A →+* B))
    (Canon.adicEval_eq φ (AlgHom.mk P fun c => (congrArg P (PowerSeries.algebraMap_apply)).trans
      ((hC _).trans (φ.commutes c))) hC hX)

/-- The extension of a homomorphism to power series is the official one. -/
theorem preEval_series (u : PowerSeries (Free I k)) :
    preEval k (fun i => φ (freeE i)) (fun i => φ (freeF i)) (fun i => φ (freeH i)) (series I k u) =
      Canon.adicEval φ u := by
  have h := eq_adicEval (φ := φ) (P := (preEval k (fun i => φ (freeE i)) (fun i => φ (freeF i))
    fun i => φ (freeH i)).comp (series I k).toRingHom) (fun a => ?_) ?_
  · exact RingHom.congr_fun h u
  · rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, series_C, preEval,
      Hadic.seriesEval_C, genHom_symbols]
  · rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, series_X, preEval_X]

variable [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ} {t : k⟦X⟧}
  (ht : ∀ i, C.d i • t = PowerSeries.C (half d i))
  (h : ∀ r, Rel d C.toOther.a r → Canon.adicEval φ r = 0)

include ht h in
/-- If the extension of `φ` kills the relators of the proofs, the values of the symbols satisfy the
official relations. -/
theorem satisfiesRelations : UhUniversal.SatisfiesRelations C t (fun i => φ (freeE i))
    (fun i => φ (freeF i)) fun i => φ (freeH i) := by
  refine satisfiesRelations_of_preEval ?_
  rw [← series_image_rel_of ht]
  rintro _ ⟨r, hr, rfl⟩
  rw [preEval_series, h r hr]

/-- The homomorphism of the proofs out of the quantum group is the official one of the universal
property, for every parameter. -/
theorem lift_equiv (x : Canon.FormalQuantumGroup C.toOther.a d) :
    UhUniversal.lift C t (satisfiesRelations φ ht h) (parameterEquiv ht x) = liftEval φ h x := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal C.toOther.a d).ringCon) x
  exact preEval_series φ u

end Published2.Links.FormalUh
