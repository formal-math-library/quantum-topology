import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallDimension
import Canon.QuantumGroup.ReducedLusztigHopf

/-!
# The small quantum group as a quotient of the quantum group

At a root of unity `q` of odd order `l` the quantum group `U_q` maps onto the small quantum group
with `K_i ^ l = 1`, and this map respects the coproducts.

## Main statements

* `QuantumGroup.CartanDatum.exists_toReducedSmallQuantumGroup`: the map.
-/

noncomputable section

open Coalgebra

namespace QuantumGroup.CartanDatum

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) {l : ℕ}

/-- **The small quantum group as a quotient of `U_q`**: the generators `E_i`, `F_i` and `K_μ` map to
the elements of the same name, and this is compatible with the coproducts. -/
theorem exists_toReducedSmallQuantumGroup (hprim : ∀ i, IsPrimitiveRoot (q ^ C.d i) l)
    (hodd : Odd l) (hl : 1 < l) :
    ∃ σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] C.reducedSmallQuantumGroup ℂ q l,
      Function.Surjective σ ∧
      (∀ u, comul (R := ℂ) (σ u) =
        Algebra.TensorProduct.map σ σ (Uq.comul ℂ q (RootDatum.rootLattice C) u)) ∧
      (∀ i, (σ (Uq.E ℂ q _ i) : C.reducedLusztigQuantumGroup ℂ q l) =
        reducedLusztigQuantumGroup.mk C ℂ q l (lusztigQuantumGroup.E C ℂ q i 1)) ∧
      (∀ i, (σ (Uq.F ℂ q _ i) : C.reducedLusztigQuantumGroup ℂ q l) =
        reducedLusztigQuantumGroup.mk C ℂ q l (lusztigQuantumGroup.F C ℂ q i 1)) ∧
      ∀ μ, (σ (Uq.K ℂ q _ μ) : C.reducedLusztigQuantumGroup ℂ q l) =
        C.toReduced q l (RestrictedUq.K (RootDatum.rootLattice C) ℂ q μ) := by
  obtain ⟨σ₀, hrange, hE, hF, hK⟩ : ∃ σ₀ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ]
      C.reducedLusztigQuantumGroup ℂ q l, σ₀.range = C.reducedSmallQuantumGroup ℂ q l ∧
      (∀ i, σ₀ (Uq.E ℂ q _ i) =
        reducedLusztigQuantumGroup.mk C ℂ q l (lusztigQuantumGroup.E C ℂ q i 1)) ∧
      (∀ i, σ₀ (Uq.F ℂ q _ i) =
        reducedLusztigQuantumGroup.mk C ℂ q l (lusztigQuantumGroup.F C ℂ q i 1)) ∧
      ∀ μ, σ₀ (Uq.K ℂ q _ μ) =
        C.toReduced q l (RestrictedUq.K (RootDatum.rootLattice C) ℂ q μ) := by
    have hne := RestrictedUq.val_sub_inv_ne_zero q hprim hodd hl
    refine ⟨(C.toReduced q l).comp (RestrictedUq.ofUq (RootDatum.rootLattice C) ℂ q hne), ?_,
      fun i => congrArg (C.toReduced q l) (RestrictedUq.ofUq_E _ _ _ hne i),
      fun i => congrArg (C.toReduced q l) (RestrictedUq.ofUq_F _ _ _ hne i),
      fun μ => congrArg (C.toReduced q l) (RestrictedUq.ofUq_K _ _ _ hne μ)⟩
    rw [reducedSmallQuantumGroup, smallQuantumGroup_eq_range_ofUq C q hprim hodd hl]
    exact AlgHom.range_comp _ _
  have hΔ : (Bialgebra.comulAlgHom ℂ (C.reducedLusztigQuantumGroup ℂ q l)).comp σ₀ =
      (Algebra.TensorProduct.map σ₀ σ₀).comp (Uq.comul ℂ q (RootDatum.rootLattice C)) := by
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, Uq.comul_E, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, map_one, hE, hK]
      refine (reducedLusztigQuantumGroup.comul_mk C q l _).trans ?_
      refine (congrArg _ (RestrictedUq.comul_E_one (RootDatum.rootLattice C) ℂ q i)).trans ?_
      refine (map_add (Algebra.TensorProduct.map (C.toReduced q l) (C.toReduced q l)) _ _).trans ?_
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, Uq.comul_F, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, map_one, hF, hK]
      refine (reducedLusztigQuantumGroup.comul_mk C q l _).trans ?_
      refine (congrArg _ (RestrictedUq.comul_F_one (RootDatum.rootLattice C) ℂ q i)).trans ?_
      refine (map_add (Algebra.TensorProduct.map (C.toReduced q l) (C.toReduced q l)) _ _).trans ?_
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, Uq.comul_K, Algebra.TensorProduct.map_tmul, hK]
      refine (reducedLusztigQuantumGroup.comul_mk C q l _).trans ?_
      exact congrArg _ (RestrictedUq.comul_K (RootDatum.rootLattice C) ℂ q μ)
  have hmem : ∀ u, σ₀ u ∈ C.reducedSmallQuantumGroup ℂ q l := fun u => hrange ▸ ⟨u, rfl⟩
  refine ⟨σ₀.codRestrict _ hmem, fun u => ?_, fun u => ?_, hE, hF, hK⟩
  · obtain ⟨a, ha⟩ := (SetLike.ext_iff.1 hrange _).2 u.2
    exact ⟨a, Subtype.ext ha⟩
  · have : IsFractionRing ℂ ℂ := IsFractionRing.idem ℂ ℂ
    refine (C.reducedSmallQuantumGroup ℂ q l).tensorVal_injective (K := ℂ) ?_
    refine (Subalgebra.tensorVal_comulOfFractionRing (K := ℂ) _ _ _).trans ?_
    refine (DFunLike.congr_fun hΔ u).trans ?_
    have h : Algebra.TensorProduct.map σ₀ σ₀ =
        ((C.reducedSmallQuantumGroup ℂ q l).tensorVal (K := ℂ)).comp (Algebra.TensorProduct.map
          (σ₀.codRestrict _ hmem) (σ₀.codRestrict _ hmem)) :=
      Algebra.TensorProduct.ext' fun _ _ => rfl
    exact DFunLike.congr_fun h _

end QuantumGroup.CartanDatum

end
