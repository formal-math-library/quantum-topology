import Canon.Lemmas.Lie.ClassicalRMatrix.ConstantOperator
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Projection
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleOperator

/-!
# The components of the Casimir tensor for the grading by heights

The operator of the second leg of the component `t_j` of the Casimir tensor is the projection to
the degree `j` of the grading by heights.

## Main results

* `LieAlgebra.BelavinDrinfeld.tensorOperator_comm_coxeterCasimir`: the operator of `t_j`.
* `LieAlgebra.BelavinDrinfeld.sum_range_coxeterCasimir`: the components add up to the Casimir
  tensor.
* `LieAlgebra.BelavinDrinfeld.coxeterCasimir_zero`: the component `t_0`.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeldTriple

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base}
  {B : LinearMap.BilinForm ℂ g} {e : Dual ℂ H → g} {c : ℂ}

/-- A root vector has the degree of the height of its root. -/
theorem mem_heightPart_of_mem_rootSpace (N : ℕ) (β : H.root) {n : ℤ}
    (hn : (N : ℤ) ∣ b.height β - n) {x : g} (hx : x ∈ rootSpace H β.1.1) :
    x ∈ heightPart b N n :=
  Submodule.mem_sup_right
    (Submodule.mem_iSup_of_mem (⟨β, hn⟩ : {β : H.root // (N : ℤ) ∣ b.height β - n}) hx)

/-- The Cartan subalgebra has degree zero. -/
theorem mem_heightPart_zero (N : ℕ) {x : g} (hx : x ∈ H) : x ∈ heightPart b N 0 :=
  Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (dvd_zero (N : ℤ)) hx)

/-- The operator of the component `t_j` of the Casimir tensor. -/
theorem tensorOperator_comm_coxeterCasimir (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm ℂ g x y) (he : IsNormalisedRootVectors B H e) {N : ℕ}
    (hV : IsPeriodicGrading B N (heightPart b N)) (j : ℕ) :
    B.tensorOperator (TensorProduct.comm ℂ g g (coxeterCasimir B b e N (j : ZMod N))) =
      gradingProj N (heightPart b N) j := by
  classical
  let := (rootSystem H).indexNeg
  obtain ⟨hnd, hsymm, -⟩ := nondegenerate_of_eq_mul hc hB
  have hbij := bijective_restrict (H := H) hc hB
  refine linearMap_ext_rootVectors b he.mem_and_ne_zero (fun x hx ↦ ?_) fun k ↦ ?_
  · let BH : LinearMap.BilinForm ℂ H := B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)
    have hrest : BH.tensorOperator (TensorProduct.comm ℂ H H (cartanCasimir B H)) = 1 := by
      refine LinearMap.ext fun a ↦ hbij.1 (LinearMap.ext fun a' ↦ ?_)
      change BH (BH.tensorOperator (TensorProduct.comm ℂ H H (casimirTensor BH)) a) a' = BH a a'
      rw [LinearMap.BilinForm.apply_tensorOperator_comm (B := BH) ⟨fun p q ↦ hsymm.eq _ _⟩,
        LinearMap.BilinForm.tensorOperator_casimirTensor hbij, Module.End.one_apply]
    rw [coxeterCasimir, map_add, map_add, LinearMap.add_apply, map_sum, map_sum,
      LinearMap.sum_apply, Finset.sum_eq_zero fun β _ ↦ ?_, add_zero,
      hV.gradingProj_apply hnd (mem_heightPart_zero N hx)]
    · by_cases hj : (j : ZMod N) = 0
      · have hd : (N : ℤ) ∣ 0 - j := by
          rw [zero_sub, Int.dvd_neg]
          exact_mod_cast (ZMod.natCast_eq_zero_iff j N).mp hj
        rw [if_pos hj, if_pos hd, ← TensorProduct.map_comm,
          tensorOperator_map_incl_apply _ ⟨x, hx⟩, hrest]
        rfl
      · rw [if_neg hj, if_neg]
        · simp
        · rw [zero_sub, Int.dvd_neg, Int.natCast_dvd_natCast]
          exact mt (ZMod.natCast_eq_zero_iff j N).mpr hj
    · split_ifs
      · rw [TensorProduct.comm_tmul, LinearMap.BilinForm.tensorOperator_tmul, ← root_neg,
          (he.form_cartan hB _ hx).1, zero_smul]
      · simp
  · have hk : e ((rootSystem H).root k) ∈ heightPart b N (b.height k) :=
      mem_heightPart_of_mem_rootSpace N k (by simp) (he k).1
    rw [coxeterCasimir, map_add, map_add, LinearMap.add_apply, map_sum, map_sum,
      LinearMap.sum_apply, hV.gradingProj_apply hnd hk, Finset.sum_eq_single k]
    · rw [apply_ite (TensorProduct.comm ℂ g g), map_zero, apply_ite B.tensorOperator, map_zero,
        ← TensorProduct.map_comm]
      have h0 := tensorOperator_map_incl_eq_zero (TensorProduct.comm ℂ H H (cartanCasimir B H))
        fun a ha ↦ (he.form_cartan hB k ha).2
      have hiff : ((b.height k : ℤ) : ZMod N) = ((j : ℕ) : ZMod N) ↔
          (N : ℤ) ∣ b.height k - j := by
        rw [show ((j : ℕ) : ZMod N) = ((j : ℤ) : ZMod N) by norm_cast,
          ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
      rw [apply_ite (fun f : Module.End ℂ g ↦ f (e ((rootSystem H).root k))), h0,
        LinearMap.zero_apply, ite_self, zero_add]
      by_cases h : (N : ℤ) ∣ b.height k - j
      · rw [if_pos (hiff.2 h), if_pos h, TensorProduct.comm_tmul,
          LinearMap.BilinForm.tensorOperator_tmul, he.form_neg_apply hB, if_pos rfl, one_smul]
      · rw [if_neg (mt hiff.1 h), if_neg h, map_zero, map_zero, LinearMap.zero_apply]
    · intro β _ hβ
      split_ifs
      · rw [TensorProduct.comm_tmul, LinearMap.BilinForm.tensorOperator_tmul,
          he.form_neg_apply hB, if_neg hβ, zero_smul]
      · simp
    · simp

open Classical in
/-- The components of one period add up to the Casimir tensor of the form. -/
theorem sum_coxeterCasimir (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm ℂ g x y)
    (hv : IsNormalisedRootVectors B H e) (N : ℕ) [NeZero N] :
    ∑ j : ZMod N, coxeterCasimir B b e N j = casimirTensor B := by
  let := (IsKilling.rootSystem H).indexNeg
  rw [casimirTensor_eq_rootVectors b hc hB hv]
  simp only [coxeterCasimir, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine congrArg _ ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hneg : ∀ β : H.root, b.IsPos (-β) ↔ ¬b.IsPos β := fun β =>
    RootPairing.Base.IsPos.neg_iff_not b β
  let F : H.root → g ⊗[ℂ] g := fun β =>
    if b.IsPos β then e (-(IsKilling.rootSystem H).root β) ⊗ₜ[ℂ]
      e ((IsKilling.rootSystem H).root β) else 0
  let G : H.root → g ⊗[ℂ] g := fun β =>
    if b.IsPos β then 0 else e ((IsKilling.rootSystem H).root β) ⊗ₜ[ℂ]
      e (-(IsKilling.rootSystem H).root β)
  have hFG : ∑ β, F β = ∑ β, G β := by
    refine Fintype.sum_equiv (Equiv.neg _) F G fun β => ?_
    simp only [F, G, Equiv.neg_apply, hneg, BelavinDrinfeldTriple.root_neg, neg_neg]
    split_ifs <;> rfl
  rw [show (∑ β : H.root, if b.IsPos β then e ((IsKilling.rootSystem H).root β) ⊗ₜ[ℂ]
        e (-(IsKilling.rootSystem H).root β) + e (-(IsKilling.rootSystem H).root β) ⊗ₜ[ℂ]
        e ((IsKilling.rootSystem H).root β) else 0) =
      ∑ β : H.root, ((if b.IsPos β then e ((IsKilling.rootSystem H).root β) ⊗ₜ[ℂ]
        e (-(IsKilling.rootSystem H).root β) else 0) + F β) from
    Finset.sum_congr rfl fun β _ => by simp only [F]; split_ifs <;> simp,
    Finset.sum_add_distrib, hFG, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ => by simp only [G]; split_ifs <;> simp

open Classical in
/-- The same sum over the residues below the period. -/
theorem sum_range_coxeterCasimir (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm ℂ g x y)
    (hv : IsNormalisedRootVectors B H e) (N : ℕ) [NeZero N] :
    ∑ j ∈ Finset.range N, coxeterCasimir B b e N (j : ZMod N) = casimirTensor B := by
  rw [← sum_coxeterCasimir hc hB hv N]
  refine Finset.sum_nbij' (fun j ↦ (j : ZMod N)) ZMod.val (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
    (fun j hj ↦ ZMod.val_cast_of_lt (Finset.mem_range.mp hj))
    (fun j _ ↦ ZMod.natCast_zmod_val j) fun _ _ ↦ rfl

/-- For the period of the highest root the component of degree zero is the Casimir tensor of the
Cartan subalgebra. -/
theorem coxeterCasimir_zero {θ : H.root} (hθ : ∀ β : H.root, b.height β ≤ b.height θ) :
    coxeterCasimir B b e ((b.height θ).toNat + 1) 0 =
      TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H) := by
  let := (rootSystem H).indexNeg
  rw [coxeterCasimir, if_pos rfl, add_eq_left]
  refine Finset.sum_eq_zero fun β _ ↦ if_neg fun h ↦ b.height_ne_zero β ?_
  have h1 := hθ β
  have h2 := hθ (-β)
  rw [RootPairing.Base.height_reflectionPerm_self] at h2
  refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) ?_
  rw [abs_lt]
  push_cast
  omega

end LieAlgebra.BelavinDrinfeld

end
