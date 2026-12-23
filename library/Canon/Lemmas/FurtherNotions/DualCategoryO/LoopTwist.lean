/-
The antipode between the quantum loop algebras at inverse parameters.
-/
import Canon.Lemmas.Checks.QuantumAffine.Borel.Nodes
import Canon.Lemmas.GarsideBaxter.Borel.InvertParameter

/-!
# The antipode between the loop algebras at `q⁻¹` and `q`

Let `q q' = 1` and let `ι` be the anti-isomorphism of the quantum loop algebras at `q'` and `q` that
fixes the generators.  The antipode followed by `ι` is a homomorphism of algebras `τ`, with
`τ(k) = k⁻¹`, `τ(e) = -k⁻¹ e` and `τ(f) = -f k` for the generators of all nodes.

## Main definitions

* `FurtherNotions.GradedDual.IsLoopTwist`: the values of `τ` on the generators.

## Main statements

* `FurtherNotions.GradedDual.isNodeZeroPair_invert`: `ι` on the generators of the node `0`.
* `FurtherNotions.GradedDual.exists_isLoopTwist`, `FurtherNotions.GradedDual.IsLoopTwist.surjective`: the
  homomorphism exists and is surjective.
-/

open MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel

namespace FurtherNotions.GradedDual

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q q' : ℂˣ}
  (hqq : q * q' = 1) (hqq' : q' * q = 1)

/-- The anti-isomorphism fixes the `k_o` of all nodes. -/
theorem invertLoop_nodeK (s : ℤˣ) (o : Option I) :
    invertLoop hqq (nodeK C q s o : QuantumLoop C q) =
      op (nodeK C q' s o : QuantumLoop C q') := by
  cases o with
  | none => exact invertLoop_kMonomial hqq _
  | some i => exact invertLoop_k hqq s i

include hqq' in
/-- **The anti-isomorphism takes a pair of generators of the node `0` to one.** -/
theorem isNodeZeroPair_invert {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) :
    IsNodeZeroPair C q' (unop (invertBorel hqq hqq' e₀)) (unop (invertLoop hqq f₀)) := by
  obtain ⟨l, j, hpath, ⟨a, ha⟩, ⟨b, hb⟩, hrel⟩ := h
  obtain ⟨d, hd⟩ := invertLoop_eZero (C := C) hqq l j
  obtain ⟨d', hd'⟩ := invertLoop_fZero (C := C) hqq l j
  refine ⟨l, j, hpath, ⟨a * d, ?_⟩, ⟨b * d', ?_⟩, ?_⟩
  · rw [coe_unop_invertBorel, ha, map_smul, hd, ← op_smul, unop_op, smul_smul, Units.val_mul]
  · rw [hb, map_smul, hd', ← op_smul, unop_op, smul_smul, Units.val_mul]
  · have h := congrArg (fun z => unop (invertLoop hqq z)) hrel
    have hk : ∀ s, invertLoop hqq (QuantumAffine.Borel.kZero C q s : QuantumLoop C q) =
        op (QuantumAffine.Borel.kZero C q' s : QuantumLoop C q') := fun s =>
      invertLoop_nodeK hqq s none
    simp only [map_smul, map_sub, map_mul, hk, unop_smul, unop_sub, unop_mul, unop_op] at h
    have hv : ∀ n : ℤ, q' ^ n = (q ^ n)⁻¹ := fun n => by
      rw [eq_inv_of_mul_eq_one_right hqq, inv_zpow]
    rw [coe_unop_invertBorel, ← h, hv, inv_inv]
    module

/-- The homomorphism `τ` from the loop algebra at `q'` to the one at `q` is the antipode on the
generators `k_o`, `e_o`, `f_o` of all nodes: `τ(k) = k⁻¹`, `τ(e) = -k⁻¹ e` and `τ(f) = -f k`. -/
structure IsLoopTwist (e₀ : borel C q') (f₀ : QuantumLoop C q')
    (τ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q) : Prop where
  /-- The generators of the node `0`. -/
  pair : IsNodeZeroPair C q' e₀ f₀
  /-- The value on the `k_o`. -/
  map_k (s : ℤˣ) (o : Option I) : τ (nodeK C q' s o) = nodeK C q (-s) o
  /-- The value on the `e_o`. -/
  map_e (o : Option I) : τ (nodeE C q' e₀ o) =
    -((nodeK C q (-1) o : QuantumLoop C q) * nodeE C q (unop (invertBorel hqq' hqq e₀)) o)
  /-- The value on the `f_o`. -/
  map_f (o : Option I) : τ (nodeF C q' f₀ o) =
    -(nodeF C q (unop (invertLoop hqq' f₀)) o * (nodeK C q 1 o : QuantumLoop C q))

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq' : ¬ IsOfFinOrder q')
include hC hind hq'

/-- **The antipode between the loop algebras at inverse parameters exists.** -/
theorem exists_isLoopTwist {e₀ : borel C q'} {f₀ : QuantumLoop C q'}
    (h : IsNodeZeroPair C q' e₀ f₀) :
    ∃ τ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q, IsLoopTwist hqq hqq' e₀ f₀ τ := by
  obtain ⟨Φ, hK, hE, hF, -⟩ := Checks.QuantumAffine.Borel.exists_algEquiv_borel hC hind hq' h
  have hqn : ∀ n : ℤ, q' ^ n = 1 → n = 0 := fun n h => by
    by_contra hn
    exact hq' (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, h⟩)
  let Ψ := Φ.toAlgHom.comp (ChevalleyLoop.ofUq hqn)
  let g := (AlgHom.opComm ((invertLoop (C := C) hqq').comp Ψ)).comp
    (Uq.antipode ℂ q' (RootDatum.rootLattice (C.affineExtension hC hind)))
  have hg : ∀ z, g z = unop (invertLoop hqq' (Ψ (unop (Uq.antipode ℂ q' _ z)))) := fun _ => rfl
  have hΨK : ∀ (s : ℤˣ) o, Ψ (Uq.K ℂ q' _ (Finsupp.single o (s : ℤ))) = nodeK C q' s o :=
    fun s o => (congrArg Φ (ChevalleyLoop.ofUq_K_single hqn s o)).trans (hK s o)
  have hΨE : ∀ o, Ψ (Uq.E ℂ q' _ o) = nodeE C q' e₀ o := fun o =>
    (congrArg Φ (ChevalleyLoop.ofUq_E hqn o)).trans (hE o)
  have hΨF : ∀ o, Ψ (Uq.F ℂ q' _ o) = nodeF C q' f₀ o := fun o =>
    (congrArg Φ (ChevalleyLoop.ofUq_F hqn o)).trans (hF o)
  obtain ⟨T, hT⟩ := ChevalleyLoop.exists_comp_ofUq (a := kacLabel C) hqn g (by
    rw [hg, Uq.antipode_K, unop_op, ← neg_one_zsmul]
    exact (congrArg (fun z => unop (invertLoop hqq' (Φ z))) (ChevalleyLoop.ofUq_K_smul hqn _)).trans
      (by simp))
  have hτ : ∀ z, T (Φ.symm (Ψ z)) = g z := fun z =>
    (congrArg T (Φ.symm_apply_apply _)).trans (DFunLike.congr_fun hT z)
  have hroot : ∀ o, (RootDatum.rootLattice (C.affineExtension hC hind)).root o =
      Finsupp.single o ((1 : ℤˣ) : ℤ) := fun o => LatticeDatum.rootLattice_root _ o
  have hroot' : ∀ o, -(RootDatum.rootLattice (C.affineExtension hC hind)).root o =
      Finsupp.single o ((-1 : ℤˣ) : ℤ) := fun o => by
    rw [hroot, ← Finsupp.single_neg]
    rfl
  refine ⟨T.comp Φ.symm.toAlgHom, h, fun s o => ?_, fun o => ?_, fun o => ?_⟩
  · refine ((congrArg (fun z => T (Φ.symm z)) (hΨK s o)).symm.trans (hτ _)).trans ?_
    rw [hg, Uq.antipode_K, unop_op, ← Finsupp.single_neg, ← Units.val_neg, hΨK, invertLoop_nodeK,
      unop_op]
  · refine ((congrArg (fun z => T (Φ.symm z)) (hΨE o)).symm.trans (hτ _)).trans ?_
    rw [hg, Uq.antipode_E, unop_op, map_neg, map_mul, hroot', hΨE, hΨK, map_neg, map_mul, unop_neg,
      unop_mul, invertLoop_nodeK, unop_op]
    congr 2
    cases o with
    | none => rfl
    | some i => exact congrArg unop (invertLoop_x hqq' 1 i 0)
  · refine ((congrArg (fun z => T (Φ.symm z)) (hΨF o)).symm.trans (hτ _)).trans ?_
    rw [hg, Uq.antipode_F, unop_op, map_neg, map_mul, hroot, hΨF, hΨK, map_neg, map_mul, unop_neg,
      unop_mul, invertLoop_nodeK, unop_op]
    congr 2
    cases o with
    | none => rfl
    | some i => exact congrArg unop (invertLoop_x hqq' (-1) i 0)

variable {hqq hqq'} in
/-- **The antipode between the loop algebras is surjective.** -/
theorem IsLoopTwist.surjective {e₀ : borel C q'} {f₀ : QuantumLoop C q'}
    {τ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q} (h : IsLoopTwist hqq hqq' e₀ f₀ τ) :
    Function.Surjective τ := by
  have hq : ¬ IsOfFinOrder q := by
    rwa [eq_inv_of_mul_eq_one_right hqq', isOfFinOrder_inv_iff]
  obtain ⟨Φ, hK', hE', hF', -⟩ := Checks.QuantumAffine.Borel.exists_algEquiv_borel hC hind hq
    (isNodeZeroPair_invert hqq' hqq h.pair)
  have hk : ∀ o, (nodeK C q 1 o : QuantumLoop C q) * (nodeK C q (-1) o : QuantumLoop C q) = 1 :=
    fun o => by
    rw [← hK', ← hK', ← map_mul]
    exact (congrArg Φ (ChevalleyLoop.kUnit o).mul_inv).trans (map_one Φ)
  intro y
  obtain ⟨w, hw⟩ : ∃ w, ChevalleyLoop.mk _ _ _ w = Φ.symm y := RingQuot.mkAlgHom_surjective ℂ _ _
  suffices Φ (ChevalleyLoop.mk _ _ _ w) ∈ τ.range by
    rwa [hw, Φ.apply_symm_apply] at this
  clear hw
  induction w using FreeAlgebra.induction with
  | grade0 c => exact ⟨algebraMap ℂ _ c, by simp⟩
  | grade1 x =>
    rcases x with o | o | ⟨s, o⟩
    · refine ⟨-((nodeK C q' (-1) o : QuantumLoop C q') * nodeE C q' e₀ o), ?_⟩
      change τ _ = Φ (.of _ _ _ (.e o))
      rw [hE', map_neg, map_mul, h.map_k, h.map_e, neg_neg, mul_neg, neg_neg, ← mul_assoc, hk,
        one_mul]
    · refine ⟨-(nodeF C q' f₀ o * (nodeK C q' 1 o : QuantumLoop C q')), ?_⟩
      change τ _ = Φ (.of _ _ _ (.f o))
      rw [hF', map_neg, map_mul, h.map_k, h.map_f, neg_mul, neg_neg, mul_assoc, hk, mul_one]
    · refine ⟨nodeK C q' (-s) o, ?_⟩
      change τ _ = Φ (.of _ _ _ (.k s o))
      rw [hK', h.map_k, neg_neg]
  | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

end FurtherNotions.GradedDual
