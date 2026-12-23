/-
The generators of the node zero of the quantum loop algebra as Chevalley generators.
-/
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Affine
import Canon.Lemmas.QuantumAffine.NodeZeroPairs

/-!
# The generators of the node zero

The quantum loop algebra is the algebra in the Chevalley generators `e_o`, `f_o`, `k_o^{±1}` of the
nodes of the affine diagram.  The pairs of generators of the node zero are `e_0` and `f_0`, up to a
scalar for `e_0` and its inverse for `f_0`.

## Main statements

* `FurtherNotions.IsUntwistedAffine.exists_algEquiv_isNodeZeroPair_iff`: the comparison.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace FurtherNotions

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : CartanDatum (Option I)}
  {a : Option I → ℕ} (hC : C.IsFiniteType) (hind : C.IsIndecomposable)

include hC hind in
/-- **The generators of the node zero.**  The algebra with the generators `e_o`, `f_o`, `k_o^{±1}`
of the nodes of the affine diagram and the relations of Drinfeld and Jimbo is isomorphic to the
quantum loop algebra, with `e_i`, `f_i`, `k_i` going to `x⁺_{i,0}`, `x⁻_{i,0}`, `k_i`; and the pairs
of generators of the node zero are the images of `c e_0` and `c⁻¹ f_0`, `c ≠ 0`. -/
theorem IsUntwistedAffine.exists_algEquiv_isNodeZeroPair_iff (h : IsUntwistedAffine C D a)
    {q : ℂˣ} (hq : ¬ IsOfFinOrder q) : ∃ Φ : ChevalleyLoop D a q ≃ₐ[ℂ] QuantumLoop C q,
      (∀ i, Φ (.of _ _ _ (.e (some i))) = toLoop C q (x C q 1 i 0)) ∧
      (∀ i, Φ (.of _ _ _ (.f (some i))) = toLoop C q (x C q (-1) i 0)) ∧
      (∀ i, Φ (.of _ _ _ (.k 1 (some i))) = toLoop C q (k C q 1 i)) ∧
      ∀ (e₀ : borel C q) (f₀ : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ ↔
        ∃ c : ℂˣ, (e₀ : QuantumLoop C q) = (c : ℂ) • Φ (.of _ _ _ (.e none)) ∧
          f₀ = ((c⁻¹ : ℂˣ) : ℂ) • Φ (.of _ _ _ (.f none)) := by
  obtain ⟨rfl, rfl⟩ := (isUntwistedAffine_iff hC hind).1 h
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨l, j, -, -, hpath, -⟩ := exists_path_commutator.{0} hC hind hqi
  obtain ⟨Φ, hE, hF, hK, hE0, hK0, b, hb, hF0⟩ := exists_chevalleyLoop_algEquiv hC hind hq hpath
  refine ⟨Φ, hE, hF, hK, ?_⟩
  have hpair (c : ℂˣ) (e₀ : borel C q)
      (he : (e₀ : QuantumLoop C q) = (c : ℂ) • Φ (.of _ _ _ (.e none))) :
      IsNodeZeroPair C q e₀ (((c⁻¹ : ℂˣ) : ℂ) • Φ (.of _ _ _ (.f none))) := by
    refine ⟨l, j, hpath, ⟨c, he.trans (by rw [hE0])⟩, ⟨c⁻¹ * Units.mk0 b hb, by
      rw [hF0, smul_smul, Units.val_mul, Units.val_mk0]⟩, ?_⟩
    have hrel := congrArg Φ (ChevalleyLoop.mk_rel (a := kacLabel C) (q := q)
      (.e_f (D := C.affineExtension hC hind) none))
    simp only [map_sub, map_mul, map_smul, ChevalleyLoop.mk_ι] at hrel
    have hk : Φ (.of _ _ _ (.k (-1) none)) = toLoop C q (kTheta C q l j 1) := by
      refine left_inv_eq_right_inv (a := Φ (.of _ _ _ (.k 1 none))) ?_ ?_
      · rw [← map_mul]
        exact (congrArg Φ (ChevalleyLoop.kUnit none).inv_mul).trans (map_one Φ)
      · rw [hK0, ← map_mul, kTheta_one, kTheta_neg_one, kWeight_neg_mul, map_one]
    obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form (hC.isGreatest_highestRoot hind).1
    obtain ⟨hn, hpos⟩ := CartanDatum.rootNorm_highestRoot_eq hC hind
    have hv : ((q ^ (C.rootNorm C.highestRoot / 2) : ℂˣ) : ℂ) -
        ((q ^ (C.rootNorm C.highestRoot / 2))⁻¹ : ℂˣ) ≠ 0 := by
      rw [hi, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast, Units.val_inv_eq_inv_val]
      exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hqi i)
    have hd : q ^ (C.affineExtension hC hind).d none = q ^ (C.rootNorm C.highestRoot / 2) := by
      rw [hn, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast]
      rfl
    rw [coe_kZero hpath, coe_kZero hpath, neg_neg, he, smul_mul_smul_comm, smul_mul_smul_comm,
      Units.mul_inv, Units.inv_mul, one_smul, one_smul, hrel, hd, smul_inv_smul₀ hv, hK0, hk]
  refine fun e₀ f₀ => ⟨fun h => ?_, ?_⟩
  · have hmem : Φ (.of _ _ _ (.e none)) ∈ borel C q := by
      rw [hE0]
      exact Algebra.subset_adjoin (.inr (.inr ⟨l, j, hpath, rfl⟩))
    obtain ⟨c, h1, h2⟩ := (hpair 1 ⟨_, hmem⟩ (one_smul ℂ _).symm).exists_eq_smul hC hind hq h
    exact ⟨c, h1, by simpa using h2⟩
  · rintro ⟨c, he, rfl⟩
    exact hpair c e₀ he

end FurtherNotions
