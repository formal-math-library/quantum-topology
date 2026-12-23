/-
The kernel of the map from the affine quantum group to the quantum loop algebra.
-/
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Leading
import Canon.Lemmas.QuantumAffine.Borel.RMatrix

/-!
# The kernel of the map from the affine quantum group to the loop algebra

Let `C` be indecomposable of finite type and `q` not a root of unity.  The map from the quantum
group of the affine datum to the quantum loop algebra has the relations `K_μ = 1`, for `μ` a
multiple of the null root, as its only additional ones.

## Main statements

* `FurtherNotions.triangularSum_eq_zero`: type one modules separate the combinations of triangular
  monomials.
* `FurtherNotions.map_eq_zero_of_isAffineHom`: the kernel.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop TensorProduct
open Finsupp (single linearCombination)

namespace FurtherNotions

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable} (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ)
include hq hΨ

/-- Combinations of raising words with torus parts that act by zero lie in the radical. -/
theorem mem_radical_of_raising (S : Finset (I → ℤ)) (xs : (I → ℤ) → List (Option I) →₀ ℂ)
    (h : ∀ (W : TypeOneModule C q) (w : W), ∑ ν ∈ S,
      W.loopEnd (Ψ (Words.eval (Uq.E ℂ q _) (xs ν) * Uq.K ℂ q _ (affineWeight ν))) w = 0)
    {ν : I → ℤ} (hν : ν ∈ S) : xs ν ∈ Words.radical q (C.affineExtension hC hind) := by
  refine mem_radical_of_mem_moduleKernel hC hind hq hΨ.path
    (mem_moduleKernel_of_sum hC hind hq hΨ.path S xs (fun W w => ?_) hν)
  refine (Finset.sum_congr rfl fun ν _ => ?_).trans (h W w)
  have hE : ∀ o, Ψ (Uq.E ℂ q _ o) = toLoop C q (affineE C q l j o) := by
    rintro (_ | i)
    exacts [hΨ.map_E_none, hΨ.map_E i]
  rw [map_mul, Words.map_eval, hΨ.map_K, finiteWeight_affineWeight, funext hE, ← Words.map_eval,
    ← map_mul, loopEnd_toLoop]

/-- The exchange of the two halves sends the lowering generators to multiples of the raising
ones. -/
theorem exists_flip_F : ∃ d : Option I → ℂ, (∀ o, d o ≠ 0) ∧
    ∀ o, Loop.flip C q (Ψ (Uq.F ℂ q _ o)) = d o • Ψ (Uq.E ℂ q _ o) := by
  obtain ⟨c, hc, hcf⟩ := hΨ.map_F_none
  have h0 := swapHom_eZero hC hind hq hΨ.path (toLoop_cHalf (C := C) (q := q))
  rw [← descend_toLoop _ (swapHom_cHalf toLoop_cHalf 1)] at h0
  set a : ℂˣ := ∏ i, (qPow C q i ^ C.toWeight C.highestRoot i) ^ C.highestRoot i
  refine ⟨fun o => o.elim (c * a) fun _ => 1, ?_, ?_⟩
  · rintro (_ | i)
    exacts [mul_ne_zero hc a.ne_zero, one_ne_zero]
  · rintro (_ | i)
    · rw [hcf, h0, map_smul, map_smul, hΨ.map_E_none, smul_smul]
      exact congrArg _ (flip_flip _)
    · rw [hΨ.map_F, hΨ.map_E]
      refine (flip_xgen (-1) i 0).trans ?_
      rw [neg_neg, neg_zero]
      exact (one_smul _ _).symm

/-- Combinations of lowering words that act by zero lie in the radical. -/
theorem mem_radical_of_lowering {x : List (Option I) →₀ ℂ}
    (h : ∀ (V : TypeOneModule C q) (v : V), V.loopEnd (Ψ (Words.eval (Uq.F ℂ q _) x)) v = 0) :
    x ∈ Words.radical q (C.affineExtension hC hind) := by
  obtain ⟨d, hd, hde⟩ := exists_flip_F hq hΨ
  have hmem : Words.scale (fun m => (m.map d).prod) x ∈
      Words.radical q (C.affineExtension hC hind) := by
    refine mem_radical_of_mem_moduleKernel hC hind hq hΨ.path (mem_moduleKernel.2 fun V v => ?_)
    obtain ⟨V', e, he⟩ :=
      exists_pullback (Loop.flip C q) (-1) (fun i => flip_kgen i) (zpow_one q).symm V
    have h1 := h V' (e v)
    rw [he, e.map_eq_zero_iff, Words.map_eval, Words.map_eval, funext hde, eval_smul_family] at h1
    have hE : ∀ o, Ψ (Uq.E ℂ q _ o) = toLoop C q (affineE C q l j o) := by
      rintro (_ | i)
      exacts [hΨ.map_E_none, hΨ.map_E i]
    rwa [funext hE, ← Words.map_eval, loopEnd_toLoop] at h1
  have h' := Words.scale_mem_radical q _ (fun m => (m.map d).prod⁻¹) hmem
  convert h' using 1
  refine Finsupp.ext fun w => ?_
  have hne : ((w : Multiset (Option I)).map d).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun hm => ?_
    obtain ⟨o, -, ho⟩ := Multiset.mem_map.1 hm
    exact hd o ho
  rw [Words.scale_apply, Words.scale_apply, inv_mul_cancel_left₀ hne]

omit hΨ in
/-- The radical goes to zero at the generators of the affine quantum group. -/
theorem eval_eq_zero_of_mem_radical {x : List (Option I) →₀ ℂ}
    (hx : x ∈ Words.radical q (C.affineExtension hC hind)) :
    Words.eval (Uq.E ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))) x = 0 ∧
      Words.eval (Uq.F ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))) x = 0 := by
  rw [Words.radical_eq_serreSub_of_fintype (RootDatum.rootLattice (C.affineExtension hC hind))
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
    (LatticeDatum.exists_weight_root_ne_zero _)] at hx
  exact ⟨(Words.eval_E_eq_zero_iff q _ x).2 hx, (Words.eval_F_eq_zero_iff q _ x).2 hx⟩

/-- The leading part of a combination that acts by zero vanishes. -/
theorem triangularSum_leading_eq_zero {X : List (Option I) × List (Option I) × (I → ℤ) →₀ ℂ}
    {N : ℕ} (hN : ∀ s ∈ X.support, s.1.length ≤ N)
    (hX : ∀ V : TypeOneModule C q, V.loopEnd (Ψ (triangularSum q hC hind X)) = 0) :
    triangularSum q hC hind (X.filter fun s => s.1.length = N) = 0 := by
  classical
  have hlead := leading_eq_zero hq hΨ hN hX
  let f : List (Option I) × List (Option I) × (I → ℤ) →
      Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) := fun s =>
    (s.1.map (Uq.F ℂ q _)).prod
  let e : List (Option I) × List (Option I) × (I → ℤ) →
      Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) := fun s =>
    (s.2.1.map (Uq.E ℂ q _)).prod
  let K : (I → ℤ) → Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) := fun μ =>
    Uq.K ℂ q _ (affineWeight μ)
  set T := X.support.filter fun s => s.1.length = N
  set S := T.image fun s => s.2.2
  have hTS : ∀ s ∈ T, s.2.2 ∈ S := fun s hs => Finset.mem_image_of_mem _ hs
  have key : ∀ μ ∈ S, ∑ s ∈ T with s.2.2 = μ, X s • (e s ⊗ₜ[ℂ] f s) = 0 := by
    intro μ hμ
    refine eq_zero_of_forall_dual_left _ fun P => ?_
    -- the combination of lowering words that a functional on the second factor leaves
    set x : List (Option I) →₀ ℂ := ∑ s ∈ T with s.2.2 = μ, single s.1 (X s * P (e s)) with hx
    have hxf : Words.eval (Uq.F ℂ q _) x = ∑ s ∈ T with s.2.2 = μ, (X s * P (e s)) • f s := by
      rw [hx, map_sum]
      exact Finset.sum_congr rfl fun s _ => Words.eval_single _ _ _
    suffices h : x ∈ Words.radical q (C.affineExtension hC hind) by
      have h0 := (eval_eq_zero_of_mem_radical hq h).2
      rw [hxf] at h0
      rw [← h0]
      simp [mul_smul]
    refine mem_radical_of_lowering hq hΨ fun V v => ?_
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => ?_
    set v' := V.loopEnd (Ψ (K (-μ))) v with hv'
    have hv : ∀ z, V.loopEnd (Ψ (z * K μ)) v' = V.loopEnd (Ψ z) v := fun z => by
      have hμ : K μ * K (-μ) = 1 := by
        have h : affineWeight (-μ) = -affineWeight μ := by
          refine Finsupp.ext fun o => ?_
          cases o <;> simp [affineWeight]
        simp only [K]
        rw [h, Uq.K_mul_K_neg]
      rw [hv', ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc, hμ, mul_one]
    -- the combinations of raising words that a functional on the first factor leaves
    let ys : (I → ℤ) → List (Option I) →₀ ℂ := fun ν => ∑ s ∈ T with s.2.2 = ν,
      single s.2.1 (X s * L (V.loopEnd (Ψ (f s * K ν)) v'))
    have hys : ∀ ν, Words.eval (Uq.E ℂ q _) (ys ν) = ∑ s ∈ T with s.2.2 = ν,
        (X s * L (V.loopEnd (Ψ (f s * K ν)) v')) • e s := fun ν => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => Words.eval_single _ _ _
    have hy := mem_radical_of_raising hq hΨ S ys (fun W w => ?_) hμ
    · have h0 := congrArg P (eval_eq_zero_of_mem_radical hq hy).1
      rw [hys, map_sum, map_zero] at h0
      rw [hxf, map_sum, map_sum, LinearMap.sum_apply, map_sum, ← h0]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hv, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
        smul_eq_mul, mul_right_comm]
    · have h0 := congrArg (fun t => TensorProduct.lid ℂ W (L.rTensor W t)) (hlead V W v' w)
      simp only [map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero] at h0
      rw [← h0, ← Finset.sum_fiberwise_of_maps_to hTS]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hys, Finset.sum_mul, map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain rfl := (Finset.mem_filter.1 hs).2
      rw [smul_mul_assoc, map_smul, map_smul, LinearMap.smul_apply, mul_smul]
  have hsum : triangularSum q hC hind (X.filter fun s => s.1.length = N) =
      ∑ s ∈ T, X s • (f s * e s * K s.2.2) := by
    rw [triangularSum, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.support_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finsupp.filter_apply_pos (fun s => s.1.length = N) X (Finset.mem_filter.1 hs).2]
    rfl
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hTS]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have h := congrArg (fun t => LinearMap.mul' ℂ _ (TensorProduct.comm ℂ _ _ t) * K μ) (key μ hμ)
  simp only [map_sum, map_smul, TensorProduct.comm_tmul, LinearMap.mul'_apply, map_zero, zero_mul,
    Finset.sum_mul, smul_mul_assoc] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]

/-- **Type one modules separate the combinations of triangular monomials.** -/
theorem triangularSum_eq_zero {X : List (Option I) × List (Option I) × (I → ℤ) →₀ ℂ}
    (hX : ∀ V : TypeOneModule C q, V.loopEnd (Ψ (triangularSum q hC hind X)) = 0) :
    triangularSum q hC hind X = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ X.support, s.1.length < N :=
    ⟨X.support.sup (fun s => s.1.length) + 1, fun s hs =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun s => s.1.length) hs)⟩
  induction N generalizing X with
  | zero =>
    rw [Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun s hs =>
      Nat.not_lt_zero _ (hN s hs)), map_zero]
  | succ N ih =>
    have h0 := triangularSum_leading_eq_zero hq hΨ (fun s hs => Nat.le_of_lt_succ (hN s hs)) hX
    have hX' := congrArg (triangularSum q hC hind)
      (X.filter_add_filter_not fun s => s.1.length = N)
    rw [map_add, h0, zero_add] at hX'
    rw [← hX']
    refine ih (fun V => by rw [hX', hX]) fun s hs => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hs
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (hN s hs.1)) hs.2

/-- **The kernel of the map to the loop algebra.**  A homomorphism from the affine quantum group
that sends the torus elements of the multiples of the null root to one vanishes on this kernel. -/
theorem map_eq_zero_of_isAffineHom {A : Type*} [Ring A] [Algebra ℂ A]
    (g : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] A)
    (hg : ∀ μ, C.finiteWeight μ = 0 → g (Uq.K ℂ q _ μ) = 1)
    {z : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))} (hz : Ψ z = 0) : g z = 0 := by
  have key : ∃ X, Ψ (triangularSum q hC hind X) = Ψ z ∧ g (triangularSum q hC hind X) = g z := by
    clear hz
    have hz : z ∈ Submodule.span ℂ (Set.range (triangular q _)) :=
      span_triangular q (RootDatum.rootLattice (C.affineExtension hC hind)) ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨X, hX, hX'⟩ := ha
      obtain ⟨Y, hY, hY'⟩ := hb
      exact ⟨X + Y, by simp [hX, hY], by simp [hX', hY']⟩
    | smul c a _ ha =>
      obtain ⟨X, hX, hX'⟩ := ha
      exact ⟨c • X, by simp [hX], by simp [hX']⟩
    | mem a ha =>
      obtain ⟨⟨w, w', μ⟩, rfl⟩ := ha
      have h0 : C.finiteWeight (μ - affineWeight (C.finiteWeight μ)) = 0 := by
        rw [map_sub, finiteWeight_affineWeight, sub_self]
      have hK : Uq.K ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) μ =
          Uq.K ℂ q _ (affineWeight (C.finiteWeight μ)) *
            Uq.K ℂ q _ (μ - affineWeight (C.finiteWeight μ)) := by
        rw [Uq.K_mul_K, add_sub_cancel]
      refine ⟨single (w, w', C.finiteWeight μ) 1, ?_, ?_⟩
      · have h1 : Ψ (Uq.K ℂ q _ (μ - affineWeight (C.finiteWeight μ))) = 1 := by
          rw [hΨ.map_K, h0, kWeight_zero, Units.val_one, map_one]
        simp [triangularSum, triangular, hK, h1]
      · simp [triangularSum, triangular, hK, hg _ h0]
  obtain ⟨X, hX, hX'⟩ := key
  rw [← hX', triangularSum_eq_zero hq hΨ fun V => by rw [hX, hz, map_zero], map_zero]

end FurtherNotions
