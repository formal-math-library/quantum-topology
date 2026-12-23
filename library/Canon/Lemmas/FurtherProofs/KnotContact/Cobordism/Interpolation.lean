/-
Interpolation of tamed structures depends smoothly on them and commutes with linear maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Exists

/-!
# Interpolation of tamed structures

The Cayley transform of tamed structures and its inverse are smooth and commute with linear maps,
and so does interpolation.

## Main results

* `KnotContact.contDiffOn_cayley`, `KnotContact.contDiffOn_uncayley`
* `KnotContact.interpolate_comp`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

theorem cayley_self (J : Phase →L[ℝ] Phase) : cayley J J = 0 := by
  rw [cayley, sub_self, ContinuousLinearMap.zero_comp]

theorem uncayley_zero (J : Phase →L[ℝ] Phase) : uncayley J 0 = J := by
  rw [uncayley, sub_zero, add_zero, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.id_comp]

theorem combination_cayley_self (J J' : Phase →L[ℝ] Phase) (t : ℝ) :
    (1 - t) • cayley J J + t • cayley J J' = t • cayley J J' := by
  rw [cayley_self]
  module

theorem IsCompatible.isInvertible_sub_smul_cayley {J J' : Phase →L[ℝ] Phase} (h : IsCompatible J)
    (h' : IsTamed J') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ContinuousLinearMap.id ℝ Phase - t • cayley J J').IsInvertible := by
  rw [← combination_cayley_self]
  exact (h.isContraction_combination (h.isContraction_cayley h.toIsTamed)
    (h.isContraction_cayley h') ht).isInvertible_sub

/-- The Cayley transform is smooth. -/
theorem contDiffOn_cayley : ContDiffOn ℝ ∞
    (fun q : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) => cayley q.1 q.2)
    {q | (q.2 + q.1).IsInvertible} :=
  (contDiff_snd.sub contDiff_fst).contDiffOn.clm_comp
    (contDiffOn_inverse (contDiff_snd.add contDiff_fst).contDiffOn fun _ hq => hq)

/-- Its inverse is smooth. -/
theorem contDiffOn_uncayley : ContDiffOn ℝ ∞
    (fun q : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) => uncayley q.1 q.2)
    {q | (ContinuousLinearMap.id ℝ Phase - q.2).IsInvertible} :=
  (contDiffOn_inverse (contDiff_const.sub contDiff_snd).contDiffOn fun _ hq => hq).clm_comp
    ((contDiff_const.add contDiff_snd).clm_comp contDiff_fst).contDiffOn

variable {M M' A A' B B' T : Phase →L[ℝ] Phase}

theorem inverse_comp_of_comp (hM : M.IsInvertible) (hM' : M'.IsInvertible)
    (h : M'.comp T = T.comp M) : M'.inverse.comp T = T.comp M.inverse := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : M' (T (M.inverse v)) = T v := by
    refine (DFunLike.congr_fun h (M.inverse v)).trans ?_
    exact congrArg T (hM.self_apply_inverse v)
  change M'.inverse (T v) = T (M.inverse v)
  rw [← h1, hM'.inverse_apply_self]

/-- The Cayley transform commutes with linear maps. -/
theorem cayley_comp (hA : IsCompatible A) (hA' : IsCompatible A') (hB : IsTamed B)
    (hB' : IsTamed B') (h : A'.comp T = T.comp A) (h' : B'.comp T = T.comp B) :
    (cayley A' B').comp T = T.comp (cayley A B) := by
  have h1 : (B' + A').comp T = T.comp (B + A) := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h, h']
  have h2 : (B' - A').comp T = T.comp (B - A) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h, h']
  rw [cayley, ContinuousLinearMap.comp_assoc,
    inverse_comp_of_comp (hA.isInvertible_add hB) (hA'.isInvertible_add hB') h1,
    ← ContinuousLinearMap.comp_assoc, h2, ContinuousLinearMap.comp_assoc, cayley]

/-- Interpolation commutes with linear maps. -/
theorem interpolate_comp (hA : IsCompatible A) (hA' : IsCompatible A') (hB : IsTamed B)
    (hB' : IsTamed B') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : A'.comp T = T.comp A)
    (h' : B'.comp T = T.comp B) :
    (interpolate A' t A' B').comp T = T.comp (interpolate A t A B) := by
  have h1 := cayley_comp hA hA' hA.toIsTamed hA'.toIsTamed h h
  have h2 := cayley_comp hA hA' hB hB' h h'
  have hW := hA.isContraction_combination (hA.isContraction_cayley hA.toIsTamed)
    (hA.isContraction_cayley hB) ht
  have hW' := hA'.isContraction_combination (hA'.isContraction_cayley hA'.toIsTamed)
    (hA'.isContraction_cayley hB') ht
  have h3 : ((1 - t) • cayley A' A' + t • cayley A' B').comp T =
      T.comp ((1 - t) • cayley A A + t • cayley A B) := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.smul_comp, h1, h2, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul]
  rw [interpolate, interpolate]
  generalize (1 - t) • cayley A' A' + t • cayley A' B' = W' at hW' h3 ⊢
  generalize (1 - t) • cayley A A + t • cayley A B = W at hW h3 ⊢
  have h4 : (ContinuousLinearMap.id ℝ Phase - W').comp T =
      T.comp (ContinuousLinearMap.id ℝ Phase - W) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h3,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  have h5 : (ContinuousLinearMap.id ℝ Phase + W').comp T =
      T.comp (ContinuousLinearMap.id ℝ Phase + W) := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h3,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [uncayley, uncayley, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h,
    ← ContinuousLinearMap.comp_assoc _ T A, h5, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, inverse_comp_of_comp hW.isInvertible_sub hW'.isInvertible_sub
      h4, ContinuousLinearMap.comp_assoc]

end KnotContact
