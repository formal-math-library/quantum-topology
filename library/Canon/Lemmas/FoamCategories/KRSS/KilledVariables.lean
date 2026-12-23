import Canon.Lemmas.Soergel.Symmetrizer.TorusComplex
import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.PolynomialAction
import Canon.Lemmas.Soergel.TwistedTensor
import Canon.Lemmas.Soergel.TwoStrandHomology

/-!
# Variables of a killed complex

If a complex kills the bimodule of the crossing `i` from the right, then the difference of the
right actions of the two variables of the crossing is null-homotopic by a map of bimodules: it
factors through the tensor product with that bimodule. The extension to more variables keeps this
and makes each new variable act alike on both sides.

## Main results

* `FoamCat.isNullHtpy_xr_lo_sub_xr_hi`.
* `FoamCat.xl_eq_xr_extendTo`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Crossing

variable {k : Type} [CommRing k] {n : ℕ}

/-- A complex that kills `B i` from the right has a null-homotopic difference of the right
actions of the two variables of `i`. -/
theorem isNullHtpy_xr_lo_sub_xr_hi {K : BimoduleComplex k n} (i : Fin (n - 1))
    (h : Contractible (K.tensor (soergel k n i))) :
    IsNullHtpy K K 2 0 (K.xr (lo n i) - K.xr (hi n i)) := by
  have hu := (IsBimodHom.id K).tensorMap (isBimodHom_unitMap k n i)
  have hm := (IsBimodHom.id K).tensorMap (isBimodHom_mulMap k n i)
  have hF : IsChainMap K (K.tensor (soergel k n i)) 1 0 (BimoduleComplex.tensorMap LinearMap.id
      (unitMap k n i) (IsBimodHom.id K).xr (isBimodHom_unitMap k n i).xl ∘ₗ
        (rightUnitEquiv K).toLinearMap) := by
    refine IsChainMap.of_comm ((hu.comp (rightUnitEquiv_isBimodHom K)).congr_deg (by ring)
      (by ring)) fun m => ?_
    change tmul K (soergel k n i) (K.d m) _ =
      (K.tensor (soergel k n i)).d (tmul K (soergel k n i) m _)
    simp [tensor_d_tmul, show (soergel k n i).d = 0 from rfl]
  have hG : IsChainMap (K.tensor (soergel k n i)) K 1 0 ((rightUnitInv K) ∘ₗ
      BimoduleComplex.tensorMap LinearMap.id (mulMap k n i) (IsBimodHom.id K).xr
        (isBimodHom_mulMap k n i).xl) := by
    refine IsChainMap.of_comm
      (((IsBimodHom.symm _ (rightUnitEquiv_isBimodHom K)).comp hm).congr_deg (by ring) (by ring))
        fun t => ?_
    induction t using tensor_induction with
    | tmul m x =>
      simp only [LinearMap.comp_apply, tensor_d_tmul, show (soergel k n i).d = 0 from rfl,
        LinearMap.zero_apply, tmul_zero, add_zero]
      change rightUnitInv K (tmul K (regular k n) (K.d m) (mulMap k n i x)) =
        K.d (rightUnitInv K (tmul K (regular k n) m (mulMap k n i x)))
      obtain ⟨p, hp⟩ := ofPoly.surjective (show (regular k n).carrier from mulMap k n i x)
      change rightUnitInv K (tmul K (regular k n) (K.d m) (show (regular k n).carrier from _)) =
        K.d (rightUnitInv K (tmul K (regular k n) m (show (regular k n).carrier from _)))
      rw [← hp, rightUnitInv_tmul, rightUnitInv_tmul]
      exact (comp_ract K K K.d (fun j m => LinearMap.congr_fun (K.d_xr j) m) p m).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have hnull := (IsNullHtpy.comp_left hG h).comp_right hF
  convert hnull.congr_deg (show _ = (2 : ℤ) by ring) (show _ = (0 : ℤ) by ring) using 1
  refine LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, rightUnitEquiv_apply,
    LinearMap.sub_apply]
  change _ = ract K (mulMap k n i (unitMap k n i 1)) m
  rw [Soergel.mulMap_unitMap, mul_one, map_sub, LinearMap.sub_apply]
  rw [ract, polyAct_X, polyAct_X]

/-- In an extension to more variables a new variable acts alike on both sides. -/
theorem xl_eq_xr_extendTo {l : ℕ} (M : BimoduleComplex k l) : ∀ {N : ℕ}, l ≤ N →
    ∀ j : Fin N, l ≤ j.val → (M.extendTo N).xl j = (M.extendTo N).xr j := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact fun j hj => absurd hj (by omega)
  | succ N hN ih =>
    rw [extendTo_succ M hN]
    intro j hj
    refine Fin.lastCases ?_ (fun j hj => ?_) j hj
    · intro _
      rw [extend_xl_last, extend_xr_last]
    · rw [extend_xl_castSucc, extend_xr_castSucc, ih j (by simpa using hj)]

end FoamCat
