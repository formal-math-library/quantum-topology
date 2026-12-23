/-
The cone of a crossing change slides along the strands.
-/
import Canon.Soergel.TwistedAction
import Canon.Lemmas.Soergel.CrossingChange
import Canon.Lemmas.Soergel.Symmetrizer.Interchange

/-!
# The cone of a crossing change slides along the strands

The cone of a crossing change is the complex `R(-1)[1] → R(1)` of the multiplication by a
difference `x_p - x_q` of variables.  Tensoring a complex with it on one side or the other gives
the cones of the right and of the left action of such a difference, and dot-sliding homotopies
identify the two when the strands of the complex lead from one pair of ends to the other.

## Main results

* `FurtherTheory.htpyEquiv_tensor_crossingDiff`: the identification.
-/

noncomputable section

namespace FurtherTheory

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n}

/-- The twisting map from `M(-1)[1]` to `M(1)` given by a chain map of bidegree `(2, 0)`. -/
def endTwist (f : M.carrier →ₗ[k] M.carrier) (hf : IsChainMap M M 2 0 f) :
    TwistMap (M.shift 1 (-1)) (M.shift (-1) 0) where
  toFun := (unshift M (-1) 0).symm.toLinearMap ∘ₗ f ∘ₗ (unshift M 1 (-1)).toLinearMap
  isBimodHom := ((isBimodHom_unshift_symm M (-1) 0).comp (hf.toIsBimodHom.comp
    (isBimodHom_unshift M 1 (-1)))).congr_deg (by norm_num) (by norm_num)
  anti m := by
    apply (unshift M (-1) 0).injective
    have h := hf.d_apply (unshift M 1 (-1) m)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, LinearEquiv.apply_symm_apply,
      unshift_d, h, map_smul, map_zero]
    simp

/-- Homotopic chain maps have homotopy equivalent cones. -/
theorem twist_endTwist_htpyEquiv {f g : M.carrier →ₗ[k] M.carrier} (hf : IsChainMap M M 2 0 f)
    (hg : IsChainMap M M 2 0 g) (h : IsNullHtpy M M 2 0 (f - g)) :
    HtpyEquiv (twist _ _ (endTwist f hf)) (twist _ _ (endTwist g hg)) := by
  obtain ⟨s, hs, hfg⟩ := h
  let A := M.shift 1 (-1)
  let B := M.shift (-1) 0
  let s' : A.carrier →ₗ[k] B.carrier :=
    (unshift M (-1) 0).symm.toLinearMap ∘ₗ s ∘ₗ (unshift M 1 (-1)).toLinearMap
  have hs' : IsBimodHom A B 0 0 s' := ((isBimodHom_unshift_symm M (-1) 0).comp (hs.comp
    (isBimodHom_unshift M 1 (-1)))).congr_deg (by norm_num) (by norm_num)
  have key : ∀ u : A.carrier, (endTwist f hf).toFun u + s' (A.d u) =
      (endTwist g hg).toFun u + B.d (s' u) := fun u => by
    apply (unshift M (-1) 0).injective
    have h := hfg (unshift M 1 (-1) u)
    simp only [LinearMap.sub_apply, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul] at h
    have e1 : unshift M (-1) 0 (s' (A.d u)) = -s (M.d (unshift M 1 (-1) u)) := by
      change s (unshift M 1 (-1) (A.d u)) = _
      rw [unshift_d]
      simp
    have e2 : unshift M (-1) 0 (B.d (s' u)) = M.d (s (unshift M 1 (-1) u)) := by
      rw [unshift_d]
      simp [s']
    rw [map_add, map_add, e1, e2]
    change f _ + _ = g _ + _
    linear_combination (norm := module) h
  let e : (twist A B (endTwist f hf)).carrier ≃ₗ[k] (twist A B (endTwist g hg)).carrier :=
    { toFun := fun u => (u.1, u.2 + s' u.1)
      map_add' := fun u v => Prod.ext rfl (by
        change u.2 + v.2 + s' (u.1 + v.1) = u.2 + s' u.1 + (v.2 + s' v.1)
        rw [map_add]; abel)
      map_smul' := fun c u => Prod.ext rfl (by
        change c • u.2 + s' (c • u.1) = c • (u.2 + s' u.1)
        rw [map_smul, smul_add])
      invFun := fun u => (u.1, u.2 - s' u.1)
      left_inv := fun u => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun u => Prod.ext rfl (sub_add_cancel _ _) }
  refine ⟨HtpyData.ofEquiv' e ⟨fun i u => Prod.ext rfl ?_, fun i u => Prod.ext rfl ?_,
    fun p q u hu => ?_⟩ fun u => Prod.ext rfl ?_⟩
  · change B.xl i u.2 + s' (A.xl i u.1) = B.xl i (u.2 + s' u.1)
    rw [hs'.xl, map_add]
  · change B.xr i u.2 + s' (A.xr i u.1) = B.xr i (u.2 + s' u.1)
    rw [hs'.xr, map_add]
  · have h := hs'.mem p q u.1 hu.1
    rw [add_zero, add_zero] at h ⊢
    exact ⟨hu.1, add_mem hu.2 h⟩
  · change (endTwist f hf).toFun u.1 + B.d u.2 + s' (A.d u.1) =
      (endTwist g hg).toFun u.1 + B.d (u.2 + s' u.1)
    rw [map_add, add_right_comm, key]
    abel

/-- The left action of a difference of variables is a chain map. -/
theorem isChainMap_xl_sub (p q : Fin n) : IsChainMap M M 2 0 (M.xl p - M.xl q) :=
  have h : ∀ p, IsChainMap M M 2 0 (M.xl p) := fun p => IsChainMap.of_comm
    ⟨fun i m => M.xl_comm_apply p i m, fun i m => M.xl_xr_comm_apply p i m,
      fun a b m hm => by rw [add_zero]; exact M.xl_mem p a b m hm⟩ fun m => M.d_xl_apply p m |>.symm
  (h p).sub (h q)

/-- The right action of a difference of variables is a chain map. -/
theorem isChainMap_xr_sub (p q : Fin n) : IsChainMap M M 2 0 (M.xr p - M.xr q) :=
  have h : ∀ p, IsChainMap M M 2 0 (M.xr p) := fun p => IsChainMap.of_comm
    ⟨fun i m => (M.xl_xr_comm_apply i p m).symm, fun i m => M.xr_comm_apply p i m,
      fun a b m hm => by rw [add_zero]; exact M.xr_mem p a b m hm⟩ fun m => M.d_xr_apply p m |>.symm
  (h p).sub (h q)

/-- The cone of a crossing change on the left of a complex is the cone of the left action of the
difference of two variables. -/
theorem crossingDiff_tensor_htpyEquiv (M : BimoduleComplex k n) (i : Fin (n - 1)) :
    HtpyEquiv ((crossingDiff k n i).tensor M)
      (twist _ _ (endTwist _ (isChainMap_xl_sub (M := M) (lo n i) (hi n i)))) := by
  refine (HtpyEquiv.twist_tensor (diffTwist k n i) M).trans ⟨HtpyData.twistCongr _ _
    (shiftRegularTensorEquiv M 1 (-1)) (shiftRegularTensorEquiv M (-1) 0)
    (shiftRegularTensorEquiv_isBimodHom M 1 (-1)) (shiftRegularTensorEquiv_isBimodHom M (-1) 0)
    (shiftRegularTensorEquiv_d M 1 (-1)) (shiftRegularTensorEquiv_d M (-1) 0) fun x => ?_⟩
  induction x using tensor_induction with
  | tmul r m =>
    have h : ∀ r : MvPolynomial (Fin n) k, lact M (diffMul k n i r) m =
        (M.xl (lo n i) - M.xl (hi n i)) (lact M r m) := fun r => by
      rw [diffMul_apply, sub_mul, map_sub, LinearMap.sub_apply, lact_X_mul, lact_X_mul]
      rfl
    exact h r
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The cone of a crossing change on the right of a complex is the cone of the right action of the
difference of two variables. -/
theorem tensor_crossingDiff_htpyEquiv (M : BimoduleComplex k n) (i : Fin (n - 1)) :
    HtpyEquiv (M.tensor (crossingDiff k n i))
      (twist _ _ (endTwist _ (isChainMap_xr_sub (M := M) (lo n i) (hi n i)))) := by
  let e := fun a b : ℤ => (tensorShiftEquiv M (regular k n) a b).trans
    (shiftEquiv (rightUnitEquiv M).symm a b)
  have he : ∀ a b : ℤ, IsBimodHom _ _ 0 0 (e a b).toLinearMap := fun a b =>
    ((shiftEquiv_isBimodHom a b (rightUnitEquiv M).symm
      (IsBimodHom.symm _ (rightUnitEquiv_isBimodHom M))).comp
      (tensorShiftEquiv_isBimodHom M (regular k n) a b)).congr_deg (by ring) (by ring)
  have hd : ∀ (a b : ℤ) x, e a b ((M.tensor ((regular k n).shift a b)).d x) =
      (M.shift a b).d (e a b x) := fun a b x => by
    change shiftEquiv _ a b (tensorShiftEquiv M (regular k n) a b _) = _
    rw [tensorShiftEquiv_d, shiftEquiv_d a b _ fun m => by
      apply (rightUnitEquiv M).injective
      rw [LinearEquiv.apply_symm_apply, rightUnitEquiv_d, LinearEquiv.apply_symm_apply]]
    rfl
  refine (HtpyEquiv.tensor_twist M (diffTwist k n i)).trans ⟨HtpyData.twistCongr _ _
    (e 1 (-1)) (e (-1) 0) (he _ _) (he _ _) (hd _ _) (hd _ _) fun x => ?_⟩
  induction x using tensor_induction with
  | tmul m r =>
    have h : ∀ (r : MvPolynomial (Fin n) k) m, ract M (diffMul k n i r) m =
        (M.xr (lo n i) - M.xr (hi n i)) (ract M r m) := fun r m => by
      rw [diffMul_apply, sub_mul, map_sub]
      exact congrArg₂ (· - ·) (polyAct_X_mul M.xr M.xr_comm r _ m)
        (polyAct_X_mul M.xr M.xr_comm r _ m)
    refine (h r _).trans ?_
    change _ = (M.xr (lo n i) - M.xr (hi n i)) (ract M (show MvPolynomial (Fin n) k from r)
      (signPow M (-1) m))
    rw [signPow_neg_one]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The cone of a crossing change slides along the strands.**  If dot-sliding homotopies of `M`
lead from the two strands of the crossing `j` on the left to those of the crossing `i` on the
right, then the cones of the two crossing changes may be exchanged on the two sides of `M`. -/
theorem htpyEquiv_tensor_crossingDiff {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)
    {i j : Fin (n - 1)} (hlo : σ (lo n j) = lo n i) (hhi : σ (hi n j) = hi n i) :
    HtpyEquiv (M.tensor (crossingDiff k n i)) ((crossingDiff k n j).tensor M) := by
  have hT := T.isTwistedAction
  refine (tensor_crossingDiff_htpyEquiv M i).trans ((twist_endTwist_htpyEquiv _ _
    ⟨T.ξ (hi n j) - T.ξ (lo n j), ⟨fun p m => ?_, fun p m => ?_, fun a b m hm => ?_⟩,
      fun m => ?_⟩).trans (crossingDiff_tensor_htpyEquiv M j).symm)
  · exact (LinearMap.congr_fun ((hT.x_ξ p (hi n j)).sub_right (hT.x_ξ p (lo n j))).eq m).symm
  · exact (LinearMap.congr_fun ((hT.y_ξ p (hi n j)).sub_right (hT.y_ξ p (lo n j))).eq m).symm
  · exact sub_mem (T.hasBidegree_ξ _ a b m hm) (T.hasBidegree_ξ _ a b m hm)
  · have h1 := LinearMap.congr_fun (hT.d_ξ (hi n j)) m
    have h2 := LinearMap.congr_fun (hT.d_ξ (lo n j)) m
    rw [hhi] at h1
    rw [hlo] at h2
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply] at h1 h2
    simp only [LinearMap.sub_apply, map_sub, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul]
    linear_combination (norm := module) h2 - h1

end FurtherTheory
