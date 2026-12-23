/-
The number of residual fields of a glued manifold.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamTensor

/-!
# The number of residual fields of a glued manifold

The residual fields of a glued manifold are the cohomology of those of the pieces for the
differential of the seam.  So the pieces have more of them by twice the rank of this differential.

## Main results

* `FurtherTheorems.BVBFVGluing.card_joined_eq`: the number of residual fields.
-/

open scoped Classical
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂) (c : ResidualBases gf)

/-- The form of the seam on an `A`-coordinate and a `B`-coordinate. -/
theorem seamMatrix_true_false {ι : Type} (i j : ι) (r s : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    seamMatrix G c₁ c₂ (true, i, r) (false, j, s) =
      if i = j then koszulSign ℝ (2 - (joinedDegree c₁ c₂ s : ℤ)) (joinedDegree c₁ c₂ s - 2) *
        actionSign n (joinedDegree c₁ c₂ s - 1) * chiDifferential G c₁ c₂ r s else 0 := by
  rw [seamMatrix_symm, seamMatrix_false_true]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm, ← mul_assoc]
    by_cases h : joinedDegree c₁ c₂ s = joinedDegree c₁ c₂ r + 1
    · rw [h, Nat.add_sub_cancel]
      refine congrArg (· * _ * _) (congrArg₂ (koszulSign ℝ) ?_ ?_)
      · show (1 - (joinedDegree c₁ c₂ r : ℤ)) = _
        push_cast
        ring
      · show (joinedDegree c₁ c₂ s : ℤ) - 2 = _
        rw [h]
    · have h0 : chiDifferential G c₁ c₂ r s = 0 := by
        rcases r with r | r <;> rcases s with s | s <;> try rfl
        exact if_neg h
      rw [h0, mul_zero, mul_zero]
  · rw [if_neg hij, if_neg fun e => hij e.symm, mul_zero]

include c in
/-- **The pieces have more residual fields than the glued manifold**, by twice the rank of the
differential of the seam. -/
theorem card_joined_eq :
    Fintype.card (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) =
      Fintype.card c.gaugeData.Res + 2 * (Matrix.of (chiDifferential G c₁ c₂)).rank := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, σ, q, hdeg, horth, hdual, hspan, -, -, -,
    hdet, hq⟩ := GluedState.exists_frame G c₁ c₂ c Unit
  let D := Matrix.of (chiDifferential G c₁ c₂)
  have hq' : ∀ r s, q r s = Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) (e r) (e s) :=
    fun r s => by
      rw [hq, Matrix.toBilin'_apply]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
        rw [Matrix.of_apply]; ring
  -- the form against the lines, and the differential with its transpose
  let L : (Bool × Unit × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) →ₗ[ℝ] Fin m → ℝ :=
    LinearMap.pi fun r => (Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂))).flip (e r)
  let T : (Bool × Unit × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) →ₗ[ℝ]
      LinearMap.range D.mulVecLin × LinearMap.range D.transpose.mulVecLin :=
    (D.mulVecLin.rangeRestrict ∘ₗ LinearMap.funLeft ℝ ℝ fun r => (false, (), r)).prod
      (D.transpose.mulVecLin.rangeRestrict ∘ₗ LinearMap.funLeft ℝ ℝ fun r => (true, (), r))
  have hL : LinearMap.range L = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ?_
    refine ⟨∑ r, Matrix.vecMul w q⁻¹ r • e r, funext fun s => ?_⟩
    have h : L (∑ r, Matrix.vecMul w q⁻¹ r • e r) s = Matrix.vecMul (Matrix.vecMul w q⁻¹) q s := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact congrArg (_ * ·) (hq' r s).symm
    rw [h, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.vecMul_one]
  have hT : LinearMap.range T = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ?_
    obtain ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩ := w
    exact ⟨fun z => if z.1 then y z.2.2 else x z.2.2, rfl⟩
  have hker : LinearMap.ker T = LinearMap.ker L := by
    ext v
    have hv : v ∈ LinearMap.ker L ↔ ∀ y, ∑ y', v y' * seamMatrix G c₁ c₂ y' y = 0 := by
      refine ⟨fun h y => ?_, fun h => funext fun r => ?_⟩
      · have := GluedState.seamMatrix_radical G hb₁ hb₂ hΦ (fun r x => (horth r x).1)
          hdual hspan hq' hdet (fun r => congrFun h r) (Pi.single y 1)
        simpa [Matrix.toBilin'_apply, Pi.single_apply] using this
      · show Matrix.toBilin' (Matrix.of (seamMatrix G c₁ c₂)) v (e r) = 0
        rw [Matrix.toBilin'_apply, Finset.sum_comm]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [← Finset.sum_mul]
        exact mul_eq_zero_of_left (h y) _
    have hsum : ∀ s, ∑ y, v y * seamMatrix G c₁ c₂ y (true, (), s) =
          actionSign n (joinedDegree c₁ c₂ s) * D.mulVec (fun r => v (false, (), r)) s ∧
        ∑ y, v y * seamMatrix G c₁ c₂ y (false, (), s) =
          koszulSign ℝ (2 - (joinedDegree c₁ c₂ s : ℤ)) (joinedDegree c₁ c₂ s - 2) *
            actionSign n (joinedDegree c₁ c₂ s - 1) *
              D.transpose.mulVec (fun r => v (true, (), r)) s := by
      intro s
      constructor <;>
      · rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, Matrix.mulVec,
          dotProduct, Finset.mul_sum]
        simp only [GluedState.seamMatrix_eq_zero_of_kind, mul_zero, Finset.sum_const_zero,
          zero_add, add_zero, PUnit.default_eq_unit, seamMatrix_false_true, seamMatrix_true_false]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [D, Matrix.transpose_apply, Matrix.of_apply, if_true]
        ring
    have hT' : v ∈ LinearMap.ker T ↔ (∀ s, D.mulVec (fun r => v (false, (), r)) s = 0) ∧
        ∀ s, D.transpose.mulVec (fun r => v (true, (), r)) s = 0 :=
      ⟨fun h => ⟨congrFun (congrArg (fun w => w.1.1) h), congrFun (congrArg (fun w => w.2.1) h)⟩,
        fun h => Prod.ext (Subtype.ext (funext h.1)) (Subtype.ext (funext h.2))⟩
    rw [hv, hT']
    refine ⟨fun h => ?_, fun h => ⟨fun s => ?_, fun s => ?_⟩⟩
    · rintro ⟨_ | _, ⟨⟩, s⟩
      · rw [(hsum s).2, h.2, mul_zero]
      · rw [(hsum s).1, h.1, mul_zero]
    · exact (mul_eq_zero.1 ((hsum s).1.symm.trans (h _))).resolve_left
        (left_ne_zero_of_mul_eq_one (actionSign_mul_self n _))
    · exact (mul_eq_zero.1 ((hsum s).2.symm.trans (h _))).resolve_left (mul_ne_zero
        (left_ne_zero_of_mul_eq_one (koszulSign_mul_self _ _))
        (left_ne_zero_of_mul_eq_one (actionSign_mul_self n _)))
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := T.finrank_range_add_finrank_ker
  rw [hL, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h₁
  rw [hT, finrank_top, finrank_prod, hker, finrank_fintype_fun_eq_card] at h₂
  have h₃ : finrank ℝ (LinearMap.range D.transpose.mulVecLin) =
      finrank ℝ (LinearMap.range D.mulVecLin) := D.rank_transpose
  have h₄ := Fintype.card_congr σ
  change _ = _ + 2 * finrank ℝ (LinearMap.range D.mulVecLin)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit, one_mul,
    Fintype.card_bool] at h₁ h₂ h₄ ⊢
  omega

end FurtherTheorems.BVBFVGluing
