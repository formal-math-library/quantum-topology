/-
The map which an equivariant function cuts out commutes with the differential.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.OneSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Number
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Cut maps commute with the differential

The trajectories of dimension three on which an equivariant function vanishes at time zero form
curves.  At their ends they break into a trajectory of dimension one and one of dimension two on
which the function vanishes.  So the numbers of the latter are a matrix which commutes with the
differential.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsCutFunction.commute`.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot AdmissibleFloer

/-- Matrices of which one commutes with a third one, and the other is a multiple. -/
private theorem commute_of_eq_mul {α : Type*} [Finite α] {k n F : α → α → ℤ} {c s : ℤ}
    (hc : IsUnit c) (hs : IsUnit s) (hF : ∀ x y, F x y = c * k x y)
    (h : s • mapOfMatrix F ∘ₗ mapOfMatrix n + -s • mapOfMatrix n ∘ₗ mapOfMatrix F = 0) :
    Commute (matrixEndomorphism k) (matrixEndomorphism n) := by
  have h1 : mapOfMatrix F = c • mapOfMatrix k :=
    Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
      simp [mapOfMatrix_single_apply, hF, mul_left_comm]
  obtain ⟨u, hu⟩ := hs.mul hc
  rw [h1, LinearMap.smul_comp, LinearMap.comp_smul, neg_smul, smul_smul, smul_smul, ← hu,
    ← sub_eq_add_neg, sub_eq_zero] at h
  exact smul_left_cancel u h

variable {D : SliceDatum} {p : D.Slice} {χ : (D.Slice → ℂ) → ℂ}
  {τ f g : MonopoleFloer.Field D.Slice → ℂ}

/-- **The cut map commutes with the differential.** -/
theorem IsCutFunction.commute (h : D.IsCutFunction f g 3) (hD : D.IsRegular)
    (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) {d : D.OrientationData} {o : D.Signs} {ε : ℤ}
    (hε : IsUnit ε) (ho : D.HasOfficialCutSigns d o τ f g ε)
    (hi : ∀ x, (o.withParameter x).IsInvariant) {n : D.CriticalClass → D.CriticalClass → ℤ}
    {δ : ∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D) k).CriticalClass → ZMod 2}
    {s : ℤ} (hs : IsUnit s)
    (hloss : ∀ x k, D.cylinder.HasLoss x ((D.family (Unit × ℝ)).problem (cutCondition f g))
      {l | 2 * l.2 ^ 2 - 1 < 0} ((o.withParameter x).sgn (Ψ := (ℂ × ℝ) × ℝ)) k
        ((if 0 < (Sum.elim (fun _ => -1) fun _ => 1 : Unit ⊕ Unit → ℝ) k then -s else s) *
          D.cylinder.lossNumber (fun _ => 0) δ (fun | .inl _ => n | .inr _ => n)
            (fun y => ((D.family (Unit × ℝ)).problem (cutCondition f g)).number
              {z | z.2 ∈ withLimits D.cylinder.toEnd y ∧ 2 * z.1.2 ^ 2 - 1 < 0}
                (o.withParameter y).sgn) x k)) :
    Commute (matrixEndomorphism (D.cutNumber d fun c => τ c.blowDown * f c.blowDown))
      (matrixEndomorphism n) := by
  have hC := isCondition_cutCondition hτ hf hg
  have : Finite D.CriticalClass := hD.finite_criticalClass
  have h1 : IsCompact {l : Unit × ℝ | 2 * l.2 ^ 2 - 1 ≤ 1} :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun l (hl : 2 * l.2 ^ 2 - 1 ≤ 1) =>
        ⟨trivial, abs_le.1 (sq_le_one_iff_abs_le_one l.2 |>.1 (by linarith))⟩
  have h2 := h.number_eq (by norm_num) hD hτ hf hg ho hi (U := {l | 2 * l.2 ^ 2 - 1 < 0})
    (by norm_num)
  have h3 : IsUnit (lastSign Unit * lastSign ℂ * ε) :=
    ((Int.isUnit_iff.2 (lastSign_eq Unit)).mul (Int.isUnit_iff.2 (lastSign_eq ℂ))).mul hε
  refine commute_of_eq_mul h3 hs h2 (smul_comp_add_smul_comp_eq_zero
    (hD.hasRegularEnds_family hC) hi (φ := fun l => 2 * l.2 ^ 2 - 1) (by fun_prop) one_pos h1
      (fun x => (h.isRegularTo hD hτ hf hg x).mono fun u hu => hu.1)
        (fun x z hz d hd h4 h0 => ?_) hloss)
  have h5 := (h.exists_isFlowLine hD hC hz.1 hz.2 h4
      (le_sub_iff_add_le.1 (hd.trans (by norm_num)))).1
  rw [h5] at h0
  norm_num at h0

end FurtherProofs.MonopoleKnot.SliceDatum
