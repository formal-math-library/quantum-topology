/-
Insertions by the product of a cut-off function and a gauge.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Gauge
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Insertion
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Insertions by gauges

The product of a cut-off function and a gauge carries sections and right-hand sides for one operator
to those for another one, and the operators commute with it up to a small error.

## Main definitions

* `ScaledHalfPlane.IsCut X X' O δ β`: the cut-off functions.

## Main results

* `ScaledHalfPlane.BorderedOperator.IsGauge.nonempty_insertion`: the insertion.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- The function `β` with values between zero and one has its support in `O`, and varies by `δ` at
the scale of `X` off the points of `X'`. -/
structure IsCut (X X' : Finset ℂ) (O : Set ℂ) (δ : ℝ) (β : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  mem_Icc : ∀ z, β z ∈ Icc (0 : ℝ) 1
  tsupport_subset : tsupport β ⊆ O
  norm_fderiv_le : ∀ z ∈ upperHalf \ (X ∪ X' : Finset ℂ), scale X z * ‖fderiv ℝ β z‖ ≤ δ

namespace BorderedOperator

variable {d : ℕ} {U Q U' Q' : Type*} {P : BorderedOperator d U Q} {R : BorderedOperator d U' Q'}
  {O : Set ℂ} {κ η : ℝ} {G : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {N : ℕ} {C δ : ℝ} {β : ℂ → ℝ}

private theorem IsGauge.norm_le (hG : P.IsGauge R O η G) (hη : η ≤ 1) {z : ℂ}
    (hz : z ∈ (O ∩ upperHalf) \ P.marks) : ‖G z‖ ≤ 2 := by
  have h₁ := norm_le_norm_add_norm_sub' (G z) (.id ℝ _)
  have h₂ : ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith [hG.norm_sub_le z hz]

/-- The scaled derivative of the product of a cut-off function and a gauge. -/
private theorem IsGauge.norm_fderivWithin_le (hG : P.IsGauge R O η G) (hη : η ≤ 1)
    (hP : IsMarking P.marks) (hO : IsOpen O) (hβ : IsCut P.marks R.marks O δ β) {z : ℂ}
    (hz : z ∈ (O ∩ upperHalf) \ P.marks) (hδ : scale P.marks z * ‖fderiv ℝ β z‖ ≤ δ) :
    scale P.marks z * ‖fderivWithin ℝ (smulField β G) upperHalf z‖ ≤ 2 * δ + η := by
  have hs := scale_pos hP.1 (z := z) hz.2
  have h₁ := norm_fderivWithin_smulField_le hz.1.2
    (hβ.contDiff.contDiffAt.differentiableAt (x := z) (by simp))
    ((hG.contDiffWithinAt hO hz).differentiableWithinAt (by simp))
  rw [abs_of_nonneg (hβ.mem_Icc z).1] at h₁
  have h₂ := hG.norm_fderiv_le z hz
  have h₃ := hG.norm_le hη hz
  have h₄ := hβ.mem_Icc z
  have h₅ : 0 ≤ scale P.marks z * ‖fderivWithin ℝ G upperHalf z‖ := by positivity
  have h₆ : 0 ≤ scale P.marks z * ‖fderiv ℝ β z‖ := by positivity
  calc _ ≤ scale P.marks z * (β z * ‖fderivWithin ℝ G upperHalf z‖ + ‖fderiv ℝ β z‖ * ‖G z‖) :=
        mul_le_mul_of_nonneg_left h₁ hs.le
    _ = β z * (scale P.marks z * ‖fderivWithin ℝ G upperHalf z‖) +
        scale P.marks z * ‖fderiv ℝ β z‖ * ‖G z‖ := by ring
    _ ≤ 1 * η + δ * 2 := add_le_add (mul_le_mul h₄.2 h₂ h₅ zero_le_one)
      (mul_le_mul hδ h₃ (norm_nonneg _) (h₆.trans hδ))
    _ = 2 * δ + η := by ring

/-- The product of a cut-off function and a gauge is a multiplier. -/
theorem IsGauge.isMultiplier (hG : P.IsGauge R O η G) (h : P.IsComparable R O κ) (hκ : 1 ≤ κ)
    (hη : η ≤ 1) (hP : P.IsAdmissible N C) (hR : R.IsAdmissible N C) (hO : IsOpen O)
    (hβ : IsCut P.marks R.marks O δ β) (hδ : δ ≤ 1) :
    IsMultiplier P.marks P.weight P.boundary R.marks R.weight R.boundary (3 * κ)
      (smulField β G) := by
  have hz' {z : ℂ} (hz : z ∈ upperHalf \ (P.marks ∪ R.marks : Finset ℂ)) :
      (z ∈ upperHalf \ P.marks) ∧ z ∈ upperHalf \ R.marks := by
    simpa [hz.1, not_or] using hz.2
  have hwP {z : ℂ} (hz : z ∈ upperHalf \ (P.marks ∪ R.marks : Finset ℂ)) : 0 ≤ 3 * κ * P.weight z :=
    mul_nonneg (by positivity) (hP.isWeight.pos z (hz' hz).1).le
  have hβO := hβ.tsupport_subset
  refine ⟨by linarith, contDiffOn_smulField hβ.contDiff hβO sdiff_subset fun z hz =>
    hG.contDiffWithinAt hO ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, fun s hs x hx => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hsO : (s : ℂ) ∈ O
    · rw [← hG.boundary s ⟨hsO, hs⟩]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hx)
    · rw [smulField_eq_zero hβO hsO]
      exact zero_mem _
  · by_cases hzO : z ∈ O
    · have h₁ := (norm_smulField_le (m := G) (hβ.mem_Icc z)).trans
        (hG.norm_le hη ⟨⟨hzO, hz.1⟩, (hz' hz).1.2⟩)
      have h₂ := (h z ⟨⟨hzO, hz.1⟩, hz.2⟩).2.2.1
      have h₃ := hR.isWeight.pos z (hz' hz).2
      calc R.weight z * ‖smulField β G z‖ ≤ κ * P.weight z * 2 :=
            mul_le_mul h₂ h₁ (norm_nonneg _) (h₃.le.trans h₂)
        _ ≤ 3 * κ * P.weight z := by linarith
    · rw [smulField_eq_zero hβO hzO]
      simpa using hwP hz
  · by_cases hzO : z ∈ O
    · have h₁ := hG.norm_fderivWithin_le hη hP.isMarking hO hβ ⟨⟨hzO, hz.1⟩, (hz' hz).1.2⟩
        (hβ.norm_fderiv_le z hz)
      have h₂ := (h z ⟨⟨hzO, hz.1⟩, hz.2⟩).2.2.1
      have h₃ := hR.isWeight.pos z (hz' hz).2
      have h₄ := scale_pos hP.isMarking.1 (hz' hz).1.2
      calc R.weight z * (scale P.marks z * ‖fderivWithin ℝ (smulField β G) upperHalf z‖)
          ≤ κ * P.weight z * 3 :=
            mul_le_mul h₂ (h₁.trans (by linarith)) (by positivity) (h₃.le.trans h₂)
        _ = 3 * κ * P.weight z := by ring
    · rw [norm_fderivWithin_smulField_eq_zero hβO hzO, mul_zero, mul_zero]
      exact hwP hz
  · refine (em (z ∈ O)).symm.imp (fun hzO => (smulField_eventuallyEq_zero hβO hzO).filter_mono
      nhdsWithin_le_nhds) fun hzO => ?_
    obtain ⟨h₁, h₂, -⟩ := h z ⟨⟨hzO, hz.1⟩, hz.2⟩
    have h₃ := scale_pos hP.isMarking.1 (hz' hz).1.2
    have h₄ := scale_pos hR.isMarking.1 (hz' hz).2.2
    exact ⟨by nlinarith, by nlinarith⟩

private theorem norm_smul_le_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s s' a : ℝ}
    (hs : 0 ≤ s') (hκ : 0 ≤ κ) (h : s' ≤ κ * s) {x : V} (hx : s * ‖x‖ ≤ a) : ‖s' • x‖ ≤ κ * a := by
  rw [norm_smul, Real.norm_of_nonneg hs]
  calc s' * ‖x‖ ≤ κ * s * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = κ * (s * ‖x‖) := by ring
    _ ≤ κ * a := mul_le_mul_of_nonneg_left hx hκ

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {t : ℝ} {S : V →L[ℝ] V}

/-- The term of order zero in the commutator with a gauge. -/
private theorem norm_commutator_le {s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) (hη : η ≤ 1)
    {A B : V →L[ℝ] V} (hS : ‖S - .id ℝ V‖ ≤ η) (hA : s * ‖A‖ ≤ C)
    (hAB : s * ‖B - A‖ ≤ η) (x : V) :
    s * ‖B (t • S x) - t • S (A x)‖ ≤ (2 * η + 2 * C * η) * ‖x‖ := by
  have hη0 := (norm_nonneg _).trans hS
  have h₁ := norm_apply_sub_le hS
  have h₂ : ‖S x‖ ≤ 2 * ‖x‖ := by
    nlinarith [h₁ x, norm_nonneg x, norm_le_norm_add_norm_sub' (S x) x]
  have h₃ : B (t • S x) - t • S (A x) =
      t • ((B - A) (S x) + (A (S x - x) - (S (A x) - A x))) := by
    simp only [sub_apply, map_sub, map_smul]
    module
  have h₄ := (A.le_opNorm (S x - x)).trans (mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg A))
  have h₅ := (h₁ (A x)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm x) hη0)
  have h₆ := (norm_add_le ((B - A) (S x)) _).trans (add_le_add ((B - A).le_opNorm (S x))
    ((norm_sub_le _ _).trans (add_le_add h₄ h₅)))
  rw [h₃, norm_smul, Real.norm_of_nonneg ht.1]
  calc _ ≤ s * (‖B - A‖ * ‖S x‖ + (‖A‖ * (η * ‖x‖) + η * (‖A‖ * ‖x‖))) :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h₆) hs
    _ = s * ‖B - A‖ * ‖S x‖ + 2 * (s * ‖A‖) * η * ‖x‖ := by ring
    _ ≤ η * (2 * ‖x‖) + 2 * C * η * ‖x‖ := by gcongr
    _ = (2 * η + 2 * C * η) * ‖x‖ := by ring

/-- The failure of a gauge to be complex linear. -/
private theorem norm_smul_I_sub_le [NormedSpace ℂ V] [SMulCommClass ℝ ℂ V] (ht : t ∈ Icc (0 : ℝ) 1)
    (hS : ‖S - .id ℝ V‖ ≤ η) (x : V) :
    ‖Complex.I • t • S x - t • S (Complex.I • x)‖ ≤ 2 * η * ‖x‖ := by
  have h₁ := norm_apply_sub_le hS
  have h₂ : Complex.I • t • S x - t • S (Complex.I • x) =
      t • (Complex.I • (S x - x) - (S (Complex.I • x) - Complex.I • x)) := by
    rw [smul_comm Complex.I t, ← smul_sub]
    congr 1
    rw [smul_sub]
    abel
  have h₃ := h₁ (Complex.I • x)
  rw [norm_smul Complex.I x, Complex.norm_I, one_mul] at h₃
  rw [h₂, norm_smul, Real.norm_of_nonneg ht.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith [h₁ x]

end Linear

/-- The operators commute with the product of a cut-off function and a gauge up to a small error, at
each point. -/
private theorem IsGauge.norm_symbol_sub_le (hG : P.IsGauge R O η G) (h : P.IsComparable R O κ)
    (hη : η ≤ 1) (hC : 0 ≤ C) (hP : P.IsAdmissible N C) (hR : IsMarking R.marks) (hO : IsOpen O)
    (hβ : IsCut P.marks R.marks O δ β) {z : ℂ}
    (hz : z ∈ (O ∩ upperHalf) \ (P.marks ∪ R.marks : Finset ℂ))
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    ‖symbol R.marks R.term z (productRule P.marks R.marks (smulField β G) z j) -
      (scale R.marks z / scale P.marks z) • smulField β G z (symbol P.marks P.term z j)‖ ≤
      κ * (6 + 2 * C) * (δ + η) * ‖j‖ := by
  obtain ⟨hzP, hzR⟩ : z ∉ P.marks ∧ z ∉ R.marks := by simpa [not_or] using hz.2
  have hzG : z ∈ (O ∩ upperHalf) \ P.marks := ⟨hz.1, hzP⟩
  have hd := hβ.norm_fderiv_le z ⟨hz.1.2, hz.2⟩
  have h01 := hβ.mem_Icc z
  have hs := scale_pos hP.isMarking.1 hzP
  have hs' := scale_pos hR.1 hzR
  have hss := (h z hz).2.1
  have hκ : 0 < κ := pos_of_mul_pos_left (hs'.trans_le hss) hs.le
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hG.norm_sub_le z hzG)
  have hj1 : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hj2 : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le _).trans (norm_snd_le j)
  rw [symbol_productRule_real hzP hP.isMarking.1 P.term R.term j]
  have h₁ : ‖scale R.marks z • (fderivWithin ℝ (smulField β G) upperHalf z 1 j.1 +
      Complex.I • fderivWithin ℝ (smulField β G) upperHalf z Complex.I j.1)‖ ≤
      κ * (2 * (2 * δ + η) * ‖j‖) := by
    have hD := hG.norm_fderivWithin_le hη hP.isMarking hO hβ hzG hd
    have hu (u : ℂ) (hu : ‖u‖ = 1) :
        scale P.marks z * ‖fderivWithin ℝ (smulField β G) upperHalf z u j.1‖ ≤
          (2 * δ + η) * ‖j‖ := by
      have h := (fderivWithin ℝ (smulField β G) upperHalf z).le_opNorm u
      rw [hu, mul_one] at h
      have h' := ((fderivWithin ℝ (smulField β G) upperHalf z u).le_of_opNorm_le h j.1)
      refine (mul_le_mul_of_nonneg_left h' hs.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hD hj1 (norm_nonneg _) (le_trans (by positivity) hD)
    refine norm_smul_le_mul hs'.le hκ.le hss ?_
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans ?_
    rw [norm_smul Complex.I, Complex.norm_I, one_mul]
    linarith [hu 1 (by simp), hu Complex.I (by simp)]
  have h₂ : ‖scale R.marks z • (R.term z (smulField β G z j.1) - smulField β G z (P.term z j.1))‖ ≤
      κ * ((2 * η + 2 * C * η) * ‖j‖) :=
    norm_smul_le_mul hs'.le hκ.le hss ((norm_commutator_le h01 hs.le hη (hG.norm_sub_le z hzG)
      (hP.norm_term_le z ⟨hz.1.2, hzP⟩) (hG.norm_term_le z hzG) j.1).trans (by gcongr))
  have h₃ : ‖(scale R.marks z / scale P.marks z) • (Complex.I • smulField β G z j.2.2 -
      smulField β G z (Complex.I • j.2.2))‖ ≤ κ * (2 * η * ‖j‖) :=
    norm_smul_le_mul (s := 1) (by positivity) hκ.le (by rwa [mul_one, div_le_iff₀ hs]) (by
      rw [one_mul]
      exact (norm_smul_I_sub_le h01 (hG.norm_sub_le z hzG) j.2.2).trans (by gcongr))
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hd
  have h₄ (x a b c e y : Fin d → ℂ) (s : ℝ) :
      x + s • (a + b + c - e) + y - x = s • (a + b) + s • (c - e) + y := by module
  rw [h₄]
  refine (norm_add₃_le.trans (add_le_add_three h₁ h₂ h₃)).trans ?_
  have h₅ : 0 ≤ κ * ‖j‖ * ((2 + 2 * C) * δ) := by positivity
  linarith

/-- **Insertion.**  The product of a cut-off function and a gauge carries sections and right-hand
sides for `P` to those for `R`, and the operators commute with it up to a small error. -/
theorem IsGauge.nonempty_insertion (hG : P.IsGauge R O η G) (h : P.IsComparable R O κ) (hκ : 1 ≤ κ)
    (hη0 : 0 ≤ η) (hη : η ≤ 1) (hC : 0 ≤ C) (hP : P.IsAdmissible N C) (hR : R.IsAdmissible N C)
    (hO : IsOpen O) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hβ : IsCut P.marks R.marks O δ β) {ε : ℝ}
    (hε : κ ^ 3 * (6 + 2 * C) * (δ + η) ≤ ε) :
    Nonempty (P.Insertion R (smulField β G) (162 * κ ^ 4) ε) := by
  have hm := hG.isMultiplier h hκ hη hP hR hO hβ hδ
  have hβO := hβ.tsupport_subset
  obtain ⟨M, hM, hMξ⟩ := hm.exists_map hP.isMarking hR.isMarking hP.isWeight hR.isWeight
  have hz' {z : ℂ} (hz : z ∈ upperHalf \ (P.marks ∪ R.marks : Finset ℂ)) :
      z ∈ upperHalf \ P.marks ∧ z ∈ upperHalf \ R.marks := by
    simpa [hz.1, not_or] using hz.2
  obtain ⟨T, hT, hTf⟩ : ∃ T : Lp (Fin d → ℂ) 4 (area P.marks P.weight) →L[ℝ]
      Lp (Fin d → ℂ) 4 (area R.marks R.weight), ‖T‖ ≤ 2 * κ ^ 2 * κ ∧
      ∀ f, (T f : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
        smulField (fun z => scale R.marks z / scale P.marks z) (smulField β G) z (f z) := by
    refine exists_fieldMap hP.isMarking hR.isMarking hP.isWeight hR.isWeight ?_ (by positivity) hκ
      ?_
    · refine aestronglyMeasurable_of_continuousOn (X := P.marks ∪ R.marks)
        (continuousOn_smulField (.div ?_ ?_ ?_) ?_)
      · exact (continuousOn_scale hR.isMarking).mono fun z hz => (hz' hz).2
      · exact (continuousOn_scale hP.isMarking).mono fun z hz => (hz' hz).1
      · exact fun z hz => (scale_pos hP.isMarking.1 (hz' hz).1.2).ne'
      · exact hm.contDiffOn.continuousOn.mono fun z hz => (hz' hz).1
    · filter_upwards [ae_restrict_mem_diff (P.marks ∪ R.marks)] with z hz
      by_cases hzO : z ∈ O
      · obtain ⟨h₁, h₂, h₃, -⟩ := h z ⟨⟨hzO, hz.1⟩, hz.2⟩
        have h₄ := (norm_smulField_le (m := G) (hβ.mem_Icc z)).trans
          (hG.norm_le hη ⟨⟨hzO, hz.1⟩, (hz' hz).1.2⟩)
        have hs := scale_pos hP.isMarking.1 (hz' hz).1.2
        have hs' := scale_pos hR.isMarking.1 (hz' hz).2.2
        have hw := hP.isWeight.pos z (hz' hz).1
        refine .inr ⟨?_, h₁⟩
        rw [norm_smulField, abs_of_nonneg (by positivity)]
        calc R.weight z * (scale R.marks z / scale P.marks z * ‖smulField β G z‖)
            ≤ κ * P.weight z * (κ * 2) := by
              refine mul_le_mul h₃ (mul_le_mul ((div_le_iff₀ hs).2 h₂) h₄ (norm_nonneg _)
                (by positivity)) (by positivity) (by positivity)
          _ = 2 * κ ^ 2 * P.weight z := by ring
      · exact .inl (smulField_smulField_eq_zero _ hβO hzO)
  refine ⟨M, T, hM.trans_eq (by ring), hT.trans ?_, hm.contDiffOn,
    fun v hv => hm.isTest hP.isMarking hv, hMξ, hTf, fun ξ => ?_⟩
  · calc 2 * κ ^ 2 * κ = 2 * κ ^ 3 := by ring
      _ ≤ 162 * κ ^ 4 := by gcongr <;> norm_num
  have hb :=
    isBoundedField_symbol hP.isMarking (w := P.weight) hP.continuousOn_term hP.norm_term_le
  have hb' :=
    isBoundedField_symbol hR.isMarking (w := R.weight) hR.continuousOn_term hR.norm_term_le
  refine ((norm_le_of_ae (a := κ * (κ * (6 + 2 * C) * (δ + η))) hP.isMarking hR.isMarking
    hP.isWeight hR.isWeight ξ.1 _ (by positivity) hκ ?_).trans_eq
      (by rw [Submodule.coe_norm]; ring)).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg ξ))
  filter_upwards [ae_restrict_mem_diff (P.marks ∪ R.marks), hMξ ξ,
    hTf (operator P.marks P.weight P.boundary P.term ξ),
    (ae_area_iff hP.isMarking hP.isWeight).1 (coeFn_operator hb ξ),
    (ae_area_iff hR.isMarking hR.isWeight).1 (coeFn_operator hb' (M ξ)),
    (ae_area_iff hR.isMarking hR.isWeight).1
      (Lp.coeFn_sub (operator R.marks R.weight R.boundary R.term (M ξ))
        (T (operator P.marks P.weight P.boundary P.term ξ)))] with z hz h₁ h₂ h₃ h₄ h₅
  rw [h₅, Pi.sub_apply, h₄, h₂, h₃, h₁]
  by_cases hzO : z ∈ O
  · obtain ⟨h₆, h₇, h₈, -⟩ := h z ⟨⟨hzO, hz.1⟩, hz.2⟩
    have h₉ := hG.norm_symbol_sub_le h hη hC hP hR.isMarking hO hβ ⟨⟨hzO, hz.1⟩, hz.2⟩ (ξ.1 z)
    have hw := hP.isWeight.pos z (hz' hz).1
    refine .inr ⟨?_, h₆⟩
    calc _ ≤ κ * P.weight z * (κ * (6 + 2 * C) * (δ + η) * ‖ξ.1 z‖) :=
          mul_le_mul h₈ h₉ (norm_nonneg _) (by positivity)
      _ = κ * (κ * (6 + 2 * C) * (δ + η)) * (P.weight z * ‖ξ.1 z‖) := by ring
  · left
    rw [productRule_eq_zero hz.1 ((smulField_eventuallyEq_zero hβO hzO).filter_mono
      nhdsWithin_le_nhds), smulField_smulField_eq_zero _ hβO hzO]
    simp

section Border

variable {c ε : ℝ}

/-- Where the cut-off function is one, the field is near the identity. -/
theorem IsGauge.norm_smulField_sub_le (hG : P.IsGauge R O η G) (hβ : IsCut P.marks R.marks O δ β)
    {z : ℂ} (hz : z ∈ upperHalf \ P.marks) (h : β z = 1) :
    z ∈ O ∧ ‖smulField β G z - .id ℝ _‖ ≤ η := by
  have hzO : z ∈ O := hβ.tsupport_subset (subset_tsupport β (by simp [h]))
  rw [smulField, h, one_smul]
  exact ⟨hzO, hG.norm_sub_le z ⟨⟨hzO, hz.1⟩, hz.2⟩⟩

/-- An added right-hand side that lives where the cut-off function is one. -/
theorem IsGauge.norm_onValues_sub_le (hG : P.IsGauge R O η G) (h : P.IsComparable R O κ)
    (hκ : 1 ≤ κ) (hη : 0 ≤ η) (hP : P.IsAdmissible N C) (hR : R.IsAdmissible N C)
    (hβ : IsCut P.marks R.marks O δ β) (I : P.Insertion R (smulField β G) c ε)
    {f : Lp (Fin d → ℂ) 4 (area P.marks P.weight)}
    {g : Lp (Fin d → ℂ) 4 (area R.marks R.weight)} {v : ℂ → Fin d → ℂ}
    (hf : f =ᵐ[area P.marks P.weight] fun z => scale P.marks z • v z)
    (hg : g =ᵐ[area R.marks R.weight] fun z => scale R.marks z • v z)
    (hv : ∀ z ∈ upperHalf, v z ≠ 0 → β z = 1) : ‖I.onValues f - g‖ ≤ κ ^ 3 * η * ‖f‖ := by
  refine I.norm_onValues_sub_le hP.isMarking hR.isMarking hP.isWeight hR.isWeight hκ hη hf hg
    fun z hz => (em (v z = 0)).imp_right fun hvz => ?_
  obtain ⟨hzO, h₁⟩ := hG.norm_smulField_sub_le hβ
    ⟨hz.1, fun h => hz.2 (Finset.mem_coe.2 (Finset.mem_union_left _ h))⟩ (hv z hz.1 hvz)
  obtain ⟨h₂, h₃, h₄, -⟩ := h z ⟨⟨hzO, hz.1⟩, hz.2⟩
  exact ⟨h₁, h₂, h₃, h₄⟩

end Border

end BorderedOperator

end ScaledHalfPlane

end
