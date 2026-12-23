/-
Weighted spaces in which all problems over a cap can be solved.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedSections
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.WeightedSpaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds

/-!
# Weights for a cap

A problem with one end is solved by the small weights, and how small they have to be depends on the
problem.  The spaces for a larger weight contain those for a smaller one.  As long as the end stays
invertible the operator has one index for all weights, so that it has the same solutions.  Hence one
bound will do for all problems with the end of a given cap.

## Main results

* `KnotContact.EndOperator.IsCap.exists_isSolvedBy`: weights for all problems over a cap.
-/

open MeasureTheory Set

noncomputable section

namespace KnotContact

open ScaledHalfPlane (IsInvertibleEnd IsMarking area endIndex operator scale)
open Gluing (endWeight isWeight_endWeight)

/-- Shifts of an end that are joined by invertible ones have one index. -/
theorem endIndex_shift_eq {d : ℕ} {T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {δ₀ s t : ℝ}
    (hT : ∀ s ∈ Ioo 0 δ₀, IsInvertibleEnd fun θ => T θ + s • .id ℝ _) (hs : s ∈ Ioo 0 δ₀)
    (ht : t ∈ Ioo 0 δ₀) :
    endIndex (fun θ => T θ + s • .id ℝ _) = endIndex fun θ => T θ + t • .id ℝ _ := by
  have hT₀ : ContinuousOn T (Icc 0 Real.pi) :=
    ((hT s hs).1.sub continuousOn_const).congr fun θ _ => (add_sub_cancel_right (T θ) _).symm
  have hc : ContinuousOn (fun x : ℝ × ℝ => T x.2 + (AffineMap.lineMap s t x.1 : ℝ) •
      ContinuousLinearMap.id ℝ (Fin d → ℂ)) (Icc 0 1 ×ˢ Icc 0 Real.pi) := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => T x.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      hT₀.comp continuousOn_snd fun x hx => hx.2
    have h2 : Continuous fun x : ℝ × ℝ => (AffineMap.lineMap s t x.1 : ℝ) :=
      AffineMap.lineMap_continuous.comp continuous_fst
    exact h1.add (h2.continuousOn.smul continuousOn_const)
  have h := ScaledHalfPlane.endIndex_eq_of_homotopy
    (T := fun a θ => T θ + (AffineMap.lineMap s t a : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) hc
    fun a ha => hT _ ((convex_Ioo 0 δ₀).lineMap_mem hs ht ha)
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h
  exact h

variable {X : Finset ℂ} {E : EndProblem} {r : Vec}

/-- Without punctures no point of the half plane is marked. -/
theorem EndProblem.notMem_of_isMarkedBy (hX : (E.problem r).IsMarkedBy X) {z : ℂ}
    (hz : z ∈ upperHalf) : z ∉ X :=
  (hX.sdiff_eq.ge ⟨hz, fun i => i.elim0⟩).2

/-- **Problems with one end** are Fredholm for the weights that make the end invertible, of one
index. -/
theorem EndProblem.exists_isFredholm {Φ : ℂ → Vec →L[ℂ] Vec}
    {T : Option (Fin 0) → ℝ → Vec →L[ℝ] Vec} (h : (E.problem r).IsGaugedBy Φ T)
    (hX : (E.problem r).IsMarkedBy X) {δ₀ : ℝ}
    (hT : ∀ s ∈ Ioo 0 δ₀, IsInvertibleEnd fun θ => T none θ + s • .id ℝ Vec) :
    ∃ n : ℤ, ∀ δ ∈ Ioo 0 δ₀, let A := (E.problem r).weightedOperator X (endWeight X δ 0)
      A.IsFredholm ∧ A.toLinearMap.index = n := by
  refine ⟨endIndex fun θ => T none θ + (δ₀ / 2) • .id ℝ _, fun δ hδ => ?_⟩
  obtain ⟨C, hw⟩ := isWeight_endWeight hX.1 δ 0
  obtain ⟨M, N, -, -, hMN⟩ := h.exists_equiv hX hw
  have h0 : ∀ a ∈ X, a.im ≠ 0 := fun a ha h => EndProblem.notMem_of_isMarkedBy hX h.ge ha
  have h1 : δ - 2 * 0 = δ := by ring
  obtain ⟨h2, h3⟩ := isFredholm_index_endWeight hX.1
    (h.contDiffOn_gaugePotential hX).continuousOn (T := 0) (δ' := 0)
    (fun a ha ha' => (h0 a ha ha').elim) h.hasTop (h1.symm ▸ hT δ hδ)
  rw [Finset.filter_false_of_mem h0, Finset.sum_empty, sub_zero, h1] at h3
  have h4 := FloerAnalysis.isFredholm_equiv_comp h2 M.symm N
  intro A
  have h5 : A = (N : _ →L[ℝ] _) ∘L operator X (endWeight X δ 0)
      (ScaledHalfPlane.realBoundary 3) (gaugePotential Φ (E.problem r).potential) ∘L
        (M.symm : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun ξ => by
      simpa using hMN (M.symm ξ)
  rw [h5]
  exact ⟨h4.1, h4.2.trans (h3.trans (endIndex_shift_eq hT hδ
    ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.1, hδ.2]⟩))⟩

/-- Without marked points in the half plane the spaces for a smaller exponent lie in those for a
larger one. -/
theorem exists_inclusion_of_notMem (hX : IsMarking X) (h0 : ∀ z ∈ upperHalf, z ∉ X) {δ δ' : ℝ}
    (h : δ' ≤ δ) (F : ℝ → Submodule ℝ Vec) :
    ∃ (i : ScaledHalfPlane.sections X (endWeight X δ' 0) F →L[ℝ]
        ScaledHalfPlane.sections X (endWeight X δ 0) F)
      (j : Lp Vec 4 (area X (endWeight X δ' 0)) →L[ℝ] Lp Vec 4 (area X (endWeight X δ 0))),
      Function.Injective i ∧ DenseRange j ∧
      (∀ ξ, (i ξ).1 =ᵐ[volume.restrict upperHalf] ξ.1) ∧
      (∀ f, j f =ᵐ[volume.restrict upperHalf] f) ∧
      ∀ B, (∀ w, FloerAnalysis.GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X B)) →
        ∀ ξ, operator X (endWeight X δ 0) F B (i ξ) = j (operator X (endWeight X δ' 0) F B ξ) := by
  obtain ⟨C, hw⟩ := isWeight_endWeight hX δ 0
  obtain ⟨C', hw'⟩ := isWeight_endWeight hX δ' 0
  have hs {z : ℂ} (hz : z ∈ upperHalf) := ScaledHalfPlane.scale_pos hX.1 (h0 z hz)
  have hdiv {z : ℂ} (hz : z ∈ upperHalf) : scale X z / scale X z = 1 := div_self (hs hz).ne'
  -- the scale is bounded below
  obtain ⟨c, hc, hcs⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ z ∈ upperHalf, 1 ≤ c * scale X z := by
    obtain ⟨c, -, hc⟩ := ScaledHalfPlane.exists_scale_le isMarking_neg_I.1 hX.1
      ScaledHalfPlane.isClosed_upperHalf fun x hx hxX => (h0 x hx hxX).elim
    refine ⟨max 1 c, le_max_left _ _, fun z hz => ?_⟩
    have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (z - -Complex.I))
    rw [Complex.sub_im, Complex.neg_im, Complex.I_im, ← scale_singleton] at h1
    calc 1 ≤ scale {-Complex.I} z := by linarith [show 0 ≤ z.im from hz]
      _ ≤ c * scale X z := hc z hz (notMem_neg_I hz) (h0 z hz)
      _ ≤ max 1 c * scale X z := by gcongr; exacts [(hs hz).le, le_max_right _ _]
  have hc' := Real.one_le_rpow hc (sub_nonneg.2 h)
  have hle (z : ℂ) (hz : z ∈ upperHalf) :
      endWeight X δ 0 z ≤ c ^ (δ - δ') * endWeight X δ' 0 z := by
    simp only [endWeight, Real.rpow_zero, mul_one]
    have h1 := Real.one_le_rpow (hcs z hz) (sub_nonneg.2 h)
    rw [Real.mul_rpow (by positivity) (hs hz).le] at h1
    calc scale X z ^ (-δ) ≤ c ^ (δ - δ') * scale X z ^ (δ - δ') * scale X z ^ (-δ) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (hs hz).le _) h1
      _ = c ^ (δ - δ') * scale X z ^ (-δ') := by
          rw [mul_assoc, ← Real.rpow_add (hs hz)]
          ring_nf
  obtain ⟨i, j, hi, hj, hi', hj', hij⟩ := ScaledHalfPlane.exists_inclusion hX hX hw' hw hc'
    (fun z hz => ⟨hle z hz.1, le_mul_of_one_le_left (hs hz.1).le hc',
      le_mul_of_one_le_left (hs hz.1).le hc'⟩) F
  refine ⟨i, j, hi, hj, fun ξ => ?_, fun f => ?_, fun B hB => hij B (hB _) (hB _)⟩
  · filter_upwards [hi' ξ, ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf] with z h1 hz
    rw [h1, hdiv hz, one_smul]
  · filter_upwards [hj' f, ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf] with z h1 hz
    rw [h1, hdiv hz, one_smul]

/-- **Weights for a cap.**  Below a bound that depends on its end alone every weight solves all
problems over the cap. -/
theorem EndOperator.IsCap.exists_isSolvedBy {top : EndOperator} (h : top.IsCap r) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ E : EndProblem, E.IsOver top →
      (∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        ∀ X, (E.problem r).IsMarkedBy X → ∃ m, (E.problem r).IsSolvedBy X (endWeight X δ 0) m := by
  obtain ⟨δ₀, hδ₀, hg⟩ := h.exists_isGaugedBy
  refine ⟨δ₀, hδ₀, fun δ hδ E hE himg X hX => ?_⟩
  have hae (δ : ℝ) {p : ℂ → Prop} : (∀ᵐ z ∂area X (endWeight X δ 0), p z) ↔
      ∀ᵐ z ∂volume.restrict upperHalf, p z :=
    (isWeight_endWeight hX.1 δ 0).elim fun _ hw => ScaledHalfPlane.ae_area_iff hX.1 hw
  have hinc {δ' : ℝ} (h : δ' ≤ δ) := exists_inclusion_of_notMem hX.1
    (fun z => EndProblem.notMem_of_isMarkedBy hX) h fun s => (E.frame s).range
  obtain ⟨Φ, T, hΦ, hT⟩ := hg E hE
  obtain ⟨m, hm⟩ := EndProblem.exists_isFredholm hΦ hX hT
  -- exponents as small as one likes
  have hmin {δ₁ : ℝ} (h1 : 0 < δ₁) : min δ δ₁ / 2 ∈ Ioo 0 δ₁ ∧ min δ δ₁ / 2 ∈ Ioo 0 δ₀ ∧
      min δ δ₁ / 2 ≤ δ := by
    have h2 : 0 < min δ δ₁ := lt_min hδ.1 h1
    have h3 := min_le_left δ δ₁
    have h4 := min_le_right δ δ₁
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [hδ.2]⟩, by linarith⟩
  obtain ⟨k, ⟨hr, -, Φ', T', n', hΦ', hT', -⟩, -⟩ := h.exists_hasIndex hE himg
  obtain ⟨δ₁, hδ₁, hmem⟩ := hΦ'.exists_mem_sections hr hX hT'
  refine ⟨_, isWeight_endWeight hX.1 δ 0, (hm δ hδ).1, rfl,
    hE.contDiffOn_potential.continuousOn.mono sdiff_subset, hΦ.exists_norm_potential_le hX,
    fun j => ?_, fun v hv _ => ?_, fun f hf ξ hξ => ?_⟩
  · obtain ⟨δ₂, hδ₂, h2⟩ := exists_memLp_scale_smul hX (himg j)
    obtain ⟨h3, -, h4⟩ := hmin hδ₂
    obtain ⟨-, J, -, -, -, hJ, -⟩ := hinc h4
    have h5 := h2 _ h3 0 (by simpa using hδ₂)
    exact (memLp_congr_ae ((hae δ).2 ((hJ h5.toLp).trans ((hae _).1 h5.coeFn_toLp)))).1 (Lp.memLp _)
  · obtain ⟨δ', h2, h3⟩ :=
      ((hX.eventually_exists_section hv).and (Ioo_mem_nhdsGT hδ.1)).exists
    obtain ⟨i, -, -, -, hi, -⟩ := hinc h3.2.le
    obtain ⟨ξ, hξ⟩ := h2 0 (by linarith [h3.1])
    exact ⟨i ξ, (hae δ).2 ((hi ξ).trans ((hae _).1 hξ))⟩
  · obtain ⟨δ₂, hδ₂, h2⟩ := exists_memLp_scale_smul hX hf
    obtain ⟨h3, h3', h4⟩ := hmin (lt_min hδ₁ hδ₂)
    obtain ⟨i, J, hi, hd, hi', hJ, hiJ⟩ := hinc h4
    have h5 := h2 _ ⟨h3.1, h3.2.trans_le (min_le_right _ _)⟩ 0 (by simpa using hδ₂)
    obtain ⟨x, rfl, hx⟩ := ScaledHalfPlane.exists_eq_of_nested (hm _ h3').1 (hm δ hδ).1
      ((hm _ h3').2.trans (hm δ hδ).2.symm) hi hd (hiJ _ (hΦ.isBoundedField hX)) (x' := ξ)
      (y := h5.toLp)
      (Lp.ext (hξ.trans ((hae δ).2 ((hJ h5.toLp).trans ((hae _).1 h5.coeFn_toLp)).symm)))
    obtain ⟨v, hv, hvf, hxv⟩ := (hmem _ ⟨h3.1, h3.2.trans_le (min_le_left _ _)⟩).2 f hf x
      (by rw [hx]; exact h5.coeFn_toLp)
    exact ⟨v, hv, hvf, (hae δ).2 ((hi' x).trans ((hae _).1 hxv))⟩

end KnotContact

end
