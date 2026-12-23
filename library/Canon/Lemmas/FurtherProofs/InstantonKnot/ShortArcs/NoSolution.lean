/-
Solutions with little energy on a manifold with ends, and holonomies around short discs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Discs
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Near

/-!
# Holonomies exclude solutions with little energy

A solution with little energy on the ends of a manifold is close to one of finitely many models
there.  If the holonomies of the models around the boundaries of some discs are not close to 1, then
the solution has energy on the discs.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasQuietEnds.exists_lt_lintegral`
-/

open scoped Manifold ContDiff Quaternion Real NNReal ENNReal
open Set Metric Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {𝓠 : Set (Perturbation F)} {τ : M → ℝ} {𝓑 : Set (M → FormSpace)}

/-- **The holonomy excludes solutions with little energy.**  Let there be a family of discs whose
boundaries lie far out on the ends and are not long, such that the holonomies of the models around
these boundaries are not close to 1.  Then no solution has little energy on the ends and on the
discs.  The discs may lie in the domain of a further gauge. -/
theorem Perturbation.HasQuietEnds.exists_lt_lintegral (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (hE : finrank ℝ E = 4) {O : Set M} {c L : ℝ} (hc : 0 < c)
    (h : ∀ t, ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (k : T₁.Index) (q : ℂ × ℂ → M),
      F.IsIdentification F₁.toMetricBundle (.refl M) ∧ T₁.IsDiscFamily k q ∧
      MapsTo q (closedBall 0 1) O ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
        (∀ s, t < τ (rim q w s)) ∧ (∀ s, ∑ i, T₁.coeff i (rim q w s)
          (mfderiv 𝓘(ℝ) I (rim q w) s (1 : ℝ)) ^ 2 ≤ L ^ 2) ∧
        ∀ B ∈ 𝓑, c ≤ ‖PropertyP.transport (F₁.alongCurve k B (rim q w)) 1 - 1‖) :
    ∃ K ⊆ O, IsCompact K ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ Q ∈ 𝓠, ∀ A : M → FormSpace, F.IsConnection A →
      (∀ x, 0 < τ x → Q.equation A x = 0) →
      ∫⁻ x in {x | 0 < τ x}, F.endDensity τ A x ∂T.volume ≤ η →
      η < ∫⁻ x in K, ENNReal.ofReal (F.energyDensity A x) ∂T.volume := by
  obtain ⟨ε, hε, h1⟩ := hQ.exists_isQuiet
  obtain ⟨r, hr⟩ := h1 (c / (2 * (|L| + 1))).toNNReal (Real.toNNReal_pos.2 (by positivity))
  obtain ⟨T₁, F₁, k, q, hF, hq, hqO, h2⟩ := h r
  obtain ⟨C, hC⟩ := hq.exists_norm_transport_sub_one_sq_le hE
  obtain ⟨η, hη, hηε, hηC⟩ : ∃ η : ℝ≥0, 0 < η ∧ η ≤ ε ∧ (C * η : ℝ) < (c / 2) ^ 2 := by
    refine ⟨min ε ((c / 2) ^ 2 / (C + 1)).toNNReal, lt_min hε (Real.toNNReal_pos.2 (by positivity)),
      min_le_left _ _, ?_⟩
    have h3 := NNReal.coe_le_coe.2 (min_le_right ε ((c / 2) ^ 2 / (C + 1)).toNNReal)
    rw [Real.coe_toNNReal _ (by positivity), le_div_iff₀ (by positivity)] at h3
    nlinarith [NNReal.coe_pos.2 (lt_min hε (Real.toNNReal_pos.2
      (by positivity : 0 < (c / 2) ^ 2 / (C + 1))))]
  -- connections for the other gauges
  have hcon {A : M → FormSpace} (hA : F.IsConnection A) : F₁.IsConnection A :=
    ⟨MetricBundle.isSmooth_iff.2 fun x =>
      (hF.forms.isSmoothAt_comp_iff (mem_univ x)).1 (hA.1.isSmoothAt x), hA.2⟩
  have hvol : T₁.volume = T.volume := by
    simpa using hF.toIsIdentification.map_restrict.symm
  refine ⟨q '' closedBall 0 1, hqO.image_subset, (isCompact_closedBall _ _).image
    hq.contMDiff.continuous, η, hη, fun Q hQQ A hA hAQ hAη => lt_of_not_ge fun hK => ?_⟩
  obtain ⟨w, hw, h3⟩ := hC F₁ A (hcon hA)
  obtain ⟨h4, h5, h6⟩ := h2 w hw
  obtain ⟨B, hB, g, hg, -⟩ := hr Q hQQ A r hA le_rfl (by simpa using hAQ)
    (by simpa using hAη.trans (by exact_mod_cast hηε))
  have h7 : ‖PropertyP.transport (F₁.alongCurve k A (rim q w)) 1 - 1‖ < c / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_le_of_lt ?_ hηC)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    refine h3.trans (mul_le_mul_right (le_trans (le_of_eq ?_) hK) _)
    rw [hvol]
    exact lintegral_congr fun x => congrArg ENNReal.ofReal
      (QuaternionBundle.energyDensity_comp hF (mem_univ x) ((hcon hA).1.isDiffAt x)).symm
  have h8 (s : ℝ) : (circleMap 0 1 (2 * π * s), w) ∈ closedBall (0 : ℂ × ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hw ⊢
    exact max_le (by simp) hw
  have hg1 (s : ℝ) : F₁.IsSmoothAt g (rim q w s) :=
    (hF.isSmoothAt_comp_iff (mem_univ _)).1 (hg _ (h4 s)).1
  have h9 := F₁.norm_transport_sub_one_le_of_close (hcon hA) (hcon (hQ.isConnection B hB)) (k := k)
    (γ := rim q w)
    (hq.contMDiff.comp (((contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)).prodMk
      contDiff_const).contMDiff) (fun s => hq.mapsTo (h8 s))
    (by simp [rim, circleMap]) (L := |L|) (fun s _ => (h5 s).trans_eq (sq_abs L).symm)
    (abs_nonneg L) (fun s => ⟨hg1 s, (hg _ (h4 s)).2.1⟩) fun s _ => by
      have h10 : F₁.gaugeTransform g A (rim q w s) = F.gaugeTransform g A (rim q w s) := by
        ext i : 1
        rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply]
        congr 2
        exact (hF.deriv_comp (mem_univ (rim q w s)) (hg1 s).isDiffAt i).symm
      rw [h10]
      exact (hg _ (h4 s)).2.2
  have h10 : |L| * (c / (2 * (|L| + 1))) ≤ c / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [Real.coe_toNNReal _ (by positivity)] at h9
  linarith [h6 B hB]

end FurtherProofs.InstantonKnot
