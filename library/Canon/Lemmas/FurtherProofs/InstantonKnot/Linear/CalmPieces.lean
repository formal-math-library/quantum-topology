/-
Solutions of the linearised equation on calm pieces of the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Windows
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CalmBound

/-!
# The linearised equation on calm pieces of the ends

A connection on a four-manifold with ends solves the equation on a piece of an end and has little
energy on all windows of length one there.  Then the solutions of the linearised equation on this
piece are small in the middle, in terms of the distance from both ends of the piece.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_eLpNorm_middle_le`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- Gauge transformations of translates. -/
private theorem SliceDatum.exists_gaugeTransform_translate {N : SliceDatum J} (c : ℝ)
    {g : ℝ × N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.cylinder.gaugeGroup) :
    ∃ u ∈ N.bundle.cylinder.gaugeGroup, ∀ (A B : ℝ × N.Slice → FormSpace) (p : ℝ × N.Slice),
      A p = B (translate N.Slice c p) → N.bundle.cylinder.gaugeTransform u A p =
        N.bundle.cylinder.gaugeTransform g B (translate N.Slice c p) := by
  have hid := N.bundle.toMetricBundle.isIdentification_translate c
  refine ⟨g ∘ translate N.Slice c, ⟨MetricBundle.isSmooth_iff.2 fun p =>
    (hid.isSmoothAt_comp_iff (mem_univ p)).2 (hg.1.isSmoothAt _), fun p => hg.2 _⟩,
      fun A B p hAB => PiLp.ext fun i => ?_⟩
  have h1 : N.bundle.cylinder.deriv i (g ∘ translate N.Slice c) p =
      N.bundle.cylinder.deriv i g (translate N.Slice c p) :=
    hid.deriv_comp (mem_univ p) (hg.1.isDiffAt _) i
  rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply, h1, hAB]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} [J.Boundaryless] {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {R : ℝ}

/-- **Solutions of the linearised equation on calm pieces of the ends** are small in the middle of
these pieces. -/
theorem QuaternionBundle.Ends.exists_eLpNorm_middle_le
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hN : ∀ k, (N k).term.IsRegular)
    (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ δ : ℝ, 0 < δ → ∃ D > 0, ∀ A, F.IsConnection A → ∀ k a b, D ≤ a →
      a + D ≤ b → (∀ x ∈ W.piece k (Ioo a b), P.equation A x = 0) →
        (∀ t, a ≤ t → t + 1 ≤ b →
          ∫⁻ x in W.piece k (Ico t (t + 1)), F.endDensity W.time A x ∂T.volume ≤ e) →
            ∀ v, F.IsConnection v →
              (∀ x ∈ W.piece k (Ioo a b), F.deformation A v x + P.deriv A v x = 0) →
                eLpNorm v 2 (T.volume.restrict (W.piece k (Icc (a + D) (b - D)))) ≤
                  ENNReal.ofReal δ * eLpNorm v 2 (T.volume.restrict (W.piece k (Icc a b))) := by
  obtain ⟨e, he, δ₀, hδ₀, C₀, hC₀, r, h⟩ := exists_norm_sub_le_of_calm hP hN hc
  choose c δ₁ hδ₁ hmid using fun k => (N k).exists_eLpNorm_middle_le (hN k)
  refine ⟨e, he, fun δ hδ => ?_⟩
  have h1 : Tendsto (fun D => C₀ * Real.exp (-δ₀ * D)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.2 hδ₀))).const_mul C₀
  obtain ⟨D₁, hD₁, h1⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun k =>
    h1.eventually_le_const (hδ₁ k))).exists
  obtain ⟨D₂, hD₂, h2⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k =>
    ((tendsto_const_nhds (x := (c k : ℝ))).div_atTop tendsto_id).eventually_le_const hδ)).exists
  refine ⟨max (D₁ + D₂) (max r R), lt_max_of_lt_left (by linarith),
    fun A hA k a b ha hab h0 hE v hv hv0 => ?_⟩
  obtain ⟨ha₀, ha⟩ := max_le_iff.1 ha
  obtain ⟨har, haR⟩ := max_le_iff.1 ha
  have hbr : a + r ≤ b := by linarith [le_max_right (D₁ + D₂) (max r R), le_max_left r R]
  have hbD : a + (D₁ + D₂) ≤ b := by linarith [le_max_left (D₁ + D₂) (max r R)]
  obtain ⟨s, g, hg, h⟩ := (h A hA k a har).1 b hbr h0 hE
  set t := (a + b) / 2 with ht
  set ℓ := (b - a) / 2 with hℓ
  have hℓt : ℓ < t := by linarith
  have hRt : max R 0 + ℓ ≤ t := by
    have := max_le haR (show 0 ≤ a by linarith)
    linarith
  obtain ⟨C, hC, -, hAC⟩ := exists_isWindow (W := W) (k := k) hA (show 0 ≤ ℓ by linarith) hℓt
  obtain ⟨c', hc', hcs, hvc⟩ := exists_isWindow (W := W) (k := k) hv (show 0 ≤ ℓ by linarith) hℓt
  have hta : t - ℓ = a := by linarith
  have htb : t + ℓ = b := by linarith
  have h3 := IsWindow.isTangentOn (hP k) hRt hA hC hAC hv hc' hcs hvc (hta ▸ htb ▸ hv0)
    (show ℓ - D₁ < ℓ by linarith)
  obtain ⟨u, hu, huA⟩ := SliceDatum.exists_gaugeTransform_translate (ε k * t) hg
  have h4 := hmid k C s (ℓ - D₁) D₂ hD₂ hC ⟨u, hu, fun q hq y => ?_⟩ c' hc' h3.deformation_add_deriv
  · rw [(hvc.mono (by linarith)).eLpNorm_eq (by linarith),
      (hvc.mono (by linarith)).eLpNorm_eq (by linarith)] at h4
    have h5 {S S' : Set ℝ} (h : S ⊆ S') : eLpNorm v 2 (T.volume.restrict (W.piece k S)) ≤
        eLpNorm v 2 (T.volume.restrict (W.piece k S')) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono
        (show W.piece k S ⊆ W.piece k S' from fun x hx => ⟨hx.1, h hx.2⟩) le_rfl)
    have h6 := le_max_left (D₁ + D₂) (max r R)
    exact (h5 (Icc_subset_Icc (by linarith) (by linarith))).trans (h4.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (h2 k)) (h5 (Icc_subset_Icc (by linarith)
        (by linarith)))))
  · have h5 := abs_le.1 ((W.abs_sign_mul_sub k q t).trans_le hq)
    rw [huA C (A ∘ (W.endAt k).map) (q, y) (hAC (q, y) (by linarith))]
    have h6 : ε k * (translate _ (ε k * t) (q, y)).1 ∈ Icc (a + D₁) (b - D₁) := by
      constructor
      · show _ ≤ ε k * (q + ε k * t)
        linarith
      · show ε k * (q + ε k * t) ≤ _
        linarith
    have h7 := le_min (le_sub_iff_add_le'.2 h6.1) (le_sub_comm.1 h6.2)
    refine (h _ ⟨by linarith [h6.1], by linarith [h6.2]⟩).trans (le_trans ?_ (h1 k))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h7
      (neg_nonpos.2 hδ₀.le))) hC₀.le

end FurtherProofs.InstantonKnot
