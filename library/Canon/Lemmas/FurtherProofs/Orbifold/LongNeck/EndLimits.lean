/-
Sections over an orbifold which are cut off far out on an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedJets

/-!
# Sections which are cut off far out

An orbifold with an end is glued from itself and from a cylinder, far out on the end.  So a section
over the orbifold hardly changes if it is glued with zero over the cylinder.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.tendsto_glueF`: functions.
* `FurtherProofs.Orbifold.IsEndSystem.tendsto_glue`: sections of class `L²_1`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (coeFn_tailLp neckSlope tailLp tendsto_tailLp translate)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold.IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) (k : κ) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle (Φ k).frame.cylinder V} (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
  (hF : F'.IsIdentification F (Φ k).map)

/-- **Functions which are cut off late** tend to the given ones. -/
theorem tendsto_glueF (f : Lp W 2 T.volume) :
    Tendsto (fun r => (h.pieces k W hF' hF r).glueF (f, 0)) atTop (𝓝 f) := by
  have hs := (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.measurable
  have h1 : Tendsto (fun r : Ioi (0 : ℝ) => 2 * ‖tailLp hs (r / 2) f‖) atTop (𝓝 0) := by
    have h2 := ((tendsto_tailLp hs f).comp (Tendsto.atTop_div_const two_pos
      (map_val_Ioi_atTop (0 : ℝ)).le)).const_mul 2
    rwa [mul_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) h1)
  let X := h.neck k r.2
  have h2 : (h.pieces k W hF' hF r).glueF (f, 0) = X.isSharedCutoff.symm.cutLp W f := by
    simp [pieces, LongNeck.pieces, X]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub ((h.pieces k W hF' hF r).glueF (f, 0)) f,
    X.isSharedCutoff.symm.coeFn_cutLp f, coeFn_tailLp hs (r / 2) f] with y e1 e2 e3
  rw [e1, Pi.sub_apply, h2, e2, e3]
  change ‖neckLeft ((lateTimeOn τ Φ {k} y - r) / r) • f y - f y‖ ≤ _
  by_cases hy : (r : ℝ) / 2 ≤ lateTimeOn τ Φ {k} y
  · rw [indicator_of_mem (by exact hy)]
    have h3 : |neckLeft ((lateTimeOn τ Φ {k} y - r) / r)| ≤ 1 := Real.abs_cos_le_one _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg (f y)]
  · rw [indicator_of_notMem (by exact hy), norm_zero, mul_zero, neckLeft_eq_one, one_smul, sub_self,
      norm_zero]
    rw [div_le_iff₀ r.2]
    linarith [not_le.1 hy]

/-- **Sections which are cut off late** tend to the given ones. -/
theorem tendsto_glue (K : F.jets) :
    Tendsto (fun r => (h.pieces k W hF' hF r).glue (K, 0)) atTop (𝓝 K) := by
  let A : Ioi (0 : ℝ) → F.jets →L[ℝ] F.jets := fun r =>
    (h.pieces k W hF' hF r).glue ∘L .inl ℝ _ _ - .id ℝ _
  refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_of_compact (A := A) (C := 5) ?_
    (fun K w hw hK => ?_) K)
  · filter_upwards [Tendsto.eventually_ge_atTop (map_val_Ioi_atTop (0 : ℝ)).le neckSlope]
      with r hr K
    have h1 := ((h.neck k r.2).isBoundedBy_pieces (W := W) (hF' := h.isIdentification_neck_left k
      r.2 F) (hF'' := h.isIdentification_neck_right k r.2 hF' hF) hr).norm_glue (K, 0)
    refine (norm_sub_le _ _).trans ((add_le_add_left h1 _).trans_eq ?_)
    simp [Prod.norm_def]
    ring
  · obtain ⟨C, hC⟩ := (hw.isCompact.image
      (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous).bddAbove
    filter_upwards [Tendsto.eventually_ge_atTop (map_val_Ioi_atTop (0 : ℝ)).le (2 * C)] with r hr
    let X := h.neck k r.2
    have h1 := X.isSharedCutoff.symm.isJet_cutJets (h.isIdentification_neck_left k r.2 F).symm hK
    have h2 : (fun y => neckLeft (X.time y / r) • w (X.left.symm y)) = w := funext fun y => by
      by_cases hy : y ∈ tsupport w
      · have h3 : lateTimeOn τ Φ {k} y ≤ C := hC (mem_image_of_mem _ hy)
        change neckLeft ((lateTimeOn τ Φ {k} y - r) / r) • w y = w y
        rw [neckLeft_eq_one, one_smul]
        rw [div_le_iff₀ r.2]
        linarith
      · have h3 : w y = 0 := image_eq_zero_of_notMem_tsupport hy
        change _ • w y = w y
        rw [h3, smul_zero]
    rw [h2] at h1
    have h3 : (h.pieces k W hF' hF r).glue (K, 0) = X.isSharedCutoff.symm.cutJets
        (h.isIdentification_neck_left k r.2 F).symm K := by
      simp [pieces, LongNeck.pieces, X]
    exact sub_eq_zero.2 (h3.trans (Subtype.ext (h1.eq hK)))

end FurtherProofs.Orbifold.IsEndSystem
