/-
Operators over a manifold and over the cylinders over its ends, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCylinder

/-!
# Operators over the cylinders over the ends over orbifolds

The ends of a manifold are cut at places which move away.  The operators over the cylinder over an
end whose slice terms converge in both directions can be attached to the end.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.areEndCuts`: the ends are cut at places which move
  away.
* `FurtherProofs.Orbifold.IsEndSystem.hasCylinder`: the operators over the cylinders.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (AreEndCuts HasCylinder eventually_forall_norm_sub_le_of_atBot mul_div_mul_le neckSlope
  norm_stopped_sub_eq_zero stopped tailLp tailLp_zero translate)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold.IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {B : MetricBundle T V'}

private theorem mul_zero_mul_mul (x y z : ℝ) : x * 0 * y * z = 0 := by
  rw [mul_zero, zero_mul, zero_mul]

/-- **The ends are cut** at places which move away. -/
theorem areEndCuts {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V'}
    (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
    (hB : ∀ k, (F' k).IsIdentification B (Φ k).map) :
    AreEndCuts atTop (fun k => h.pieces k W (hF' k) (hB k))
      fun k a => MetricFrame.End.laterPieces W (hF' k) a where
  isExhausting k := h.isExhausting_pieces k W (hF' k) (hB k)
  exists_isBoundedBy k := ⟨4, .of_forall fun a =>
    (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun _ hb =>
      MetricFrame.End.isBoundedBy_laterPieces W (hF' k) a hb⟩
  same k := .of_forall fun a =>
    (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le (3 * (a : ℝ))).mono fun _ hb =>
      h.isTwoCuts_laterPieces W (hF' k) (hB k) hb
  different hjk := .of_forall fun a => .of_forall fun b =>
    h.isTwoCuts_pieces W (hF' _) (hB _) (hF' _) (hB _) hjk a b

set_option maxSynthPendingDepth 3

variable {k : κ} {F : MetricBundle (Φ k).frame V} {F' : MetricBundle (Φ k).frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
  (hB : F'.IsIdentification B (Φ k).map)
  {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {K : F'.jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}

omit [SigmaCompactSpace M] in
/-- Cutting a glued function over the cylinder only changes its early part. -/
private theorem norm_cutF_glueF_sub_le {r : Ioi (0 : ℝ)} (hr : neckSlope ≤ r)
    (hs : Continuous fun t => -(Φ k).sign * t) (w : Lp W 2 (Φ k).frame.cylinder.volume) :
    ‖(h.pieces k W hF' hB r).cutF ((h.pieces k W hF' hB r).glueF (0, w)) - (0, w)‖ ≤
      17 * ‖tailLp (hs.measurable.comp measurable_fst) (r / 2) w‖ := by
  have h3 := (h.neck k r.2).norm_cutF_glueF_sub_le W (h.isIdentification_neck_left k r.2 B)
    (h.isIdentification_neck_right k r.2 hF' hB) hr
      (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.measurable
        (hs.measurable.comp measurable_fst) (0, w)
  have h4 : ‖tailLp (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.measurable (r / 2)
      (0 : Lp W 2 T.volume)‖ = 0 := norm_eq_zero.2 (tailLp_zero _ _)
  exact h3.trans (mul_le_mul_of_nonneg_left ((add_le_add h4.le le_rfl).trans_eq (zero_add _))
    (by norm_num))

omit [SigmaCompactSpace M] in
/-- The values of the difference to the first limit live far away from the place of the cut. -/
private theorem eventually_norm_sub_le (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ r in atTop, ∀ v,
      ‖(h.pieces k W hF' hB r).cutF ((h.pieces k W hF' hB r).glueF
        (0, (K - F.lineOperator F' γ L L' (.const ℝ β₀)) v)) -
          (0, (K - F.lineOperator F' γ L L' (.const ℝ β₀)) v)‖ ≤ ε * ‖v‖ := by
  obtain ⟨b, hb, -, rfl⟩ := hK
  have h1 : 0 < ε / (17 * (‖L'‖ * ‖L‖ + 1)) := by positivity
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
  have hs : Continuous fun t => -(Φ k).sign * t := by fun_prop
  filter_upwards [Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope,
    h2.eventually (eventually_forall_norm_sub_le_of_atBot (Φ k).sign_mul_self hb h1)]
    with r hr hr' v
  have h6 : ∀ t, r / 2 ≤ -(Φ k).sign * t →
      ‖b t - BoundedContinuousFunction.const ℝ β₀ t‖ ≤ ε / (17 * (‖L'‖ * ‖L‖ + 1)) := fun t ht =>
    hr' t (by linarith)
  have h7 := MetricBundle.norm_tailLp_lineOperator_sub_le (γ := γ) (L := L) (L' := L') hs h1.le h6 v
  exact (h.norm_cutF_glueF_sub_le hF' hB hr hs _).trans
    ((mul_le_mul_of_nonneg_left h7 (by norm_num)).trans ((mul_left_comm _ _ _).trans_le
      (mul_div_mul_le (norm_nonneg L') (norm_nonneg L) (by norm_num) hε.le (norm_nonneg v))))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] in
/-- If the part of a section after a late time is taken away, nothing is left after this time. -/
private theorem jetValue_sub_tail (a : ℝ) (r : Ioi (0 : ℝ)) (G : F'.jets) :
    ∀ᵐ p ∂(Φ k).frame.cylinder.volume, p.1 ∈ {t | 3 / 2 * r - 2 * a < (Φ k).sign * t} →
      F'.jetValue (G - (MetricFrame.End.laterPieces W hF' a r).tail G) p = 0 := by
  have h1 := ((Φ k).laterNeck a r.2).jetValue_sub_glue_cut_snd (W := W)
    (F'.isIdentification_ofSet _)
    ((hF' _).restrOpen (isOpen_lt (by fun_prop) continuous_const)) G
  refine h1.mono fun p h2 hp => h2 ?_
  have h3 : 3 / 2 * r - 2 * a < (Φ k).sign * p.1 := hp
  exact le_of_lt (by linarith : (r : ℝ) / 2 < (Φ k).sign * p.1 + 2 * a - r)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] in
/-- Up to a late time the difference to the first limit is a limit of operators of finite rank. -/
private theorem sub_comp_mem [FiniteDimensional ℝ W] (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁)
    (a : ℝ) (r : Ioi (0 : ℝ)) : (K - F.lineOperator F' γ L L' (.const ℝ β₀)) ∘L
      (.id ℝ F'.jets - (MetricFrame.End.laterPieces W hF' a r).tail) ∈ approximable _ _ := by
  obtain ⟨b, hb, -, rfl⟩ := hK
  have h2 := mem_approximable_comp (MetricBundle.sub_mem_approximable_of_mem_lineOperators
    (γ := γ) (L := L) (L' := L') (F' := F') (MetricBundle.const_mem_lineOperators β₀)
      (MetricBundle.stopped_mem_lineOperators (3 / 2 * r - 2 * a) hb))
        (.id ℝ F'.jets - (MetricFrame.End.laterPieces W hF' a r).tail)
  have h3 : ∀ t ∉ {t | 3 / 2 * r - 2 * a < (Φ k).sign * t},
      ‖stopped (Φ k).sign (3 / 2 * r - 2 * a) β₀ b t - b t‖ ≤ 0 := fun t ht =>
    (norm_stopped_sub_eq_zero (not_lt.1 (by exact ht))).le
  convert h2 using 1
  ext1 G
  have h4 := MetricBundle.norm_lineOperator_sub_le (γ := γ) (L := L) (L' := L')
    (isOpen_lt continuous_const (by fun_prop)) le_rfl h3 (jetValue_sub_tail (W := W) hF' a r G)
  have h5 := sub_eq_zero.1 (norm_le_zero_iff.1 (h4.trans_eq (mul_zero_mul_mul _ _ _)))
  exact congrArg (· - F.lineOperator F' γ L L' (.const ℝ β₀)
    (G - (MetricFrame.End.laterPieces W hF' a r).tail G)) h5.symm

omit [SigmaCompactSpace M] in
/-- **The operators over the cylinder over an end** whose slice terms converge. -/
theorem hasCylinder [FiniteDimensional ℝ W] {𝓛 : Type*}
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hβ : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible) :
    HasCylinder atTop (h.pieces k W hF' hB) (fun a => MetricFrame.End.laterPieces W hF' a)
      (fun s => F.lineOperator F' γ L L' (.const ℝ (β s)))
      fun s t => F.lineOperators F' γ L L' (β s) (β t) where
  mem s := MetricBundle.const_mem_lineOperators (β s)
  isGlueing r s t := .of_forall fun a => MetricBundle.isGlueing_lineOperators hF' hβ a r s t
  agreeNear hK := MetricBundle.agreeNear_of_mem_lineOperators
    ((Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun r hr =>
      LongNeck.isBoundedBy_pieces (X := h.neck k r.2) hr) (fun r =>
        (h.neck k r.2).cut_glue_sub_mem' (h.isIdentification_neck_left k r.2 B)
          (h.isIdentification_neck_right k r.2 hF' hB)) hK
  eventually_norm_sub_le hK _ hε := h.eventually_norm_sub_le hF' hB hK hε
  eventually_mem hK := .of_forall fun a => .of_forall fun r => sub_comp_mem hF' hK a r
  isSplitting hK := .of_forall fun _ => MetricBundle.isSplitting_of_mem_lineOperators hF' hK

end FurtherProofs.Orbifold.IsEndSystem
