/-
The classes of discs near a disc and near a pair of consecutive discs.
-/
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Gluable

/-!
# The classes of nearby discs

A Whitney disc that stays in the tube of a chart family is a section of it, and all sections have
one class.  So Whitney discs near a holomorphic disc have its class, and those near a pair of
consecutive holomorphic discs, with a long neck, have the class of the juxtaposition.

## Main results

* `SeidelSmith.isBallSection_inverse`: discs in the tube are sections.
* `SeidelSmith.IsStraightPair.eventually_mk_eq`: the class near a disc.
* `SeidelSmith.IsStraightPair.exists_forall_mk_eq_juxtapose`: the class near a pair.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.GLUA
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y z : X} {u v w : C(closedBall (0 : ℂ) 1, X)}

/-- **Discs in the tube are sections.**  The coordinates of a Whitney disc in a chart family, when
they are defined and smaller than the radius, are a continuous section that is real on the edges
and tends to zero at the ends. -/
theorem isBallSection_inverse {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hw : IsWhitneyDisk Tα Tβ x y w)
    (hn : ∀ q ∈ strip, (q, stripForm w q) ∈ W ∧ ‖Ψ (q, stripForm w q)‖ < ρ) :
    GLUB.IsBallSection ρ fun q => Ψ (q, stripForm w q) where
  continuousOn := h.contMDiffOn_inverse.continuousOn.comp
    (continuousOn_id.prodMk (StripDisc.continuousOn_stripForm w)) fun q hq => (hn q hq).1
  mem_ball q hq := mem_ball_zero_iff.2 (hn q hq).2
  edge_zero t := by
    obtain ⟨hW, hρ⟩ := hn (0, t) ⟨by simp, mem_univ _⟩
    refine (h.edge_zero t _ (mem_ball_zero_iff.2 hρ)).1 ?_
    rw [(h.right_inv _ hW).2]
    exact StripDisc.stripForm_mem_of_zero hw t
  edge_one t := by
    obtain ⟨hW, hρ⟩ := hn (1, t) ⟨by simp, mem_univ _⟩
    refine (h.edge_one t _ (mem_ball_zero_iff.2 hρ)).1 ?_
    rw [(h.right_inv _ hW).2]
    exact StripDisc.stripForm_mem_of_one hw t
  tendsto_bot := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨M, hM⟩ := (stripForm_limits hw).2 _ (h.eventually_inverse_small (t₀ := -(R + 1))
      (fun s hs => h.inverse_bottom hs (by linarith)) hε)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (min (-M) (-(R + 1))))),
      mem_inf_of_right (mem_principal_self strip)] with q hq hqs
    obtain ⟨hqM, hqR⟩ := le_min_iff.1 (show q.2 ≤ _ from hq)
    obtain ⟨h₁, h₂⟩ := hM q hqs hqM q.1 hqs.1
    rw [dist_zero_right, (h.inverse_static_neg (t' := q.2) h₁ (by linarith) (by linarith)).2]
    exact h₂
  tendsto_top := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨M, hM⟩ := (stripForm_limits hw).1 _ (h.eventually_inverse_small (t₀ := R + 1)
      (fun s hs => h.inverse_top hs (by linarith)) hε)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop (max M (R + 1)))),
      mem_inf_of_right (mem_principal_self strip)] with q hq hqs
    obtain ⟨hqM, hqR⟩ := max_le_iff.1 (show _ ≤ q.2 from hq)
    obtain ⟨h₁, h₂⟩ := hM q hqs hqM q.1 hqs.1
    rw [dist_zero_right, (h.inverse_static_pos (t' := q.2) h₁ (by linarith) (by linarith)).2]
    exact h₂

namespace IsStraightPair

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)

include hT hJ

/-- **The class near a disc.**  Whitney discs near a disc of a tamed path have its class. -/
theorem eventually_mk_eq [T2Space X] (hu : IsDiscBetween Tα Tβ J x y u) :
    ∀ᶠ v in 𝓝 u, ∀ hv : IsWhitneyDisk Tα Tβ x y v,
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ :=
    hT.exists_sectionChart hJ 3 hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨r, hr, hle⟩ := hξ.1
  filter_upwards [TR.eventually_forall_inverse_close h hp hp' hu.isWhitneyDisk hξ
    (ε := (ρ - r) / 2) (by linarith)] with v hv hW
  refine GLUB.mk_eq_mk_of_isDiscChart h (isBallSection_inverse h hW fun q hq => ⟨(hv q hq).1, ?_⟩)
    (TR.isBallSection_rep hp hp' hξ.1) (fun q hq => ((h.right_inv _ (hv q hq).1).2).symm) hξ.2
  linarith [norm_le_norm_add_norm_sub' (Ψ (q, stripForm v q)) (CR.rep ξ q), (hv q hq).2, hle q]

/-- **The class near a pair.**  Whitney discs near a splice of two consecutive discs of a tamed
path, seen through an embedding, have the class of their juxtaposition. -/
theorem exists_forall_mk_eq_juxtapose {M : Type*} [MetricSpace M] {e : X → M}
    (he : Topology.IsEmbedding e) (hu : IsDiscBetween Tα Tβ J x y u)
    (hv : IsDiscBetween Tα Tβ J y z v) :
    ∃ ε > 0, ∀ (w : C(closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyDisk Tα Tβ x z w) (a b : ℝ),
      GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε a b (GLUB.stripCurve e w) →
        (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ x z) =
          juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) := by
  have : T2Space X := he.t2Space
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, h, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    hT.exists_joinedChart hJ 3 hu hv
  have hρ := h.fst.radius_pos
  let : MetricSpace X := he.comapMetricSpace e
  obtain ⟨ε, hε, T₀, hT₀⟩ := exists_dist_preSection_le h (r := ρ / 4) (by linarith)
    (f₁ := GLUB.stripCurve id u) (f₂ := GLUB.stripCurve id v) (fun q _ => hb₁ q)
    (fun q _ => hb₂ q)
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' ξ₁ hδ).imp fun R' h q hq hqR =>
      h q hq (hqR.trans (le_abs_self _)))
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' ξ₂ hδ).imp fun R' h q hq hqR =>
      h q hq (by linarith [neg_le_abs q.2]))
    (fun s t => (GLUB.apply_stripPointIn u s t).trans (hξ₁.2 _ ⟨s.2, mem_univ _⟩))
    (fun s t => (GLUB.apply_stripPointIn v s t).trans (hξ₂.2 _ ⟨s.2, mem_univ _⟩))
    (show 0 < ρ / 4 by linarith)
  refine ⟨min ε (2 * (|max T₀ R| + 1))⁻¹, by positivity, fun w hw a b hab => ?_⟩
  obtain ⟨T, hTab⟩ : ∃ T, T = (b - a) / 2 := ⟨_, rfl⟩
  have hlt : max T₀ R < T := by
    have h₁ := (inv_anti₀ (by positivity) (min_le_right ε (2 * (|max T₀ R| + 1))⁻¹)).trans_lt hab.1
    rw [inv_inv] at h₁
    linarith [le_abs_self (max T₀ R)]
  obtain ⟨hTT₀, hTR⟩ := max_lt_iff.1 hlt
  -- the disc moved so that the neck is about the time zero
  obtain ⟨w', hww'⟩ : ∃ w', w' = translate ((a + b) / 2) w := ⟨_, rfl⟩
  have hw' : IsWhitneyDisk Tα Tβ x z w' :=
    hww' ▸ hw.comp_diskTranslation (abs_shiftParam_lt ((a + b) / 2))
  have hcls : (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ x z) = Quot.mk _ ⟨w', hw'⟩ := by
    subst hww'
    exact (hw.whitneyClass_mk_comp_diskTranslation (abs_shiftParam_lt ((a + b) / 2))).symm
  have hclose : ∀ s t, dist (GLUB.stripCurve id w' s t)
      (GLUB.splice (GLUB.stripCurve id u) (GLUB.stripCurve id v) (-T) T s t) ≤ ε := fun s t => by
    have h₁ := (hab.shift ((a + b) / 2)).2 s t
    have h₂ : GLUB.splice (GLUB.stripCurve e u) (GLUB.stripCurve e v) (-T) T s t =
        e (GLUB.splice (GLUB.stripCurve id u) (GLUB.stripCurve id v) (-T) T s t) := by
      simp only [GLUB.splice]
      split_ifs <;> rfl
    rw [show a - (a + b) / 2 = -T by linarith, show b - (a + b) / 2 = T by linarith, h₂] at h₁
    refine le_trans (le_of_eq ?_) (h₁.trans (min_le_left _ _))
    subst hww'
    exact congrArg (fun m => dist (e m) _) (GLUB.translate_stripPointIn _ w s t)
  have key : ∀ q ∈ strip, (q, stripForm w' q) ∈ GLUB.glueSet T R W₁ W₂ ∧
      GLUB.glueTime T Φ₁ Φ₂ (q, GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm w' q)) = stripForm w' q ∧
      ‖GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm w' q) -
        preSection T (CR.rep ξ₁) (CR.rep ξ₂) q‖ ≤ ρ / 4 := fun q hq => by
    simpa only [GLUB.stripCurve, id_eq, GLUB.apply_stripPointIn, Prod.mk.eta] using
      hT₀ T hTT₀ (GLUB.stripCurve id w') hclose ⟨q.1, hq.1⟩ q.2
  have hn : ∀ q ∈ strip, (q, stripForm w' q) ∈ GLUB.glueSet T R W₁ W₂ ∧
      ‖GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm w' q)‖ < ρ := fun q hq => by
    have hpre : ‖preSection T (CR.rep ξ₁) (CR.rep ξ₂) q‖ ≤ ρ / 4 := by
      rcases le_total q.2 0 with h0 | h0
      · exact ((norm_preSection_sub_le T q).1 h0).1.trans (hb₁ _)
      · exact ((norm_preSection_sub_le T q).2 h0).1.trans (hb₂ _)
    refine ⟨(key q hq).1, ?_⟩
    linarith [norm_le_norm_add_norm_sub' (GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm w' q))
      (preSection T (CR.rep ξ₁) (CR.rep ξ₂) q), (key q hq).2.2]
  exact hcls.trans (h.mk_eq_juxtapose hTR hu.left_mem hu.right_mem hv.right_mem
    (TR.isBallSection_rep hp hp' hξ₁.1) (TR.isBallSection_rep hp hp' hξ₂.1)
    (isBallSection_inverse (h.isDiscChart_glue hTR) hw' hn) (w := ⟨_, hw'⟩)
    (u := ⟨u, hu.isWhitneyDisk⟩) (v := ⟨v, hv.isWhitneyDisk⟩) hξ₁.2 hξ₂.2
    fun q hq => (key q hq).2.1.symm)

end IsStraightPair

end SeidelSmith
