/-
Gluing a rigid disc and a disc with a condition on its centre, from their pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.CutSection
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Translates
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCentre
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CentrePiece

/-!
# The discs with the condition near a broken pair

The piece of a rigid disc with its centre functional and the piece of a disc with a condition on its
centre, normalised by the condition, are glued in joined chart families.  Near the spliced section
the second normalisation says that the glued disc satisfies the condition.  So for every long time
`T` exactly one disc with the condition is near the first disc moved to `-T` followed by the second
and has there a zero of the centre functional at `-T`; likewise when the disc with the condition
comes first.

## Main results

* `SeidelSmith.PointCondition.exists_centre_disc_member`: the rigid disc first.
* `SeidelSmith.PointCondition.exists_centre_member_disc`: the disc with the condition first.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.TR (StripSections IsDiscChart)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt glueTime stripPointIn apply_stripPointIn)
open FloerAnalysis.Continuation (discs exists_disc_near_splice exists_forall_eq_of_near_splice
  isPathJoining_const isFamilyCoefficients_of_isClampedChart centre_restrict centre_translate
  dist_splice_translate_iff stripForm_translate)

noncomputable section

namespace SeidelSmith.PointCondition

section Condition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {h : PointCondition d X} {c : ℂ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {q : ℝ × ℝ}
  {L : (Fin d → ℂ) →L[ℝ] ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the function is affine in the chart family, the condition says that the linear part
vanishes on the coordinates. -/
theorem IsStraightenedAt.mem_fibre_iff (hL : h.IsStraightenedAt c Φ ρ q L)
    (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {a : X} (ha : (q, a) ∈ W) (hb : ‖Ψ (q, a)‖ < ρ) :
    a ∈ h.fibre c ↔ L (Ψ (q, a)) = 0 := by
  have h1 := hL _ (mem_ball_zero_iff.2 hb)
  rw [(hD.right_inv _ ha).2] at h1
  exact ⟨fun h2 => by simpa [h1.2] using h2.2, fun h2 => ⟨h1.1, by rw [h1.2, h2, add_zero]⟩⟩

end Condition

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y z : X} {h : PointCondition d X} {c : ℂ} {L : (Fin d → ℂ) →L[ℝ] ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
  {P P₁ P₂ : GLUA.Piece hW}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The functional of the piece says that the condition holds.**  Let the functional of a piece
vanish with the linear part of the function at the centre, and let an increment over the piece at
the centre be the difference of the coordinates of a point near the centre of the disc. -/
theorem exists_functional_eq_zero_iff (hL : h.IsStraightenedAt c Φ ρ centre L)
    (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : r < ρ)
    (hfun : ∀ η, P.functional η = 0 ↔ L (CR.rep η centre) = 0) {u : C(closedBall (0 : ℂ) 1, X)}
    (hcond : stripForm u centre ∈ h.fibre c) (hn : (centre, stripForm u centre) ∈ W ∧
      ‖Ψ (centre, stripForm u centre)‖ ≤ r) :
    ∃ ε > 0, ∀ (a : X) (η : StripSections d p), dist a (stripForm u centre) ≤ ε →
      CR.rep η centre = Ψ (centre, a) - Ψ (centre, stripForm u centre) →
        (P.functional η = 0 ↔ a ∈ h.fibre c) := by
  have hcont : ContinuousAt (fun a : X => Ψ (centre, a)) (stripForm u centre) :=
    (hD.contMDiffOn_inverse.continuousOn.continuousAt (hD.isOpen_target.mem_nhds hn.1)).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hev : ∀ᶠ a in 𝓝 (stripForm u centre), (centre, a) ∈ W ∧ ‖Ψ (centre, a)‖ < ρ :=
    ((continuousAt_const.prodMk continuousAt_id).eventually_mem
      (hD.isOpen_target.mem_nhds hn.1)).and (hcont.norm.eventually_lt_const (hn.2.trans_lt hr))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  refine ⟨ε, hε, fun a η ha hη => ?_⟩
  obtain ⟨haW, haρ⟩ := hball (mem_closedBall.2 ha)
  rw [hfun, hη, map_sub, (hL.mem_fibre_iff hD hn.1 (hn.2.trans_lt hr)).1 hcond, sub_zero,
    hL.mem_fibre_iff hD haW haρ]

/-- The discs of a path are the solutions of the constant family. -/
theorem mem_discs_const_iff (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {χ : WhitneyClass Tα Tβ x z} {v : C(closedBall (0 : ℂ) 1, X)} :
    v ∈ discs (fun _ => J) Tα Tβ x z χ ↔ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ :=
  ⟨fun hv => ⟨hJ, hv.2⟩, fun hv => ⟨(isPathJoining_const hJ).isAlmostComplexFamily, hv.2⟩⟩

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The increment over the second of two spliced sections, at the centre. -/
theorem rep_shift_centre_snd {u w : C(closedBall (0 : ℂ) 1, X)} {T : ℝ} (hT : 2 ≤ T)
    (hsol : EqOn (CR.rep P₂.sol) (fun q => Ψ₂ (q, stripForm u q)) HeegaardFloer.strip)
    {η : StripSections d p} (hη : EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
      (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) HeegaardFloer.strip) :
    CR.rep (hW.shift T η) centre =
      Ψ₂ (centre, stripForm w (1 / 2, T)) - Ψ₂ (centre, stripForm u centre) := by
  have hq : ((1 / 2, T) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨centre_mem_strip.1, mem_univ _⟩
  have hc : ((1 / 2, T) : ℝ × ℝ) + (0, -T) = centre := by simp [centre]
  have h1 := hη hq
  rw [map_add, Pi.add_apply, GLUB.rep_splicedSection P₁ P₂ T hq, GLUA.preSection,
    GLUA.leftCutoff_eq_zero (by linarith), GLUA.rightCutoff_eq_one hT, hc, hsol centre_mem_strip,
    zero_smul, one_smul, zero_add] at h1
  rw [FarFloer.Signs.rep_shift hW T η centre_mem_strip,
    show (centre.1, centre.2 + T) = (1 / 2, T) by simp [centre], eq_sub_iff_add_eq', h1]
  simp only [glueTime]
  rw [if_neg (by linarith), hc]

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The increment over the first of two spliced sections, at the centre. -/
theorem rep_shift_centre_fst {u w : C(closedBall (0 : ℂ) 1, X)} {T : ℝ} (hT : 2 ≤ T)
    (hsol : EqOn (CR.rep P₁.sol) (fun q => Ψ₁ (q, stripForm u q)) HeegaardFloer.strip)
    {η : StripSections d p} (hη : EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
      (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) HeegaardFloer.strip) :
    CR.rep (hW.shift (-T) η) centre =
      Ψ₁ (centre, stripForm w (1 / 2, -T)) - Ψ₁ (centre, stripForm u centre) := by
  have hq : ((1 / 2, -T) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨centre_mem_strip.1, mem_univ _⟩
  have hc : ((1 / 2, -T) : ℝ × ℝ) + (0, T) = centre := by simp [centre]
  have h1 := hη hq
  rw [map_add, Pi.add_apply, GLUB.rep_splicedSection P₁ P₂ T hq, GLUA.preSection,
    GLUA.leftCutoff_eq_one (by linarith), GLUA.rightCutoff_eq_zero (by linarith), hc,
    hsol centre_mem_strip, zero_smul, one_smul, add_zero] at h1
  rw [FarFloer.Signs.rep_shift hW (-T) η centre_mem_strip,
    show (centre.1, centre.2 + -T) = (1 / 2, -T) by simp [centre], eq_sub_iff_add_eq', h1]
  simp only [glueTime]
  rw [if_pos (by linarith), hc]

variable {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
  {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z u}}
  {χ : WhitneyClass Tα Tβ x z} {Φc : ↥(univ : Set C(closedBall (0 : ℂ) 1, X)) → ℝ → ℝ}

/-- **A rigid disc and a disc with the condition.**  A centre functional of the first has near every
splice with the second at time zero exactly one zero, and for every large `T` exactly one disc with
the condition is near the splice at `(-T, 0)` with a zero at `-T`. -/
theorem exists_centre_disc_member (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hj : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hP : GLUA.IsCentredPiece P₁ Φ₁ Ψ₁ J R r u₁.1 Φc)
    (hn₁ : ∀ q ∈ HeegaardFloer.strip,
      (q, stripForm u₁.1 q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁.1 q)‖ ≤ r / 2)
    (hc₂ : GLUB.IsClampedChart P₂.coeff Φ₂ J R r)
    (hn₂ : ∀ q ∈ HeegaardFloer.strip,
      (q, stripForm u₂.1 q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂.1 q)‖ ≤ r / 2)
    (hsol₂ : EqOn (CR.rep P₂.sol) (fun q => Ψ₂ (q, stripForm u₂.1 q)) HeegaardFloer.strip)
    (hL : h.IsStraightenedAt c Φ₂ ρ centre L)
    (hfun : ∀ η, P₂.functional η = 0 ↔ L (CR.rep η centre) = 0)
    (hcond : stripForm u₂.1 centre ∈ h.fibre c)
    (hjoin : GLUA.IsJoined P₁ P₂ R') (hχ : χ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂))
    (hsmooth : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x z) :
    ∃ C : h.members J c χ → ℝ → ℝ, Continuous (fun q : h.members J c χ × ℝ => C q.1 q.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (w : h.members J c χ) t,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε t 0 (stripCurve id w.1) →
          ∃ t', |t' - t| ≤ η ∧ C w t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C w t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∃ w : h.members J c χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε (-T) 0 (stripCurve id w.1) ∧
          C w (-T) = 0) ∧
      ∃ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∀ w w' : h.members J c χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε (-T) 0 (stripCurve id w.1) →
          C w (-T) = 0 →
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε (-T) 0 (stripCurve id w'.1) →
          C w' (-T) = 0 → w = w' := by
  have hK := isPathJoining_const hJ
  have hC := hP.isCentre_fst (stripCurve id u₂.1)
  obtain ⟨hcont, δ, hδ, hu⟩ := centre_restrict (S := h.members J c χ) hC
  have hc₁ := isFamilyCoefficients_of_isClampedChart hj.fst hr hP.isClamped
  have hc₂ := isFamilyCoefficients_of_isClampedChart hj.snd hr hc₂
  have hr0 : 0 < r := hP.isClamped.radius_eq ▸ P₁.coeff.radius_pos
  obtain ⟨ε₁, hε₁, T₁, hcen⟩ := hP.centre_left (P₂ := P₂) (Ψ₂ := Ψ₂) (stripCurve id u₂.1)
  obtain ⟨ε₀, hε₀, hiff⟩ := exists_functional_eq_zero_iff hL hj.snd hr hfun hcond
    ⟨(hn₂ _ centre_mem_strip).1, (hn₂ _ centre_mem_strip).2.trans (by linarith)⟩
  have hmem : ∀ (T : ℝ), 4 ≤ T → ∀ (v : C(closedBall (0 : ℂ) 1, X)) (η : StripSections d p),
      EqOn (CR.rep (GLUA.splicedSection P₁ P₂ (T / 2) + η))
        (fun q => glueTime (T / 2) Ψ₁ Ψ₂ (q, stripForm (translate (-(T / 2)) v) q))
        HeegaardFloer.strip →
      (∀ s t, dist (stripCurve id v s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) 0 s t) ≤ ε₀) →
      (P₂.functional (hW.shift (T / 2) η) = 0 ↔ stripForm v centre ∈ h.fibre c) := by
    intro T hT v η hη hd
    refine hiff _ _ ?_ ((rep_shift_centre_snd (by linarith) hsol₂ hη).trans ?_)
    · have h1 := hd ⟨1 / 2, centre_mem_strip.1⟩ 0
      rw [GLUB.splice, if_neg (by linarith), sub_zero] at h1
      simpa only [stripCurve, id_eq, apply_stripPointIn, centre] using h1
    · rw [stripForm_translate _ _ (p := (1 / 2, T / 2)) ⟨centre_mem_strip.1, mem_univ _⟩]
      simp [centre]
  refine ⟨_, hcont, ⟨δ, hδ, fun η hη => (hu η hη).imp fun ε hε =>
    ⟨hε.1, fun u t hut => hε.2 u t 0 hut⟩⟩, fun ε hε => ?_, ?_⟩
  · obtain ⟨T₂, hex⟩ := exists_disc_near_splice (τ := fun T => -T) hp hp' hK hj hr hx hy hz hc₁ hc₂
      (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hjoin hn₁ hn₂ hP.rep_sol hsol₂ hχ
      (lt_min hε (lt_min hε₀ hε₁))
    refine ⟨max (max (2 * max T₁ T₂) ε⁻¹) 4, fun T hT => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    obtain ⟨⟨⟨hT₁, hT₂⟩, hTε⟩, hT4⟩ := hT
    obtain ⟨v, hv, η, hl₁, hl₂, hrep, hd⟩ := hex (T / 2) (by linarith)
    have hd' : ∀ s t, dist (stripCurve id v s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) 0 s t) ≤
          min ε (min ε₀ ε₁) := fun s t => by
      have h' := dist_splice_translate_iff.1 hd s t
      rwa [show -(T / 2) + -(T / 2) = -T by ring, add_neg_cancel] at h'
    have hvc := (hmem T hT4.le v η hrep fun s t =>
      (hd' s t).trans ((min_le_right _ _).trans (min_le_left _ _))).1 hl₂
    refine ⟨⟨v, (mem_discs_const_iff hJ).1 hv, hvc⟩, ⟨by simpa using hTε, fun s t =>
      (hd' s t).trans (min_le_left _ _)⟩, ?_⟩
    have h0 := (hcen (T / 2) (by linarith) ⟨translate (-(T / 2)) v, mem_univ _⟩ η hrep
      fun s t => (hd s t).trans ((min_le_right _ _).trans (min_le_right _ _))).2 hl₁
    rwa [centre_translate hC, show -(T / 2) + -(T / 2) = -T by ring] at h0
  · obtain ⟨ε₂, hε₂, T₂, huniq⟩ := exists_forall_eq_of_near_splice (τ := fun T => -T) hp hp' hK hj
      hr hc₁ hc₂ (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hjoin hn₁ hn₂ hP.rep_sol hsol₂
      fun _ w hw => hsmooth w ((mem_discs_const_iff hJ).1 hw)
    refine ⟨min ε₀ (min ε₁ ε₂), lt_min hε₀ (lt_min hε₁ hε₂), max (2 * max T₁ T₂) 4,
      fun T hT u u' hu₁ h0 hu₂ h0' => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    have hmove : ∀ w : h.members J c χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₀ (min ε₁ ε₂)) (-T) 0 (stripCurve id w.1) →
        ∀ s t, dist (stripCurve id (translate (-(T / 2)) w.1) s t)
          (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-(T / 2)) (T / 2) s t) ≤
            min ε₁ ε₂ := fun w hw => dist_splice_translate_iff.2 fun s t => by
      rw [show -(T / 2) + -(T / 2) = -T by ring, add_neg_cancel]
      exact (hw.2 s t).trans (min_le_right _ _)
    have hfn : ∀ w : h.members J c χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₀ (min ε₁ ε₂)) (-T) 0 (stripCurve id w.1) → Φc ⟨w.1, mem_univ _⟩ (-T) = 0 →
        ∀ η : StripSections d p, EqOn (CR.rep (GLUA.splicedSection P₁ P₂ (T / 2) + η))
          (fun q => glueTime (T / 2) Ψ₁ Ψ₂ (q, stripForm (translate (-(T / 2)) w.1) q))
            HeegaardFloer.strip →
        P₁.functional (hW.shift (-(T / 2)) η) = 0 ∧ P₂.functional (hW.shift (T / 2) η) = 0 := by
      refine fun w hw hw0 η hη => ⟨(hcen (T / 2) (by linarith [hT.1.1])
        ⟨translate (-(T / 2)) w.1, mem_univ _⟩ η hη
        fun s t => (hmove w hw s t).trans (min_le_left _ _)).1 ?_,
        (hmem T hT.2.le w.1 η hη fun s t => (hw.2 s t).trans (min_le_left _ _)).2 w.2.2⟩
      rwa [centre_translate hC, show -(T / 2) + -(T / 2) = -T by ring]
    exact Subtype.ext (huniq (T / 2) (by linarith [hT.1.2]) u.1 ((mem_discs_const_iff hJ).2 u.2.1)
      u'.1 ((mem_discs_const_iff hJ).2 u'.2.1)
      (fun s t => (hmove u hu₁ s t).trans (min_le_right _ _)) (hfn u hu₁ h0)
      (fun s t => (hmove u' hu₂ s t).trans (min_le_right _ _)) (hfn u' hu₂ h0'))

/-- **A disc with the condition and a rigid disc.**  The mirror image of
`SeidelSmith.PointCondition.exists_centre_disc_member`. -/
theorem exists_centre_member_disc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hj : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hc₁ : GLUB.IsClampedChart P₁.coeff Φ₁ J R r)
    (hn₁ : ∀ q ∈ HeegaardFloer.strip,
      (q, stripForm u₁.1 q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁.1 q)‖ ≤ r / 2)
    (hsol₁ : EqOn (CR.rep P₁.sol) (fun q => Ψ₁ (q, stripForm u₁.1 q)) HeegaardFloer.strip)
    (hL : h.IsStraightenedAt c Φ₁ ρ centre L)
    (hfun : ∀ η, P₁.functional η = 0 ↔ L (CR.rep η centre) = 0)
    (hcond : stripForm u₁.1 centre ∈ h.fibre c)
    (hP : GLUA.IsCentredPiece P₂ Φ₂ Ψ₂ J R r u₂.1 Φc)
    (hn₂ : ∀ q ∈ HeegaardFloer.strip,
      (q, stripForm u₂.1 q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂.1 q)‖ ≤ r / 2)
    (hjoin : GLUA.IsJoined P₁ P₂ R') (hχ : χ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂))
    (hsmooth : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x z) :
    ∃ C : h.members J c χ → ℝ → ℝ, Continuous (fun q : h.members J c χ × ℝ => C q.1 q.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (w : h.members J c χ) t,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 t (stripCurve id w.1) →
          ∃ t', |t' - t| ≤ η ∧ C w t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C w t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∃ w : h.members J c χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 T (stripCurve id w.1) ∧
          C w T = 0) ∧
      ∃ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∀ w w' : h.members J c χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 T (stripCurve id w.1) →
          C w T = 0 →
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 T (stripCurve id w'.1) →
          C w' T = 0 → w = w' := by
  have hK := isPathJoining_const hJ
  have hC := hP.isCentre_snd (stripCurve id u₁.1)
  obtain ⟨hcont, δ, hδ, hu⟩ := centre_restrict (S := h.members J c χ) hC
  have hc₁ := isFamilyCoefficients_of_isClampedChart hj.fst hr hc₁
  have hc₂ := isFamilyCoefficients_of_isClampedChart hj.snd hr hP.isClamped
  have hr0 : 0 < r := hP.isClamped.radius_eq ▸ P₂.coeff.radius_pos
  obtain ⟨ε₁, hε₁, T₁, hcen⟩ := hP.centre_right (P₁ := P₁) (Ψ₁ := Ψ₁) (stripCurve id u₁.1)
  obtain ⟨ε₀, hε₀, hiff⟩ := exists_functional_eq_zero_iff hL hj.fst hr hfun hcond
    ⟨(hn₁ _ centre_mem_strip).1, (hn₁ _ centre_mem_strip).2.trans (by linarith)⟩
  have hmem : ∀ (T : ℝ), 4 ≤ T → ∀ (v : C(closedBall (0 : ℂ) 1, X)) (η : StripSections d p),
      EqOn (CR.rep (GLUA.splicedSection P₁ P₂ (T / 2) + η))
        (fun q => glueTime (T / 2) Ψ₁ Ψ₂ (q, stripForm (translate (id (T / 2)) v) q))
        HeegaardFloer.strip →
      (∀ s t, dist (stripCurve id v s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) 0 T s t) ≤ ε₀) →
      (P₁.functional (hW.shift (-(T / 2)) η) = 0 ↔ stripForm v centre ∈ h.fibre c) := by
    intro T hT v η hη hd
    refine hiff _ _ ?_ ((rep_shift_centre_fst (by linarith) hsol₁ hη).trans ?_)
    · have h1 := hd ⟨1 / 2, centre_mem_strip.1⟩ 0
      rw [GLUB.splice, if_pos (by linarith), sub_zero] at h1
      simpa only [stripCurve, id_eq, apply_stripPointIn, centre] using h1
    · rw [stripForm_translate _ _ (p := (1 / 2, -(T / 2))) ⟨centre_mem_strip.1, mem_univ _⟩]
      simp [centre]
  refine ⟨_, hcont, ⟨δ, hδ, fun η hη => (hu η hη).imp fun ε hε =>
    ⟨hε.1, fun u t hut => hε.2 u 0 t hut⟩⟩, fun ε hε => ?_, ?_⟩
  · obtain ⟨T₂, hex⟩ := exists_disc_near_splice (τ := id) hp hp' hK hj hr hx hy hz hc₁ hc₂
      (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hjoin hn₁ hn₂ hsol₁ hP.rep_sol hχ
      (lt_min hε (lt_min hε₀ hε₁))
    refine ⟨max (max (2 * max T₁ T₂) ε⁻¹) 4, fun T hT => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    obtain ⟨⟨⟨hT₁, hT₂⟩, hTε⟩, hT4⟩ := hT
    obtain ⟨v, hv, η, hl₁, hl₂, hrep, hd⟩ := hex (T / 2) (by linarith)
    have hd' : ∀ s t, dist (stripCurve id v s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) 0 T s t) ≤
          min ε (min ε₀ ε₁) := fun s t => by
      have h' := dist_splice_translate_iff.1 hd s t
      rwa [id_eq, neg_add_cancel, add_halves] at h'
    have hvc := (hmem T hT4.le v η hrep fun s t =>
      (hd' s t).trans ((min_le_right _ _).trans (min_le_left _ _))).1 hl₁
    refine ⟨⟨v, (mem_discs_const_iff hJ).1 hv, hvc⟩, ⟨by simpa using hTε, fun s t =>
      (hd' s t).trans (min_le_left _ _)⟩, ?_⟩
    have h0 := (hcen (T / 2) (by linarith) ⟨translate (id (T / 2)) v, mem_univ _⟩ η hrep
      fun s t => (hd s t).trans ((min_le_right _ _).trans (min_le_right _ _))).2 hl₂
    rwa [centre_translate hC, id_eq, add_halves] at h0
  · obtain ⟨ε₂, hε₂, T₂, huniq⟩ := exists_forall_eq_of_near_splice (τ := id) hp hp' hK hj hr hc₁ hc₂
      (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hjoin hn₁ hn₂ hsol₁ hP.rep_sol
      fun _ w hw => hsmooth w ((mem_discs_const_iff hJ).1 hw)
    refine ⟨min ε₀ (min ε₁ ε₂), lt_min hε₀ (lt_min hε₁ hε₂), max (2 * max T₁ T₂) 4,
      fun T hT u u' hu₁ h0 hu₂ h0' => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    have hmove : ∀ w : h.members J c χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₀ (min ε₁ ε₂)) 0 T (stripCurve id w.1) →
        ∀ s t, dist (stripCurve id (translate (id (T / 2)) w.1) s t)
          (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-(T / 2)) (T / 2) s t) ≤
            min ε₁ ε₂ := fun w hw => dist_splice_translate_iff.2 fun s t => by
      rw [id_eq, neg_add_cancel, add_halves]
      exact (hw.2 s t).trans (min_le_right _ _)
    have hfn : ∀ w : h.members J c χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₀ (min ε₁ ε₂)) 0 T (stripCurve id w.1) → Φc ⟨w.1, mem_univ _⟩ T = 0 →
        ∀ η : StripSections d p, EqOn (CR.rep (GLUA.splicedSection P₁ P₂ (T / 2) + η))
          (fun q => glueTime (T / 2) Ψ₁ Ψ₂ (q, stripForm (translate (id (T / 2)) w.1) q))
            HeegaardFloer.strip →
        P₁.functional (hW.shift (-(T / 2)) η) = 0 ∧ P₂.functional (hW.shift (T / 2) η) = 0 := by
      refine fun w hw hw0 η hη =>
        ⟨(hmem T hT.2.le w.1 η hη fun s t => (hw.2 s t).trans (min_le_left _ _)).2 w.2.2,
        (hcen (T / 2) (by linarith [hT.1.1]) ⟨translate (id (T / 2)) w.1, mem_univ _⟩ η hη
          fun s t => (hmove w hw s t).trans (min_le_left _ _)).1 ?_⟩
      rwa [centre_translate hC, id_eq, add_halves]
    exact Subtype.ext (huniq (T / 2) (by linarith [hT.1.2]) u.1 ((mem_discs_const_iff hJ).2 u.2.1)
      u'.1 ((mem_discs_const_iff hJ).2 u'.2.1)
      (fun s t => (hmove u hu₁ s t).trans (min_le_right _ _)) (hfn u hu₁ h0)
      (fun s t => (hmove u' hu₂ s t).trans (min_le_right _ _)) (hfn u' hu₂ h0'))

end SeidelSmith.PointCondition
