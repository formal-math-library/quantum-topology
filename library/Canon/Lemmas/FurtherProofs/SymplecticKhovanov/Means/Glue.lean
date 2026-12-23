/-
Gluing two discs with conditions on means.
-/
import Canon.Lemmas.FloerApplications.Signs.CutSection
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Translates
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCentre
import Canon.Lemmas.FloerAnalysis.GLUA.GluableIsometry
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Moved
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Piece

/-!
# Gluing discs with conditions on means

Two consecutive discs are given, each regular and with as many conditions on means as its index, cut
out transversally.  For every long neck exactly one disc of the juxtaposed class is near the two
discs put at its ends and has the means of both there.

## Main results

* `SeidelSmith.MeanCondition.IsStraightenedAlong.exists_slope_eq`: the increments of the means near
  a disc.
* `SeidelSmith.MeanCondition.exists_gluing`: the glued discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt glueTime stripPointIn apply_stripPointIn)

noncomputable section

namespace SeidelSmith

variable {d k l : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y z : X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {P₁ P₂ : GLUA.Piece hW} {u v w : C(closedBall (0 : ℂ) 1, X)} {T : ℝ} {q : ℝ × ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The increments of the means** near a disc are the derivative on the increment of the
section. -/
theorem MeanCondition.IsStraightenedAlong.exists_slope_eq {h : MeanCondition d X k}
    (hL : h.IsStraightenedAlong Φ ρ (stripForm u)) (hD : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hdef : h.IsDefinedAt (stripForm u)) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ ε > 0, ∀ w : C(closedBall (0 : ℂ) 1, X),
      (∀ q ∈ h.support, dist (stripForm w q) (stripForm u q) ≤ ε) → h.IsDefinedAt (stripForm w) ∧
        ∀ η : StripSections d p,
          (∀ q ∈ h.support, CR.rep η q = Ψ (q, stripForm w q) - CR.rep ξ q) →
            h.slope (stripForm u) (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q)) =
              h.value (stripForm w) - h.value (stripForm u) := by
  have hs : h.support ⊆ strip := h.support_subset.trans TR.openStrip_subset_strip
  have hU : IsOpen (W ∩ (fun a => ‖Ψ a‖) ⁻¹' Iio ρ) :=
    hD.contMDiffOn_inverse.continuousOn.norm.isOpen_inter_preimage hD.isOpen_target isOpen_Iio
  have hK : IsCompact ((fun q => (q, stripForm u q)) '' h.support) :=
    h.isCompact_support.image_of_continuousOn
      (continuousOn_id.prodMk ((StripDisc.continuousOn_stripForm u).mono hs))
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU (by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hξ.eq_inverse hD (hs hq)
    exact ⟨h1, by simpa [h2] using hξ.mem_ball q⟩)
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hL.value_eq hD hdef (w := w) fun q hq => hsub <|
    mem_cthickening_of_dist_le _ _ _ _ ⟨q, hq, rfl⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hw q hq)
  refine ⟨h1, fun η hη => ?_⟩
  rw [h2, add_sub_cancel_left]
  refine MeanCondition.slope_congr _ (fun _ _ => rfl) fun q hq => ?_
  have h0 : CR.rep ξ q = 0 := by
    rw [← (hξ.eq_inverse hD (hs hq)).2, hL.inverse_eq_zero hD hq]
  simp only [hη q hq, h0, sub_zero]

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The increment over the first of two spliced sections, before the neck. -/
theorem rep_shift_fst (hq : q ∈ strip) (hT : q.2 + 2 ≤ T) {η : StripSections d p}
    (hη : EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
      (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) strip) :
    CR.rep (hW.shift (-T) η) q = Ψ₁ (q, stripForm w (q + (0, -T))) - CR.rep P₁.sol q := by
  have hq' : q + (0, -T) ∈ strip := ⟨by simpa using hq.1, mem_univ _⟩
  have h1 := hη hq'
  have hc : q + (0, -T) + (0, T) = q := by simp [add_assoc]
  have h2 : (q + (0, -T)).2 = q.2 - T := by simp [sub_eq_add_neg]
  rw [map_add, Pi.add_apply, GLUB.rep_splicedSection P₁ P₂ T hq', GLUA.preSection, hc, h2,
    GLUA.leftCutoff_eq_one (by linarith), GLUA.rightCutoff_eq_zero (by linarith), zero_smul,
    one_smul, add_zero] at h1
  rw [FarFloer.Signs.rep_shift hW (-T) η hq,
    show (q.1, q.2 + -T) = q + (0, -T) by simp [Prod.add_def], eq_sub_iff_add_eq', h1]
  simp only [glueTime]
  rw [if_pos (by rw [h2]; linarith), hc]

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The increment over the second of two spliced sections, after the neck. -/
theorem rep_shift_snd (hq : q ∈ strip) (hT : 2 ≤ q.2 + T) {η : StripSections d p}
    (hη : EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
      (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) strip) :
    CR.rep (hW.shift T η) q = Ψ₂ (q, stripForm w (q + (0, T))) - CR.rep P₂.sol q := by
  have hq' : q + (0, T) ∈ strip := ⟨by simpa using hq.1, mem_univ _⟩
  have h1 := hη hq'
  have hc : q + (0, T) + (0, -T) = q := by simp [add_assoc]
  have h2 : (q + (0, T)).2 = q.2 + T := rfl
  rw [map_add, Pi.add_apply, GLUB.rep_splicedSection P₁ P₂ T hq', GLUA.preSection, hc, h2,
    GLUA.leftCutoff_eq_zero (by linarith), GLUA.rightCutoff_eq_one hT, zero_smul,
    one_smul, zero_add] at h1
  rw [FarFloer.Signs.rep_shift hW T η hq, show (q.1, q.2 + T) = q + (0, T) by simp [Prod.add_def],
    eq_sub_iff_add_eq', h1]
  simp only [glueTime]
  rw [if_neg (by rw [h2]; linarith), hc]

namespace MeanCondition

variable {h₁ : MeanCondition d X k} {h₂ : MeanCondition d X l}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near two spliced discs the functionals of the pieces vanish on the increment exactly when the
means are those of the discs. -/
theorem exists_functional_eq_zero_iff
    (hj : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hL₁ : h₁.IsStraightenedAlong Φ₁ ρ (stripForm u))
    (hL₂ : h₂.IsStraightenedAlong Φ₂ ρ (stripForm v))
    (hu : h₁.IsDefinedAt (stripForm u)) (hv : h₂.IsDefinedAt (stripForm v))
    (hs₁ : IsSectionOf Φ₁ ρ P₁.sol u) (hs₂ : IsSectionOf Φ₂ ρ P₂.sol v)
    (hf₁ : ∀ η, P₁.functional η = 0 ↔ h₁.slope (stripForm u)
      (fun q => GLUB.fibreDeriv Φ₁ (q, CR.rep P₁.sol q) (CR.rep η q)) = 0)
    (hf₂ : ∀ η, P₂.functional η = 0 ↔ h₂.slope (stripForm v)
      (fun q => GLUB.fibreDeriv Φ₂ (q, CR.rep P₂.sol q) (CR.rep η q)) = 0) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (w : C(closedBall (0 : ℂ) 1, X)) (η : StripSections d p),
      EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
        (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) strip →
      (∀ s t, dist (stripCurve id w s t)
        (GLUB.splice (stripCurve id u) (stripCurve id v) (-T) T s t) ≤ ε) →
      (P₁.functional (hW.shift (-T) η) = 0 ↔
        (h₁.moved (-T)).value (stripForm w) = h₁.value (stripForm u)) ∧
      (P₂.functional (hW.shift T η) = 0 ↔
        (h₂.moved T).value (stripForm w) = h₂.value (stripForm v)) := by
  obtain ⟨ε₁, hε₁, H₁⟩ := hL₁.exists_slope_eq hj.fst hu hs₁
  obtain ⟨ε₂, hε₂, H₂⟩ := hL₂.exists_slope_eq hj.snd hv hs₂
  obtain ⟨M₁, hM₁⟩ := h₁.isCompact_support.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨M₂, hM₂⟩ := h₂.isCompact_support.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max M₁ M₂ + 2, fun T hT w η hη hd => ?_⟩
  have hbd : ∀ {M : ℝ} {S : Set (ℝ × ℝ)}, S ⊆ closedBall 0 M → ∀ q ∈ S, |q.2| ≤ M :=
    fun hS q hq => (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (mem_closedBall_zero_iff.1 (hS hq))
  have hcurve : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1) (t : ℝ),
      stripCurve id w s t = stripForm w (s, t) := fun w s t => apply_stripPointIn w s t
  have hstrip : ∀ {m : ℕ} (h : MeanCondition d X m), h.support ⊆ strip := fun h =>
    h.support_subset.trans TR.openStrip_subset_strip
  have e : ∀ (c : ℝ) {q : ℝ × ℝ}, q ∈ strip →
      stripForm (translate c w) q = stripForm w (q + (0, c)) := fun c q hq => by
    rw [Continuation.stripForm_translate c w hq]
    simp [Prod.add_def]
  have h1 := max_lt_iff.1 (show max M₁ M₂ < T - 2 by linarith)
  constructor
  · have hT₁ : ∀ q ∈ h₁.support, q.2 + 2 ≤ T := fun q hq => by
      linarith [(abs_le.1 (hbd hM₁ q hq)).2]
    obtain ⟨-, H⟩ := H₁ (translate (-T) w) fun q hq => by
      have h2 := hd ⟨q.1, (hstrip h₁ hq).1⟩ (q.2 - T)
      rw [GLUB.splice, if_pos (by linarith [hT₁ q hq]), hcurve, hcurve, sub_neg_eq_add,
        sub_add_cancel] at h2
      rw [e _ (hstrip h₁ hq)]
      simp only [Prod.mk.eta, le_min_iff] at h2
      simpa [Prod.add_def, sub_eq_add_neg] using h2.1
    rw [hf₁, H _ fun q hq => (rep_shift_fst (hstrip h₁ hq) (hT₁ q hq) hη).trans
      (by rw [e _ (hstrip h₁ hq)]), sub_eq_zero, value_translate]
  · have hT₂ : ∀ q ∈ h₂.support, 2 ≤ q.2 + T := fun q hq => by
      linarith [(abs_le.1 (hbd hM₂ q hq)).1]
    obtain ⟨-, H⟩ := H₂ (translate T w) fun q hq => by
      have h2 := hd ⟨q.1, (hstrip h₂ hq).1⟩ (q.2 + T)
      rw [GLUB.splice, if_neg (by linarith [hT₂ q hq]), hcurve, hcurve, add_sub_cancel_right] at h2
      rw [e _ (hstrip h₂ hq)]
      simp only [Prod.mk.eta, le_min_iff] at h2
      simpa [Prod.add_def] using h2.2
    rw [hf₂, H _ fun q hq => (rep_shift_snd (hstrip h₂ hq) (hT₂ q hq) hη).trans
      (by rw [e _ (hstrip h₂ hq)]), sub_eq_zero, value_translate]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The moved means of a translated disc. -/
theorem value_moved_translate (h : MeanCondition d X k) (a c : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) :
    (h.moved a).value (stripForm (translate c w)) = (h.moved (a + c)).value (stripForm w) := by
  rw [value_moved, value_moved]
  refine value_congr _ fun q hq => ?_
  rw [Continuation.stripForm_translate c w (p := q + (0, a))
    ⟨by simpa using Ioo_subset_Icc_self (h.support_subset hq).1, mem_univ _⟩]
  simp [Prod.add_def, add_assoc]

/-- **Gluing.**  Two consecutive discs are regular, with as many conditions on means as their
indices, cut out transversally.  For every long neck exactly one disc near the two discs put at its
ends has the means of both there. -/
theorem exists_gluing {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {x y z : X} {u v : C(closedBall (0 : ℂ) 1, X)} {E : Type*} [MetricSpace E] {e : X → E}
    (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v)
    {χ : WhitneyClass Tα Tβ x z}
    (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    (hru : IsRegularOfIndex p Tα Tβ J x y u k) (hrv : IsRegularOfIndex p Tα Tβ J y z v l)
    {h₁ : MeanCondition d X k} {h₂ : MeanCondition d X l} (h₁u : h₁.IsDefinedAt (stripForm u))
    (h₂v : h₂.IsDefinedAt (stripForm v)) (hreg₁ : h₁.IsRegularAt p Tα Tβ J x y u)
    (hreg₂ : h₂.IsRegularAt p Tα Tβ J y z v) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ a b, T₀ < b - a →
      ∃ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ,
        IsSplicedAt (stripCurve e u) (stripCurve e v) ε a b (stripCurve e w) ∧
          (h₁.moved a).value (stripForm w) = h₁.value (stripForm u) ∧
          (h₂.moved b).value (stripForm w) = h₂.value (stripForm v)) ∧
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ a b, T₀ < b - a →
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ,
      ∀ w' ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ,
        IsSplicedAt (stripCurve e u) (stripCurve e v) ε a b (stripCurve e w) →
        IsSplicedAt (stripCurve e u) (stripCurve e v) ε a b (stripCurve e w') →
        (h₁.moved a).value (stripForm w) = h₁.value (stripForm u) →
        (h₂.moved b).value (stripForm w) = h₂.value (stripForm v) →
        (h₁.moved a).value (stripForm w') = h₁.value (stripForm u) →
        (h₂.moved b).value (stripForm w') = h₂.value (stripForm v) → w = w' := by
  have : T2Space X := he.t2Space
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, hL₁, hL₂, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    exists_joinedChart p h₁ h₂ hT hJ hu hv h₁u h₂v
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  have hiff : ∀ (ε a b : ℝ) (w : C(closedBall (0 : ℂ) 1, X)),
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε a b (stripCurve e w) ↔
        IsSplicedAt (stripCurve id u) (stripCurve id v) ε a b (stripCurve id w) :=
    fun _ _ _ _ => GLUA.isSplicedAt_comp_isometry hisom
  obtain ⟨Λ₁, hΛ₁, e₁⟩ := exists_slopeForm hp hp' hj.fst hξ₁ h₁u
  obtain ⟨Λ₂, hΛ₂, e₂⟩ := exists_slopeForm hp hp' hj.snd hξ₂ h₂v
  obtain ⟨P₁, hc₁, rfl, hsm₁, hf₁, -⟩ := exists_piece hp hp' hT hJ hru hu hW hj.fst hξ₁ hb₁ hΛ₁
    (by simpa only [e₁] using hreg₁ _ _ _ _ _ _ hj.fst ξ₁ hξ₁)
  obtain ⟨P₂, hc₂, rfl, hsm₂, hf₂, -⟩ := exists_piece hp hp' hT hJ hrv hv hW hj.snd hξ₂ hb₂ hΛ₂
    (by simpa only [e₂] using hreg₂ _ _ _ _ _ _ hj.snd ξ₂ hξ₂)
  simp only [e₁] at hf₁
  simp only [e₂] at hf₂
  have hr := half_lt_self hj.fst.radius_pos
  have hjoin := GLUB.isJoined_of_isJoinedChart hj hr hc₁ hc₂ hsm₁ hsm₂
  have hn₁ := fun q hq => Continuation.mem_and_norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := q) hq
  have hn₂ := fun q hq => Continuation.mem_and_norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := q) hq
  have hsol₁ := fun q hq => (hξ₁.eq_inverse hj.fst (q := q) hq).2.symm
  have hsol₂ := fun q hq => (hξ₂.eq_inverse hj.snd (q := q) hq).2.symm
  have hK := Continuation.isPathJoining_const hJ.1
  have hc₁' := Continuation.isFamilyCoefficients_of_isClampedChart hj.fst hr hc₁
  have hc₂' := Continuation.isFamilyCoefficients_of_isClampedChart hj.snd hr hc₂
  obtain ⟨ε₀, hε₀, T₀, hval⟩ := exists_functional_eq_zero_iff (P₁ := P₁) (P₂ := P₂) hj hL₁ hL₂ h₁u
    h₂v hξ₁ hξ₂ hf₁ hf₂
  have htime : ∀ a b : ℝ, a + -((a + b) / 2) = -((b - a) / 2) ∧ b + -((a + b) / 2) = (b - a) / 2 :=
    fun a b => ⟨by ring, by ring⟩
  constructor
  · intro ε hε
    obtain ⟨T₁, hex⟩ := Continuation.exists_disc_near_splice (τ := fun _ => 0)
      (u₁ := ⟨u, hu.isWhitneyDisk⟩) (u₂ := ⟨v, hv.isWhitneyDisk⟩) hp hp' hK hj hr hu.left_mem
      hu.right_mem hv.right_mem hc₁' hc₂' (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hjoin hn₁
      hn₂ hsol₁ hsol₂ hχ (lt_min hε hε₀)
    refine ⟨max (2 * max T₀ T₁) ε⁻¹, fun a b hab => ?_⟩
    simp only [max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hab
    obtain ⟨w, hw, η, hl₁, hl₂, hrep, hd⟩ := hex ((b - a) / 2) (by linarith)
    have hv := hval ((b - a) / 2) (by linarith) _ η hrep fun s t => (hd s t).trans (min_le_right _ _)
    refine ⟨translate (-((a + b) / 2)) (translate 0 w), translate_mem_moduliSpace
      (translate_mem_moduliSpace ⟨hJ.1, hw.2⟩ _) _, (hiff _ _ _ _).2 ⟨hab.2,
        Continuation.dist_splice_translate_iff.2 ?_⟩, ?_, ?_⟩
    · rw [(htime a b).1, (htime a b).2]
      exact fun s t => (hd s t).trans (min_le_left _ _)
    · rw [value_moved_translate, (htime a b).1]
      exact hv.1.1 hl₁
    · rw [value_moved_translate, (htime a b).2]
      exact hv.2.1 hl₂
  · obtain ⟨ε₁, hε₁, T₁, huniq⟩ := Continuation.exists_forall_eq_of_near_splice (τ := fun _ => 0)
      (u₁ := ⟨u, hu.isWhitneyDisk⟩) (u₂ := ⟨v, hv.isWhitneyDisk⟩) (χ := χ) hp hp' hK hj hr hc₁' hc₂'
      (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hjoin hn₁ hn₂ hsol₁ hsol₂
      fun _ w ⟨_, hw, _, hhol⟩ => hT.smooth_disc hJ hu.left_mem hv.right_mem hw hhol
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, 2 * max T₀ T₁, fun a b hab => ?_⟩
    rw [mul_max_of_nonneg _ _ (zero_le_two (α := ℝ)), max_lt_iff] at hab
    have hnear : ∀ w, IsSplicedAt (stripCurve e u) (stripCurve e v) (min ε₀ ε₁) a b
        (stripCurve e w) → ∀ s t, dist (stripCurve id (translate 0 (translate ((a + b) / 2) w)) s t)
          (GLUB.splice (stripCurve id u) (stripCurve id v) (-((b - a) / 2)) ((b - a) / 2) s t) ≤
            min ε₀ ε₁ := fun w hw => by
      rw [FarFloer.Signs.translate_zero_eq]
      refine Continuation.dist_splice_translate_iff.2 ?_
      rw [show -((b - a) / 2) + (a + b) / 2 = a by ring, show (b - a) / 2 + (a + b) / 2 = b by ring]
      exact ((hiff _ _ _ _).1 hw).2
    have hzero : ∀ w, IsSplicedAt (stripCurve e u) (stripCurve e v) (min ε₀ ε₁) a b
        (stripCurve e w) → (h₁.moved a).value (stripForm w) = h₁.value (stripForm u) →
        (h₂.moved b).value (stripForm w) = h₂.value (stripForm v) → ∀ η : StripSections d p,
        EqOn (CR.rep (GLUA.splicedSection P₁ P₂ ((b - a) / 2) + η)) (fun q =>
          glueTime ((b - a) / 2) Ψ₁ Ψ₂ (q, stripForm (translate 0 (translate ((a + b) / 2) w)) q))
          strip → P₁.functional (hW.shift (-((b - a) / 2)) η) = 0 ∧
            P₂.functional (hW.shift ((b - a) / 2) η) = 0 := fun w hw h₁w h₂w η hη => by
      have h := hval ((b - a) / 2) (by linarith) _ η hη fun s t =>
        (hnear w hw s t).trans (min_le_left _ _)
      simp only [value_moved_translate, add_zero, show -((b - a) / 2) + (a + b) / 2 = a by ring,
        show (b - a) / 2 + (a + b) / 2 = b by ring] at h
      exact ⟨h.1.2 h₁w, h.2.2 h₂w⟩
    have hmem : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ,
        translate ((a + b) / 2) w ∈ Continuation.discs (fun _ => J) Tα Tβ x z χ := fun w hw =>
      ⟨hK.isAlmostComplexFamily, (translate_mem_moduliSpace hw _).2⟩
    exact fun w hw w' hw' hs hs' h₁w h₂w h₁w' h₂w' => Continuation.eq_of_translate_eq <|
      huniq ((b - a) / 2) (by linarith) _ (hmem w hw) _ (hmem w' hw')
        (fun s t => (hnear w hs s t).trans (min_le_right _ _)) (hzero w hs h₁w h₂w)
        (fun s t => (hnear w' hs' s t).trans (min_le_right _ _)) (hzero w' hs' h₁w' h₂w')

end MeanCondition

end SeidelSmith
