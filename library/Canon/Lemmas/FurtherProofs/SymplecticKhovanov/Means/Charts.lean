/-
Joined chart families in which conditions on means are affine.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Condition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.FibreChange

/-!
# Chart families in which conditions on means are affine

Two consecutive discs at which conditions on means are defined are small sections of two joined
chart families in which the submersions of the conditions are affine, so that the means are affine
functions of the sections.

## Main definitions and results

* `SeidelSmith.MeanCondition.IsStraightenedAlong`: the submersion is affine in the chart family.
* `SeidelSmith.MeanCondition.exists_joinedChart`: the chart families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : MeanCondition d X k)

/-- In the chart family the map `u` of the strip is the zero section where the mean is taken, and
the submersion is affine on the balls of radius `ρ` there. -/
def IsStraightenedAlong (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ : ℝ) (u : ℝ × ℝ → X) : Prop :=
  ∀ q ∈ h.support, Φ (q, 0) = u q ∧ ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (q, Φ (q, w)) ∈ h.source ∧
    h.toFun (q, Φ (q, w)) = h.toFun (q, u q) + h.form q (u q) (GLUB.fibreDeriv Φ (q, 0) w)

variable {h} {Tα Tβ : Set X} {x y z : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : C(closedBall (0 : ℂ) 1, X)}

/-- The derivative of the submersion along the fibres of a chart family. -/
theorem hasFDerivAt_fibre (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ} {b : Fin d → ℂ}
    (hb : (q, b) ∈ V) (hs : (q, Φ (q, b)) ∈ h.source) :
    HasFDerivAt (fun w => h.toFun (q, Φ (q, w)))
      ((h.form q (Φ (q, b))).comp (GLUB.fibreDeriv Φ (q, b))) b := by
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun w => Φ (q, w)) b :=
    (hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds hb)).comp b
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin h.card → ℝ) ∞ (fun a => h.toFun (q, a))
      (Φ (q, b)) :=
    (h.contMDiffOn_toFun.contMDiffAt (h.isOpen_source.mem_nhds hs)).comp (Φ (q, b))
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have h3 := (h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp b
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [FarFloer.Signs.mfderiv_fibre hΦ hb] at h3
  exact h3.hasFDerivAt

/-- Where conditions on means are defined at a disc, a change of the fibres makes the submersion
affine near the disc. -/
theorem exists_straightening_family (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hdef : h.IsDefinedAt (stripForm u)) :
    ∃ θ θ' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ, IsFibreFamily openStrip θ θ' ∧ ∃ r > 0,
      ∀ Φ' Ψ' V' W' ρ' R', IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R' → ρ' ≤ r →
        (∀ q ∈ h.support, ∀ w, Φ' (q, w) = Φ (q, CR.rep ξ q + θ (q, w))) →
          h.IsStraightenedAlong Φ' ρ' (stripForm u) := by
  have hu' := hu.mono TR.openStrip_subset_strip
  set s := CR.rep ξ
  have hs : ContDiffOn ℝ ∞ s openStrip := TR.contDiffOn_rep hΦ hξ hu'
  have hΦs : ∀ q ∈ openStrip, (q, s q) ∈ V ∧ Φ (q, s q) = stripForm u q := fun q hq =>
    ⟨hΦ.rep_mem_source hξ (TR.openStrip_subset_strip hq),
      (hξ.2 q (TR.openStrip_subset_strip hq)).symm⟩
  set T : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun a => (a.1, s a.1 + a.2)
  set g : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × X := fun a => (a.1, Φ a)
  set O : Set ((ℝ × ℝ) × (Fin d → ℂ)) := openStrip ×ˢ univ
  have hT : ContDiffOn ℝ ∞ T O :=
    contDiffOn_fst.prodMk ((hs.comp contDiffOn_fst fun a ha => ha.1).add contDiffOn_snd)
  have hg : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞ g V :=
    contDiffOn_fst.contMDiffOn.prodMk hΦ.contMDiffOn
  have hO : IsOpen O := isOpen_openStrip.prod isOpen_univ
  set U : Set ((ℝ × ℝ) × (Fin d → ℂ)) := O ∩ T ⁻¹' (V ∩ g ⁻¹' h.source)
  have hU : IsOpen U := hT.continuousOn.isOpen_inter_preimage hO
    (hg.continuousOn.isOpen_inter_preimage hΦ.isOpen_source h.isOpen_source)
  have hf : ContDiffOn ℝ ∞ (fun a => h.toFun (g (T a))) U :=
    contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn_toFun.comp (hg.comp
      (hT.contMDiffOn.mono inter_subset_left) fun a ha => ha.2.1) fun a ha => ha.2.2)
  set N : Set (ℝ × ℝ) := openStrip ∩ (fun q => (q, stripForm u q)) ⁻¹' h.source
  have hN : IsOpen N := (continuousOn_id.prodMk hu'.continuousOn).isOpen_inter_preimage
    isOpen_openStrip h.isOpen_source
  have h0 : ∀ q ∈ N, (q, (0 : Fin d → ℂ)) ∈ U := fun q hq => by
    have e : T (q, 0) = (q, s q) := by simp [T]
    refine ⟨⟨hq.1, mem_univ _⟩, ?_⟩
    rw [mem_preimage, e]
    exact ⟨(hΦs q hq.1).1, by simpa only [g, mem_preimage, (hΦs q hq.1).2] using hq.2⟩
  set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] Fin h.card → ℝ := fun q =>
    (h.form q (stripForm u q)).comp (GLUB.fibreDeriv Φ (q, s q))
  have hA : ∀ q ∈ N, HasFDerivAt (fun w => h.toFun (g (T (q, w)))) (A q) 0 := fun q hq => by
    obtain ⟨h1, h2⟩ := hΦs q hq.1
    have h3 := hasFDerivAt_fibre (h := h) hΦ h1 (by rw [h2]; exact hq.2)
    rw [h2] at h3
    rw [← add_zero (s q)] at h3
    exact (HasFDerivAt.comp (0 : Fin d → ℂ) h3 ((hasFDerivAt_id 0).const_add (s q))).congr_fderiv
      (by simp [A])
  obtain ⟨θ, θ', hθ, r, hr, hlin⟩ := exists_straightening hU hf hN h.isCompact_support
    (fun q hq => ⟨h.support_subset hq, hdef q hq⟩) h0 hA fun q hq =>
      (h.surjective_mfderiv _ (hdef q hq)).comp
        (hΦ.isInvertible _ (hΦs q (h.support_subset hq)).1).bijective.surjective
  refine ⟨θ, θ', hθ.mono inter_subset_left, r, hr, fun Φ' Ψ' V' W' ρ' R' hΦ' hρ' heq q hq => ?_⟩
  have hqs := h.support_subset hq
  have hz : Φ' (q, 0) = stripForm u q := by
    rw [heq q hq, hθ.map_zero, add_zero, (hΦs q hqs).2]
  have haff : ∀ w ∈ ball (0 : Fin d → ℂ) ρ', (q, Φ' (q, w)) ∈ h.source ∧
      h.toFun (q, Φ' (q, w)) = h.toFun (q, stripForm u q) + A q w := fun w hw => by
    obtain ⟨h1, h2⟩ := hlin q hq w (ball_subset_ball hρ' hw)
    have e : g (T (q, 0)) = (q, stripForm u q) := by simp [T, g, (hΦs q hqs).2]
    rw [e] at h2
    rw [heq q hq]
    exact ⟨h1.2.2, h2⟩
  have hA' : A q = (h.form q (stripForm u q)).comp (GLUB.fibreDeriv Φ' (q, 0)) := by
    have h1 := hasFDerivAt_fibre (h := h) hΦ' (hΦ'.subset_source
      ⟨TR.openStrip_subset_strip hqs, mem_ball_self hΦ'.radius_pos⟩) (hz ▸ hdef q hq)
    rw [hz] at h1
    refine HasFDerivAt.unique ?_ h1
    exact ((A q).hasFDerivAt.const_add _).congr_of_eventuallyEq
      (eventually_of_mem (ball_mem_nhds 0 hΦ'.radius_pos) fun w hw => (haff w hw).2)
  exact ⟨hz, fun w hw => ⟨(haff w hw).1, (haff w hw).2.trans (by rw [hA']; rfl)⟩⟩

/-- **Joined chart families** along two consecutive discs in which the submersions of conditions on
the two discs are affine. -/
theorem exists_joinedChart [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h₁ : MeanCondition d X k) (h₂ : MeanCondition d X l) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v)
    (h₁u : h₁.IsDefinedAt (stripForm u)) (h₂v : h₂.IsDefinedAt (stripForm v)) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      h₁.IsStraightenedAlong Φ₁ ρ (stripForm u) ∧ h₂.IsStraightenedAlong Φ₂ ρ (stripForm v) ∧
      (∃ ξ : StripSections d p, IsSectionOf Φ₁ ρ ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ₂ ρ ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    hT.exists_joinedChart hJ p hu hv
  obtain ⟨θ₁, θ₁', hθ₁, r₁, hr₁, H₁⟩ := exists_straightening_family (h := h₁) hj.fst hξ₁
    (TR.contMDiffOn_stripForm_of_smooth (hT.smooth_of_isDiscBetween hJ hu).1) h₁u
  obtain ⟨θ₂, θ₂', hθ₂, r₂, hr₂, H₂⟩ := exists_straightening_family (h := h₂) hj.snd hξ₂
    (TR.contMDiffOn_stripForm_of_smooth (hT.smooth_of_isDiscBetween hJ hv).1) h₂v
  obtain ⟨Φ₁', Φ₂', Ψ₁', Ψ₂', V₁', V₂', ρ', R', hρ', hj', hΦ₁, hΦ₂, hs⟩ :=
    exists_recentred_joinedChart_of_family hT hJ hu hv hj hξ₁ hb₁ hξ₂ hb₂ h₁.isCompact_support
      h₁.support_subset h₂.isCompact_support h₂.support_subset hθ₁ hθ₂ (lt_min hr₁ hr₂)
  exact ⟨Φ₁', Φ₂', Ψ₁', Ψ₂', V₁', V₂', W₁, W₂, ρ', R', hj',
    H₁ _ _ _ _ _ _ hj'.fst (hρ'.trans (min_le_left _ _)) hΦ₁,
    H₂ _ _ _ _ _ _ hj'.snd (hρ'.trans (min_le_right _ _)) hΦ₂, hs⟩

end SeidelSmith.MeanCondition
