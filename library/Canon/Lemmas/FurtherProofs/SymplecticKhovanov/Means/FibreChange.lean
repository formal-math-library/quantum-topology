/-
Changing the fibres of a chart family over a compact part of the interior of the strip.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.FibreChange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Straightening

/-!
# Changing the fibres of a chart family inside the strip

A chart family along a disc can be changed so that the disc becomes as small a section as wanted,
with the origin as its value over a given compact part of the interior of the strip, while the
fibres there are changed by given diffeomorphisms.

## Main results

* `SeidelSmith.exists_recentred_chart_of_family`: for one disc.
* `SeidelSmith.exists_recentred_joinedChart_of_family`: for two consecutive discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
  {θ₀ θ₀' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} {K : Set (ℝ × ℝ)}

/-- A chart family in which a disc is a section of at most a quarter of the radius can be changed
so that the disc becomes as small as wanted, its points over the compact set `K` become the origins
and the fibres there are changed by a given family of diffeomorphisms. -/
theorem exists_recentred_chart_of_family (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : IsWhitneyDisk Tα Tβ x y u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) (hb : ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) (hK : IsCompact K)
    (hKs : K ⊆ openStrip) (hθ₀ : IsFibreFamily openStrip θ₀ θ₀') :
    ∃ ρ₀ > 0, ∀ ρ' ∈ Ioc 0 ρ₀, ∃ R₀ ≥ R, ∀ R' ≥ R₀,
      ∃ θ θ' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ,
        IsDiscChart Tα Tβ x y (fun q => Φ (q.1, θ q)) (fun q => θ' (q.1, Ψ q))
          {q | (q.1, θ q) ∈ V} W ρ' R' ∧ (∀ q w, R' < |q.2| → θ (q, w) = w) ∧
        (∀ q ∈ K, ∀ w, θ (q, w) = CR.rep ξ q + θ₀ (q, w)) ∧
        ∃ ξ' : StripSections d p, IsSectionOf (fun q => Φ (q.1, θ q)) ρ' ξ' u ∧
          ∀ q, ‖CR.rep ξ' q‖ ≤ ρ' / 4 := by
  have hρ := h.radius_pos
  set s := CR.rep ξ
  have hs : ContDiffOn ℝ ∞ s openStrip :=
    TR.contDiffOn_rep h hξ (hsm.mono TR.openStrip_subset_strip)
  have hΨ : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ Ψ (q, stripForm u q) = s q := fun q hq =>
    hξ.eq_inverse h hq
  obtain ⟨ρ₀, hρ₀, hθρ⟩ := hθ₀.exists_norm_lt (show 0 < ρ / 4 by linarith)
  refine ⟨ρ₀, hρ₀, fun ρ' hρ' => ?_⟩
  obtain ⟨ε, hε, hθε⟩ := hθ₀.symm.exists_norm_lt (show 0 < ρ' / 4 by linarith [hρ'.1])
  set m := min ε (ρ / 4) / 2 with hm_def
  have hm : 0 < m := by positivity
  have hmε : m < ε := by linarith [min_le_left ε (ρ / 4)]
  have hmρ : m < ρ / 4 := by linarith [min_le_right ε (ρ / 4)]
  -- a smooth field close to the section
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨ξ₃, hξ₃, hrep₃⟩ := GLUA.exists_isSectionOf (p := 3) h hu hsm hends
    (show ρ / 4 < ρ by linarith) fun q hq => ⟨(hΨ q hq).1, (hΨ q hq).2.symm ▸ hb q⟩
  obtain ⟨f, η, hf, hfc, hfre, -, hrepη, hclose⟩ :=
    TR.exists_smooth_section_near (by norm_num) (by norm_num) ξ₃ hm
  have hfs : ∀ q ∈ strip, ‖s q - f q‖ ≤ m := fun q hq => by
    have := hclose q hq
    rwa [map_sub, Pi.sub_apply, hrepη q hq, (hrep₃ hq).trans (hΨ q hq).2] at this
  -- a bump over the compact set
  obtain ⟨C, hC, hKC, hCs⟩ := exists_compact_between hK isOpen_openStrip hKs
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × ℝ)
    (isOpen_interior (s := C)).isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKC)
  have hβC : ∀ q ∉ C, β q = 0 := fun q hq => hβ0 fun h => hq (interior_subset h)
  set ζ : ℝ × ℝ → Fin d → ℂ := fun q => f q + β q • (s q - f q) with hζ_def
  have hζs : ContDiff ℝ ∞ ζ := hf.add <| contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ C
    · exact β.contMDiff.contDiff.contDiffAt.smul
        ((hs.contDiffAt (isOpen_openStrip.mem_nhds (hCs hq))).sub hf.contDiffAt)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with q' hq'
      rw [hβC q' hq', zero_smul]
  have hζ : ∀ q ∈ strip, ‖s q - ζ q‖ ≤ m := fun q hq => by
    have e : s q - ζ q = (1 - β q) • (s q - f q) := by
      simp only [hζ_def, sub_smul, one_smul]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [(hβ q).2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hβ q).1])).trans (hfs q hq)
  -- far away and on the edges nothing is changed
  obtain ⟨C₀, hC₀s, hC₀, hid⟩ := hθ₀.exists_compact
  obtain ⟨T, hT⟩ := ((hfc.isCompact.union hC).union hC₀).isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hout : ∀ q : ℝ × ℝ, T < |q.2| → q ∉ tsupport f ∧ q ∉ C ∧ q ∉ C₀ := fun q hq => by
    have h0 : q ∉ closedBall (0 : ℝ × ℝ) T := fun h =>
      hq.not_ge ((Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans (mem_closedBall_zero_iff.1 h))
    exact ⟨fun h => h0 (hT (.inl (.inl h))), fun h => h0 (hT (.inl (.inr h))),
      fun h => h0 (hT (.inr h))⟩
  refine ⟨max R T, le_max_left _ _, fun R' hR' => ?_⟩
  set θ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun q => ζ q.1 + θ₀ q with hθ_def
  set θ' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun q => θ₀' (q.1, q.2 - ζ q.1) with hθ'_def
  have hfar : ∀ q w, R' < |q.2| → θ (q, w) = w := fun q w hq => by
    obtain ⟨h1, h2, h3⟩ := hout q (((le_max_right _ _).trans hR').trans_lt hq)
    simp only [hθ_def, hζ_def, image_eq_zero_of_notMem_tsupport h1, hβC q h2, hid q h3, zero_smul,
      add_zero, zero_add]
  have hreq : ∀ a v : Fin d → ℂ, a ∈ realVectors d →
      (a + v ∈ realVectors d ↔ v ∈ realVectors d) := fun a v ha =>
    forall_congr' fun k => by simp [ha k]
  have hedge : ∀ q : ℝ × ℝ, q ∉ openStrip → ∀ w, θ (q, w) = f q + w := fun q hq w => by
    simp only [hθ_def, hζ_def, hβC q fun h => hq (hCs h), hid q fun h => hq (hC₀s h), zero_smul,
      add_zero]
  have hchart := isDiscChart_comp_fibre h (θ := θ) (θ' := θ') (ρ' := ρ') (R' := R')
    ((hζs.comp contDiff_fst).add hθ₀.contDiff)
    (hθ₀.contDiff_inverse.comp (contDiff_fst.prodMk (contDiff_snd.sub (hζs.comp contDiff_fst))))
    (fun q w => by simp only [hθ_def, hθ'_def, add_sub_cancel_left, hθ₀.left_inv])
    (fun q w => by simp only [hθ_def, hθ'_def, hθ₀.right_inv, add_sub_cancel])
    hρ'.1 ((le_max_left _ _).trans hR') hfar (fun q hq w hw => mem_ball_zero_iff.2 (by
      have h3 := hθρ w ((mem_ball_zero_iff.1 hw).trans_le hρ'.2) q
      have h4 : ‖ζ q‖ ≤ ‖s q‖ + ‖s q - ζ q‖ := norm_le_norm_add_norm_sub _ _
      linarith [norm_add_le (ζ q) (θ₀ (q, w)), hζ q hq, hb q]))
    fun t w _ => by
      rw [hedge (0, t) (fun h => lt_irrefl _ h.1.1), hedge (1, t) fun h => lt_irrefl _ h.1.2]
      exact ⟨hreq _ w (hfre t).1, hreq _ w (hfre t).2⟩
  have hval : ∀ q ∈ strip, ‖θ' (q, Ψ (q, stripForm u q))‖ ≤ ρ' / 4 := fun q hq => by
    rw [(hΨ q hq).2]
    exact (hθε _ ((hζ q hq).trans_lt hmε) q).le
  obtain ⟨ξ', hξ', hrep'⟩ := GLUA.exists_isSectionOf (p := p) hchart hu hsm hends
    (r := ρ' / 4) (by linarith [hρ'.1]) fun q hq => ⟨(hΨ q hq).1, hval q hq⟩
  refine ⟨θ, θ', hchart, hfar, fun q hq w => ?_, ξ', hξ', fun q => ?_⟩
  · have e : β q = 1 := hβ1 hq
    simp only [hθ_def, hζ_def, e, one_smul, add_sub_cancel]
  by_cases hq : q ∈ strip
  · rw [hrep' hq]
    exact hval q hq
  · rw [CR.rep_of_notMem ξ' hq, norm_zero]
    linarith [hρ'.1]

section Joined

variable {z : X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {v : C(closedBall (0 : ℂ) 1, X)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {ξ₁ ξ₂ : StripSections d p} {θ₁ θ₁' θ₂ θ₂' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ}
  {K₁ K₂ : Set (ℝ × ℝ)}

/-- Joined chart families with two consecutive discs as small sections can be changed so that the
discs become as small as wanted, their points over given compact sets become the origins and the
fibres there are changed by given families of diffeomorphisms. -/
theorem exists_recentred_joinedChart_of_family [T2Space X] (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hξ₁ : IsSectionOf Φ₁ ρ ξ₁ u) (hb₁ : ∀ q, ‖CR.rep ξ₁ q‖ ≤ ρ / 4)
    (hξ₂ : IsSectionOf Φ₂ ρ ξ₂ v) (hb₂ : ∀ q, ‖CR.rep ξ₂ q‖ ≤ ρ / 4)
    (hK₁ : IsCompact K₁) (hK₁s : K₁ ⊆ openStrip) (hK₂ : IsCompact K₂) (hK₂s : K₂ ⊆ openStrip)
    (hθ₁ : IsFibreFamily openStrip θ₁ θ₁') (hθ₂ : IsFibreFamily openStrip θ₂ θ₂')
    {r : ℝ} (hr : 0 < r) :
    ∃ Φ₁' Φ₂' Ψ₁' Ψ₂' V₁' V₂' ρ' R', ρ' ≤ r ∧
      GLUB.IsJoinedChart Tα Tβ x y z Φ₁' Φ₂' Ψ₁' Ψ₂' V₁' V₂' W₁ W₂ ρ' R' ∧
      (∀ q ∈ K₁, ∀ w, Φ₁' (q, w) = Φ₁ (q, CR.rep ξ₁ q + θ₁ (q, w))) ∧
      (∀ q ∈ K₂, ∀ w, Φ₂' (q, w) = Φ₂ (q, CR.rep ξ₂ q + θ₂ (q, w))) ∧
      (∃ ξ : StripSections d p, IsSectionOf Φ₁' ρ' ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ' / 4) ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ₂' ρ' ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ' / 4 := by
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  obtain ⟨ρ₁, hρ₁, H₁⟩ := exists_recentred_chart_of_family h.fst hu.isWhitneyDisk
    (TR.contMDiffOn_stripForm_of_smooth husm) huends hξ₁ hb₁ hK₁ hK₁s hθ₁
  obtain ⟨ρ₂, hρ₂, H₂⟩ := exists_recentred_chart_of_family h.snd hv.isWhitneyDisk
    (TR.contMDiffOn_stripForm_of_smooth hvsm) hvends hξ₂ hb₂ hK₂ hK₂s hθ₂
  have hρ' : 0 < min r (min ρ₁ ρ₂) := lt_min hr (lt_min hρ₁ hρ₂)
  obtain ⟨R₁, hR₁, H₁⟩ := H₁ _ ⟨hρ', (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨R₂, hR₂, H₂⟩ := H₂ _ ⟨hρ', (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨θ₁, θ₁', hΦ₁, hfar₁, hθ₁, hs₁⟩ := H₁ (max R₁ R₂) (le_max_left _ _)
  obtain ⟨θ₂, θ₂', hΦ₂, hfar₂, hθ₂, hs₂⟩ := H₂ (max R₁ R₂) (le_max_right _ _)
  refine ⟨_, _, _, _, _, _, _, _, min_le_left _ _, ⟨hΦ₁, hΦ₂, fun s t t' w ht ht' => ?_⟩,
    fun q hq w => by simp only [hθ₁ q hq], fun q hq w => by simp only [hθ₂ q hq], hs₁, hs₂⟩
  have hR : R ≤ max R₁ R₂ := hR₁.trans (le_max_left _ _)
  simp only [mem_ofPred_eq, hfar₁ (s, t) w (ht.trans_le (le_abs_self _)),
    hfar₂ (s, t') w ((lt_neg.2 ht').trans_le (neg_le_abs _))]
  exact h.agree s t t' w (hR.trans_lt ht) (ht'.trans_le (neg_le_neg hR))

end Joined

end SeidelSmith
