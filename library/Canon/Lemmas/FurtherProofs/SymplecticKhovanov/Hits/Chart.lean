/-
Chart families along a disc that meets the centre of a blow-down.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleChange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.StripDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Charts

/-!
# Chart families at a hit

Along a holomorphic disc that crosses the exceptional set of a blow-down at one point there are
chart families in which the coordinates of the blow-down are affine over a ring about this point.

## Main definitions

* `SeidelSmith.BlowDown.IsHitChart`: the chart families.

## Main results

* `SeidelSmith.BlowDown.IsChart.exists_isHitChart`: they exist.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith

namespace BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (B : BlowDown J O f e F)

/-- A chart family whose values over the disc of radius `3 r` about `c` have coordinates with the
slope, are off the centre over the ring from `r` to `3 r`, and in which the coordinates of the
blow-down are affine over the ring from `r` to `2 r`. -/
structure IsHitChart (Θ : OpenPartialHomeomorph X F) (Tα Tβ : Set X) (x y : X) (c : ℝ × ℝ) (r : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) : Prop
    extends IsDiscChart Tα Tβ x y Φ Ψ V W ρ R where
  isChart : B.IsChart Θ
  pos : 0 < r
  interior : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1
  mem_times : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ B.times
  mem_chart : ∀ q, StripRep.distFrom c q ≤ 3 * r → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
    Φ (q, w) ∈ Θ.source
  fst_ne_zero : ∀ q, r ≤ StripRep.distFrom c q → StripRep.distFrom c q ≤ 3 * r →
    ∀ w ∈ ball (0 : Fin d → ℂ) ρ, B.fst (B.toFun (Φ (q, w))) ≠ 0
  exists_affine : ∀ q, r ≤ StripRep.distFrom c q → StripRep.distFrom c q ≤ 2 * r →
    ∃ L : (Fin d → ℂ) →L[ℝ] F, ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      B.toFun (Φ (q, w)) = B.toFun (Φ (q, 0)) + L w

variable {B} {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X}
  {v : C(closedBall (0 : ℂ) 1, X)} {c : ℝ × ℝ} {r : ℝ} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Chart families at a hit** exist along every holomorphic disc. -/
theorem IsChart.exists_isHitChart [T2Space X] (hΘ : B.IsChart Θ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hv : IsDiscBetween Tα Tβ J x y v) (hr : 0 < r)
    (hint : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1)
    (htimes : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ B.times)
    (hmem : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ Θ.source)
    (hne : ∀ q, r ≤ StripRep.distFrom c q → StripRep.distFrom c q ≤ 3 * r →
      B.fst (B.toFun (stripForm v q)) ≠ 0) :
    ∃ Φ Ψ V W ρ R, B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨hsm, hends⟩ := hT.smooth_of_isDiscBetween hJ hv
  have hsm' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm v) strip :=
    TR.contMDiffOn_stripForm_of_smooth hsm
  have hconst : IsDiscBetween Tα Tβ J y y (ContinuousMap.const _ y) := by
    have hform : stripForm (ContinuousMap.const (closedBall (0 : ℂ) 1) y) = fun _ => y := by
      funext q
      rw [stripForm, diskExtension]
      split_ifs <;> rfl
    refine ⟨hv.right_mem, hv.right_mem, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ =>
      hv.right_mem.1, fun _ _ _ => hv.right_mem.2⟩, GLUB.isHolomorphicDisk_of_flat_equation
        hJ.1.1 (hform ▸ contMDiffOn_const) fun q hq => ?_⟩
    rw [hform]
    have h0 : GLUB.flatDeriv (E := Fin d → ℂ) (fun _ : ℝ × ℝ => y) q = 0 := mfderiv_const
    rw [h0]
    simp
  obtain ⟨Φ, _, Ψ, _, V, _, W, _, ρ, R, hj, ⟨ξ, hξ, hb⟩, -⟩ := hT.exists_joinedChart hJ p hv hconst
  have hΦ := hj.fst
  have hFd := B.finiteDimensional
  set L : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  set K : Set (ℝ × ℝ) := {q | StripRep.distFrom c q ≤ 3 * r} with hK
  have hKc : IsCompact K := isCompact_distFrom_le c _
  set N : Set X := {x | x ∈ B.source ∧ B.fst (B.toFun x) ≠ 0} with hN
  have hNo : IsOpen N := B.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage B.isOpen_source
    (isOpen_ne_fun B.fst.continuous continuous_const)
  have hsrc : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ B.source := fun q hq =>
    B.finite_subset (hΘ.subset (hmem q hq))
  let h : MeanCondition d X 0 :=
    { card := Module.finrank ℝ F
      support := {q | StripRep.distFrom c q ≤ 2 * r} ∩ {q | r ≤ StripRep.distFrom c q}
      weight := 0
      source := univ ×ˢ N
      toFun := fun q => L (B.toFun q.2)
      coeff := fun _ => 0
      isCompact_support := (isCompact_distFrom_le c _).inter_right
        (isClosed_le continuous_const (continuous_distFrom c))
      support_subset := fun q hq => ⟨hint q (hq.1.trans (by linarith)), mem_univ _⟩
      weight_univ_lt_top := by simp
      weight_compl_support := rfl
      isOpen_source := isOpen_univ.prod hNo
      contMDiffOn_toFun := L.contDiff.contMDiff.comp_contMDiffOn (B.contMDiffOn_toFun.comp
        contMDiffOn_snd fun q hq => hq.2.1)
      surjective_mfderiv := fun q hq => by
        rw [show (fun x => L (B.toFun x)) = L ∘ B.toFun from rfl, mfderiv_comp q.2
          L.differentiableAt.mdifferentiableAt ((B.contMDiffOn_toFun.contMDiffAt
            (B.isOpen_source.mem_nhds hq.2.1)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
          L.fderiv]
        exact L.surjective.comp (B.bijective_derivAt hq.2.1 (Or.inl hq.2.2)).2
      continuous_coeff := continuous_const }
  obtain ⟨θ₀, θ₀', hθ₀, r₀, hr₀, hstr⟩ := MeanCondition.exists_straightening_family (h := h) hΦ hξ
    hsm' fun q hq => ⟨mem_univ _, hsrc q (hq.1.trans (by linarith)),
      hne q hq.2 (hq.1.trans (by linarith))⟩
  have hKo : K ⊆ openStrip := fun q hq => ⟨hint q hq, mem_univ _⟩
  have hrep : ∀ q ∈ K, (q, CR.rep ξ q) ∈ V ∧ Φ (q, CR.rep ξ q) = stripForm v q := fun q hq =>
    ⟨hΦ.rep_mem_source hξ (TR.openStrip_subset_strip (hKo hq)),
      (hξ.2 q (TR.openStrip_subset_strip (hKo hq))).symm⟩
  -- the values near the disc
  have hsmall : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ q ∈ K, Φ (q, CR.rep ξ q + θ₀ (q, w)) ∈ Θ.source ∧
      (r ≤ StripRep.distFrom c q → B.fst (B.toFun (Φ (q, CR.rep ξ q + θ₀ (q, w)))) ≠ 0) := by
    refine hKc.eventually_forall_of_forall_eventually fun q hq => ?_
    have hcξ : ContinuousAt (CR.rep ξ) q := (CR.continuousOn_rep ξ).continuousAt
      (mem_of_superset (isOpen_openStrip.mem_nhds (hKo hq)) TR.openStrip_subset_strip)
    have h0 : CR.rep ξ q + θ₀ (q, 0) = CR.rep ξ q := by rw [hθ₀.map_zero, add_zero]
    have hc : ContinuousAt (fun a : (Fin d → ℂ) × (ℝ × ℝ) => Φ (a.2, CR.rep ξ a.2 + θ₀ (a.2, a.1)))
        (0, q) := by
      refine ContinuousAt.comp_of_eq (g := Φ) (y := (q, CR.rep ξ q))
        (hΦ.contMDiffOn.continuousOn.continuousAt (hΦ.isOpen_source.mem_nhds (hrep q hq).1))
        (continuousAt_snd.prodMk ((hcξ.comp_of_eq continuousAt_snd rfl).add
          (hθ₀.contDiff.continuous.comp continuous_swap).continuousAt)) (by rw [h0])
    have hv0 : Φ (q, CR.rep ξ q + θ₀ (q, 0)) = stripForm v q := by rw [h0, (hrep q hq).2]
    have h1 := hc.eventually_mem (s := Θ.source) (Θ.open_source.mem_nhds (by
      rw [hv0]
      exact hmem q hq))
    by_cases hqr : r ≤ StripRep.distFrom c q
    · filter_upwards [h1, hc.eventually_mem (hNo.mem_nhds (x := Φ (q, CR.rep ξ q + θ₀ (q, 0))) (by
        rw [hv0]
        exact ⟨hsrc q hq, hne q hqr hq⟩))] with a h2 h3 using ⟨h2, fun _ => h3.2⟩
    · filter_upwards [h1, ((continuous_distFrom c).comp continuous_snd).continuousAt.eventually_lt
        (continuousAt_const (y := r)) (not_le.1 hqr)] with a h2 h3 using
          ⟨h2, fun h4 => absurd h4 (not_le.2 h3)⟩
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  obtain ⟨ρ₀, hρ₀, hrec⟩ := exists_recentred_chart_of_family hΦ hv.isWhitneyDisk hsm' hends hξ hb
    hKc hKo hθ₀
  obtain ⟨R₀, -, hrec⟩ := hrec (min ρ₀ (min r₀ δ)) ⟨lt_min hρ₀ (lt_min hr₀ hδ), min_le_left _ _⟩
  obtain ⟨θ, θ', hchart, -, hθK, ξ', hξ', hb'⟩ := hrec R₀ le_rfl
  have hle : min ρ₀ (min r₀ δ) ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hle' : min ρ₀ (min r₀ δ) ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hval : ∀ q ∈ K, ∀ w, Φ (q, θ (q, w)) = Φ (q, CR.rep ξ q + θ₀ (q, w)) := fun q hq w => by
    rw [hθK q hq w]
  have hs := hstr _ _ _ _ _ _ hchart hle fun q hq w => hval q
    (show StripRep.distFrom c q ≤ 3 * r from
      (show StripRep.distFrom c q ≤ 2 * r from hq.1).trans (by linarith)) w
  refine ⟨_, _, _, _, _, _, ⟨hchart, hΘ, hr, hint, htimes, fun q hq w hw => ?_,
    fun q hq hq' w hw => ?_, fun q hq hq' => ?_⟩, ξ', hξ', hb'⟩
  · change Φ (q, θ (q, w)) ∈ _
    rw [hval q hq]
    exact (hsmall w (ball_subset_ball hle' hw) q hq).1
  · change B.fst (B.toFun (Φ (q, θ (q, w)))) ≠ 0
    rw [hval q hq']
    exact (hsmall w (ball_subset_ball hle' hw) q hq').2 hq
  · obtain ⟨h1, h2⟩ := hs q ⟨hq', hq⟩
    refine ⟨(L.symm : _ →L[ℝ] F).comp ((h.form q (Φ (q, θ (q, 0)))).comp
      (GLUB.fibreDeriv (fun q => Φ (q.1, θ q)) (q, 0))), fun w hw => L.injective ?_⟩
    have h3 := (h2 w hw).2
    rw [← h1] at h3
    rw [map_add]
    refine h3.trans ?_
    simp
    rfl

end BlowDown

end SeidelSmith
