/-
Riemannian metrics of space-time that are flat in given charts.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.PullbackBilinearSection

/-!
# Metrics that are flat in given charts

Space-time has a smooth Riemannian metric that near finitely many points is the flat metric in given
coordinates.

## Main definitions

* `InstantonWeb.SpaceTimeMetric`: smooth Riemannian metrics of space-time.

## Main results

* `InstantonWeb.exists_metric_of_charts`
-/

open Set Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace InstantonWeb

/-- A smooth Riemannian metric of space-time. -/
abbrev SpaceTimeMetric : Type :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, SpaceTime) ∞ SpaceTime fun p : SpaceTime =>
    TangentSpace 𝓘(ℝ, SpaceTime) p

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : OpenPartialHomeomorph E E}
  (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) {p q : E}
include hφ hφ'

/-- The derivative of a smooth chart is invertible. -/
theorem exists_fderiv_eq_equiv (hp : p ∈ φ.source) : ∃ A : E ≃L[ℝ] E,
    HasFDerivAt φ (A : E →L[ℝ] E) p ∧ HasFDerivAt φ.symm (A.symm : E →L[ℝ] E) (φ p) := by
  have ht := φ.map_source hp
  have h1 := ((hφ.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hφ'.contDiffAt (φ.open_target.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt φ (fderiv ℝ φ p) (φ.symm (φ p)) := by rwa [φ.left_inv hp]
  exact ⟨.equivOfInverse _ _ (DFunLike.congr_fun ((h2.comp p h1).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq (φ.eventually_left_inverse hp))))
    (DFunLike.congr_fun ((h3.comp (φ p) h2).unique
      ((hasFDerivAt_id (φ p)).congr_of_eventuallyEq (φ.eventually_right_inverse ht)))), h1, h2⟩

/-- A smooth family of scalar products may be changed near a point to a constant one in a chart. -/
theorem exists_form_eq_pullback [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hBs : ∀ v w, B v w = B w v) (hB : ∀ v, v ≠ 0 → 0 < B v v) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiff ℝ ∞ G) (hs : ∀ p v w, G p v w = G p w v) (hpos : ∀ p v, v ≠ 0 → 0 < G p v v)
    (hq : q ∈ φ.source) {O : Set E} (hO : O ∈ 𝓝 q) : ∃ G' : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiff ℝ ∞ G' ∧ (∀ p v w, G' p v w = G' p w v) ∧ (∀ p v, v ≠ 0 → 0 < G' p v v) ∧
        (∀ᶠ p in 𝓝 q, ∀ v w, G' p v w = B (fderiv ℝ φ p v) (fderiv ℝ φ p w)) ∧
          ∀ p ∉ O, G' p = G p := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (φ.open_source.mem_nhds hq) hO)
  let ρ : ContDiffBump q := ⟨r / 2, r, by positivity, by linarith⟩
  have h0 {p : E} (hp : p ∉ Metric.closedBall q r) : ρ =ᶠ[𝓝 p] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 (by rwa [ρ.tsupport_eq])
  let H (p : E) : E →L[ℝ] E →L[ℝ] ℝ := B.bilinearComp (fderiv ℝ φ p) (fderiv ℝ φ p)
  have hH (p v w) : ((1 - ρ p) • G p + ρ p • H p) v w = (1 - ρ p) * G p v w +
      ρ p * B (fderiv ℝ φ p v) (fderiv ℝ φ p w) := rfl
  refine ⟨fun p => (1 - ρ p) • G p + ρ p • H p, contDiff_iff_contDiffAt.2 fun p => ?_,
    fun p v w => ?_, fun p v hv => ?_, ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ Metric.closedBall q r
    · have h1 : ContDiffAt ℝ ∞ (fderiv ℝ φ) p :=
        (hφ.contDiffAt (φ.open_source.mem_nhds (hrO hp).1)).fderiv_right le_rfl
      have h2 : ContDiffAt ℝ ∞ H p := ContDiffAt.comp
        (g := fun x : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) => x.1.bilinearComp x.2 x.2)
        (f := fun p => (B, fderiv ℝ φ p)) p Manifold.contDiff_bilinearComp_self.contDiffAt
        (contDiffAt_const.prodMk h1)
      have : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] ℝ) := @NormedSpace.toIsBoundedSMul ℝ _ _
        ContinuousLinearMap.toSeminormedAddCommGroup ContinuousLinearMap.toNormedSpace
      exact ((contDiffAt_const.sub ρ.contDiff.contDiffAt).smul hG.contDiffAt).add
        (ρ.contDiff.contDiffAt.smul h2)
    · refine hG.contDiffAt.congr_of_eventuallyEq ((h0 hp).mono fun x hx => ?_)
      exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by simp [hx]
  · rw [hH, hH, hs, hBs]
  · rw [hH]
    by_cases hp : p ∈ Metric.closedBall q r
    · obtain ⟨A, hA, -⟩ := exists_fderiv_eq_equiv hφ hφ' (hrO hp).1
      rw [hA.fderiv]
      have h1 := hB _ (A.map_ne_zero_iff.2 hv)
      obtain h2 | h2 := (ρ.nonneg (x := p)).eq_or_lt
      · simpa [← h2] using hpos p v hv
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ρ.le_one) (hpos p v hv).le)
          (mul_pos h2 h1)
    · simpa [(h0 hp).self_of_nhds] using hpos p v hv
  · filter_upwards [ρ.eventuallyEq_one] with p hp v w
    simp [hp, H]
  · exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by
      simp [(h0 fun h => hp (hrO h).2).self_of_nhds]

end Charts

/-- **Metrics that are flat in given charts** near finitely many points. -/
theorem exists_metric_of_charts {T : Set SpaceTime} (hT : T.Finite)
    (φ : SpaceTime → OpenPartialHomeomorph SpaceTime SpaceTime) (hp : ∀ q ∈ T, q ∈ (φ q).source)
    (hφ : ∀ q ∈ T, ContDiffOn ℝ ∞ (φ q) (φ q).source)
    (hφ' : ∀ q ∈ T, ContDiffOn ℝ ∞ (φ q).symm (φ q).target) :
    ∃ g : SpaceTimeMetric, ∀ q ∈ T, ∀ᶠ p in 𝓝 q, ∀ v w : SpaceTime, g.inner p v w =
      (fderiv ℝ (φ q) p v).1 * (fderiv ℝ (φ q) p w).1 +
        inner ℝ (fderiv ℝ (φ q) p v).2 (fderiv ℝ (φ q) p w).2 := by
  -- the flat scalar product
  let B : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.fst ℝ ℝ Space) (.fst ℝ ℝ Space) +
      ContinuousLinearMap.bilinearComp (show Space →L[ℝ] Space →L[ℝ] ℝ from innerSL ℝ)
        (.snd ℝ ℝ Space) (.snd ℝ ℝ Space)
  have hB (v w : SpaceTime) : B v w = v.1 * w.1 + inner ℝ v.2 w.2 := rfl
  have hBs (v w) : B v w = B w v := by rw [hB, hB, mul_comm, real_inner_comm]
  have hBp (v : SpaceTime) (hv : v ≠ 0) : 0 < B v v := by
    rw [hB]
    by_cases h : v.1 = 0
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
        (real_inner_self_pos.2 fun h' => hv (Prod.ext h h'))
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) real_inner_self_nonneg
  suffices h : ∃ G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ, ContDiff ℝ ∞ G ∧
      (∀ p v w, G p v w = G p w v) ∧ (∀ p v, v ≠ 0 → 0 < G p v v) ∧ ∀ q ∈ T, ∀ᶠ p in 𝓝 q,
        ∀ v w, G p v w = B (fderiv ℝ (φ q) p v) (fderiv ℝ (φ q) p w) by
    obtain ⟨G, hG, hs, hpos, h⟩ := h
    exact ⟨⟨G, hs, hpos, fun p => isVonNBounded_setOf_posDef_lt_one (G p) (hpos p),
      (contMDiff_bilinearFormSection_iff G).2 hG⟩, h⟩
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => B, contDiff_const, fun _ => hBs, fun _ => hBp, by simp⟩
  | @insert q T hq hT ih =>
    obtain ⟨G, hG, hs, hpos, h⟩ := ih (fun p h => hp p (.inr h)) (fun p h => hφ p (.inr h))
      fun p h => hφ' p (.inr h)
    obtain ⟨O, hO, hOc, hTO⟩ := exists_mem_nhds_isClosed_subset (hT.isClosed.compl_mem_nhds hq)
    obtain ⟨G', hG', hs', hpos', h1, h2⟩ := exists_form_eq_pullback (hφ q (.inl rfl))
      (hφ' q (.inl rfl)) hBs hBp hG hs hpos (hp q (.inl rfl)) hO
    refine ⟨G', hG', hs', hpos', ?_⟩
    rintro p (rfl | hp)
    · exact h1
    · filter_upwards [h p hp, hOc.compl_mem_nhds fun h => hTO h hp] with x hx hxO
      rwa [h2 x hxO]

end InstantonWeb
