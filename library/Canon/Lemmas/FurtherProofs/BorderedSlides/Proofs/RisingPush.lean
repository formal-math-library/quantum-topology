/-
Fingers made by isotopies that move all points upwards.
-/
import Canon.Bridge.Proofs.Sutured.Nice.FingerLines
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareShear
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Rising pushes

In the chart of a finger the beta line is pushed onto the graph of the finger along the vertical
lines.  The isotopy can be chosen so that no point of the chart goes down.

## Main definitions

* `FurtherProofs.BorderedSlides.IsRise`: the end of such an isotopy.

## Main results

* `FurtherProofs.BorderedSlides.exists_rise`: such an isotopy.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold (IsSupportedFamily)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- A motion of the line upwards that carries the origin to each height up to `2`. -/
theorem exists_lineRise : ∃ θ : ℝ → ℝ → ℝ, IsSupportedFamily univ θ ∧
    (∀ s ∈ Icc (0 : ℝ) 2, θ s 0 = s) ∧ ∀ s, 0 ≤ s → ∀ y, y ≤ θ s y := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩
  obtain ⟨B, hB⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    ((f.contDiff (n := 1)).continuous_deriv le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c : ℝ := 6 * B + 1 with hc
  have hc0 : 0 < c := by linarith
  let σ : ℝ → ℝ := fun s => s * χ s
  have hσ3 : ∀ s, |σ s| ≤ 3 := fun s => by
    rcases le_or_gt 3 |s| with h | h
    · rw [show σ s = 0 from by
        simp only [σ, χ.zero_of_le_dist (x := s) (by simpa [χ] using h), mul_zero]]
      norm_num
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg s) χ.le_one).trans h.le
  let g : ℝ → ℝ → ℝ := fun s y => σ s * f (y / c)
  have hg : ContDiff ℝ ∞ (uncurry g) :=
    (contDiff_fst.mul (χ.contDiff.comp contDiff_fst)).mul
      (f.contDiff.comp (contDiff_snd.div_const c))
  refine ⟨fun s y => y + g s y, Manifold.isSupportedFamily_add hg (fun y => by simp [g, σ])
    (isCompact_Icc (a := -(2 * c)) (b := 2 * c)) (subset_univ _) (fun s y hy => ?_)
    (fun s y => ?_), fun s hs => ?_, fun s hs y => ?_⟩
  · have : f (y / c) = 0 := f.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hc0, le_div_iff₀ hc0]
      exact le_of_not_gt fun h => hy (abs_le.1 h.le))
    simp only [g, this, mul_zero]
  · have hd : HasDerivAt (g s) (σ s * (deriv f (y / c) * (1 / c))) y :=
      (((f.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp y
        ((hasDerivAt_id y).div_const c)).const_mul (σ s)
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← norm_deriv_eq_norm_fderiv, hd.deriv, norm_mul,
      norm_mul (deriv f _), Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / c)]
    have h1 : |σ s| * (‖deriv f (y / c)‖ * (1 / c)) ≤ 3 * (B * (1 / c)) := by
      gcongr
      exacts [hσ3 s, hB _]
    refine h1.trans ?_
    rw [mul_one_div, mul_div, div_le_iff₀ hc0]
    push_cast
    linarith
  · have h0 : f 0 = 1 := f.one_of_mem_closedBall (by simp [f])
    have h1 : χ s = 1 := χ.one_of_mem_closedBall (by simpa [χ, abs_of_nonneg hs.1] using hs.2)
    simp [g, σ, h0, h1]
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hs χ.nonneg) f.nonneg)

/-- The push of the plane that moves the line `y = 0` onto the graph of the finger, along the
vertical lines and upwards. -/
theorem exists_planeRise : ∃ Φ : ℝ → E2 → E2, IsSupportedFamily univ Φ ∧
    ∀ v, Φ 1 v 0 = v 0 ∧ v 1 ≤ Φ 1 v 1 ∧ (v 1 < 0 ↔ Φ 1 v 1 < fingerProfile (v 0)) ∧
      (0 < v 1 ↔ fingerProfile (v 0) < Φ 1 v 1) := by
  obtain ⟨θ, hθ, hθ0, hup⟩ := exists_lineRise
  have hp : ∀ x, fingerProfile x ∈ Icc (0 : ℝ) 2 := fun x =>
    ⟨(fingerProfile_mem_Icc x).1, fingerProfile_le_two x⟩
  obtain ⟨h1, h2, ⟨θ', h3, h4⟩, K, hK, -, hid⟩ := id hθ
  have h0 : ContDiff ℝ ∞ fun p : ℝ × E2 => p.2 0 :=
    (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).comp contDiff_snd
  have hs : ∀ g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry g) →
      ContDiff ℝ ∞ fun p : ℝ × E2 => (!₂[p.2 0, g (p.1 * fingerProfile (p.2 0)) (p.2 1)] : E2) := by
    refine fun g hg => (contDiff_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · simpa using h0
    · exact hg.comp ((contDiff_fst.mul (contDiff_fingerProfile.comp h0)).prodMk
        ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp contDiff_snd))
  have hmono : ∀ x, StrictMono (θ (1 * fingerProfile x)) := fun x =>
    FloerAnalysis.Link.strictMono_supportedFamily hθ _
  have hθp : ∀ x, θ (1 * fingerProfile x) 0 = fingerProfile x := fun x => by
    rw [one_mul, hθ0 _ (hp x)]
  refine ⟨fun t v => !₂[v 0, θ (t * fingerProfile (v 0)) (v 1)],
    ⟨hs θ h1, fun v => ?_, ⟨fun t v => !₂[v 0, θ' (t * fingerProfile (v 0)) (v 1)], hs θ' h3,
      fun t v => ⟨?_, ?_⟩⟩, (fun p : ℝ × ℝ => !₂[p.1, p.2]) '' (Icc (-2) 2 ×ˢ K),
      (isCompact_Icc.prod hK).image (by fun_prop), subset_univ _, fun t v hv => ?_⟩,
    fun v => ⟨rfl, ?_, ?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [h2]
  · ext i; fin_cases i <;> simp [(h4 _ _).1]
  · ext i; fin_cases i <;> simp [(h4 _ _).2]
  · have : θ (t * fingerProfile (v 0)) (v 1) = v 1 := by
      by_cases hv0 : v 0 ∈ Icc (-2 : ℝ) 2
      · exact hid _ _ fun h => hv ⟨(v 0, v 1), ⟨hv0, h⟩, by ext i; fin_cases i <;> rfl⟩
      · rw [fingerProfile_eq_zero (by
          by_contra! h
          exact hv0 ⟨by nlinarith, by nlinarith⟩), mul_zero, h2]
    ext i; fin_cases i <;> simp [this]
  · exact hup _ (by simpa using (hp (v 0)).1) _
  · conv_rhs => rw [← hθp]
    exact (hmono _).lt_iff_lt.symm
  · conv_rhs => rw [← hθp]
    exact (hmono _).lt_iff_lt.symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- A map that makes the finger of a chart and moves no point of the chart down. -/
structure IsRise (c : H.FingerChart o) (φ : S → S) : Prop where
  /-- The points off the chart are fixed. -/
  apply_of_notMem : ∀ z ∉ c.chart.source, φ z = z
  /-- The chart is kept. -/
  mem_source : ∀ z ∈ c.chart.source, φ z ∈ c.chart.source
  /-- No point goes down. -/
  le : ∀ z ∈ c.chart.source, c.chart z 1 ≤ c.chart (φ z) 1
  /-- The points below the beta line are those that go below the finger. -/
  neg_iff : ∀ z ∈ c.chart.source,
    c.chart z 1 < 0 ↔ c.chart (φ z) 1 < fingerProfile (c.chart (φ z) 0)
  /-- The points above the beta line are those that go above the finger. -/
  pos_iff : ∀ z ∈ c.chart.source,
    0 < c.chart z 1 ↔ fingerProfile (c.chart (φ z) 0) < c.chart (φ z) 1

/-- The points of the chart come from there. -/
theorem IsRise.mem_source_iff {c : H.FingerChart o} {φ : S → S} (h : IsRise c φ)
    {z : S} : φ z ∈ c.chart.source ↔ z ∈ c.chart.source :=
  ⟨fun hz => by_contra fun hn => hn (h.apply_of_notMem z hn ▸ hz), h.mem_source z⟩

/-- The beta curves go onto the finger. -/
theorem IsRise.mem_image_iff {c : H.FingerChart o} {φ : S → S} (h : IsRise c φ)
    (hφ : Bijective φ) {z : S} (hz : z ∈ c.chart.source) :
    z ∈ φ '' H.betaUnion ↔ c.chart z 1 = fingerProfile (c.chart z 0) := by
  obtain ⟨y, rfl⟩ := hφ.2 z
  have hy := h.mem_source_iff.1 hz
  rw [hφ.1.mem_set_image, c.beta_iff y hy, le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt,
    ← not_lt, ← not_lt, h.neg_iff y hy, h.pos_iff y hy]

/-- **A rising push**: the finger of a chart is made by an isotopy that moves no point down. -/
theorem exists_rise [T2Space S] (c : H.FingerChart o) :
    ∃ (Φ : ℝ → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (K : Set S), IsCompact K ∧ K ⊆ c.chart.source ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => Φ p.1 p.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ t z, z ∉ K → Φ t z = z) ∧ IsRise c (Φ 1) := by
  obtain ⟨g, hg, hg1⟩ := exists_planeRise
  obtain ⟨hgs, hg0, -, C, hC, -, hgC⟩ := id hg
  have hψs : ContMDiff (𝓡 2) (𝓡 2) ∞ c.chart.symm := by
    rw [← contMDiffOn_univ, ← c.target_eq]
    exact contMDiffOn_symm_of_mem_maximalAtlas c.isPositive.1
  obtain ⟨Φ, hΦ, hin, hid, hout⟩ := Canon.exists_diffeomorph_extend (P := ℝ) (I := 𝓡 2) (J := 𝓡 2)
    (F := S) (M := E2) c.isOpenEmbedding_symm hψs
    (fun v => ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (show IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.chart.symm v from
        ⟨{ c.chart.symm.toPartialEquiv with
            open_source := c.chart.open_target
            open_target := c.chart.open_source
            contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas c.isPositive.1
            contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas c.isPositive.1 },
          c.mem_target v, fun _ _ => rfl⟩) (by simp))).bijective) (g := g)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hgs.contMDiff)
    hg.bijective (fun t v => by rw [mfderiv_eq_fderiv]; exact hg.bijective_fderiv t v) hC hgC
  have hsub : c.chart.symm '' C ⊆ c.chart.source := by
    rintro _ ⟨v, -, rfl⟩
    exact c.symm_mem_source v
  have hch : ∀ z ∈ c.chart.source, Φ 1 z = c.chart.symm (g 1 (c.chart z)) := fun z hz => by
    rw [← hin, c.chart.left_inv hz]
  refine ⟨Φ, c.chart.symm '' C, hC.image c.continuous_symm, hsub, hΦ,
    hid 0 (funext hg0), hout, fun z hz => hout 1 z fun h => hz (hsub h), fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  all_goals rw [hch z hz]
  · exact c.symm_mem_source _
  all_goals
    obtain ⟨h0, h1, h2, h3⟩ := hg1 (c.chart z)
    rw [c.apply_symm]
  exacts [h1, h0.symm ▸ h2, h0.symm ▸ h3]

end FurtherProofs.BorderedSlides
