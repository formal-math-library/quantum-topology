/-
Velocities cut off near injective points complete the range of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Velocities supported near one point

At an injective point of a strip, a velocity that is multiplied by a function with small support
in the time and the target gives a term with small support in the strip: the term of the velocity
times a non-negative function.  So when such velocities take enough values at the points of an
open set, finitely many of their terms complete a closed range of finite codimension.

## Main definitions and results

* `SeidelSmith.IsCutOffOf x₀ f Z₀ Z`: the velocity `Z` is `f Z₀`.
* `SeidelSmith.velocityTerm_eq`: the term of a velocity in a chart of the manifold.
* `SeidelSmith.exists_cutOff_velocityTerm`: the terms of cut off velocities.
* `SeidelSmith.exists_spanning_velocities`: finitely many of them complete the range.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.GLUB (flatPath flatDeriv fibreDeriv)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- At the times in `[0, 1]` the field `Z` is `Z₀` times the function `f` of the time and of the
coordinates of the chart at `x₀`, and it is zero outside this chart. -/
def IsCutOffOf (x₀ : X) (f : ℝ × (Fin d → ℂ) → ℝ) (Z₀ Z : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, (q ∈ (chartAt (Fin d → ℂ) x₀).source →
      flatPath Z s q = f (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ q) • flatPath Z₀ s q) ∧
    (q ∉ (chartAt (Fin d → ℂ) x₀).source → flatPath Z s q = 0)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {u : ℝ × ℝ → X}
  {ξ₀ : ℝ × ℝ → Fin d → ℂ}

/-- The term of a velocity in a chart of the manifold. -/
theorem velocityTerm_eq {Z : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {q : ℝ × ℝ} {x₀ : X}
    (hu : Φ (q, ξ₀ q) = u q) (hud : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u q)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, ξ₀ q))
    (hf : (fibreDeriv Φ (q, ξ₀ q)).IsInvertible) (hx : u q ∈ (chartAt (Fin d → ℂ) x₀).source) :
    velocityTerm Φ Z u ξ₀ q =
      ((fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ) (q, ξ₀ q)).comp
          (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))).inverse
        (coefficients Z x₀ (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (u q))
          (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (u q)) q (0, 1))) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) (u q) with hL
  have hx' : u q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source := by rwa [extChartAt_source]
  have hco : ∀ v : Fin d → ℂ, coefficients Z x₀ (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (u q)) (L v) =
      L (flatPath Z q.1 (u q) v) := fun v => by
    show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀)
        ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (u q)))
        (Z q.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (u q)))
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm
            (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (u q)) (L v))) = _
    rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).left_inv hx']
    exact congrArg (fun w => L (flatPath Z q.1 (u q) w))
      (ContinuousLinearMap.ext_iff.1 (mfderiv_extChartAt_symm_comp hx) v)
  have hder : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (u q)) q (0, 1) =
      L (flatDeriv u q (0, 1)) := by
    have h := mfderiv_comp (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ)) q
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hx) hud
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h ((0, 1) : ℝ × ℝ)
  have hgr : (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ) (q, ξ₀ q)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) = L.comp (fibreDeriv Φ (q, ξ₀ q)) :=
    ContinuousLinearMap.ext fun v => by
      rw [hL, ← hu]
      exact GLUB.fderiv_extChartAt_comp hΦ (hu ▸ hx) _
  have hLinv : L.IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (by rwa [extChartAt_source])
  rw [hgr, hder, hco]
  refine (hLinv.comp hf).bijective.1 ?_
  rw [(hLinv.comp hf).self_apply_inverse]
  simp only [velocityTerm, ContinuousLinearMap.comp_apply, hf.self_apply_inverse]

variable [T2Space X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X}

/-- **Cut off velocities.**  At an injective point of a strip the term of a velocity, with
coefficients that are continuous near the point, is continuous, and the terms of the velocity
times functions of small support are the term times functions of small support. -/
theorem exists_cutOff_velocityTerm (h : IsOpenStripSolution J u x y)
    (hΦ : ∀ q ∈ openStrip,
      ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ (q, ξ₀ q))
    (hf : ∀ q ∈ openStrip, (fibreDeriv Φ (q, ξ₀ q)).IsInvertible)
    (hu : ∀ q ∈ openStrip, Φ (q, ξ₀ q) = u q) (hξ : ContinuousOn ξ₀ openStrip) {z : ℝ × ℝ}
    (hz : z ∈ openStrip) (hzx : u z ≠ x) (hzy : u z ≠ y) (hinj : ∀ t, u (z.1, t) = u z → t = z.2)
    {Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hZ₀ : ∀ᶠ p in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)),
      ContinuousAt (coefficients Z₀ (u z)) p) :
    ContinuousAt (velocityTerm Φ Z₀ u ξ₀) z ∧ ∀ W ∈ 𝓝 z, ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)), f.rOut ≤ r →
        ∀ Z, IsCutOffOf (u z) f Z₀ Z → ∃ ρ : ℝ × ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧
          Continuous ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ W ∧
          Continuous (fun q => ρ q • velocityTerm Φ Z₀ u ξ₀ q) ∧
          ∀ q ∈ openStrip, ρ q • velocityTerm Φ Z₀ u ξ₀ q = velocityTerm Φ Z u ξ₀ q := by
  set x₀ := u z with hx₀
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hc
  set g : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := c ∘ Φ with hg
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    (fderiv ℝ g (q, ξ₀ q)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) with hG
  have hzs : u z ∈ c.source := mem_extChartAt_source _
  have hch := h.eventually_chart hz hzs
  set p₀ : ℝ × (Fin d → ℂ) := (z.1, c (u z)) with hp₀
  have hpair : ∀ᶠ q in 𝓝 z, ContinuousAt (fun q : ℝ × ℝ => (q.1, c (u q))) q :=
    hch.mono fun q hq => continuousAt_fst.prodMk hq.2.2.1.continuousAt
  -- the term is continuous near the point
  have hwc : ∀ᶠ q in 𝓝 z, ContinuousAt (velocityTerm Φ Z₀ u ξ₀) q := by
    filter_upwards [hch, eventually_eventually_nhds.2 hch, hpair,
      hpair.self_of_nhds.tendsto.eventually hZ₀] with q hq hq' hqc hqZ
    have hsrc : ∀ {q}, u q ∈ c.source → u q ∈ (chartAt (Fin d → ℂ) x₀).source := fun h => by
      rwa [hc, extChartAt_source] at h
    have hmd : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
        (q, ξ₀ q) := fun q hq => (hΦ q hq).mdifferentiableAt (by simp)
    have hinv : (G q).IsInvertible := (GLUB.chart_coefficients_eq (J := J) (hmd q hq.1)
      (by rw [hu q hq.1]; exact hsrc hq.2.1) (hf q hq.1)).1
    have hgq : ContDiffAt ℝ ∞ g (q, ξ₀ q) := by
      refine ((contMDiffAt_extChartAt' ?_).comp _ (hΦ q hq.1)).contDiffAt
      rw [hu q hq.1]
      exact hsrc hq.2.1
    have h1 : ContinuousAt (fderiv ℝ g) (q, ξ₀ q) :=
      ((hgq.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt
    have h2 : ContinuousAt G q :=
      (h1.comp (f := fun q => (q, ξ₀ q)) (continuousAt_id.prodMk
        (hξ.continuousAt (isOpen_openStrip.mem_nhds hq.1)))).clm_comp continuousAt_const
    have h3 : ContinuousAt (fun q => (G q).inverse) q :=
      ContinuousAt.comp (g := ContinuousLinearMap.inverse)
        (hinv.contDiffAt_map_inverse (n := (0 : WithTop ℕ∞))).continuousAt h2
    have h4 : ContinuousAt (fun q : ℝ × ℝ => coefficients Z₀ x₀ (q.1, c (u q))) q :=
      hqZ.comp (f := fun q : ℝ × ℝ => (q.1, c (u q))) hqc
    refine (h3.clm_apply (h4.clm_apply
      (((hq.2.2.1.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt.clm_apply (continuousAt_const (y := ((0, 1) : ℝ × ℝ)))))).congr ?_
    filter_upwards [hq'] with q' hq'
    exact (velocityTerm_eq (hu q' hq'.1)
      ((h.smooth.contMDiffAt (isOpen_openStrip.mem_nhds hq'.1)).mdifferentiableAt (by simp))
      (hmd q' hq'.1) (hf q' hq'.1) (hsrc hq'.2.1)).symm
  refine ⟨hwc.self_of_nhds, fun W hW => ?_⟩
  -- a compact neighbourhood of the point
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_openStrip.eventually_mem hz).and
      ((Filter.eventually_mem_set.2 hW).and (hch.and (hwc.and hpair))))
  let χ : ContDiffBump z := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  obtain ⟨O, hO, hOs⟩ := h.exists_nhds_preimage_subset hz hzx hzy hinj
    (closedBall_mem_nhds z χ.rIn_pos)
  have hg' : ContinuousAt (fun q : ℝ × (Fin d → ℂ) => (q.1, c.symm q.2)) p₀ :=
    continuous_fst.continuousAt.prodMk
      ((continuousAt_extChartAt_symm x₀).comp' (f := Prod.snd (α := ℝ)) (x := p₀)
        continuous_snd.continuousAt)
  have hpre : (fun q : ℝ × (Fin d → ℂ) => (q.1, c.symm q.2)) ⁻¹' O ∈ 𝓝 p₀ := by
    refine hg' ?_
    show O ∈ 𝓝 (z.1, c.symm (c (u z)))
    rwa [c.left_inv hzs]
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 hpre
  refine ⟨r, hr, fun f hfr Z hZ => ?_⟩
  set w := velocityTerm Φ Z₀ u ξ₀ with hw
  have hfO : ∀ q ∈ openStrip, u q ∈ c.source → f (q.1, c (u q)) ≠ 0 → q ∈ closedBall z χ.rIn := by
    intro q hq hqs hne
    refine hOs q hq ?_
    have h1 := hrsub (closedBall_subset_closedBall hfr (by
      rw [← f.tsupport_eq]
      exact subset_tsupport f hne))
    rwa [mem_preimage, c.left_inv hqs] at h1
  have hterm : ∀ q ∈ openStrip, u q ∈ c.source →
      velocityTerm Φ Z u ξ₀ q = f (q.1, c (u q)) • w q := fun q hq hqs => by
    have h1 := (hZ q.1 (Ioo_subset_Icc_self hq.1) (u q)).1 (by rwa [← extChartAt_source 𝓘(ℝ, _)])
    simp only [hw, velocityTerm, h1, smul_apply, map_smul]
    rfl
  have hterm0 : ∀ q ∈ openStrip, u q ∉ c.source → velocityTerm Φ Z u ξ₀ q = 0 := fun q hq hqs => by
    have h1 := (hZ q.1 (Ioo_subset_Icc_self hq.1) (u q)).2 (by rwa [← extChartAt_source 𝓘(ℝ, _)])
    simp [velocityTerm, h1]
  set ρ : ℝ × ℝ → ℝ := fun q => χ q * f (q.1, c (u q)) with hρ
  have hout : ∀ q, q ∉ ball z δ → χ q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      rw [χ.tsupport_eq] at h'
      exact hq (closedBall_subset_ball (half_lt_self hδ) h')
  have hsub : closedBall z χ.rIn ⊆ ball z δ :=
    closedBall_subset_ball (by linarith [show χ.rIn = δ / 3 from rfl])
  have hext : ∀ {F : Type} [NormedAddCommGroup F] {g : ℝ × ℝ → F},
      (∀ q ∈ ball z δ, ContinuousAt g q) → (∀ q, ρ q = 0 → g q = 0) → Continuous g := by
    refine fun {F} _ {g} hg h0 => continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q ∈ ball z δ
    · exact hg q hq
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      have hq' : q ∉ tsupport (χ : ℝ × ℝ → ℝ) := by
        rw [χ.tsupport_eq]
        exact fun h' => hq (closedBall_subset_ball (half_lt_self hδ) h')
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq'] with q hq
      exact (h0 q (by simp [hρ, hq])).symm
  have hρc : ∀ q ∈ ball z δ, ContinuousAt ρ q := fun q hq =>
    χ.continuous.continuousAt.mul (ContinuousAt.comp (g := f) f.continuous.continuousAt
      (hδs q hq).2.2.2.2)
  refine ⟨ρ, fun q => mul_nonneg χ.nonneg f.nonneg, ?_, hext hρc fun q hq => hq,
    χ.hasCompactSupport.mul_right, ?_, hext (fun q hq => (hρc q hq).smul (hδs q hq).2.2.2.1)
      fun q hq => by rw [hq, zero_smul], fun q hq => ?_⟩
  · simp only [hρ, ← hp₀, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
      f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le), one_mul, zero_lt_one]
  · refine (tsupport_mul_subset_left).trans ?_
    rw [χ.tsupport_eq]
    exact fun q hq => (hδs q (closedBall_subset_ball (half_lt_self hδ) hq)).2.1
  · by_cases hqs : u q ∈ c.source
    · rw [hterm q hq hqs]
      by_cases hq' : q ∈ closedBall z χ.rIn
      · rw [hρ]
        simp only [χ.one_of_mem_closedBall hq', one_mul]
      · have h0 : f (q.1, c (u q)) = 0 := by
          by_contra hne
          exact hq' (hfO q hq hqs hne)
        simp [hρ, h0]
    · rw [hterm0 q hq hqs]
      have hqb : q ∉ ball z δ := fun hqb => hqs (hδs q hqb).2.2.1.2.1
      simp [hρ, hout q hqb]

/-- **Spanning velocities.**  Let cut off velocities of a family take the values `P z` at the
injective points `z` of an open set, and values in `P q` at all points `q`.  When a functional that
kills a closed subspace of finite codimension, and terms of these values with small supports,
vanishes, the terms of finitely many velocities of the family complete the subspace. -/
theorem exists_spanning_velocities (h : IsOpenStripSolution J u x y)
    (hΦ : ∀ q ∈ openStrip,
      ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ (q, ξ₀ q))
    (hf : ∀ q ∈ openStrip, (fibreDeriv Φ (q, ξ₀ q)).IsInvertible)
    (hu : ∀ q ∈ openStrip, Φ (q, ξ₀ q) = u q) (hξ : ContinuousOn ξ₀ openStrip) {U : Set (ℝ × ℝ)}
    (hU : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, u z ≠ x ∧ u z ≠ y ∧ ∀ t, u (z.1, t) = u z → t = z.2) {Y : Type*}
    (Z : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {P : ℝ × ℝ → Set (Fin d → ℂ)}
    (hZ : ∀ z ∈ U, ∀ v ∈ P z, ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ p in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)),
        ContinuousAt (coefficients Z₀ (u z)) p) ∧ velocityTerm Φ Z₀ u ξ₀ z = v ∧
      (∀ q ∈ openStrip, velocityTerm Φ Z₀ u ξ₀ q ∈ P q) ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)), f.rOut ≤ r →
        ∃ y, IsCutOffOf (u z) f Z₀ (Z y))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : Submodule ℝ (Lp (Fin d → ℂ) p (volume.restrict strip))}
    (hR : IsClosed (R : Set (Lp (Fin d → ℂ) p (volume.restrict strip)))) (hfin : R.CoFG)
    (hcok : ∀ l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ, (∀ g ∈ R, l g = 0) →
      (∀ z ∈ U, ∀ v ∈ P z, ∃ w : ℝ × ℝ → Fin d → ℂ, ContinuousAt w z ∧ w z = v ∧
        (∀ q ∈ openStrip, w q ∈ P q) ∧ ∀ W ∈ 𝓝 z, ∃ ρ : ℝ × ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧
          Continuous ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ W ∧ Continuous (fun q => ρ q • w q) ∧
          ∀ hm : MemLp (fun q => ρ q • w q) p (volume.restrict strip), l (hm.toLp _) = 0) →
      l = 0) :
    ∃ (m : ℕ) (y : Fin m → Y)
      (hm : ∀ i, MemLp (velocityTerm Φ (Z (y i)) u ξ₀) p (volume.restrict strip)),
      ∀ η, ∃ g ∈ R, ∃ c : Fin m → ℝ, g + ∑ i, c i • (hm i).toLp _ = η := by
  let ι := {y : Y // MemLp (velocityTerm Φ (Z y) u ξ₀) p (volume.restrict strip)}
  suffices key : ∀ l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ, (∀ g ∈ R, l g = 0) →
      (∀ y : ι, l (y.2.toLp _) = 0) → l = 0 by
    obtain ⟨m, i, hi⟩ := exists_finite_augmentation hR hfin (fun y : ι => y.2.toLp _) key
    exact ⟨m, fun k => (i k).1, fun k => (i k).2, hi⟩
  refine fun l hl hlY => hcok l hl fun z hz v hv => ?_
  obtain ⟨Z₀, hZ₀, hv, hP, r₀, hr₀, hcut⟩ := hZ z hz v hv
  obtain ⟨hzx, hzy, hzinj⟩ := hinj z hz
  obtain ⟨hc, hsmall⟩ :=
    exists_cutOff_velocityTerm h hΦ hf hu hξ (hU hz) hzx hzy hzinj hZ₀
  refine ⟨_, hc, hv, hP, fun W hW => ?_⟩
  obtain ⟨r, hr, hr'⟩ := hsmall W hW
  have hmin : 0 < min r r₀ := lt_min hr hr₀
  let f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)) :=
    ⟨min r r₀ / 2, min r r₀, half_pos hmin, half_lt_self hmin⟩
  obtain ⟨y, hy⟩ := hcut f (min_le_right _ _)
  obtain ⟨ρ, hρ, hρz, hρc, hcs, hts, hcρ, heq⟩ := hr' f (min_le_left _ _) _ hy
  refine ⟨ρ, hρ, hρz, hρc, hcs, hts, hcρ, fun hm => ?_⟩
  have hae : (fun q => ρ q • velocityTerm Φ Z₀ u ξ₀ q) =ᵐ[volume.restrict strip]
      velocityTerm Φ (Z y) u ξ₀ := by
    filter_upwards [TR.ae_mem_openStrip] with q hq using heq q hq
  rw [MemLp.toLp_congr hm (hm.ae_eq hae) hae]
  exact hlY ⟨y, hm.ae_eq hae⟩

end SeidelSmith
