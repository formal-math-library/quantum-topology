/-
Spanning directions for paths whose linearised equation covers one with dense range.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fibred
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FormSpan

/-!
# Spanning directions in a fibration

When a path of almost complex structures covers a structure on the base of a fibration, and the
linearised equation of the base has dense range at a disc, velocities with values in the vertical
vectors complete the range of the linearised equation.

## Main results

* `SeidelSmith.IsStraightPair.hasSpanningDirections_of_isFibred`: vertical velocities that take
  every vertical value have spanning directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath lead)
open FloerAnalysis.GLUB (flatPath flatDeriv fibreDeriv)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Vertical velocities.**  Let the linearised equation at a disc cover an equation with dense
range, with the vectors in `V` as kernels.  Velocities with values in `V` that take every such value
at the injective points of an open set complete the range of the linearised equation. -/
theorem IsStraightPair.hasSpanningDirections_of_isFibred (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween Tα Tβ J x y u) {m : ℕ} {V : X → Set (Fin d → ℂ)}
    (hfib : ∀ r : StripRep d X,
      r.IsOver (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) →
      (∀ q ∈ strip, r.map q = diskExtension u (HeegaardFloer.stripPoint q)) →
      r.IsLinearization J → ∃ (Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ))
        (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)), IsFibred p (r.operator J) Q E ∧
          ∀ q ∈ strip, ∀ v, Q q v = 0 ↔ r.frame q v ∈ V (r.map q))
    {Y : Type*}
    {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm u z ≠ x ∧ stripForm u z ≠ y ∧
      ∀ t, stripForm u (z.1, t) = stripForm u z → t = z.2)
    (hvel : ∀ z ∈ U, ∀ w ∈ V (stripForm u z), ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        ContinuousAt (coefficients Z₀ (stripForm u z)) q) ∧ (∀ s q v, flatPath Z₀ s q v ∈ V q) ∧
      flatPath Z₀ z.1 (stripForm u z) (flatDeriv (stripForm u) z (0, 1)) = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        f.rOut ≤ r → ∃ y, IsCutOffOf (stripForm u z) f Z₀ (vel y J)) :
    HasSpanningDirections p Tα Tβ vel J x y u := by
  obtain ⟨Φ, Ψ, V', W, ρ, R, hΦ, ξ, hsec⟩ :=
    hT.exists_sectionChart hJ p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  have hs : IsOpenStripSolution J (stripForm u) x y :=
    IsOpenStripSolution.of_isHolomorphicDisk hJ.1 hu.isWhitneyDisk hu.isHolomorphicDisk
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := TR.contDiffOn_rep hΦ hsec hs.smooth
  have hV' : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V' := fun q hq =>
    hΦ.rep_mem_source hsec (TR.openStrip_subset_strip hq)
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (TR.openStrip_subset_strip hq)).symm
  have hinv : ∀ q ∈ openStrip, (fibreDeriv Φ (q, CR.rep ξ q)).IsInvertible := fun q hq =>
    hΦ.isInvertible _ (hV' q hq)
  have hfr := hfred x y u hu Φ Ψ V' W ρ R hΦ ξ hsec
  obtain ⟨hr, hlin⟩ := hT.linearisation_eq hJ hp hp' hu hΦ hsec
  obtain ⟨hm, hl⟩ := hT.isLinearization_section hJ hp hp' hu hΦ hsec
  set r := Transverse.chartRep Φ J (CR.rep ξ) with hrdef
  obtain ⟨Q, E, hQE, hQV⟩ := hfib r hr hm hl
  obtain ⟨hA, hB⟩ := Orientation.hasUniformDerivBounds_coefficients hr hJ.1
  have hsub := TR.openStrip_subset_strip
  have hmap : ∀ q ∈ openStrip, r.map q = stripForm u q := huq
  have hAc := (hA.1 ()).continuousOn
  have hBc := (hB.1 ()).continuousOn
  have hb : ∃ C, ∀ q ∈ strip, ‖lead r J q‖ ≤ C ∧ ‖r.potential q‖ ≤ C := by
    obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
    obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
    exact ⟨max CA CB, fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _),
      (hCB () q hq).trans (le_max_right _ _)⟩⟩
  have hD : ∀ ζ ∈ stripSections d, ∀ q ∈ openStrip, r.operator J ζ q =
      fderiv ℝ ζ q (1, 0) + lead r J q (fderiv ℝ ζ q (0, 1)) + r.potential q (ζ q) :=
    fun ζ _ q hq => by
      rw [Orientation.operator_eq_fieldOperator,
        Orientation.fieldOperator_apply _ _ _ (hsub hq),
        fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq) hsub)]
  obtain ⟨n, Y, hm, hspan⟩ := exists_spanning_velocities hs
    (fun q hq => hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV' q hq))) hinv huq
    hξ.continuousOn hUs hinj (fun y => vel y J) (P := fun q => {v | Q q v = 0})
    (fun z hz v hv => by
      have hmem := (hQV z (hsub (hUs hz)) v).1 hv
      rw [hmap z (hUs hz)] at hmem
      obtain ⟨Z₀, hc, hver, hw, hcut⟩ := hvel z hz _ hmem
      refine ⟨Z₀, hc, ?_, fun q hq => (hQV q (hsub hq) _).2 ?_, hcut⟩
      · rw [velocityTerm, hw]
        exact (hinv z (hUs hz)).inverse_apply_self v
      · rw [hmap q hq]
        exact ((hinv q hq).self_apply_inverse _).symm ▸ hver _ _ _)
    hfr.isClosed_range hfr.finite_coker fun l hl hpert => by
      rw [hlin] at hl
      refine hQE.eq_zero_of_cokernel hp.le hp' (((hA.1 ()).mono hsub).of_le (by simp))
        (fun q hq v => Orientation.lead_lead hr hJ.1 (hsub hq) v) (hBc.mono hsub) hD
        (fun f hf hc hts hm => ?_) (fun ζ hζ => ?_) ⟨U, hU, hUne, hUs, hpert⟩
      · obtain ⟨η, hη⟩ := TR.exists_testSection (p := p) hp' hf hc hts
        refine hl _ ⟨η, Lp.ext ?_⟩
        filter_upwards [TR.linOperator_ae_eq hAc hBc hb η, hη, hm.coeFn_toLp] with q h1 h2 h3
        rw [h3]
        exact h1.trans (by rw [h2])
      · have hmem := Orientation.fieldOperator_mem_targets hA hB ⟨ζ, hζ⟩
        rw [← Orientation.operator_eq_fieldOperator] at hmem
        exact ⟨Orientation.memLp_of_mem_stripTargets hp' hmem, hl _ ⟨_,
          Orientation.linOperator_sectionEmb hp' hAc hBc hb ⟨ζ, hζ⟩ ⟨_, hmem⟩
            fun q hq => (hD ζ hζ q hq).symm⟩⟩
  refine ⟨Φ, Ψ, V', W, ρ, R, hΦ, ξ, hsec, n, Y, hm, fun η => ?_⟩
  obtain ⟨g, ⟨ξ', hξ'⟩, c, hc⟩ := hspan η
  exact ⟨ξ', c, by rw [← hc, ← hξ']; rfl⟩

end SeidelSmith
