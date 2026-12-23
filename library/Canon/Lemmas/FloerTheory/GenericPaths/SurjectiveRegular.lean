/-
A linearised equation that is onto between decaying sections is onto `L^p`.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# Discs cut out transversally on decaying sections are regular

A disc is cut out transversally when, in some frame along it, its linearised equation maps the
decaying sections real on the edges onto the decaying right-hand sides.  Changes of frame keep
these spaces, so the same holds in the frame of any chart along the disc.  There the equation is
Fredholm from `W^{1,p}` to `L^p`, so its range is closed, and it contains the dense set of
decaying right-hand sides: the disc is regular.  This is the converse of
`FloerAnalysis.Transverse.exists_transverse_stripRep`.

## Main results

* `FloerTheory.GenericPaths.isSmoothlyOver_of_isOver`: a representative has smooth limit frames.
* `FloerTheory.GenericPaths.surjective_of_targetEmb_mem_range`: a closed range containing the
  decaying right-hand sides is everything.
* `FloerTheory.GenericPaths.isRegularDisc_of_surjOn`: the regularity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis

noncomputable section

namespace FloerTheory.GenericPaths

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}

/-- The limit frames of a representative at its ends are smooth, so it lies smoothly over its
class. -/
theorem isSmoothlyOver_of_isOver {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y}
    (hr : r.IsOver φ) : r.IsSmoothlyOver φ :=
  ⟨hr, fun _ _ he => let ⟨l, _, _, hls, _, _, hfr, _⟩ := he; ⟨l, hls, hfr⟩⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A map to `L^p` with closed range that reaches all decaying right-hand sides is onto. -/
theorem surjective_of_targetEmb_mem_range (hp' : p ≠ ⊤)
    {L : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p Orientation.stripVolume}
    (hcl : IsClosed (range L))
    (h : ∀ g, Orientation.targetEmb hp' g ∈ range L) : Function.Surjective L :=
  fun G => hcl.closure_subset ((Orientation.denseRange_targetEmb hp' G :
    G ∈ closure (range (Orientation.targetEmb (d := d) (p := p) hp'))) |>
      closure_mono (range_subset_iff.2 h))

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Transversality on decaying sections gives regularity.**  If in some frame along a smooth
disc with exponential ends the linearised equation maps the decaying sections onto the decaying
right-hand sides, and in a chart along the disc it is Fredholm, then the disc is regular. -/
theorem isRegularDisc_of_surjOn (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tα Tβ x y u) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    {ξ : TR.StripSections d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hfred : (TR.linearisation Φ J ξ).IsFredholm) {r : StripRep d X}
    (hr : r.IsOver (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y))
    (hrm : ∀ q ∈ strip, r.map q = diskExtension u (HeegaardFloer.stripPoint q))
    (hl : r.IsLinearization J)
    (hs : SurjOn (r.operator J) (stripSections d) (stripTargets d)) :
    TR.IsRegularDisc p J Tα Tβ x y u := by
  have hzero := TR.stripMap_eq_zero_of_isSectionOf h (c := (0 : EuclideanSpace ℝ (Fin 0)))
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hJ.1 hu hξ
  refine ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hzero, ?_⟩
  have hlin := Transverse.linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  obtain ⟨ρ', hρ', hle⟩ := hξ.1
  obtain ⟨hb, -, -, -, -⟩ := Transverse.exists_bounds_section h hsm hends hξ
  set f := CR.rep ξ with hfdef
  have hf : ContDiffOn ℝ ∞ f strip := (hb.1 ()).of_le le_rfl
  have hfr : ∀ q ∈ strip, ‖f q‖ ≤ ρ' := fun q _ => hle q
  have hr0 : 0 ≤ ρ' := (norm_nonneg _).trans (hle 0)
  have hsmall : ∀ q ∈ strip, ‖f q‖ < ρ := fun q _ => (hle q).trans_lt hρ'
  -- the two representatives along the disc
  set r' := Transverse.chartRep Φ J f with hr'def
  have hr' := isSmoothlyOver_of_isOver (Transverse.isOver_chartRep hJ h hab hw hsm hends hξ)
  have hm : ∀ q ∈ strip, r'.map q = r.map (q.1, q.2 - 0) := fun q hq => by
    rw [sub_zero, Prod.mk.eta, hrm q hq, Transverse.diskExtension_stripPoint, hξ.2 q hq]
    rfl
  have hm' : ∀ q ∈ strip, r.map q = r'.map (q.1, q.2 - 0) := fun q hq => by
    simpa using (hm q hq).symm
  have heq : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ f q (1, 0) +
      GLUB.chartA Φ J (q, f q) (fderiv ℝ f q (0, 1)) + GLUB.chartB Φ J (q, f q) = 0 := fun q hq =>
    (TR.contDiffOn_rep_of_stripMap_eq_zero hp hp' hab ⟨mem_univ _, ρ', hρ', hle⟩ hzero).2 q hq.1
  have hl' : r'.IsLinearization J := Transverse.isLinearization_chartRep h hJ hf hsmall heq
  -- the coefficients in the chart
  set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => GLUB.chartA Φ J (q, f q) with hA
  set P := Transverse.chartPotential Φ J f with hP
  have hPb : HasUniformDerivBounds ⊤ (fun _ : Unit => P) strip :=
    Transverse.hasUniformDerivBounds_chartPotential h hJ hab hr0 hρ' hb hfr
  have hAb : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip :=
    Transverse.hasUniformDerivBounds_comp_section (R := R + 1) hr0 hρ'
      (Transverse.contDiffOn_chartPotential h hJ).1
      (fun s hs t ht v hv =>
        (hab.static_pos s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
      (fun s hs t ht v hv =>
        (hab.static_neg s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
      hb hfr
  obtain ⟨CA, -, hCA⟩ := hAb.exists_norm_le
  obtain ⟨CP, -, hCP⟩ := hPb.exists_norm_le
  refine surjective_of_targetEmb_mem_range hp' hfred.isClosed_range fun g => ?_
  -- the preimage of a decaying right-hand side
  obtain ⟨η, hη, hηg⟩ := hs (Orientation.reframe_mem_stripTargets hr'
    (isSmoothlyOver_of_isOver hr) hm' g.2 (ξ := (g : ℝ × ℝ → Fin d → ℂ)))
  have hζ := Orientation.reframe_mem_stripSections (isSmoothlyOver_of_isOver hr) hr' hm hη
  refine ⟨Orientation.sectionEmb hp' ⟨_, hζ⟩, ?_⟩
  rw [hlin]
  refine Orientation.linOperator_sectionEmb hp' (hAb.1 ()).continuousOn (hPb.1 ()).continuousOn
    ⟨max CA CP, fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _),
      (hCP () q hq).trans (le_max_right _ _)⟩⟩ ⟨_, hζ⟩ g fun q hq => ?_
  have hqs : q ∈ strip := Transverse.openStrip_subset_strip hq
  have hop := Orientation.operator_reframe (isSmoothlyOver_of_isOver hr) hr' hm hJ hl hl' hη q hqs
  have hinv := Orientation.reframe_reframe (r := r') (r' := r) (c := 0) hr'.1 hr g.2.1
  rw [neg_zero] at hinv
  rw [hηg, hinv, Transverse.operator_chartRep Φ J f _ hqs, fderivWithin_of_mem_nhds
    (mem_of_superset (Transverse.isOpen_openStrip.mem_nhds hq)
      Transverse.openStrip_subset_strip)] at hop
  exact hop

end FloerTheory.GenericPaths
