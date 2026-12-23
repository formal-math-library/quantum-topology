import Canon.Lemmas.FloerApplications.Based.CONT.Persistence
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.OrbitSigns
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.RegularPaths

/-!
# Signed counts of hat classes near a regular path

Let tamed paths tend to a path of the data that is regular for the hat complex and let them have
as many orbits as it in every counted class.  Then, at those of them with finitely many orbits in
a class, every system for all tamed paths counts the class with the same sign sum as at the
limit: finitely many classes have discs at the limit, and by the ratio of two systems one system
is enough for each of them.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.eventually_forall_finsum_diskSign_eq`: the signed
  counts agree eventually.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Metric Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer _root_.FarFloer.Based

variable {D : BasedDiagram} (A : Based.AnalyticData D)
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- Around a regular disc of index one there is a chart in which it is small, with linearisation
onto and a line as kernel. -/
theorem exists_smallChart (hJ₀ : A.IsPath J₀) {x y : D.Generator}
    {φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1
        y.1 φ)
    (hreg : FloerAnalysis.TR.IsRegularDisc 4 J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1
        y.1 u) :
    ∃ Φ Ψ V W ρ R r,
      FloerAnalysis.TR.IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus
          D) x.1 y.1 Φ Ψ V W ρ R ∧
        2 * r < ρ ∧ ∃ ξ : FloerAnalysis.TR.StripSections D.d 4,
          FloerAnalysis.TR.IsSectionOf Φ ρ ξ u ∧
          (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
          Function.Surjective
            (fderiv ℝ (Continuation.equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ) ∧
          Module.finrank ℝ
            (fderiv ℝ (Continuation.equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ).ker = 1 := by
  obtain ⟨hJc, hW, hφ, hhol⟩ := id hu
  obtain ⟨hsm, hends⟩ := Based.TR.hasSmoothDiscs A x y ⟨J₀, hJ₀⟩ u
    ((Based.TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hu).1
  obtain ⟨e, he, hye, hy0, heflat⟩ := Based.GLUA.exists_generatorChart A.toNearlySymmetricData hJ₀ y
  obtain ⟨T, hT, hTinj, hT₀, hT₁⟩ := GLUA.exists_rotation D.d
  obtain ⟨hy, hx⟩ := GLUA.stripForm_limits hW
  obtain ⟨G, U, R, hG, -⟩ := Based.GLUA.exists_discCoordinates_diagram A ⟨J₀, hJ₀⟩ x y
    (FloerAnalysis.TR.contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hW)
    (StripDisc.stripForm_mem_of_one hW) hy hx he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, h⟩ := hG.exists_sectionChart (p := (4 : ℝ≥0∞)) hW hsm hends x.2 y.2
    (Based.GLUA.isFlattened_upperTorus A.toNearlySymmetricData hJ₀)
    (Based.GLUA.isFlattened_lowerTorus A.toNearlySymmetricData hJ₀)
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := h (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hc, -, ξ, hξ, hb⟩ := h δ ⟨hδ, le_rfl⟩
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  obtain ⟨hs, -, hk⟩ := Based.GLUA.finrank_ker_linearisation_of_isRegularDisc (n := 1) (J :=
      ⟨J₀, hJ₀⟩)
    hp hp' (A.hasDiscIndex hp hp') (by exact_mod_cast hμ) hu hreg hc hξ
  have hL := isStraightJoining_const A.toNearlySymmetricData hJ₀ 0
  have hf := Continuation.isDecayingSection_rep hc hsm hends hξ
  have hlin := (Signs.linearisation_eq_repLinOperator hL hc hW hξ hf).trans
    (hL.fderiv_eq hp hp' hc hW hf hξ.2).symm
  refine ⟨Φ, Ψ, _, W, ρ, R₀ + 1, ρ / 4, hc, by linarith, ξ, hξ, hb, ?_, ?_⟩
  · rw [← hlin]
    exact hs
  · rw [← hlin]
    exact hk

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The signed counts agree eventually.**  Along tamed paths tending to a path that is regular
for the hat complex, with as many orbits in every counted class, eventually every system for all
tamed paths gives each counted class with finitely many orbits the sign sum of the limit. -/
theorem eventually_forall_finsum_diskSign_eq (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀)
    (hreg : D.IsHatRegular 4 J₀)
    (hJ : ∀ᶠ i in l,
      Orientation.IsTamedPath (Based.TR.lowerTorus D) (Based.TR.upperTorus D) (J i))
    (ht : Tendsto J l (𝓝 J₀))
    (hdiscs : ∀ᶠ i in l, ∀ (x y : D.Generator)
      (φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1),
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (Based.TR.lowerTorus D) (Based.TR.upperTorus
          D) x.1 y.1 φ,
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w x.1 y.1)
    (hcard : ∀ᶠ i in l, ∀ (x y : D.Generator)
      (φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (Based.TR.lowerTorus D)
            (Based.TR.upperTorus D)
          x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
          x.1 y.1 φ).ncard) :
    ∀ᶠ i in l, ∀ (o : CoherentOrientation
          {K | Orientation.IsTamedPath (Based.TR.lowerTorus D) (Based.TR.upperTorus D) K}
          (Based.TR.lowerTorus D) (Based.TR.upperTorus D)) (x y : D.Generator)
      (φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1),
      IsHatClass D x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
        x.1 y.1 φ).Finite →
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (Based.TR.lowerTorus
          D) (Based.TR.upperTorus D)
          x.1 y.1 φ, o.diskSign (x := x) (y := y) (J i) φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus
            D) (Based.TR.upperTorus D)
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J₀ φ O := by
  have : Finite D.Generator := D.finite_generator
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses hl hu
  obtain ⟨O⟩ := Orientation.nonempty_coherentOrientation hF
    (P := {K | Orientation.IsTamedPath (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
        K}) fun _ h => h
  suffices h : ∀ x y : D.Generator, ∀ᶠ i in l, ∀ φ ∈
      {φ : WhitneyClass (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 |
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
            x.1 y.1 φ).Nonempty},
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
        x.1 y.1 φ).Finite →
      ∑ᶠ P ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (Based.TR.lowerTorus
          D) (Based.TR.upperTorus D)
          x.1 y.1 φ, O.diskSign (x := x) (y := y) (J i) φ P =
        ∑ᶠ P ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus
            D) (Based.TR.upperTorus D)
          x.1 y.1 φ, O.diskSign (x := x) (y := y) J₀ φ P by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (h x), hcard] with i hi hic
    intro o x y φ hφ hfin
    obtain ⟨hfree, hμ⟩ := isHatClass_iff_avoids.1 hφ
    by_cases hne : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (Based.TR.lowerTorus D)
        (Based.TR.upperTorus D) x.1 y.1 φ).Nonempty
    · obtain ⟨ε, hε⟩ := Signs.exists_diskSign_eq_unit_mul
        (Orientation.hasFlatCharts_tori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          hl hu) hF O o φ
      simp only [hε]
      rw [← mul_finsum_mem, ← mul_finsum_mem, hi x y φ ⟨hfree, hμ, hne⟩ hfin]
    · rw [not_nonempty_iff_eq_empty] at hne
      have h0 := hic x y φ hfree hμ
      rw [hne, ncard_empty, ncard_eq_zero hfin] at h0
      rw [h0, hne, finsum_mem_empty, finsum_mem_empty]
  refine fun x y => (eventually_all_finite (A.finite_classes_of_isPath hJ₀ hD x y 1)).2
    fun φ hφ => ?_
  obtain ⟨hfree, hμ, -⟩ := hφ
  refine eventually_inf_principal.1 (Signs.eventually_finsum_diskSign_eq (l := l ⊓ 𝓟 {i |
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (Based.TR.lowerTorus D) (Based.TR.upperTorus D)
        x.1 y.1 φ).Finite}) (x := x) (y := y) (φ := φ) O hF
    (fun _ hz => Based.TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ₀ hz)
    (fun _ hz => Based.TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ₀ hz)
    (fun u hu => (Based.TR.eventually_class_eq hu).mono fun v hv hv' _ => hv hv')
    (isTamedPath_of_isPath hJ₀) (hJ.filter_mono inf_le_left) (ht.mono_left inf_le_left)
    (fun w hw => Based.TR.hasSmoothDiscs A x y ⟨J₀, hJ₀⟩ w
      ((Based.TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hw).1)
    ((hdiscs.filter_mono inf_le_left).mono fun i hi => hi x y φ) (fun u hu => ?_)
    (A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ₀ hreg hfree hμ) ?_)
  · have hne : ∃ z z', u z ≠ u z' := Based.CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (Based.TR.existsUnique_isMaslovIndex φ).unique hν
          hμ) hu.2.choose hu.2.choose_spec.1
    exact ⟨hne, exists_smallChart A hJ₀ hμ hu
      (Based.Persistence.isRegularDisc_of_isHatRegular A (J₀ := ⟨J₀, hJ₀⟩) hreg hfree hu hne)⟩
  · exact eventually_inf_principal.2 (hcard.mono fun i hi hfin => ⟨hfin, hi x y φ hfree hμ⟩)

end FurtherProofs.DInvariant.FarFloer.Based

end
