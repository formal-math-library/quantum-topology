/-
Lemmas only: selected generators along the small translates of upper circles with a witness.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.BandModel
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.SameCircles

/-!
# Selected generators along small translates

Upper circles with a witness have band models at all small translates by the sine, with either
phase.  So for all small translates some shift of the crossings into given neighbourhoods makes
corresponding closed sets of generators partners in both directions.

## Main results

* `FarFloer.Sutured.eventually_hasSelectedPartners_translate`: the small translates.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve waveGraph)
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Sutured

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **Selected generators along small translates.**  For all small translates of upper circles
with a witness some shift of the crossings into given neighbourhoods moves every generator to
one of the translate and makes corresponding closed sets partners in both directions. -/
theorem eventually_hasSelectedPartners_translate (hmaps : HasHatTranslateMaps D)
    (hc : IsDiagramFamily D (bandCurve G 0))
    (hx : CurveFamily.Crosses D.lower (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower)
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ (hc' : IsDiagramFamily D (bandCurve G (c, 0)))
      (hx' : CurveFamily.Crosses D.lower (bandCurve G (c, 0))), ∃ T : D.Surface → D.Surface,
      (∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), T p ∈ U p) ∧
      (∀ x : (withCircles (isDiagramFamily_lower D) hc hx).Generator,
        ∃ v : (withCircles (isDiagramFamily_lower D) hc' hx').Generator,
          Signs.IsTranslateBy D.lower T x.1 v.1) ∧
      ∀ (S : Set (withCircles (isDiagramFamily_lower D) hc hx).Generator)
        (S' : Set (withCircles (isDiagramFamily_lower D) hc' hx').Generator),
        IsClassClosed S → IsClassClosed S' →
        (∀ x v, Signs.IsTranslateBy D.lower T x.1 v.1 → (x ∈ S ↔ v ∈ S')) →
          HasSelectedPartners (withCircles (isDiagramFamily_lower D) hc hx)
              (withCircles (isDiagramFamily_lower D) hc' hx') S S' ∧
            HasSelectedPartners (withCircles (isDiagramFamily_lower D) hc' hx')
              (withCircles (isDiagramFamily_lower D) hc hx) S' S := by
  have hG' : IsBandFamily (range D.w ∪ ((∅ : Finset D.Surface) : Set D.Surface) ∪ Q) G := by
    rwa [Finset.coe_empty, union_empty]
  have hc₀ : ∀ i, range (bandCurve G 0 i) = range fun t => G i (t, 0) := hG.range_bandCurve_zero
  have hA₀ : (withCircles (isDiagramFamily_lower D) hc hx).IsAdmissible :=
    isAdmissible_withCircles _ _ hx hwit
  -- the translates by the sine with a phase
  have hphase : ∀ ψ : ℝ, (∀ t, Real.sin (t - ψ) = 0 → Real.sin t = 0) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (Y : Fin D.d → Circle → D.Surface) (hY : IsDiagramFamily D Y)
        (hxY : CurveFamily.Crosses D.lower Y),
        (∀ i, range (Y i) = range fun t => G i (t, η * Real.sin (t - ψ))) →
        ∃ T : D.Surface → D.Surface,
        (∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), T p ∈ U p) ∧
        (∀ x : (withCircles (isDiagramFamily_lower D) hc hx).Generator,
          ∃ v : (withCircles (isDiagramFamily_lower D) hY hxY).Generator,
            Signs.IsTranslateBy D.lower T x.1 v.1) ∧
        ∀ (S : Set (withCircles (isDiagramFamily_lower D) hc hx).Generator)
          (S' : Set (withCircles (isDiagramFamily_lower D) hY hxY).Generator),
          IsClassClosed S → IsClassClosed S' →
          (∀ x v, Signs.IsTranslateBy D.lower T x.1 v.1 → (x ∈ S ↔ v ∈ S')) →
            HasSelectedPartners (withCircles (isDiagramFamily_lower D) hc hx)
                (withCircles (isDiagramFamily_lower D) hY hxY) S S' ∧
              HasSelectedPartners (withCircles (isDiagramFamily_lower D) hY hxY)
                (withCircles (isDiagramFamily_lower D) hc hx) S' S := by
    intro ψ hψ
    obtain ⟨δ, r, φ, η₀, hη₀, hφ, h⟩ := exists_isBandModel_phase
      (z := ((∅ : Finset D.Surface) : Set D.Surface)) hc hx
      hQ hwit hG' hc₀ (ψ := ψ) fun i t ht => hoff i t (hψ t ht)
    set G' : Fin D.d → ℝ × ℝ → D.Surface := fun i p => G i (p.1 + δ, p.2) with hGdef
    have hshift : Surjective fun t : ℝ => t + δ := fun t => ⟨t - δ, sub_add_cancel t δ⟩
    have hM := h (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩
    have hcore : range ∘ bandCurve G' 0 = range ∘ bandCurve G 0 := funext fun i => by
      show range (bandCurve G' 0 i) = range (bandCurve G 0 i)
      rw [hM.bands.range_bandCurve_zero, hc₀ i]
      exact hshift.range_comp fun t => G i (t, 0)
    have hcirc : circleSet (bandCurve G' 0) = circleSet (bandCurve G 0) :=
      iUnion_congr fun i => congrFun hcore i
    filter_upwards [eventually_hasSelectedPartners_bandModel hmaps hη₀ h (U := U)
      (by rw [hcirc]; exact hU), Ioo_mem_nhdsGT hη₀] with η hpair hη Y hY hxY hYr
    obtain ⟨T, hTU, htot, hsel⟩ := hpair hη
    set M := h η hη
    set N := bandQuadruple M
    have hr₂ : range ∘ N.curve 3 = range ∘ Y := funext fun i => by
      show range (bandCurve G' (η * Real.cos φ, -(η * Real.sin φ)) i) = range (Y i)
      rw [M.bands.range_bandCurve, hYr i, ← hshift.range_comp fun t =>
        G i (t, η * Real.sin (t - ψ))]
      exact congrArg range (funext fun t => by
        simp only [G', comp_apply, FloerAnalysis.Isotopy.wave_phase]
        rw [show t + δ - ψ = t - φ by linarith])
    have hwY : IsCircleWitness (range D.w) Q D.lower Y := by
      obtain ⟨hd, F, F', hF, hF', hW⟩ := M.isCircleWitness 2
      have hset : circleSet Y = circleSet (N.curve 3) :=
        iUnion_congr fun i => (congrFun hr₂ i).symm
      exact ⟨by rw [hset]; exact hd, F, F', hF, hF'.trans (congrArg range hr₂), hW⟩
    have hAY : (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible :=
      isAdmissible_withCircles _ _ hxY hwY
    have hr₁ : range ∘ N.curve 1 = range ∘ bandCurve G 0 := hcore
    have ht₁ : torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) =
        torus (range ∘ D.lower) ∩ torus (range ∘ N.curve 1) := by rw [hr₁]
    have ht₃ : torus (range ∘ D.lower) ∩ torus (range ∘ Y) =
        torus (range ∘ D.lower) ∩ torus (range ∘ N.curve 3) := by rw [hr₂]
    refine ⟨T, by rwa [← hcirc], fun x => ?_, fun S S' hS hS' hcompat => ?_⟩
    · obtain ⟨v, hv⟩ := htot ((Equiv.setCongr ht₁) x)
      exact ⟨(Equiv.setCongr ht₃).symm v, hv⟩
    set S₁ : Set (N.pair 0 1 (by decide)).Generator := (Equiv.setCongr ht₁).symm ⁻¹' S
    set S₃ : Set (N.pair 0 3 (by decide)).Generator := (Equiv.setCongr ht₃).symm ⁻¹' S'
    have hs₁ : ∀ x x', x.1 = x'.1 → (x ∈ S ↔ x' ∈ S₁) := fun x x' hxx => by
      show x ∈ S ↔ (Equiv.setCongr ht₁).symm x' ∈ S
      rw [show (Equiv.setCongr ht₁).symm x' = x from Subtype.ext hxx.symm]
    have hs₃ : ∀ x x', x.1 = x'.1 → (x ∈ S' ↔ x' ∈ S₃) := fun x x' hxx => by
      show x ∈ S' ↔ (Equiv.setCongr ht₃).symm x' ∈ S'
      rw [show (Equiv.setCongr ht₃).symm x' = x from Subtype.ext hxx.symm]
    have hc₁ : IsClassClosed S₁ := isClassClosed_of_range_eq (hc' := M.isDiagramFamily 0)
      (hx' := M.crosses 0) hr₁ hS hs₁
    have hc₃ : IsClassClosed S₃ := isClassClosed_of_range_eq (hc' := M.isDiagramFamily 2)
      (hx' := M.crosses 2) hr₂ hS' hs₃
    obtain ⟨hfwd, hbwd⟩ := hsel S₁ S₃ hc₁ hc₃ fun x v hxv =>
      hcompat ((Equiv.setCongr ht₁).symm x) ((Equiv.setCongr ht₃).symm v) hxv
    have e₁ := hasSelectedPartners_of_range_eq (hc' := M.isDiagramFamily 0) (hx' := M.crosses 0)
      hr₁ hA₀ hS hs₁
    have e₁' := hasSelectedPartners_of_range_eq (hc := M.isDiagramFamily 0) (hx := M.crosses 0)
      (hc' := hc) (hx' := hx) hr₁.symm (M.isAdmissible_pair 0) hc₁
      fun x x' hxx => (hs₁ x' x hxx.symm).symm
    have e₃ := hasSelectedPartners_of_range_eq (hc' := M.isDiagramFamily 2) (hx' := M.crosses 2)
      hr₂ hAY hS' hs₃
    have e₃' := hasSelectedPartners_of_range_eq (hc := M.isDiagramFamily 2) (hx := M.crosses 2)
      (hc' := hY) (hx' := hxY) hr₂.symm (M.isAdmissible_pair 2) hc₃
      fun x x' hxx => (hs₃ x' x hxx.symm).symm
    exact ⟨(e₁.trans hfwd).trans e₃', (e₃.trans hbwd).trans e₁'⟩
  have hwave : ∀ c : ℝ, |c| < 1 → ∀ i,
      range (bandCurve G (c, 0) i) = range fun t => G i (t, c * Real.sin t) := fun c hc i => by
    rw [hG.range_bandCurve]
    exact congrArg range (funext fun t => by simp [FloerAnalysis.Isotopy.wave])
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 :=
    (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp)
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · have hneg : Tendsto (fun c : ℝ => -c) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left
        nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun c hc => mem_Ioi.2 (neg_pos.2 (mem_Iio.1 hc))⟩
    filter_upwards [hneg.eventually (hphase π fun t ht => by simpa [Real.sin_sub_pi] using ht),
      nhdsWithin_le_nhds hsmall] with c hc' hc1 hcY hxY
    refine hc' _ hcY hxY fun i => (hwave c hc1 i).trans (congrArg range (funext fun t => ?_))
    simp [Real.sin_sub_pi]
  · filter_upwards [hphase 0 fun t ht => by simpa using ht,
      nhdsWithin_le_nhds hsmall] with c hc' hc1 hcY hxY
    exact hc' _ hcY hxY fun i => (hwave c hc1 i).trans (congrArg range (funext fun t => by simp))

end FarFloer.Sutured

end
