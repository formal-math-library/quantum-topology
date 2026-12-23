/-
Lemmas only: small translates keep the groups of twisted systems.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.SameCircles
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.BandModel
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Biholomorphism

/-!
# Twisted groups along small translates

Upper circles with a witness have band models at all small translates by the sine, with either
phase.  So for all small translates some shift of the crossings into given neighbourhoods keeps the
groups of twisted systems, for the rules of degrees on the lower circles.

## Main results

* `FurtherNotions.SuturedTransfer.ShiftKeepsGroups.of_range_eq`: only the point sets of the circles
  count.
* `FurtherNotions.SuturedTransfer.eventually_shiftKeepsGroups_translate`: the small translates.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy FarFloer.Sutured
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Signs (IsTranslateBy)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {Λ : Type*}

/-- **The same circles** have the same twisted groups on sets of the same points. -/
theorem hasTwistedGroups_of_range_eq {a c c' : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hc : IsDiagramFamily D c} {hc' : IsDiagramFamily D c'}
    {hx : CurveFamily.Crosses a c} {hx' : CurveFamily.Crosses a c'} (h : range ∘ c' = range ∘ c)
    (hadm : (withCircles ha hc' hx').IsAdmissible)
    {S : Set (withCircles ha hc hx).Generator} {S' : Set (withCircles ha hc' hx').Generator}
    (hS' : IsClassClosed S') (hsame : ∀ x x', x.1 = x'.1 → (x ∈ S ↔ x' ∈ S'))
    {n : Λ → Fin D.d → ℤ} {H : Λ → ModuleCat.{0} ℤ}
    (hH : HasTwistedGroups (fun l => lowerRule (withCircles ha hc hx) (n l)) S H) :
    HasTwistedGroups (fun l => lowerRule (withCircles ha hc' hx') (n l)) S' H := by
  have hu : circleSet c' = circleSet c := iUnion_congr fun i => congrFun h i
  have hc := carriesSystems_of_biholomorph (E := withCircles ha hc' hx') (D := withCircles ha hc hx)
    (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) rfl (congrArg range h) (image_id _) hadm (U := S) hS'
    fun x y hxy => (hsame y x (Sym.coe_injective (hxy.trans (Multiset.map_id _)))).symm
  refine hH.of_carriesSystems (fun i => mem_range_self i) hc (fun l F ε => ?_)
    (fun l => isTotalOn_lowerRule _ _ _) fun l p => exists_isTwist_lowerRule _ _ _ p
  rintro ⟨v, hv, hε⟩
  exact ⟨v, fun i s hs => hv i s (by rwa [← hu] at hs), hε⟩

/-- **Only the point sets of the circles count** for the shifts that keep the twisted groups. -/
theorem ShiftKeepsGroups.of_range_eq {b b' c c' : Fin D.d → Circle → D.Surface}
    {T : D.Surface → D.Surface} {hb : IsDiagramFamily D b} {hb' : IsDiagramFamily D b'}
    {hc : IsDiagramFamily D c} {hc' : IsDiagramFamily D c'} {xb : CurveFamily.Crosses D.lower b}
    {xb' : CurveFamily.Crosses D.lower b'} {xc : CurveFamily.Crosses D.lower c}
    {xc' : CurveFamily.Crosses D.lower c'} (h : ShiftKeepsGroups Λ b c T)
    (hA : (withCircles (isDiagramFamily_lower D) hb xb).IsAdmissible)
    (hA' : (withCircles (isDiagramFamily_lower D) hb' xb').IsAdmissible)
    (hB : (withCircles (isDiagramFamily_lower D) hc xc).IsAdmissible)
    (hB' : (withCircles (isDiagramFamily_lower D) hc' xc').IsAdmissible)
    (e : range ∘ b' = range ∘ b) (e' : range ∘ c' = range ∘ c) : ShiftKeepsGroups Λ b' c' T := by
  intro _ _ _ _ S S' hS hS' hcompat n H
  have t₁ : torus (range ∘ D.lower) ∩ torus (range ∘ b') =
    torus (range ∘ D.lower) ∩ torus (range ∘ b) := by rw [e]
  have t₃ : torus (range ∘ D.lower) ∩ torus (range ∘ c') =
    torus (range ∘ D.lower) ∩ torus (range ∘ c) := by rw [e']
  let S₁ : Set (withCircles (isDiagramFamily_lower D) hb xb).Generator :=
    (Equiv.setCongr t₁).symm ⁻¹' S
  let S₃ : Set (withCircles (isDiagramFamily_lower D) hc xc).Generator :=
    (Equiv.setCongr t₃).symm ⁻¹' S'
  have hs₁ : ∀ x x', x.1 = x'.1 → (x ∈ S ↔ x' ∈ S₁) := fun x x' hxx => by
    show x ∈ S ↔ (Equiv.setCongr t₁).symm x' ∈ S
    rw [show (Equiv.setCongr t₁).symm x' = x from Subtype.ext hxx.symm]
  have hs₃ : ∀ x x', x.1 = x'.1 → (x ∈ S' ↔ x' ∈ S₃) := fun x x' hxx => by
    show x ∈ S' ↔ (Equiv.setCongr t₃).symm x' ∈ S'
    rw [show (Equiv.setCongr t₃).symm x' = x from Subtype.ext hxx.symm]
  have c₁ : IsClassClosed S₁ := isClassClosed_of_range_eq e.symm hS hs₁
  have c₃ : IsClassClosed S₃ := isClassClosed_of_range_eq e'.symm hS' hs₃
  have key := h hb xb hc xc S₁ S₃ c₁ c₃ (fun x v hxv =>
    hcompat ((Equiv.setCongr t₁).symm x) ((Equiv.setCongr t₃).symm v) hxv) n H
  exact ⟨fun hg => hasTwistedGroups_of_range_eq e' hB' hS'
      (fun x x' hxx => (hs₃ x' x hxx.symm).symm)
      (key.1 (hasTwistedGroups_of_range_eq e.symm hA c₁ hs₁ hg)),
    fun hg => hasTwistedGroups_of_range_eq e hA' hS (fun x x' hxx => (hs₁ x' x hxx.symm).symm)
      (key.2 (hasTwistedGroups_of_range_eq e'.symm hB c₃ hs₃ hg))⟩

/-- **Twisted groups along small translates.**  For all small translates of upper circles with a
witness some shift of the crossings into given neighbourhoods moves every generator to one of the
translate and keeps the twisted groups. -/
theorem eventually_shiftKeepsGroups_translate (Λ : Type*)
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
          IsTranslateBy D.lower T x.1 v.1) ∧
      ShiftKeepsGroups Λ (bandCurve G 0) (bandCurve G (c, 0)) T := by
  have hG' : IsBandFamily (range D.w ∪ ((∅ : Finset D.Surface) : Set D.Surface) ∪ Q) G := by
    rwa [Finset.coe_empty, union_empty]
  have hc₀ := hG.range_bandCurve_zero
  -- the translates by the sine with a phase
  have hphase : ∀ ψ : ℝ, (∀ t, Real.sin (t - ψ) = 0 → Real.sin t = 0) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (Y : Fin D.d → Circle → D.Surface) (hY : IsDiagramFamily D Y)
        (hxY : CurveFamily.Crosses D.lower Y),
        (∀ i, range (Y i) = range fun t => G i (t, η * Real.sin (t - ψ))) →
        ∃ T : D.Surface → D.Surface,
        (∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), T p ∈ U p) ∧
        (∀ x : (withCircles (isDiagramFamily_lower D) hc hx).Generator,
          ∃ v : (withCircles (isDiagramFamily_lower D) hY hxY).Generator,
            IsTranslateBy D.lower T x.1 v.1) ∧ ShiftKeepsGroups Λ (bandCurve G 0) Y T := by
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
    filter_upwards [eventually_shiftKeepsGroups_bandModel (Λ := Λ) hη₀ h (U := U)
      (by rw [hcirc]; exact hU), Ioo_mem_nhdsGT hη₀] with η hpair hη Y hY hxY hYr
    obtain ⟨T, hTU, htot, hkeeps⟩ := hpair hη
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
    have hr₁ : range ∘ N.curve 1 = range ∘ bandCurve G 0 := hcore
    have ht₁ : torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) =
        torus (range ∘ D.lower) ∩ torus (range ∘ N.curve 1) := by rw [hr₁]
    have ht₃ : torus (range ∘ D.lower) ∩ torus (range ∘ Y) =
        torus (range ∘ D.lower) ∩ torus (range ∘ N.curve 3) := by rw [hr₂]
    refine ⟨T, by rwa [← hcirc], fun x => ?_, hkeeps.of_range_eq (hb := M.isDiagramFamily 0)
      (hb' := hc) (xb := M.crosses 0) (xb' := hx) (hc := M.isDiagramFamily 2) (xc := M.crosses 2)
      (hc' := hY) (xc' := hxY) (M.isAdmissible_pair 0) (isAdmissible_withCircles _ _ hx hwit)
      (M.isAdmissible_pair 2) (isAdmissible_withCircles _ _ hxY hwY) hr₁.symm hr₂.symm⟩
    obtain ⟨v, hv⟩ := htot ((Equiv.setCongr ht₁) x)
    exact ⟨(Equiv.setCongr ht₃).symm v, hv⟩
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

end FurtherNotions.SuturedTransfer

end
