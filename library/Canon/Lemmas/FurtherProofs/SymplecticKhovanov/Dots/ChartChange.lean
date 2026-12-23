/-
The linearised equation at a disc in two chart families.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fibred

/-!
# The linearised equation in two chart families

A disc can be a section of several chart families.  The change between two of their frames carries
the linearised equation of the one family to that of the other, for all sections of class
`W^{1,p}`, and keeps the vectors along the disc.  So a condition on the solutions and on a vector at
a point of the strip does not depend on the family.

## Main results

* `SeidelSmith.potential_frameChange`: the terms of order zero of two linearisations.
* `SeidelSmith.IsStraightPair.exists_linearisation_change`: the change between two families.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {r r' : StripRep d X}

/-- **The terms of order zero.** The change of frame between two linearisations along one map
carries the one term of order zero to the other. -/
theorem potential_frameChange (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ) (hm : ∀ q ∈ strip, r'.map q = r.map q) (hl : r.IsLinearization J)
    (hl' : r'.IsLinearization J) {q : ℝ × ℝ} (hq : q ∈ openStrip) (v : Fin d → ℂ) :
    fderivWithin ℝ (frameChange r r' 0) strip q (1, 0) v +
        lead r' J q (fderivWithin ℝ (frameChange r r' 0) strip q (0, 1) v) +
        r'.potential q (frameChange r r' 0 q v) =
      frameChange r r' 0 q (r.potential q v) := by
  have hs := isSmoothlyOver_of_isOver hr
  have hs' := isSmoothlyOver_of_isOver hr'
  have hm0 : ∀ q ∈ strip, r'.map q = r.map (q.1, q.2 - 0) := fun q hq => by simpa using hm q hq
  have hqs := TR.openStrip_subset_strip hq
  have hu := uniqueDiffOn_strip q hqs
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_openStrip q hq
  let χ : ContDiffBump q := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  have hχ : tsupport (χ : ℝ × ℝ → ℝ) ⊆ openStrip := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hδ)).trans hsub
  have hξ : (fun y => χ y • v) ∈ stripSections d := mem_stripSections_of_tsupport
    (χ.contDiff.smul contDiff_const) χ.hasCompactSupport.smul_right
    ((tsupport_smul_subset_left _ _).trans hχ)
  have h := operator_reframe hs hs' hm0 hJ hl hl' hξ q hqs
  have h1 : (fun y => χ y • v) =ᶠ[𝓝 q] fun _ => v :=
    χ.eventuallyEq_one.mono fun y hy => by simp [hy]
  have h2 : r.reframe r' 0 (fun y => χ y • v) =ᶠ[𝓝 q] fun y => frameChange r r' 0 y v :=
    h1.mono fun y hy => by
      simp only [StripRep.reframe, frameChange, sub_zero, Prod.mk.eta,
        ContinuousLinearMap.comp_apply]
      exact congrArg (fun w => r'.coframe y (r.frame y w)) hy
  have hG := (hasBoundedDeriv_frameChange hs hs' hm0).1
  have hd := fderivWithin_clm_apply hu ((hG q hqs).differentiableWithinAt (by simp))
    (differentiableWithinAt_const v)
  rw [operator_eq_fieldOperator, operator_eq_fieldOperator, fieldOperator_apply _ _ _ hqs,
    (h2.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h2.self_of_nhds, h2.self_of_nhds, hd] at h
  have h3 : r.reframe r' 0 (fieldOperator (lead r J) r.potential fun y => χ y • v) q =
      frameChange r r' 0 q (r.potential q v) := by
    simp only [StripRep.reframe, frameChange, sub_zero, Prod.mk.eta,
      ContinuousLinearMap.comp_apply]
    rw [fieldOperator_apply _ _ _ hqs,
      (h1.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h1.self_of_nhds,
      show χ q • v = v from h1.self_of_nhds]
    simp
  rw [h3] at h
  simpa using h

namespace IsStraightPair

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}

/-- **The change between two chart families.** The linearised equations at one disc in two chart
families correspond under a map of the sections that keeps the vectors along the disc. -/
theorem exists_linearisation_change (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (h' : IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R')
    {ξ ξ' : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) (hξ' : IsSectionOf Φ' ρ' ξ' u) :
    ∃ (E : StripSections d p → StripSections d p)
      (M : Lp (Fin d → ℂ) p stripVolume → Lp (Fin d → ℂ) p stripVolume), Function.Surjective M ∧
      ∀ v, linearisation Φ' J ξ' (E v) = M (linearisation Φ J ξ v) ∧
        ∀ q ∈ strip, GLUB.fibreDeriv Φ' (q, CR.rep ξ' q) (CR.rep (E v) q) =
          GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q) := by
  obtain ⟨hr, hlin⟩ := hT.linearisation_eq hJ hp hp' hu h hξ
  obtain ⟨hr', hlin'⟩ := hT.linearisation_eq hJ hp hp' hu h' hξ'
  obtain ⟨hm, hl⟩ := hT.isLinearization_section hJ hp hp' hu h hξ
  obtain ⟨hm', hl'⟩ := hT.isLinearization_section hJ hp hp' hu h' hξ'
  set r := Transverse.chartRep Φ J (CR.rep ξ)
  set r' := Transverse.chartRep Φ' J (CR.rep ξ')
  have hrr : ∀ q ∈ strip, r'.map q = r.map q := fun q hq => (hm' q hq).trans (hm q hq).symm
  have hs := isSmoothlyOver_of_isOver hr
  have hs' := isSmoothlyOver_of_isOver hr'
  have hG := hasBoundedDeriv_frameChange hs hs' (c := 0) fun q hq => by simpa using hrr q hq
  have hG' := hasBoundedDeriv_frameChange hs' hs (c := 0) fun q hq => by
    simpa using (hrr q hq).symm
  set G := frameChange r r' 0
  have hbound : ∀ {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, HasBoundedDeriv L strip →
      ∃ C, ∀ q ∈ strip, ‖L q‖ ≤ C := fun {L} hL => (hL.2 0).imp fun C hC q hq => by
    simpa using hC q hq
  obtain ⟨P, hP, hPG⟩ := TR.exists_extension_strip hG.1
  obtain ⟨C₀, hC₀⟩ := hbound hG
  obtain ⟨C₁, hC₁⟩ := hG.2 1
  have hPb : ∀ q ∈ strip, ‖P q‖ ≤ max C₀ C₁ ∧ ‖fderiv ℝ P q‖ ≤ max C₀ C₁ := fun q hq => by
    have h1 := hC₁ q hq
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip q hq)] at h1
    rw [(hPG q hq).1, (hPG q hq).2]
    exact ⟨(hC₀ q hq).trans (le_max_left _ _), h1.trans (le_max_right _ _)⟩
  have hedge : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t, ∀ v ∈ CR.realSubspace d,
      P (j, t) v ∈ CR.realSubspace d := fun j hj t v hv => by
    have hq : (j, t) ∈ strip := ⟨by rcases hj with rfl | rfl <;> simp, mem_univ _⟩
    rw [(hPG _ hq).1]
    exact frameChange_mem_realVectors hr' hr hrr hq hj hv
  obtain ⟨hLc, hLb⟩ := CR.continuousOn_gaugeJet hP hPb
  have hmem := CR.gauge_mem (p := p) (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hP hPb (hedge 0 (.inl rfl)) (hedge 1 (.inr rfl))
  refine ⟨fun v => ⟨_, hmem v⟩, CR.coeffMap G, fun f => ⟨CR.coeffMap (frameChange r' r 0) f,
    Lp.ext ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · filter_upwards [CR.coeffMap_ae_eq hG.1.continuousOn (hbound hG)
        (CR.coeffMap (frameChange r' r 0) f),
      CR.coeffMap_ae_eq hG'.1.continuousOn (hbound hG') f, CR.ae_mem_strip] with q h₁ h₂ hq
    rw [h₁, h₂]
    exact frameChange_frameChange hr hr' hq (f q)
  · obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hr hJ.1
    obtain ⟨hA', hB'⟩ := hasUniformDerivBounds_coefficients hr' hJ.1
    have hAB : ∀ {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip →
        HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip →
          ∃ C, ∀ q ∈ strip, ‖A q‖ ≤ C ∧ ‖B q‖ ≤ C := fun hA hB => by
      obtain ⟨a, -, ha⟩ := hA.exists_norm_le
      obtain ⟨b, -, hb⟩ := hB.exists_norm_le
      exact ⟨max a b, fun q hq => ⟨(ha () q hq).trans (le_max_left _ _),
        (hb () q hq).trans (le_max_right _ _)⟩⟩
    rw [hlin, hlin']
    refine Lp.ext ?_
    filter_upwards [TR.linOperator_ae_eq (hA'.1 ()).continuousOn (hB'.1 ()).continuousOn
        (hAB hA' hB') (⟨_, hmem v⟩ : StripSections d p),
      CR.coeffMap_ae_eq hG.1.continuousOn (hbound hG) (TR.linOperator (lead r J) r.potential v),
      TR.linOperator_ae_eq (hA.1 ()).continuousOn (hB.1 ()).continuousOn (hAB hA hB) v,
      CR.coeffMap_ae_eq hLc hLb (CR.jet v), TR.ae_mem_openStrip] with q h₁ h₂ h₃ h₄ hq
    have hqs := TR.openStrip_subset_strip hq
    rw [CR.gaugeJet_apply, (hPG q hqs).1, (hPG q hqs).2] at h₄
    have h₅ : CR.jet (⟨_, hmem v⟩ : StripSections d p) q = _ := h₄
    rw [h₅] at h₁
    have hlead : ∀ a, lead r' J q (G q a) = G q (lead r J q a) := fun a =>
      lead_frameChange hr' hr hrr hqs a
    have hpot : ∀ a, fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ univ) q (1, 0) a +
        lead r' J q (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ univ) q (0, 1) a) +
        r'.potential q (G q a) = G q (r.potential q a) := fun a =>
      potential_frameChange hJ.1 hr hr' hrr hl hl' hq a
    have hsum : ∀ a b c e f : Fin d → ℂ, a + b + (c + e) + f = a + c + (b + e + f) :=
      fun a b c e f => by abel
    refine h₁.trans (Eq.trans ?_ (h₂.trans (congrArg (G q) h₃)).symm)
    rw [map_add, map_add, ← hpot, map_add, hlead]
    exact hsum _ _ _ _ _
  · intro q hq
    have h₁ : EqOn (CR.rep (⟨_, hmem v⟩ : StripSections d p)) (fun q => P q (CR.rep v q)) strip :=
      CR.rep_eqOn _ (hP.continuous.continuousOn.clm_apply (CR.continuousOn_rep v)) (by
        filter_upwards [CR.coeffMap_ae_eq hLc hLb (CR.jet v), CR.rep_ae_eq v] with q h₁ h₂
        refine (congrArg Prod.fst h₁).trans ?_
        rw [CR.gaugeJet_apply, h₂])
    have h₂ := DFunLike.congr_fun (hr'.2.1 q hq).1 (r.frame q (CR.rep v q))
    refine (congrArg (r'.frame q) ((h₁ hq).trans ?_)).trans h₂
    show P q (CR.rep v q) = _
    rw [(hPG q hq).1]
    simp [G, frameChange]

end IsStraightPair

end SeidelSmith
