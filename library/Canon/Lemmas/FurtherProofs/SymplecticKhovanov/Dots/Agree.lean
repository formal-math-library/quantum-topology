/-
Two positive coordinates of a disc with a condition on the centre grow together.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateAgree
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Coordinates

/-!
# Coordinates of one orientation agree

Two forms at points of the sections of one disc with a condition, seen at two times in two charts,
give two coordinates.  The second is a function of the first, and its derivative is the value of the
second form on the vector of the kernel with the condition on which the first has the value one,
carried by the change of frame.  If both forms together with the condition orient the linearisation
by the same sign this derivative is positive.

## Main results

* `SeidelSmith.PointCondition.exists_nhds_order_iff`: the two coordinates order the nearby discs
  with the condition alike.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (evalForm evalAt fieldOperator)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep)
open FarFloer.Signs (coordinate IsOrbitSetting)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {S : ℝ} {h : PointCondition d X} {c : ℂ}

/-- A vector of the kernel on which the condition vanishes and a form is positive is carried by the
change of frame to one on which every form of the same orientation is positive. -/
theorem pos_reframe (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : Orientation.IsTamedJoining Tα Tβ (fun _ => J) S) {r r' : StripRep d X} {s : ℝ}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ q ∈ HeegaardFloer.strip, r'.map q = r.map (q.1, q.2 - s))
    (hl : r.IsLinearization J) (hl' : r'.IsLinearization J) {q q' p₀ p₀' : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hqq : q' = (q.1, q.2 - -s)) {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (dotBorder q (h.inFrame r q) p₀ ℓ).IsFraming
      (fieldOperator (Orientation.familyLead r fun _ => J) r.potential)
      (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (dotBorder q' (h.inFrame r' q') p₀' ℓ').IsFraming
      (fieldOperator (Orientation.familyLead r' fun _ => J) r'.potential)
      (stripSections d) (stripTargets d) (stripForms d))
    (he : Orientation.familySign o φ r' (fun _ => J) (dotBorder q' (h.inFrame r' q') p₀' ℓ') =
      Orientation.familySign o φ r (fun _ => J) (dotBorder q (h.inFrame r q) p₀ ℓ))
    {η : ℝ × ℝ → Fin d → ℂ} (hη : η ∈ stripSections d)
    (hDη : fieldOperator (Orientation.familyLead r fun _ => J) r.potential η = 0)
    (hc : h.inFrame r q (η q) = 0) (hpos : 0 < ℓ (η p₀)) : 0 < ℓ' (r.reframe r' s η p₀') := by
  subst hqq
  have hv : r.reframe r' s η ∈ stripSections d :=
    Orientation.reframe_mem_stripSections (Orientation.isSmoothlyOver_of_isOver hr)
      (Orientation.isSmoothlyOver_of_isOver hr') hm hη
  have hDv : fieldOperator (Orientation.familyLead r' fun _ => J) r'.potential
      (r.reframe r' s η) = 0 := by
    funext z
    by_cases hz : z ∈ HeegaardFloer.strip
    · rw [FarFloer.Signs.operator_reframe_family (c := s) hK hr hr' hm hl hl' η hη z hz,
        StripRep.reframe, hDη]
      simp
    · exact Orientation.fieldOperator_of_notMem _ _ _ hz
  have hmq : r'.map (q.1, q.2 - -s) = r.map q :=
    (hm (q.1, q.2 - -s) ⟨hq.1, mem_univ _⟩).trans (congrArg r.map (Prod.ext rfl (by simp)))
  have hback : r'.reframe r (-s) (r.reframe r' s η) = η :=
    Orientation.reframe_reframe hr hr' hη.1.1
  have hfr := FarFloer.Signs.isFraming_reframe_family (c := s) hF hK hr hr' hm hl hl' hb
  have hsg := FarFloer.Signs.familySign_eq_of_isFamilyLinearization (o := o) (c := s) hI hF hK hr
    hr' hm hl hl' hb
  rw [transport_dotBorder h hr hq hmq] at hfr hsg
  have hback₀ : Orientation.frameChange r' r (-s) p₀ (r.reframe r' s η (p₀.1, p₀.2 - -s)) = η p₀ :=
    congrFun hback p₀
  have hcv : h.inFrame r' (q.1, q.2 - -s) (r.reframe r' s η (q.1, q.2 - -s)) = 0 := by
    rw [← hc]
    conv_rhs => rw [← hback]
    have h₁ := DFunLike.congr_fun (hr.2.1 q hq).1
      (r'.frame (q.1, q.2 - -s) (r.reframe r' s η (q.1, q.2 - -s)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₁
    show _ = h.inFrame r q (r.coframe q (r'.frame (q.1, q.2 - -s)
      (r.reframe r' s η (q.1, q.2 - -s))))
    simp only [inFrame, ContinuousLinearMap.comp_apply, h₁, hmq]
  have key := familySign_dotBorder_mul_sign (o := o) hI hF hK hr' hfr hb' hv hDv hcv
  rw [he, ← hsg] at key
  have hone : (SignType.sign ((ℓ.comp (Orientation.frameChange r' r (-s) p₀))
      (r.reframe r' s η (p₀.1, p₀.2 - -s))) : ℤ) = 1 := by
    rw [ContinuousLinearMap.comp_apply, hback₀, sign_pos hpos]
    rfl
  rw [hone, mul_one] at key
  have hσ := Orientation.familySign_eq_one_or (o := o) hI hF hK hr' hfr
  rcases lt_trichotomy (ℓ' (r.reframe r' s η p₀')) 0 with h₀ | h₀ | h₀
  · rw [sign_neg h₀] at key
    rcases hσ with e | e <;> rw [e] at key <;> simp at key
  · rw [h₀, sign_zero] at key
    rcases hσ with e | e <;> rw [e] at key <;> simp at key
  · exact h₀

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ} {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}

/-- **Coordinates of one orientation order the nearby discs alike.** -/
theorem exists_nhds_order_iff (hI : Orientation.complexPath d X ∈ 𝒥) (hS : IsOrbitSetting p F J S φ)
    (w : h.members J c φ) {τ τ' : ℝ} (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hc' : IsDiscChart Tα Tβ (a : X) a' Φ' Ψ' V' W' ρ' R') {ξ ξ' : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1)) (hξ' : IsSectionOf Φ' ρ' ξ' (translate τ' w.1))
    {p₀ p₀' : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip) (hp₀' : p₀' ∈ HeegaardFloer.strip)
    {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v,
        h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) (centre - (0, τ))
          (CR.rep v (centre - (0, τ))), ℓ (CR.rep v p₀)))
    (hb' : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ' fun _ => J) ξ' v,
        h.inFrame (memberRep Φ' (fun _ => J) (CR.rep ξ')) (centre - (0, τ'))
          (CR.rep v (centre - (0, τ'))), ℓ' (CR.rep v p₀')))
    (he : Orientation.familySign o φ (memberRep Φ' (fun _ => J) (CR.rep ξ')) (fun _ => J)
        (dotBorder (centre - (0, τ'))
          (h.inFrame (memberRep Φ' (fun _ => J) (CR.rep ξ')) (centre - (0, τ'))) p₀' ℓ') =
      Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
        (dotBorder (centre - (0, τ))
          (h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) (centre - (0, τ))) p₀ ℓ)) :
    ∃ N ∈ 𝓝 w, ∀ u ∈ N, ∀ v ∈ N,
      coordinate Ψ p₀ ℓ τ u.1 < coordinate Ψ p₀ ℓ τ v.1 ↔
        coordinate Ψ' p₀' ℓ' τ' u.1 < coordinate Ψ' p₀' ℓ' τ' v.1 := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight
  have hf := hS.isDecayingSection hc (move τ w).2 hξ
  have hf' := hS.isDecayingSection hc' (move τ' w).2 hξ'
  have hr := hS.isOver_chartRep hc (move τ w).2 hξ
  have hr' := hS.isOver_chartRep hc' (move τ' w).2 hξ'
  have hw := (move τ w).2.2.1
  have hw' := (move τ' w).2.2.1
  set r := memberRep Φ (fun _ => J) (CR.rep ξ)
  set r' := memberRep Φ' (fun _ => J) (CR.rep ξ')
  have hm : ∀ q ∈ HeegaardFloer.strip, r'.map q = r.map (q.1, q.2 - (τ - τ')) := fun q hq => by
    have h₁ := hξ'.2 q hq
    have h₂ := hξ.2 (q.1, q.2 - (τ - τ')) ⟨hq.1, mem_univ _⟩
    rw [NICE.stripForm_translate τ' w.1 hq] at h₁
    rw [NICE.stripForm_translate τ w.1 (q := (q.1, q.2 - (τ - τ'))) ⟨hq.1, mem_univ _⟩] at h₂
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    exact congrArg (stripForm w.1) (Prod.ext rfl (by ring))
  -- the inverse and the kernel vector
  obtain ⟨g, η, hg, hg0, hη, hηc, hη1, hsec⟩ := exists_section_inverse hS hc w hξ hp₀ hb
  obtain ⟨hηs, hDη⟩ := FarFloer.Signs.kernel_mem_stripSections hp hp' hF hK hc hw hf hξ.2 hη
  have hpos : 0 < ℓ' (r.reframe r' (τ - τ') (CR.rep η) p₀') :=
    pos_reframe hI hF hK.toIsTamedJoining hr hr' hm (hS.isLinearization_chartRep hc (move τ w).2 hξ)
      (hS.isLinearization_chartRep hc' (move τ' w).2 hξ') (centre_sub_mem τ)
      (Prod.ext (by simp) (by simp))
      (isFraming_memberRep_dotBorder hK hp hp' hF hc hw hf hξ.2 (centre_sub_mem τ) hp₀ hb)
      (isFraming_memberRep_dotBorder hK hp hp' hF hc' hw' hf' hξ'.2 (centre_sub_mem τ') hp₀' hb')
      he hηs hDη hηc (hη1.symm ▸ one_pos)
  -- the second coordinate as a function of the first
  obtain ⟨p₁, hp₁d⟩ : ∃ q : ℝ × ℝ, q = (p₀'.1, p₀'.2 - (τ - τ')) := ⟨_, rfl⟩
  have hp₁ : p₁ ∈ HeegaardFloer.strip := hp₁d ▸ ⟨hp₀'.1, mem_univ _⟩
  let G := fun t => ℓ' (Ψ' (p₀', Φ (p₁, evalAt hp hp' ⟨p₁, hp₁⟩ (g t))))
  have hV : (p₁, CR.rep ξ p₁) ∈ V := hc.subset_source ⟨hp₁, hξ.mem_ball _⟩
  have hmem : Φ (p₁, CR.rep ξ p₁) = Φ' (p₀', CR.rep ξ' p₀') := hp₁d ▸ (hm p₀' hp₀').symm
  obtain ⟨hW', hΨ'⟩ := hξ'.eq_inverse hc' hp₀'
  rw [hξ'.2 p₀' hp₀', ← hmem] at hW' hΨ'
  obtain ⟨D, hD, hDeq⟩ := FarFloer.Signs.fibreDeriv_comp_fderiv hc hc' hV hW'
  rw [hΨ'] at hDeq
  have hG : HasStrictDerivAt G (ℓ' (D (CR.rep η p₁))) (coordinate Ψ p₀ ℓ τ w.1) := by
    have h1 := ((evalAt hp hp' ⟨p₁, hp₁⟩).hasStrictFDerivAt.comp_hasStrictDerivAt _ hg)
    have hat : evalAt hp hp' ⟨p₁, hp₁⟩ (g (coordinate Ψ p₀ ℓ τ w.1)) = CR.rep ξ p₁ := by
      rw [hg0]; rfl
    exact (ℓ'.hasStrictFDerivAt.comp _ hD).comp_hasStrictDerivAt_of_eq _ h1 hat.symm
  obtain ⟨N, hN, hmono⟩ :=
    FarFloer.Signs.exists_nhds_strictMonoOn hG (by rw [hDeq, hp₁d]; exact hpos)
  have hcoord : ContinuousAt (fun u : h.members J c φ => coordinate Ψ p₀ ℓ τ u.1) w :=
    (continuousAt_coordinate hc hξ hp₀ ℓ).comp continuous_subtype_val.continuousAt
  have hev : ∀ᶠ u in 𝓝 w, coordinate Ψ p₀ ℓ τ u.1 ∈ N ∧
      coordinate Ψ' p₀' ℓ' τ' u.1 = G (coordinate Ψ p₀ ℓ τ u.1) := by
    filter_upwards [hcoord.eventually_mem hN, hsec _ univ_mem] with u hu ⟨_, hs⟩
    refine ⟨hu, congrArg (fun z => ℓ' (Ψ' (p₀', z))) ?_⟩
    show stripForm (translate τ' u.1) p₀' = Φ (p₁, CR.rep (g (coordinate Ψ p₀ ℓ τ u.1)) p₁)
    rw [← hs.2 p₁ hp₁, NICE.stripForm_translate τ' u.1 hp₀', NICE.stripForm_translate τ u.1 hp₁,
      hp₁d]
    exact congrArg (stripForm u.1) (Prod.ext rfl (by ring))
  refine ⟨_, hev, fun u hu v hv => ?_⟩
  rw [hu.2, hv.2]
  exact (hmono.lt_iff_lt hu.1 hv.1).symm

end SeidelSmith.PointCondition
