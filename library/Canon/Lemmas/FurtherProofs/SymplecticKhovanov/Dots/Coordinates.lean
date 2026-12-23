/-
The coordinate of a disc with a condition on the centre.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitSetting
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Borders

/-!
# The coordinate of a disc with a condition

Let the equation, completed by the condition and by the value of a form at a point of the strip,
have bijective derivative at the section of a disc with the condition seen at some time.  Then the
sections of the nearby discs with the condition are a function, with a derivative at the disc, of
that value.

## Main definitions

* `SeidelSmith.PointCondition.move`: a disc with the condition seen at a time.

## Main results

* `SeidelSmith.PointCondition.exists_section_inverse`: the inverse and its derivative.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (evalForm evalAt)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep)
open FarFloer.Signs (coordinate IsOrbitSetting)

noncomputable section

namespace SeidelSmith

/-- The zeros of the first of three maps near a point at which they form a local diffeomorphism and
on which the second keeps its value are a curve, with a strict derivative, of the value of the
third. -/
theorem exists_strict_curve {A Z G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : A → Z} {g : A → G} {k : A → ℝ} {a : A} {E : A ≃L[ℝ] Z × G × ℝ}
    (h : HasStrictFDerivAt (fun z => (f z, g z, k z)) (E : A →L[ℝ] Z × G × ℝ) a) :
    ∃ γ : ℝ → A, γ (k a) = a ∧ HasStrictDerivAt γ (E.symm (0, 0, 1)) (k a) ∧
      ∀ᶠ z in 𝓝 a, f z = f a → g z = g a → γ (k z) = z := by
  have hι : HasStrictDerivAt (fun t : ℝ => (f a, g a, t)) (0, 0, 1) (k a) :=
    (hasStrictDerivAt_const _ _).prodMk
      ((hasStrictDerivAt_const _ _).prodMk (hasStrictDerivAt_id _))
  refine ⟨fun t => h.localInverse _ E a (f a, g a, t), h.localInverse_apply_image, ?_, ?_⟩
  · exact h.to_localInverse.comp_hasStrictDerivAt (k a) hι
  · filter_upwards [h.eventually_left_inverse] with z hz hf hg
    rw [← hf, ← hg]
    exact hz

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {c : ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : ℝ}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

namespace PointCondition

variable {h : PointCondition d X}

/-- The centre of the strip seen at a time lies in the strip. -/
theorem centre_sub_mem (τ : ℝ) : centre - (0, τ) ∈ HeegaardFloer.strip :=
  ⟨by norm_num [centre], mem_univ _⟩

/-- A disc with the condition, seen at the time `τ`. -/
def move (τ : ℝ) (w : h.members J c φ) : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ :=
  ⟨translate τ w.1, translate_mem_moduliSpace w.2.1 τ⟩

/-- Seeing a disc at a time is continuous. -/
theorem continuous_move (τ : ℝ) : Continuous (move (h := h) (J := J) (c := c) (φ := φ) τ) :=
  ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _

/-- Discs with the condition that have one section at one time are equal. -/
theorem eq_of_isSectionOf {τ : ℝ} {u u' : h.members J c φ} {ξ : StripSections d p}
    (hu : IsSectionOf Φ ρ ξ (translate τ u.1)) (hu' : IsSectionOf Φ ρ ξ (translate τ u'.1)) :
    u = u' := by
  have he := hu.disc_unique (move τ u).2.2.1 (move τ u').2.2.1 hu'
  refine Subtype.ext (GLUB.eq_of_stripForm_eq u.2.1.2.1 u'.2.1.2.1 fun q hq => ?_)
  have hq' : (q.1, q.2 - τ) ∈ HeegaardFloer.strip := ⟨hq.1, mem_univ _⟩
  have h₁ : stripForm (translate τ u.1) (q.1, q.2 - τ) =
      stripForm (translate τ u'.1) (q.1, q.2 - τ) := congrArg (stripForm · (q.1, q.2 - τ)) he
  rw [NICE.stripForm_translate τ _ hq', NICE.stripForm_translate τ _ hq'] at h₁
  simpa using h₁

/-- The centre of a disc seen at the time `τ` is the value of the translate there. -/
theorem stripForm_translate_centre (τ : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) :
    stripForm (translate τ w) (centre - (0, τ)) = stripForm w centre := by
  rw [NICE.stripForm_translate τ w (centre_sub_mem τ)]
  simp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of the function along the section of a disc. -/
theorem inFrame_memberRep {w : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ} {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w)) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    h.inFrame (memberRep Φ K (CR.rep ξ)) (centre - (0, τ)) =
      (h.form (stripForm w centre)).comp
        (GLUB.fibreDeriv Φ (centre - (0, τ), CR.rep ξ (centre - (0, τ)))) := by
  rw [← stripForm_translate_centre τ w, hξ.2 _ (centre_sub_mem τ)]
  rfl

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The value at a point of the strip is continuous in the map. -/
theorem continuous_stripForm_apply {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    Continuous fun u : C(closedBall (0 : ℂ) 1, X) => stripForm u q :=
  (continuous_eval_const (GLUB.stripPointIn ⟨q.1, hq.1⟩ q.2)).congr fun u =>
    GLUB.apply_stripPointIn u ⟨q.1, hq.1⟩ q.2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The coordinate is continuous at a map with a section. -/
theorem continuousAt_coordinate (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {τ : ℝ}
    {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ u)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) : ContinuousAt (coordinate Ψ p₀ ℓ τ) u := by
  have hv : Continuous fun u : C(closedBall (0 : ℂ) 1, X) => stripForm (translate τ u) p₀ :=
    (continuous_stripForm_apply hp₀).comp (ContinuousMap.continuous_precomp _)
  exact ℓ.continuous.continuousAt.comp ((hc.contMDiffOn_inverse.continuousOn.continuousAt
    (hc.isOpen_target.mem_nhds (hξ.eq_inverse hc hp₀).1)).comp
      (f := fun u => (p₀, stripForm (translate τ u) p₀))
      (continuousAt_const.prodMk hv.continuousAt))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The inverse.**  Near a disc with the condition at whose section the completed derivative is
bijective the sections are a function, differentiable at the disc, of the coordinate. -/
theorem exists_section_inverse (hS : IsOrbitSetting p F J S φ)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (w : h.members J c φ) {τ : ℝ} {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v,
        h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) (centre - (0, τ))
          (CR.rep v (centre - (0, τ))), ℓ (CR.rep v p₀))) :
    ∃ (g : ℝ → StripSections d p) (η : StripSections d p),
      HasStrictDerivAt g η (coordinate Ψ p₀ ℓ τ w.1) ∧ g (coordinate Ψ p₀ ℓ τ w.1) = ξ ∧
      fderiv ℝ (equation (p := p) Φ fun _ => J) ξ η = 0 ∧
      h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) (centre - (0, τ))
        (CR.rep η (centre - (0, τ))) = 0 ∧ ℓ (CR.rep η p₀) = 1 ∧
      ∀ O ∈ 𝓝 ξ, ∀ᶠ w' in 𝓝 w, g (coordinate Ψ p₀ ℓ τ w'.1) ∈ O ∧
        IsSectionOf Φ ρ (g (coordinate Ψ p₀ ℓ τ w'.1)) (translate τ w'.1) := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  set q := centre - (0, τ)
  have hq : q ∈ HeegaardFloer.strip := centre_sub_mem τ
  obtain ⟨hU, heq⟩ := Continuation.isOpen_and_contDiffOn_equation (p := p) hp hp'
    (hS.straight.isStripCoeff hc)
  set ev := evalForm hp hp' ⟨p₀, hp₀⟩ ℓ with hev
  have hξq : Φ (q, CR.rep ξ q) = stripForm w.1 centre := by
    rw [← hξ.2 q hq, stripForm_translate_centre]
  have hval := (h.hasStrictFDerivAt_comp_chart hc (hc.subset_source ⟨hq, hξ.mem_ball q⟩)
    (hξq ▸ w.2.2.1)).comp ξ (evalAt hp hp' ⟨q, hq⟩).hasStrictFDerivAt
  have hd := ((heq.contDiffAt (hU.mem_nhds hξ.1)).hasStrictFDerivAt (by simp)).prodMk
    (hval.prodMk ev.hasStrictFDerivAt)
  set L := h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) q with hL
  let D := (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).prod
    ((L.comp (evalAt hp hp' ⟨q, hq⟩)).prod ev)
  have hbD : Function.Bijective D := hb
  let e : StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) × ℂ × ℝ :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hbD.1)
      (LinearMap.range_eq_top.2 hbD.2)
  have hs : HasStrictFDerivAt (fun ζ : StripSections d p => (equation (p := p) Φ (fun _ => J) ζ,
      h.toFun (Φ (q, CR.rep ζ q)), ℓ (CR.rep ζ p₀)))
      (e : StripSections d p →L[ℝ] _) ξ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  obtain ⟨γ, hγξ, hγ, hγu⟩ := exists_strict_curve hs
  rw [← FarFloer.Signs.coordinate_eq hc hξ hp₀ ℓ] at hγξ hγ
  have he : D (e.symm (0, 0, 1)) = (0, 0, 1) := e.apply_symm_apply _
  refine ⟨γ, e.symm (0, 0, 1), hγ, hγξ, congrArg Prod.fst he, congrArg (fun z => z.2.1) he,
    congrArg (fun z => z.2.2) he, fun O hO => ?_⟩
  have hzero : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ, ∀ ζ : StripSections d p,
      IsSectionOf Φ ρ ζ v → equation (p := p) Φ (fun _ => J) ζ = 0 := fun v hv ζ hζ =>
    TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hc hS.isPath.1
      hv.2.2.2 hζ
  have hfred : (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).IsFredholm := by
    rw [hS.straight.fderiv_eq hp hp' hc (move τ w).2.2.1 (hS.isDecayingSection hc (move τ w).2 hξ)
      hξ.2]
    exact hS.straight.toIsTamedJoining.isFredholm hp hp' hS.extendsLocally
      (hS.straight.isOver hc (hS.isDecayingSection hc (move τ w).2 hξ) (move τ w).2.2.1 hξ.2)
  have hev := Continuation.eventually_exists_close_section hp hp' hc (hS.straight.isStripCoeff hc)
    (M := moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) (fun v hv => ⟨hv.2.1, hS.discs v hv⟩) hzero
    (move τ w) hξ hfred (inter_mem hO hγu)
  filter_upwards [((continuous_move τ).tendsto w).eventually hev] with w' ⟨ζ, hζ, hsec⟩
  have h₁ : h.toFun (Φ (q, CR.rep ζ q)) = h.toFun (Φ (q, CR.rep ξ q)) := by
    rw [hξq, w.2.2.2, ← hsec.2 q hq]
    exact (congrArg h.toFun (stripForm_translate_centre τ w'.1)).trans w'.2.2.2
  have h₂ := hζ.2 ((hzero _ (move τ w').2 ζ hsec).trans (hzero _ (move τ w).2 ξ hξ).symm) h₁
  rw [← FarFloer.Signs.coordinate_eq hc (w := w'.1) hsec hp₀ ℓ] at h₂
  exact ⟨h₂.symm ▸ hζ.1, h₂.symm ▸ hsec⟩

end PointCondition

end SeidelSmith
