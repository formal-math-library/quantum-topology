/-
The discs of index three with a condition on the centre are an oriented one-manifold.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrbitSetting
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fredholm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Agree
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MemberCharts

/-!
# The orientation of the discs with a condition

Where the linearised equation together with the condition is onto with a kernel of dimension one,
the value of a form at a point of the section is a coordinate near the disc.  Those for which the
border of the condition and the form has the sign one order the discs in one way, so they orient the
space of discs with the condition.

## Main results

* `SeidelSmith.PointCondition.isOrientingFamily_positiveCoordinates`: the discs of index three with
  a transverse condition are a one-manifold, oriented by the positive coordinates.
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
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : Orientation.FramedTori (d := d) Tα Tβ} {S : ℝ}
  {h : PointCondition d X} {c : ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {q p₀ : ℝ × ℝ}

section Regular

variable {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- Completed bijectivity persists near a section and a complex form. -/
theorem eventually_bijective (hS : IsOrbitSetting p F J S φ)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) (hq : q ∈ HeegaardFloer.strip)
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {L : (Fin d → ℂ) →L[ℝ] ℂ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v, L (CR.rep v q), ℓ (CR.rep v p₀))) :
    ∀ᶠ z in 𝓝 (ξ, L), Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) z.1 v, z.2 (CR.rep v q), ℓ (CR.rep v p₀)) := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨hU, heq⟩ := Continuation.isOpen_and_contDiffOn_equation (p := p) hp hp'
    (hS.straight.isStripCoeff hc)
  set ev := evalForm hp hp' (⟨p₀, hp₀⟩ : HeegaardFloer.strip) ℓ
  set eq := evalAt hp hp' (⟨q, hq⟩ : HeegaardFloer.strip)
  let D : StripSections d p × ((Fin d → ℂ) →L[ℝ] ℂ) → StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) × ℂ × ℝ := fun z =>
    (fderiv ℝ (equation (p := p) Φ fun _ => J) z.1).prod ((z.2.comp eq).prod ev)
  have hcont : ContinuousAt D (ξ, L) := by
    refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (f := fun z : StripSections d p × ((Fin d → ℂ) →L[ℝ] ℂ) =>
        (fderiv ℝ (equation (p := p) Φ fun _ => J) z.1, (z.2.comp eq).prod ev))
      (ContinuousAt.prodMk ?_ ?_)
    · exact ((heq.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
        (hU.mem_nhds hξ)).comp (f := Prod.fst) continuousAt_fst
    · exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
        (f := fun z : StripSections d p × ((Fin d → ℂ) →L[ℝ] ℂ) => (z.2.comp eq, ev))
        ((continuousAt_snd.clm_comp continuousAt_const).prodMk continuousAt_const)
  let e : StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) × ℂ × ℝ :=
    ContinuousLinearEquiv.ofBijective (D (ξ, L))
      (LinearMap.ker_eq_bot.2 (show Function.Injective (D (ξ, L)) from hb.1))
      (LinearMap.range_eq_top.2 (show Function.Surjective (D (ξ, L)) from hb.2))
  filter_upwards [hcont.eventually_mem
    (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)]
    with z ⟨u, hu⟩
  show Function.Bijective ⇑(D z)
  rw [← hu]
  exact u.bijective

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of the function along a section is continuous in the section. -/
theorem continuousAt_inFrame (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {ξ : StripSections d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) (hq : q ∈ HeegaardFloer.strip)
    (hs : Φ (q, CR.rep ξ q) ∈ h.source) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    ContinuousAt (fun ζ : StripSections d p => h.inFrame (memberRep Φ K (CR.rep ζ)) q) ξ := by
  obtain ⟨r, hr, hle⟩ := hξ
  have hV : (q, CR.rep ξ q) ∈ V :=
    hc.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hr)⟩
  have hΦ : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun v => Φ (q, v)) (CR.rep ξ q) :=
    (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)).comp _
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))
  have hd : ContDiffAt ℝ ∞ (fun v => h.toFun (Φ (q, v))) (CR.rep ξ q) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (f := fun v => Φ (q, v)) (CR.rep ξ q)
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hs)) hΦ)
  have hev : ContinuousAt (fun ζ : StripSections d p => CR.rep ζ q) ξ :=
    (evalAt hp hp' ⟨q, hq⟩).continuous.continuousAt
  refine ((hd.fderiv_right (m := 0) (by simp)).continuousAt.comp
    (f := fun ζ : StripSections d p => CR.rep ζ q) hev).congr ?_
  have h₁ : ∀ᶠ v in 𝓝 (CR.rep ξ q), (q, v) ∈ V ∧ Φ (q, v) ∈ h.source :=
    ((Continuous.prodMk_right q).continuousAt.eventually_mem (hc.isOpen_source.mem_nhds hV)).and
      (hΦ.continuousAt.eventually_mem (h.isOpen_source.mem_nhds hs))
  filter_upwards [hev.eventually h₁] with ζ hζ
  exact (h.hasStrictFDerivAt_comp_chart hc hζ.1 hζ.2).hasFDerivAt.fderiv

end Regular

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}

/-- **The sign of nearby sections.**  Where a form together with the condition completes the
linearised equation to a bijection, at the nearby decaying sections it does so too, and its border
has the same sign. -/
theorem eventually_familySign_eq (hI : Orientation.complexPath d X ∈ 𝒥)
    (hS : IsOrbitSetting p F J S φ) (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) (hq : q ∈ HeegaardFloer.strip)
    (hs : stripForm u q ∈ h.source) (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v,
        h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) q (CR.rep v q), ℓ (CR.rep v p₀))) :
    ∀ᶠ ζ in 𝓝 ξ, Continuation.IsDecayingSection ρ (CR.rep ζ) →
      (Function.Bijective fun v : StripSections d p =>
        (fderiv ℝ (equation (p := p) Φ fun _ => J) ζ v,
          h.inFrame (memberRep Φ (fun _ => J) (CR.rep ζ)) q (CR.rep v q), ℓ (CR.rep v p₀))) ∧
      Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ζ)) (fun _ => J)
          (dotBorder q (h.inFrame (memberRep Φ (fun _ => J) (CR.rep ζ)) q) p₀ ℓ) =
        Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
          (dotBorder q (h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) q) p₀ ℓ) := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight
  set L : StripSections d p → (Fin d → ℂ) →L[ℝ] ℂ := fun ζ =>
    h.inFrame (memberRep Φ (fun _ => J) (CR.rep ζ)) q with hL
  have hf := hS.isDecayingSection hc hu hξ
  have hover : ∀ g, Continuation.IsDecayingSection ρ g → (memberRep Φ (fun _ => J) g).IsOver φ :=
    fun g hg => by
      rw [← hu.2.2.1]
      exact hK.isOver_of_ball hc a.2 a'.2 hg hf.isBallSection hu.2.1 hξ.2
  have hframe : ∀ {ζ : StripSections d p} {M : (Fin d → ℂ) →L[ℝ] ℂ},
      Continuation.IsDecayingSection ρ (CR.rep ζ) → (Function.Bijective fun v : StripSections d p =>
        (fderiv ℝ (equation (p := p) Φ fun _ => J) ζ v, M (CR.rep v q), ℓ (CR.rep v p₀))) →
      (dotBorder q M p₀ ℓ).IsFraming
        (fieldOperator (Orientation.familyLead (memberRep Φ (fun _ => J) (CR.rep ζ)) fun _ => J)
          (memberRep Φ (fun _ => J) (CR.rep ζ)).potential)
        (stripSections d) (stripTargets d) (stripForms d) := fun {ζ M} hζ hM => by
    obtain ⟨v, hv, hvu⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc a.2 a'.2 hζ.isBallSection
    exact isFraming_memberRep_dotBorder hK hp hp' hF hc hv hζ hvu hq hp₀ hM
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_bijective hS hc hξ.1 hq hp₀ hb)
  rw [← ball_prod_same] at hball
  filter_upwards [ball_mem_nhds ξ hε, (continuousAt_inFrame hp hp' hc hξ.1 hq
    (hξ.2 q hq ▸ hs) fun _ => J).eventually_mem (ball_mem_nhds (L ξ) hε)] with ζ hζ hLζ hdec
  refine ⟨hball (ζ, L ζ) ⟨hζ, hLζ⟩, ?_⟩
  refine (familySign_dotBorder_eq_of_segment (o := o) hI hF hK.toIsTamedJoining (hover _ hdec)
    fun s hs => hframe hdec (hball (ζ, L ξ + s • (L ζ - L ξ)) ⟨hζ,
      (convex_ball (L ξ) ε).add_smul_sub_mem (mem_ball_self hε) hLζ hs⟩)).trans ?_
  refine Continuation.familySign_segment hI hF hK hc hf hdec hover fun s hs => ?_
  have hrep : CR.rep ((1 - s) • ξ + s • ζ) = fun q => (1 - s) • CR.rep ξ q + s • CR.rep ζ q := by
    funext q
    simp
  have := hframe (hrep ▸ hf.segment hdec hs) (hball ((1 - s) • ξ + s • ζ, L ξ)
    ⟨convex_ball ξ ε (mem_ball_self hε) hζ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s),
      mem_ball_self hε⟩)
  rwa [hrep] at this

/-- **A positive coordinate near a disc.**  Where a form and the condition complete the linearised
equation to a bijection and their border has the sign one, the value of the form is a positive
coordinate on an open set around the disc. -/
theorem exists_positiveCoordinate_of_sign (hI : Orientation.complexPath d X ∈ 𝒥)
    (hS : IsOrbitSetting p F J S φ) (w : h.members J c φ) {τ : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1)) (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v,
        h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) (centre - (0, τ))
          (CR.rep v (centre - (0, τ))), ℓ (CR.rep v p₀)))
    (hs : Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
      (dotBorder (centre - (0, τ))
        (h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) (centre - (0, τ))) p₀ ℓ) = 1) :
    ∃ f ∈ h.positiveCoordinates o p J c φ, w ∈ f.1 := by
  have hsrc : stripForm (translate τ w.1) (centre - (0, τ)) ∈ h.source := by
    rw [stripForm_translate_centre]
    exact w.2.2.1
  obtain ⟨O, hO, hOs⟩ := eventually_iff_exists_mem.1
    (eventually_familySign_eq (o := o) hI hS hc (move τ w).2 hξ (centre_sub_mem τ) hsrc hp₀ hb)
  obtain ⟨g, η, -, -, -, -, -, hsec⟩ := exists_section_inverse hS hc w hξ hp₀ hb
  set U := interior {u : h.members J c φ | g (coordinate Ψ p₀ ℓ τ u.1) ∈ O ∧
    IsSectionOf Φ ρ (g (coordinate Ψ p₀ ℓ τ u.1)) (translate τ u.1)} with hU
  refine ⟨(U, fun u => coordinate Ψ p₀ ℓ τ u.1), ⟨isOpen_interior, fun u hu => ?_,
    fun u hu u' hu' he => ?_, fun u hu => ?_⟩, mem_interior_iff_mem_nhds.2 (hsec O hO)⟩
  · exact ((continuousAt_coordinate hc (interior_subset hu).2 hp₀ ℓ).comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  · have h₁ := (interior_subset hu).2
    have h₂ := (interior_subset hu').2
    rw [show coordinate Ψ p₀ ℓ τ u.1 = coordinate Ψ p₀ ℓ τ u'.1 from he] at h₁
    exact eq_of_isSectionOf h₁ h₂
  obtain ⟨hζ, hsec'⟩ := interior_subset hu
  obtain ⟨hb', hs'⟩ := hOs _ hζ (hS.isDecayingSection hc (move τ u).2 hsec')
  have he := inFrame_memberRep (h := h) hsec' fun _ => J
  refine ⟨τ, Φ, Ψ, V, W, ρ, R, _, p₀, ℓ, hc, hsec', hp₀, ?_, ?_, .rfl⟩
  · rw [he] at hb'
    exact hb'
  · rw [border_eq, append_complexBorder_evalBorder]
    exact hs'.trans hs

variable [T2Space X]

section Disc

variable (hT : IsStraightPair (d := d) Tα Tβ) (hJ : Orientation.IsTamedPath Tα Tβ J)
include hT hJ

/-- **A positive coordinate at a regular disc** of index three with a transverse condition. -/
theorem exists_positiveCoordinate (hI : Orientation.complexPath d X ∈ 𝒥)
    (hS : IsOrbitSetting p F J S φ) (w : h.members J c φ)
    (hidx : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 3)
    (hreg : h.IsRegularAt p Tα Tβ J (a : X) a' w.1) :
    ∃ f ∈ h.positiveCoordinates o p J c φ, w ∈ f.1 := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight
  obtain ⟨hu, -⟩ := (mem_moduliSpace_iff hJ.1 a.2 a'.2).1 w.2.1
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem hu.right_mem
    hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨-, hfin, hrank⟩ := hidx _ _ _ _ _ _ hc ξ hξ
  have hsurj := hreg _ _ _ _ _ _ hc ξ hξ
  have hder := hT.fderiv_equation hJ hp hp' hc hξ
  rw [← hder] at hfin hrank
  have hξ₀ : IsSectionOf Φ ρ ξ (translate 0 w.1) := by
    rwa [FarFloer.Signs.translate_zero_eq]
  set q₀ := centre - ((0 : ℝ), (0 : ℝ))
  have hq₀ : q₀ = centre := sub_zero _
  set L := h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) q₀ with hL
  set D := fderiv ℝ (equation (p := p) Φ fun _ => J) ξ with hD
  let f : StripSections d p →ₗ[ℝ] ℂ := L.toLinearMap.comp ((LinearMap.proj q₀).comp CR.rep)
  have hs : Function.Surjective (D.toLinearMap.prod f) := by
    have e : L = (h.form (stripForm w.1 centre)).comp
        (GLUB.fibreDeriv Φ (q₀, CR.rep ξ q₀)) := inFrame_memberRep hξ₀ fun _ => J
    intro z
    obtain ⟨v, hv⟩ := hsurj z
    refine ⟨v, Eq.trans ?_ hv⟩
    rw [← hder]
    show (D v, L (CR.rep v q₀)) = _
    rw [e, hq₀]
    rfl
  obtain ⟨hfin', hk⟩ := finrank_ker_prod_add_two D.toLinearMap f hs
  have hk1 : Module.finrank ℝ (D.toLinearMap.prod f).ker = 1 := by omega
  have : Module.Free ℝ (D.toLinearMap.prod f).ker := Module.Free.of_divisionRing ℝ _
  obtain ⟨⟨η, hη⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hk1
  have hne' : η ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨q, hq, ℓ, hℓ⟩ : ∃ q ∈ HeegaardFloer.strip, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ,
      ℓ (CR.rep η q) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne' (Orientation.eq_zero_of_rep
      (Orientation.eq_zero_of_forms (fun x hx => CR.rep_of_notMem η hx) fun x hx ℓ => h x hx ℓ))
  have hbij : ∀ k : (Fin d → ℂ) →L[ℝ] ℝ, k (CR.rep η q) ≠ 0 →
      Function.Bijective fun v : StripSections d p => (D v, L (CR.rep v q₀), k (CR.rep v q)) :=
    fun k hk => (Equiv.prodAssoc _ _ _).bijective.comp
      (FarFloer.Signs.bijective_prod_of_ne_zero (D.toLinearMap.prod f)
        (evalForm hp hp' ⟨q, hq⟩ k).toLinearMap hs hη
        (fun v hv => (hspan ⟨v, hv⟩).imp fun _ h => congrArg Subtype.val h) hk)
  have hw := (move 0 w).2.2.1
  have hf := hS.isDecayingSection hc (move 0 w).2 hξ₀
  have hr := hS.isOver_chartRep hc (move 0 w).2 hξ₀
  have hq₀s : q₀ ∈ HeegaardFloer.strip := centre_sub_mem 0
  have hfr := fun k hk =>
    isFraming_memberRep_dotBorder hK hp hp' hF hc hw hf hξ₀.2 hq₀s hq (hbij k hk)
  rcases Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining hr (hfr ℓ hℓ) with
    h₁ | h₁
  · exact exists_positiveCoordinate_of_sign hI hS w hc hξ₀ hq (hbij ℓ hℓ) h₁
  have hℓ' : (-ℓ) (CR.rep η q) ≠ 0 := by simpa using hℓ
  obtain ⟨hηs, hDη⟩ := FarFloer.Signs.kernel_mem_stripSections hp hp' hF hK hc hw hf hξ₀.2
    (congrArg Prod.fst hη)
  refine exists_positiveCoordinate_of_sign hI hS w hc hξ₀ hq (hbij _ hℓ') ?_
  have key := familySign_dotBorder_mul_sign (o := o) hI hF hK.toIsTamedJoining hr (hfr ℓ hℓ)
    (hfr _ hℓ') hηs hDη (congrArg Prod.snd hη)
  rw [h₁] at key
  have e : ∀ {z : ℤ} {t : ℝ}, t ≠ 0 → z * (SignType.sign (-t) : ℤ) = -1 * (SignType.sign t : ℤ) →
      z = 1 := fun {z t} ht hz => by
    rcases lt_or_gt_of_ne ht with h₂ | h₂
    · simpa [sign_neg h₂, sign_pos (neg_pos.2 h₂)] using hz
    · simpa [sign_pos h₂, sign_neg (neg_neg_iff_pos.2 h₂)] using hz
  exact e hℓ key

omit [T2Space X] in
/-- The discs of a tamed path for two subsets with framings have Fredholm linearised equations. -/
theorem hasFredholmDiscs_of_extendsLocally (hF : F.ExtendsLocally) (hp : 2 < p) (hp' : p ≠ ⊤) :
    HasFredholmDiscs p Tα Tβ J := fun x y u hu Φ Ψ V W ρ R hc ξ hξ => by
  obtain ⟨hr, hlin⟩ := hT.linearisation_eq hJ hp hp' hu hc hξ
  have := (hJ.isTamedJoining 0).isFredholm hp hp' hF hr
  rw [hlin]
  exact this

/-- **A line chart.**  Near a regular disc of index three with a transverse condition the discs with
the condition are a one-manifold. -/
theorem exists_lineChart (hS : IsOrbitSetting p F J S φ) (w : h.members J c φ)
    (hidx : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 3)
    (hreg : h.IsRegularAt p Tα Tβ J (a : X) a' w.1) :
    ∃ e : OpenPartialHomeomorph (h.members J c φ) ℝ, w ∈ e.source := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hmem : h.members J c φ ⊆
      {u | IsDiscBetween Tα Tβ J (a : X) a' u ∧ stripForm u centre ∈ h.fibre c} :=
    fun u hu => ⟨((mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hu.1).1, hu.2⟩
  obtain ⟨e, he⟩ := h.exists_chart (n := 1) hT hJ hp hp'
    (hasFredholmDiscs_of_extendsLocally hT hJ hS.extendsLocally hp hp') ⟨w.1, hmem w.2⟩ hidx hreg
  have hι : Topology.IsOpenEmbedding (inclusion hmem) := .inclusion hmem <|
    isOpen_iff_mem_nhds.2 fun v hv => by
      obtain ⟨hvd, hvφ⟩ := (mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hv.1
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (hS.eventually_class v.1 hvd.isWhitneyDisk)] with v' hv'
      exact ⟨(mem_moduliSpace_iff hJ.1 a.2 a'.2).2
        ⟨v'.2.1, (hv' v'.2.1.isWhitneyDisk).trans hvφ⟩, v'.2.2⟩
  have : Nonempty (h.members J c φ) := ⟨w⟩
  let k : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  exact ⟨((hι.toOpenPartialHomeomorph _).trans e).transHomeomorph k, ⟨mem_univ _, he⟩⟩

end Disc

variable (h) in
/-- **The discs of index three with a transverse condition** are a one-manifold, oriented by the
positive coordinates. -/
theorem isOrientingFamily_positiveCoordinates (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : Orientation.IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (h𝒥 : ∀ K, Orientation.IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hreg : ∀ w ∈ h.members J c φ, IsRegularOfIndex p Tα Tβ J a a' w 3 ∧
      h.IsRegularAt p Tα Tβ J a a' w) :
    GLUB.IsOrientingFamily (h.positiveCoordinates o p J c φ) ∧
      ∀ w : h.members J c φ, ∃ Φ : OpenPartialHomeomorph (h.members J c φ) ℝ, w ∈ Φ.source := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ h𝒥 _ (hJ.scaled (left_mem_Icc.2 zero_le_one))
  refine ⟨⟨fun f hf => hf.1, fun f hf => hf.2.1, fun f hf => hf.2.2.1, fun w =>
    exists_positiveCoordinate hT hJ hI hS w (hreg w.1 w.2).1 (hreg w.1 w.2).2,
    fun f hf f' hf' w hw => ?_⟩, fun w => exists_lineChart hT hJ hS w (hreg w.1 w.2).1
      (hreg w.1 w.2).2⟩
  obtain ⟨τ, Φ, Ψ, V, W, ρ, R, ξ, p₀, ℓ, hc, hξ, hp₀, hb, hs, he⟩ := hf.2.2.2 w hw.1
  obtain ⟨τ', Φ', Ψ', V', W', ρ', R', ξ', p₀', ℓ', hc', hξ', hp₀', hb', hs', he'⟩ :=
    hf'.2.2.2 w hw.2
  rw [border_eq, append_complexBorder_evalBorder] at hs hs'
  obtain ⟨N, hN, hord⟩ := exists_nhds_order_iff (o := o) hI hS w hc hc' hξ hξ' hp₀ hp₀'
    (by rwa [inFrame_memberRep hξ]) (by rwa [inFrame_memberRep hξ']) (hs'.trans hs.symm)
  refine ⟨_, inter_mem hN (he.and he'), fun u hu v hv => ?_⟩
  rw [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
  exact hord u hu.1 v hv.1

end SeidelSmith.PointCondition
