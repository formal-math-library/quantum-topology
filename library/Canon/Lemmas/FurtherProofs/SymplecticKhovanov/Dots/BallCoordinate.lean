/-
A positive coordinate on the discs with a condition in a controlled ball.
-/
import Canon.Lemmas.FloerApplications.Signs.BallSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Coordinates

/-!
# A coordinate on a controlled ball

In a chart family the function of a condition is affine where the centre of a disc lies.  Let the
functional of a controlled ball of the equation be the values of its linear part there and of a form
at a point of the strip, and let the border of the two have one sign at all decaying sections of the
ball.  Then on the discs with the condition with a section in the ball that sign times the value of
the form is a positive coordinate.

## Main results

* `SeidelSmith.isFraming_complexBorder_of_mem_ball`, `SeidelSmith.isFraming_dotBorder_of_mem_ball`:
  framings.
* `SeidelSmith.PointCondition.mem_positiveCoordinates_of_ball`: the coordinate.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (fieldOperator)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep IsStraightJoining IsDecayingSection
  IsFamilyCoefficients)
open FarFloer.Signs (coordinate IsOrbitSetting)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r δ m M S : ℝ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {co : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
  {ℓc : StripSections d p →L[ℝ] G} {ξ₀ ζ : StripSections d p} {q q₀ : ℝ × ℝ}
  {L : (Fin d → ℂ) →L[ℝ] ℂ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}

section Framing

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hF : F.ExtendsLocally)
  (hK : IsStraightJoining Tα Tβ K S) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hco : IsFamilyCoefficients co Φ K r)
  (hb : GLUA.IsControlledBall hW.jets co ℓc ξ₀ δ m M) (hq : q ∈ HeegaardFloer.strip)
include hF hK hp hp' hc hco hb hq

/-- A complex form frames in a controlled ball whose functional is its value. -/
theorem isFraming_complexBorder_of_mem_ball {e : G → ℂ} (he : Function.Bijective e)
    (heℓ : ∀ w, e (ℓc w) = L (CR.rep w q)) (hζ : ζ ∈ ball ξ₀ δ)
    (hf : IsDecayingSection ρ (CR.rep ζ)) :
    (complexBorder q L).IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ K (CR.rep ζ)) K)
        (memberRep Φ K (CR.rep ζ)).potential) (stripSections d) (stripTargets d)
          (stripForms d) := by
  obtain ⟨u, hu, huf⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc a.2 a'.2 hf.isBallSection
  refine isFraming_memberRep_complexBorder hK hp hp' hF hc hu hf huf hq ?_
  convert (Function.bijective_id.prodMap he).comp
    (FarFloer.Signs.bijective_fderiv_equation_of_mem_ball hco hb hζ) using 2 with w
  exact Prod.ext rfl (heℓ w).symm

/-- A complex and a real form frame in a controlled ball whose functional is their values. -/
theorem isFraming_dotBorder_of_mem_ball (hq₀ : q₀ ∈ HeegaardFloer.strip) {e : G → ℂ × ℝ}
    (he : Function.Bijective e) (heℓ : ∀ w, e (ℓc w) = (L (CR.rep w q), ℓ (CR.rep w q₀)))
    (hζ : ζ ∈ ball ξ₀ δ) (hf : IsDecayingSection ρ (CR.rep ζ)) :
    (dotBorder q L q₀ ℓ).IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ K (CR.rep ζ)) K)
        (memberRep Φ K (CR.rep ζ)).potential) (stripSections d) (stripTargets d)
          (stripForms d) := by
  obtain ⟨u, hu, huf⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc a.2 a'.2 hf.isBallSection
  refine isFraming_memberRep_dotBorder hK hp hp' hF hc hu hf huf hq hq₀ ?_
  convert (Function.bijective_id.prodMap he).comp
    (FarFloer.Signs.bijective_fderiv_equation_of_mem_ball hco hb hζ) using 2 with w
  exact Prod.ext rfl (heℓ w).symm

end Framing

namespace PointCondition

variable {h : PointCondition d X} {c : ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- In a chart family in which the function is affine its derivative along sections is constant. -/
theorem IsStraightenedAt.inFrame_eq {x y : X} (hL : h.IsStraightenedAt c Φ ρ q L)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hq : q ∈ HeegaardFloer.strip)
    (hζ : CR.rep ζ q ∈ ball (0 : Fin d → ℂ) ρ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    h.inFrame (memberRep Φ K (CR.rep ζ)) q = L :=
  hL.form_comp_eq hc hq hζ

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (a : X) a'} {τ : ℝ}
  {e : G → ℂ × ℝ} {σ : ℤ}

/-- **The coordinate of a controlled ball.** -/
theorem mem_positiveCoordinates_of_ball (hI : Orientation.complexPath d X ∈ 𝒥)
    (hS : IsOrbitSetting p F J S φ) (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hL : h.IsStraightenedAt c Φ ρ (centre - (0, τ)) L)
    (hco : IsFamilyCoefficients co Φ (fun _ => J) r)
    (hb : GLUA.IsControlledBall hW.jets co ℓc ξ₀ δ m M) (hq₀ : q₀ ∈ HeegaardFloer.strip)
    (he : Function.Bijective e)
    (heℓ : ∀ w, e (ℓc w) = (L (CR.rep w (centre - (0, τ))), ℓ (CR.rep w q₀)))
    (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ ζ ∈ ball ξ₀ δ, IsDecayingSection ρ (CR.rep ζ) →
      Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ζ)) (fun _ => J)
        (dotBorder (centre - (0, τ)) L q₀ ℓ) = σ) :
    ({w : h.members J c φ | ∃ η ∈ ball ξ₀ δ, IsSectionOf Φ ρ η (translate τ w.1)},
      fun w : h.members J c φ => coordinate Ψ q₀ ((σ : ℝ) • ℓ) τ w.1) ∈
        h.positiveCoordinates o p J c φ := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight
  set q := centre - (0, τ)
  have hq : q ∈ HeegaardFloer.strip := centre_sub_mem τ
  have hσ0 : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hbij : ∀ η ∈ ball ξ₀ δ, Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) η v, L (CR.rep v q),
        ((σ : ℝ) • ℓ) (CR.rep v q₀)) := fun η hη => by
    convert (Function.bijective_id.prodMap ((Function.bijective_id.prodMap
      (mulLeft_bijective₀ (σ : ℝ) hσ0)).comp he)).comp
        (FarFloer.Signs.bijective_fderiv_equation_of_mem_ball hco hb hη) using 2 with v
    exact Prod.ext rfl (by simp [heℓ])
  have hin : ∀ {η : StripSections d p} {w : C(closedBall (0 : ℂ) 1, X)},
      IsSectionOf Φ ρ η w → h.inFrame (memberRep Φ (fun _ => J) (CR.rep η)) q = L := fun hη =>
    hL.inFrame_eq hc hq (hη.mem_ball q) _
  refine ⟨isOpen_iff_mem_nhds.2 ?_, fun w hw => ?_, fun u hu u' hu' he' => ?_, fun w hw => ?_⟩
  · rintro w ⟨η, hη, hsec⟩
    obtain ⟨g, -, -, -, -, -, -, hnear⟩ :=
      exists_section_inverse hS hc w hsec hq₀ (by rw [hin hsec]; exact hbij η hη)
    filter_upwards [hnear _ (isOpen_ball.mem_nhds hη)] with w' hw' using ⟨_, hw'⟩
  · obtain ⟨η, -, hsec⟩ := hw
    exact ((continuousAt_coordinate hc hsec hq₀ _).comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  · obtain ⟨η, hη, hsec⟩ := hu
    obtain ⟨η', hη', hsec'⟩ := hu'
    have hop : ∀ {u : h.members J c φ} {η}, η ∈ ball ξ₀ δ →
        IsSectionOf Φ ρ η (translate τ u.1) → co.op hW.jets η = 0 := fun {u η} hη hs => by
      rw [hco.op_eq_equation (hb.inBall η (ball_subset_closedBall hη))]
      exact TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hc
        hS.isPath.1 (move τ u).2.2.2.2 hs
    have h0 : ∀ {u : h.members J c φ} {η : StripSections d p},
        IsSectionOf Φ ρ η (translate τ u.1) → L (CR.rep η q) = 0 := fun {u η} hs => by
      have h₁ := (hL _ (hs.mem_ball q)).2
      rw [← hs.2 q hq, stripForm_translate_centre, u.2.2.2] at h₁
      simpa using h₁
    have hℓ : ℓ (CR.rep η q₀) = ℓ (CR.rep η' q₀) := by
      have := (FarFloer.Signs.coordinate_eq hc hsec hq₀ _).symm.trans
        (he'.trans (FarFloer.Signs.coordinate_eq hc hsec' hq₀ _))
      simpa [hσ0] using this
    obtain rfl : η = η' := hb.eq_of_op_eq (ball_subset_closedBall hη)
      (ball_subset_closedBall hη') ((hop hη hsec).trans (hop hη' hsec').symm)
      (he.1 (by rw [heℓ, heℓ, hℓ, h0 hsec, h0 hsec']))
    exact eq_of_isSectionOf hsec hsec'
  obtain ⟨η, hη, hsec⟩ := hw
  have hf := hS.isDecayingSection hc (move τ w).2 hsec
  have hb₁ := hbij η hη
  refine ⟨τ, Φ, Ψ, V, W, ρ, R, η, q₀, (σ : ℝ) • ℓ, hc, hsec, hq₀, ?_, ?_, .rfl⟩
  · rw [← hin hsec, inFrame_memberRep hsec] at hb₁
    exact hb₁
  rw [border_eq, append_complexBorder_evalBorder, hin hsec]
  have hs := hsign η hη hf
  rcases hσ with rfl | rfl
  · simpa using hs
  have hw := (move τ w).2.2.1
  have hr : (memberRep Φ (fun _ => J) (CR.rep η)).IsOver φ :=
    hS.isOver_chartRep hc (move τ w).2 hsec
  have hfr := isFraming_dotBorder_of_mem_ball hF hK hp hp' hc hco hb hq hq₀ he heℓ hη hf
  have hfr' := isFraming_memberRep_dotBorder hK hp hp' hF hc hw hf hsec.2 hq hq₀ hb₁
  obtain ⟨κ, hκ⟩ := hb₁.2 (0, 0, 1)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hκ
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  obtain ⟨hκs, hDκ⟩ := FarFloer.Signs.kernel_mem_stripSections hp hp' hF hK hc hw hf hsec.2 h₁
  have key := familySign_dotBorder_mul_sign (o := o) hI hF hK.toIsTamedJoining hr hfr hfr' hκs hDκ
    h₂
  have h₃ : (((-1 : ℤ) : ℝ) • ℓ) (CR.rep κ q₀) = 1 := h₃
  have h₄ : ℓ (CR.rep κ q₀) = -1 := by
    simp only [Int.cast_neg, Int.cast_one, smul_apply, smul_eq_mul] at h₃
    linarith
  rw [h₃, h₄, hs, sign_one, sign_neg neg_one_lt_zero] at key
  simpa using key

end PointCondition

end SeidelSmith
