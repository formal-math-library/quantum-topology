/-
The direction of a curve of discs with a condition near two spliced discs.
-/
import Canon.Lemmas.FloerApplications.Signs.SplicedDirection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.BallCoordinate
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CentreGlue

/-!
# The direction near two spliced discs

A curve of discs with a condition on the centre that along short intervals stays near the splices of
two discs runs in the positive direction times the sign of the ball around them, according as a form
at a point of the glued chart grows or falls along such intervals.

## Main results

* `SeidelSmith.PointCondition.forall_isDirectedAt_of_splices`: the direction.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (glueJoining)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (memberRep IsDecayingSection IsFamilyCoefficients)
open FarFloer.Signs (coordinate IsOrbitSetting)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- A path glued with itself is constant in time. -/
theorem glueJoining_const (T : ℝ) : glueJoining (fun _ => J) (fun _ => J) T = fun _ => J :=
  funext fun t => by simp [glueJoining]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {h : PointCondition d X} {c : ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r S : ℝ}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' a'' : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (a : X) a''} {P₁ P₂ : GLUA.Piece hW}
  {L : (Fin d → ℂ) →L[ℝ] ℂ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [Fact (1 ≤ p)] in
/-- The spliced coefficients are those of the glued chart family. -/
theorem isFamilyCoefficients_glue_const {x y z : X}
    {c₁ c₂ : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
    (hj : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) {T : ℝ} (hT : R < T)
    (hr : r < ρ) (hc₁ : IsFamilyCoefficients c₁ Φ₁ (fun _ => J) r)
    (hc₂ : IsFamilyCoefficients c₂ Φ₂ (fun _ => J) r) :
    IsFamilyCoefficients (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T)
      (GLUB.glueTime T Φ₁ Φ₂) (fun _ => J) r := by
  simpa only [glueJoining_const] using FarFloer.Signs.isFamilyCoefficients_glue hj hT hr hc₁ hc₂

/-- **The direction near two spliced discs.** -/
theorem forall_isDirectedAt_of_splices (hI : Orientation.complexPath d X ∈ 𝒥)
    (hS : IsOrbitSetting p F J S χ) (hC : GLUB.IsOrientingFamily (h.positiveCoordinates o p J c χ))
    (hj : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ (fun _ => J) r)
    (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ (fun _ => J) r) (hP : GLUA.IsJoined P₁ P₂ R')
    (hf₁ : IsDecayingSection ρ (CR.rep P₁.sol)) (hf₂ : IsDecayingSection ρ (CR.rep P₂.sol))
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (hu₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁ q = Φ₁ (q, CR.rep P₁.sol q))
    (hu₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂ q = Φ₂ (q, CR.rep P₂.sol q)) {τ : ℝ → ℝ}
    (hL : ∀ᶠ T in atTop, h.IsStraightenedAt c (GLUB.glueTime T Φ₁ Φ₂) ρ (centre - (0, τ T)) L)
    {q₀ : ℝ → ℝ × ℝ} (hq₀ : ∀ T, q₀ T ∈ HeegaardFloer.strip)
    {e : (Fin P₁.rank → ℝ) × (Fin P₂.rank → ℝ) → ℂ × ℝ} (he : Function.Bijective e)
    (heℓ : ∀ T w, e (GLUA.splicedFunctional P₁ P₂ T w) =
      (L (CR.rep w (centre - (0, τ T))), ℓ (CR.rep w (q₀ T)))) {C : ℝ}
    (hfun : ∀ (T m' : ℝ) (w : StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') →
        ‖GLUA.splicedFunctional P₁ P₂ T w‖ ≤ C * m')
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hball : ∃ δ > 0, ∃ m > 0, ∃ M, ∀ᶠ T in atTop,
      GLUA.IsControlledBall hW.jets
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M ∧
      ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ, IsDecayingSection ρ (CR.rep ζ) →
        Orientation.familySign o χ (memberRep (GLUB.glueTime T Φ₁ Φ₂) (fun _ => J) (CR.rep ζ))
          (fun _ => J) (dotBorder (centre - (0, τ T)) L (q₀ T) ℓ) = σ)
    {γ : ℝ → h.members J c χ} {l₀ : ℝ} (hc : ContinuousOn γ (Ioi l₀)) (hi : InjOn γ (Ioi l₀))
    {σ' : ℤ} (hσ' : σ' = 1 ∨ σ' = -1)
    (hγ : ∀ ε > 0, ∀ᶠ T in atTop, ∃ l₁ > l₀, ∃ l₂ > l₁,
      (∀ l ∈ Icc l₁ l₂, ∀ s t, dist (GLUB.stripCurve id (translate (τ T) (γ l).1) s t)
        (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) ∧
      (σ' : ℝ) * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ℓ (τ T) (γ l₁).1 <
        σ' * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ℓ (τ T) (γ l₂).1)
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (h.positiveCoordinates o p J c χ) γ (σ' * σ) l := by
  have hp' := hS.ne_top
  have hK := hS.straight
  have hK₀ := hK.of_path ⟨0, rfl⟩ 0
  obtain ⟨δ, hδ, m, hm, M, hb⟩ := hball
  obtain ⟨ε, hε, hmem⟩ := FarFloer.Signs.exists_section_near_splicedSection hp' hK₀ hK₀ rfl hj hr
    hc₁ hc₂ hP hf₁ hf₂ hu₁ hu₂ hδ hm (hb.mono fun _ hT => hT.1) hfun
  obtain ⟨T, ⟨⟨⟨hTb, hsign⟩, hTmem⟩, hTR, hTL⟩, l₁, hl₁, l₂, hl₂, hnear, hlt⟩ :=
    (((hb.and hmem).and ((eventually_gt_atTop R).and hL)).and (hγ ε hε)).exists
  have hcC := mem_positiveCoordinates_of_ball (o := o) hI hS (hj.isDiscChart_glue hTR) hTL
    (isFamilyCoefficients_glue_const hj hTR hr hc₁ hc₂) hTb (hq₀ T) he (heℓ T) hσ hsign
  refine FarFloer.Signs.forall_isDirectedAt_of_increase hC hc hi ?_ hcC hl₁ hl₂ (fun u hu => ?_) ?_
    hl
  · rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp
  · have hv := (move (τ T) (γ u)).2
    obtain ⟨hsm, hen⟩ := hS.discs _ hv
    refine hTmem (φ := χ) _ ?_ hsm hen (hnear u hu)
    rw [glueJoining_const]
    exact (mem_discs_const_iff hS.isPath).2 hv
  have hmul : ∀ w : C(closedBall (0 : ℂ) 1, X),
      ((σ' * σ : ℤ) : ℝ) * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ((σ : ℝ) • ℓ) (τ T) w =
        σ' * coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (q₀ T) ℓ (τ T) w := fun w => by
    simp only [coordinate, smul_apply, smul_eq_mul]
    rcases hσ with rfl | rfl <;> push_cast <;> ring
  simp only [hmul]
  exact hlt

end SeidelSmith.PointCondition
