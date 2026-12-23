/-
The piece of a disc in turned angles: its gauge, fields, operators and orientation along the
scaling.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscFrame
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscPath
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscTurn

/-!
# The piece of a disc

A static representative of a disc has a gauge that stands still near its ends for the angles
shifted by the turns of the rectangle.  Read in it the scaled fields are bounded and continuous,
the identity is a gauge, and the orientation along the scaling ends with that of the disc, with
the form of an evaluation read in the gauge.

## Main results

* `FloerTheory.RectangleSigns.exists_static_turned_gauge`: the gauge.
* `FloerTheory.RectangleSigns.exists_discData`: the piece.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured FarFloer.Signs
open FloerAnalysis.Continuation (evalBorder)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A field equal at equal signs of the time beyond a bound stands still after a rotation that
sees only the abscissa. -/
theorem static_mul_turn {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R' : ℝ}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| → G (s, t) = G (s, t'))
    (θ : Fin d → ℝ) : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G (s, t) * TR.endRotation θ ((s, t) : ℝ × ℝ).1 =
        G (s, t') * TR.endRotation θ ((s, t') : ℝ × ℝ).1 :=
  fun s hs t t' h ht ht' => by rw [hG s hs t t' h ht ht']

variable (k₁ : ℤ) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
include hF hr

/-- **A gauge for the shifted angles that stands still** near the ends of a static
representative. -/
theorem exists_static_turned_gauge (hst : r.IsStaticBeyond R) :
    ∃ (k₂ : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R' : ℝ),
      IsGauge (shiftAngle F k₁) r x y k₂ G ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| → G (s, t) = G (s, t') := by
  obtain ⟨k, G, hG, hGs⟩ := exists_gauge hF hr
  obtain ⟨R', hR'⟩ := hGs R hst
  exact ⟨k, _, R', isGauge_mul_turn hr hG k₁, static_mul_turn hR' _⟩

/-- **The piece of a disc** in a gauge for the shifted angles. -/
theorem exists_discData {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hJ : IsTamedPath Tα Tβ J) (hsys : IsSignSystem sgn) {k₂ : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R' : ℝ}
    (hG : IsGauge (shiftAngle F k₁) r x y k₂ G)
    (hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| → G (s, t) = G (s, t'))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (evalBorder p₀ ℓ).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ (L₂ : ℝ → PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4 →L[ℝ]
        MeasureTheory.Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ)))
      (o₂ : ℝ → StripBorder d → ℤ),
      ((∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ interior strip,
          ‖lead (gaugedRep r J G) (Scaling.scaledPath (fun _ _ => τ) J) p‖ ≤ M) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn
          (lead (gaugedRep r J G) (Scaling.scaledPath (fun _ _ => τ) J)) (interior strip)) ∧
        ContinuousOn (gaugedRep r J G).potential (interior strip)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, IsLeadMap (lead (gaugedRep r J G)
        (Scaling.scaledPath (fun _ _ => τ) J)) (gaugedRep r J G).potential (L₂ τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, (spacedStripRealisation two_lt_four four_ne_top).Realises
        (scalingOperator (gaugedRep r J G) J τ) (L₂ τ) ∧ IsFredholm (L₂ τ)) ∧
      ContinuousOn L₂ (Icc 0 1) ∧ L₂ 0 = spacedStripMap (gaugedRep r J G).potential ∧
      IsPotential (shiftEnd k₁ (F.angle x)) (shiftEnd k₂ (shiftEnd k₁ (F.angle y)))
        (gaugedRep r J G).potential ∧
      IsPathSign (sectionSubmodule d) (targetSubmodule d) (stripForms d)
        (scalingOperator (gaugedRep r J G) J) o₂ ∧
      (∀ g : StripBorder d, g.IsFraming (scalingOperator (gaugedRep r J G) J 0)
        (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d) (stripForms d) →
          IsModelFraming g (gaugedRep r J G).potential ∧ o₂ 0 g =
            sgn (shiftEnd k₁ (F.angle x)) (shiftEnd k₂ (shiftEnd k₁ (F.angle y)))
              (gaugedRep r J G).potential g) ∧
      (evalBorder p₀ (ℓ.comp (G p₀))).IsFraming (scalingOperator (gaugedRep r J G) J 1)
        (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d) (stripForms d) ∧
      o₂ 1 (evalBorder p₀ (ℓ.comp (G p₀))) = orientationSign sgn F x y J r (evalBorder p₀ ℓ) := by
  have hsgn : IsModelSigns sgn := hsys.isModelSign
  have hF' : (shiftAngle F k₁).ExtendsLocally := hF
  have hq := isOver_gaugedRep hJ hr hG hst
  set q := gaugedRep r J G
  obtain ⟨hfr, hor⟩ := orientationSign_gaugedRep hJ hr hG hst hF' hsgn hsys.translate hp₀ hb
  obtain ⟨L₂, o₂, hL, hc, h0, hS, ho, hs₀, h1⟩ :=
    exists_discPath hJ hF' hq hsgn (isGauge_gaugedRep hG)
  have hone : scalingOperator q J 1 = q.operator J := hJ.scalingOperator_one q
  have hlead : IsSupContinuous (fun τ => lead q (Scaling.scaledPath (fun _ _ => τ) J))
      (Icc (0 : ℝ) 1) :=
    isSupContinuous_lead (r := fun _ => q) (g := fun _ => (0 : ℝ)) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hq) (isContinuousFamily_const hq)
      (fun z => continuousOn_coefficients_scaled continuousOn_const (fun _ _ => hJ) continuousOn_id
        (mapsTo_id _) z) isCompact_Icc
  have hb₀ : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasBoundedDeriv (lead q (Scaling.scaledPath (fun _ _ => τ) J)) strip := fun τ hτ =>
    hasBoundedDeriv_of_uniform (hasUniformDerivBounds_coefficients hq (hJ.scaled hτ).1).1
  obtain ⟨M, -, hM⟩ := hlead.exists_bound isCompact_Icc fun τ hτ => by
    obtain ⟨C, hC⟩ := (hb₀ τ hτ).2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  refine ⟨L₂, o₂, ⟨⟨M, fun τ hτ p hp => hM τ hτ p (interior_subset hp)⟩,
      fun τ hτ => (hb₀ τ hτ).1.continuousOn.mono interior_subset,
      ((hasBoundedDeriv_of_uniform (hasUniformDerivBounds_coefficients hq hJ.1).2).1.continuousOn
        ).mono interior_subset⟩,
    fun τ hτ => (hL τ hτ).1, fun τ hτ => (hL τ hτ).2, hc, h0, hS, ho, hs₀, hone ▸ hfr, ?_⟩
  rw [h1 _ hfr, hor, orientationSign_shiftAngle hJ hF hr hsys k₁]

end FloerTheory.RectangleSigns

end
