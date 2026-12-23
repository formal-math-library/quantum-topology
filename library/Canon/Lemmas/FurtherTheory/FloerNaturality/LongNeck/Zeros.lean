/-
The regular zero of a glued equation with exact coefficients.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckRegular

/-!
# The regular zero of a long neck

Two nondegenerate joined pieces without normalisation are given, and families whose equations in
the glued chart have for long necks exactly the moved coefficients of the pieces on their sides.
Then for every long neck exactly one small increment of the spliced section solves the equation,
it tends to zero with the length of the neck, and the linearisation there is bijective.

## Main results

* `FloerAnalysis.Punctured.exists_regular_glued_zero`: the regular zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  [∀ k, CompleteSpace (G k)] [∀ k, Subsingleton (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)} {r R₀ B : ℝ}

/-- **The regular zero of a long neck.**  For families with exactly the moved coefficients of two
nondegenerate joined pieces without normalisation there is for every long neck one small
increment of the spliced section that solves the equation, and the linearisation there is
bijective. -/
theorem exists_regular_glued_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hrad : ∀ k, (P k).coeff.radius = r)
    (hreg : ∀ k, (P k).IsNondegenerate) (hP : IsJoinedPieces P R₀)
    (hK : ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B 0 ∧
        (∀ q a, c.a q a = triangleLead (glueTop T Φ₁ Φ₂)
          (fun _ : EuclideanSpace ℝ (Fin 0) => K T) q (0, a)) ∧
        ∀ q a, c.b q a = scaledZero (gluePunctures C T) (triangleZero (glueTop T Φ₁ Φ₂)
          fun _ : EuclideanSpace ℝ (Fin 0) => K T) q (0, a)) :
    ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∃ η : PuncturedSections d (hN.isSpaced hC) p,
        (∀ q, ‖rep η q‖ ≤ ε) ∧ (∀ q, ‖rep (gluedSection P hN + η) q‖ ≤ r) ∧
        gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + η) = 0 ∧
        Function.Bijective ((fderiv ℝ (puncturedMap
            (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
            (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T))
              (0, gluedSection P hN + η)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (PuncturedSections d (hN.isSpaced hC) p))) ∧
        ∀ ζ, gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + ζ) = 0 →
          (∀ q, ‖rep ζ q‖ ≤ m) → ζ = η := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hR' := isClosed_stripBoundarySpace (p := p) hp hp'
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
  obtain ⟨m, hm, hz⟩ := exists_glued_zero P hp' hR' hP hreg B
  obtain ⟨ε₀, hε₀, δ₁, hδ₁, hbij⟩ := exists_bijective_deriv_glued P hp' hR' hP hreg B
  obtain ⟨S, hS, hSb⟩ := exists_sup_bound_glued (fun k => (P k).jets) fun k => (P k).isStoredJets
  refine ⟨min m (r / 2), lt_min hm (half_pos hr0), fun ε hε => ?_⟩
  set b := min ε (min m (r / 4))
  have hb0 : 0 < b := lt_min hε (lt_min hm (by positivity))
  obtain ⟨δ, hδ, hev⟩ := hz (min ε₀ (b / (S + 1))) (lt_min hε₀ (div_pos hb0 (by linarith)))
  filter_upwards [hev, hbij, hK, eventually_ge_atTop (1 : ℝ)] with T hT hbij hKT hT₁ hN
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with x hx he
    exact ⟨hx.1.trans he.symm, hx.2⟩
  obtain ⟨c, hcg, ha, hb⟩ := hKT hN
  obtain ⟨η, hη, ⟨hop, -, -⟩, huniq⟩ := hT hN Jt hst c (hcg.mono hδ.le)
  have hrad' : c.radius = r := (hcg.radius_eq false).trans (hrad false)
  have hηq : ∀ q, ‖rep η q‖ ≤ b := fun q => by
    refine (norm_rep_le_of_ae_norm_le η (mul_nonneg hS (norm_nonneg η)) ?_ q).trans
      ((mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hS).trans ?_)
    · filter_upwards [hSb T hT₁ hN Jt hst η, hst η] with x hx he
      rwa [← he.1]
    · rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
  have hsol : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2 :=
    norm_rep_le_of_ae_norm_le _ (half_pos hr0).le (by
      filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst, hst (gluedSection P hN)]
        with x hx he
      rwa [← he.1])
  have hsum : ∀ (ζ : PuncturedSections d (hN.isSpaced hC) p) {a : ℝ}, (∀ q, ‖rep ζ q‖ ≤ a) →
      ∀ q, ‖rep (gluedSection P hN + ζ) q‖ ≤ r / 2 + a := fun ζ a hζ q => by
    rw [map_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hsol q) (hζ q))
  have hball : ∀ (ζ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ζ q‖ ≤ r / 2) →
      c.InBall Jt (gluedSection P hN + ζ) := fun ζ hζ => by
    filter_upwards [hJt (gluedSection P hN + ζ)] with x h₁
    rw [mem_closedBall_zero_iff, h₁.1, hrad']
    exact (hsum ζ hζ x).trans_eq (add_halves r)
  have hη₄ : ∀ q, ‖rep η q‖ ≤ r / 4 := fun q =>
    (hηq q).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hin := hball η fun q => (hη₄ q).trans (by linarith)
  refine ⟨η, fun q => (hηq q).trans (min_le_left _ _),
    fun q => (hsum η hη₄ q).trans (by linarith),
    (op_eq_puncturedMap hJt ha hb hin).symm.trans hop, ?_, fun ζ hζ hζm => ?_⟩
  · rw [fderiv_puncturedMap_comp_inr (hasFDerivAt_puncturedMap_slice (m := r / 4) hJt ha hb hin
      (by positivity) ?_)]
    · exact hbij hN Jt hst c (hcg.mono hδ₁.le) η (hη.trans (min_le_left _ _)) hin
    · filter_upwards [hJt (gluedSection P hN + η)] with x hx
      rw [hx.1, hrad']
      linarith [hsum η hη₄ x]
  · refine huniq ζ ((op_eq_puncturedMap hJt ha hb
      (hball ζ fun q => (hζm q).trans (min_le_right _ _))).trans hζ)
      (fun k => Subsingleton.elim _ _) ?_
    filter_upwards [hJt ζ] with x hx
    rw [hx.1]
    exact (hζm x).trans (min_le_left _ _)

end FloerAnalysis.Punctured
