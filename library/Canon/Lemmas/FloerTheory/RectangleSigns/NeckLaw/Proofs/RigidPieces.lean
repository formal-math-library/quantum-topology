/-
Lemmas only: the pieces at a neck as rigid pieces of their triangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomPieces

/-!
# The pieces at a neck are rigid

A nondegenerate piece without normalisation that is, in a chart family, a triangle of its family is
rigid: the linearisation is bijective and the empty border has the sign of the triangle.

## Main results

* `FloerTheory.RectangleSigns.isRigidPiece_of_nondegenerate`: the piece.
-/

open Set Metric Filter MeasureTheory HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)
open FarFloer.Signs
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(closedBall (0 : ℂ) 1, X)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Q : PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ)}

/-- **A nondegenerate piece without normalisation is a rigid piece** of the triangle that it reads,
if the triangles of the class are good. -/
theorem isRigidPiece_of_nondegenerate (hp : 2 < p) (hp' : p ≠ ⊤) (hK : K ∈ 𝒦)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) (hQ : Q.IsNondegenerate)
    (hrad : Q.coeff.radius = r) (hr : r < ρ)
    (ha : ∀ q w, Q.coeff.a q w =
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hb : ∀ q w, Q.coeff.b q w = Punctured.scaledZero {(0 : ℝ)}
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hsol : ∀ q ∈ FloerAnalysis.triangleStrip, stripForm u q = Φ (q, rep Q.sol q))
    (hgood : ∀ ξ : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ ρ (rep ξ) u →
      rep ξ ∈ triangleSections d ∧
        Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ) = 0) :
    IsRigidPiece o K ψ u Φ ρ r Q := by
  have hr0 : 0 < r := hrad ▸ Q.coeff.radius_pos
  have hstored : ∀ ξ : PuncturedSections d isSpaced_zero p,
      ∀ᵐ z ∂puncturedMeasure {(0 : ℝ)}, Q.jets.val ξ z = rep ξ z ∧
        Q.jets.ds ξ z = ((ξ : Lp (TR.Jet d) p (puncturedMeasure {(0 : ℝ)})) z).2.1 ∧
        Q.jets.dt ξ z = ((ξ : Lp (TR.Jet d) p (puncturedMeasure {(0 : ℝ)})) z).2.2 :=
    fun ξ => by
    filter_upwards [Q.isStoredJets ξ, Punctured.rep_ae_eq ξ] with z h₁ h₂
    exact ⟨h₁.1.trans h₂, h₁.2⟩
  have hle : ∀ q, ‖rep Q.sol q‖ ≤ r / 2 := by
    refine Punctured.norm_rep_le_of_ae_norm_le Q.sol (by positivity) ?_
    filter_upwards [Q.ae_norm_sol_le, Q.isStoredJets Q.sol] with z h₁ h₂
    rw [← hrad, ← h₂.1]
    exact h₁
  have hsec : IsTriangleSection Φ ρ (rep Q.sol) u :=
    ⟨⟨r / 2, by linarith, fun q _ => hle q⟩, hsol⟩
  obtain ⟨hgd, hzero⟩ := hgood _ hsec
  have hd : HasFDerivAt (triangleEquation (p := p) Φ K) (Q.coeff.deriv Q.jets Q.inBall) Q.sol := by
    refine Punctured.hasFDerivAt_puncturedMap_slice hstored ha hb Q.inBall (m := r / 2)
      (by positivity) ?_
    filter_upwards [Q.ae_norm_sol_le] with z hz
    rw [hrad] at hz ⊢
    linarith
  obtain ⟨e, he⟩ := hQ
  have hbij : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) Q.sol) := by
    rw [hd.fderiv]
    refine ⟨fun ξ η hξη => e.injective ?_, fun f => ?_⟩
    · rw [he, he]
      exact Prod.ext hξη (Subsingleton.elim _ _)
    · obtain ⟨ξ, hξ⟩ := e.surjective (f, 0)
      exact ⟨ξ, congrArg Prod.fst ((he ξ).symm.trans hξ)⟩
  exact ⟨⟨e, he⟩, hrad, ha, hb, hsec, hgd, fun q => by linarith [hle q], hbij,
    sign_noBorder_eq_triangleSign o rfl hS hK hp hp' hu hc hsec hgd hzero hbij⟩

end FloerTheory.RectangleSigns

end
