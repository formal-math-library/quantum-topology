/-
The signs of isolated rectangles under a correspondence of their linearisations.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Rigid
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence

/-!
# Isolated rectangles under a correspondence

When the linearisations at readings of two rectangles correspond with a rate `κ` of the height,
and two orientations correspond on the framings with a sign `σ`, an isolated rectangle and its
image have signs that differ by `σ` times the sign of `κ`.  For a turn `κ` is negative and for two
turns it is one (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.bijective_target_of_correspondence`: bijectivity passes to the image.
* `FloerTheory.RectangleSigns.IsRectangleOrientation.rigidRectangleSign_correspondence`: the signs.
-/

open Set Metric HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Bijectivity passes to the target of a correspondence. -/
theorem bijective_target_of_correspondence {W W' E E' : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {D : ℝ × W →L[ℝ] E}
    {D' : ℝ × W' →L[ℝ] E'} {P : W →L[ℝ] W'} {Q : E ≃L[ℝ] E'} {κ : ℝ} {Δ : W'}
    (hP : Function.Bijective P) (hκ : κ ≠ 0)
    (hcor : ∀ t w, Q (D (t, w)) = D' (κ * t, P w + t • Δ)) (hD : Function.Bijective D) :
    Function.Bijective D' := by
  have hφ : Function.Bijective fun z : ℝ × W => (κ * z.1, P z.2 + z.1 • Δ) := by
    refine ⟨fun z z' h => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have e := mul_left_cancel₀ hκ h1
      simp only [e, add_left_inj] at h2
      exact Prod.ext e (hP.1 h2)
    · obtain ⟨w, hw⟩ := hP.2 (y.2 - (κ⁻¹ * y.1) • Δ)
      exact ⟨(κ⁻¹ * y.1, w), by simp [hw, hκ]⟩
  refine (Function.Bijective.of_comp_iff D' hφ).1 ?_
  rw [show D' ∘ (fun z : ℝ × W => (κ * z.1, P z.2 + z.1 • Δ)) = Q ∘ D from
    funext fun z => (hcor z.1 z.2).symm]
  exact Q.bijective.comp hD

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e a' b' c' e' : Fin d → Circle → S} {J J' : RectangleFields S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o o' : RectangleSignFunction S d}
  {q q' : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {h h' : ℝ} {hh : 1 / 5 ≤ h}
  {hh' : 1 / 5 ≤ h'} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {ξ : RectangleW d hh}
  {ξ' : RectangleW d hh'}

/-- **The signs of corresponding isolated rectangles.** -/
theorem IsRectangleOrientation.rigidRectangleSign_correspondence
    (ho : IsRectangleOrientation a b c e J M o)
    (ho' : IsRectangleOrientation a' b' c' e' J' M' o') (hq : q ∈ M) (hq' : q' ∈ M')
    (hr : IsRectangleReading a b c e J q hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading a' b' c' e' J' q' hh' Φ' Ψ' 0 ξ')
    (hD : Function.Bijective (heightLinearization J hh Φ 0 ξ)) {κ : ℝ} (hκ : κ ≠ 0)
    (P : RectangleW d hh ≃L[ℝ] RectangleW d hh') (Q : RectangleE d h ≃L[ℝ] RectangleE d h')
    {Δ : RectangleW d hh'}
    (hcor : ∀ t η, Q (heightLinearization J hh Φ 0 ξ (t, η)) =
      heightLinearization J' hh' Φ' 0 ξ' (κ * t, P η + t • Δ))
    {σ : ℤ} (hturn : ∀ g : RectangleBorder d hh,
      IsRectangleFraming g (sliceLinearization J hh Φ 0 ξ) →
      o' h' hh' Φ' 0 ξ' ((operatorEquiv P Q).push g) = σ * o h hh Φ 0 ξ g) :
    rigidRectangleSign a' b' c' e' J' o' q' =
      σ * (SignType.sign κ : ℤ) * rigidRectangleSign a b c e J o q := by
  have hD' := bijective_target_of_correspondence (P := (P : RectangleW d hh →L[ℝ] RectangleW d hh'))
    P.bijective hκ hcor hD
  have key := sign_heightBorder_of_correspondence (s := o' h' hh' Φ' 0 ξ') (s' := o h hh Φ 0 ξ)
    hcor (fun f g hf hg => ho'.mul_relSign q' hq' h' hh' Φ' Ψ' 0 ξ' f g hr' hf hg) hturn hκ hD'
  rw [(ho.rigidRectangleSign_eq hq hr hD).1, (ho'.rigidRectangleSign_eq hq' hr' hD').1]
  rcases lt_trichotomy κ 0 with hlt | h0 | hlt
  · rw [sign_neg hlt] at key ⊢
    simp only [SignType.coe_neg_one, mul_neg, mul_one] at key ⊢
    linarith
  · exact absurd h0 hκ
  · rw [sign_pos hlt] at key ⊢
    simpa using key

end FloerTheory.RectangleSigns

end
