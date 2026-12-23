/-
The linearised equation along a rectangle and along the turned one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Space
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ChangedEquation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedReading

/-!
# The turn conjugates the linearised equations

At a rectangle of the dual height read in a chart family and the turned rectangle read in another,
both at the height of the chart, the derivatives of the equations in the sections are conjugate.
On the sections the isomorphism is the derivative of the change of charts times the value at the
turned point, and on the right-hand sides this times the factor of the change of variable.

## Main results

* `FloerTheory.RectangleSigns.exists_turnConjugation`: **the conjugation**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The turn on the right-hand sides** for a field of structures at the dual height. -/
theorem exists_turnFields {d : ℕ} {k : ℝ} (hk : 0 < k)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : Punctured.IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) :
    ∃ Q : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k, ∀ f,
      ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
        conjAction (A (holoMap (turnStrip k) x))
          (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) x)
          (f (holoMap (turnStrip k) x)) := by
  have hmaps := (isEndShift_turnStrip hk).mapsTo_interior
  have hAT : Punctured.IsPuncturedTerm fun x => A (holoMap (turnStrip k) x) - Gauge.mulI d :=
    ⟨hA.continuousOn.comp
      ((continuousOn_holoMap_turnStrip k).mono Punctured.interior_strip_subset) hmaps,
      hA.bounded.choose, fun x hx => hA.bounded.choose_spec _ (hmaps hx)⟩
  exact ⟨turnFields hk hAT hA (fun x hx => hsq _ (hmaps hx)) hsq fun _ _ => rfl,
    fun f => coeFn_changeFields (isWeightChange_turnStrip hk) hAT f⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d} {k : ℝ}
  {x y z v x₂ y₂ z₂ v₂ : SymmetricProductSpace S d}
  {M M₂ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}

/-- **The turn conjugates the linearised equations** along a rectangle of the dual height and
along the turned rectangle.  A section goes to the one with the same tangent vectors at the turned
points, and a right-hand side is carried by the same maps and the factor of the change of
variable. -/
theorem exists_turnConjugation (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (hS : IsRectangleSpace a b c e J x y z v M)
    (hS₂ : IsRectangleSpace b c e a (turnedFamily J) x₂ y₂ z₂ v₂ M₂)
    {ξ : RectangleW d hk'} {ξ' : RectangleW d hk}
    (hr : IsRectangleReading a b c e J q hk' Φ Ψ 0 ξ)
    (hr' : IsRectangleReading b c e a (turnedFamily J) (turnPair q) hk Φ' Ψ' 0 ξ') :
    ∃ (P : RectangleW d hk' ≃L[ℝ] RectangleW d hk)
      (Q : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k),
      (∀ η, Q (sliceLinearization J hk' Φ 0 ξ η) =
        sliceLinearization (turnedFamily J) hk Φ' 0 ξ' (P η)) ∧
      (∀ η, ∀ p ∈ interior strip,
        GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p) (Punctured.rep (P η) p) =
          GLUB.fibreDeriv Φ
            (holoMap (turnStrip k) p, Punctured.rep ξ (holoMap (turnStrip k) p))
            (Punctured.rep η (holoMap (turnStrip k) p))) ∧
      ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun p =>
        (GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p)).inverse (GLUB.fibreDeriv Φ
          (holoMap (turnStrip k) p, Punctured.rep ξ (holoMap (turnStrip k) p))
          (conjAction (rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (holoMap (turnStrip k) p) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) p)))
            (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) p)
            (f (holoMap (turnStrip k) p)))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hδ, -⟩ := id hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hδ', -⟩ := id hr'
  obtain ⟨x', y', z', v', V, V', W, W', ρ, ρ', R, R', O, g, hc, hc', hO, hsub, hg, hgc, hξ, hξ',
    hsq, hsη, hsξ', h0, hT, hinv, B', hB'⟩ := exists_turnedReading hk hk' hr hr'
  obtain ⟨R₁, hab⟩ := hS.coeff x' y' z' v' (dualHeight k) hk' Φ Ψ V W ρ R hc
  obtain ⟨R₂, hab'⟩ := hS₂.coeff y' z' v' x' k hk Φ' Ψ' V' W' ρ' R' hc'
  have hk0 := pos_of_fifth_le hk
  have hW := isWeightChange_turnStrip hk0
  have hc0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ
        Ioo (-bandRadius (dualHeight k)) (bandRadius (dualHeight k)) := ⟨trivial, abs_lt.1 hδ⟩
  have hc0' : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius k) (bandRadius k) :=
    ⟨trivial, abs_lt.1 hδ'⟩
  obtain ⟨hA, hA2⟩ := isPuncturedTerm_lead hab hc0 hξ
  obtain ⟨Q₀, hQ₀⟩ := exists_turnFields hk0 hA hA2
  have hΛ : ∀ η, ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Punctured.rep (turnSections (d := d) hk hk' η) p =
        Punctured.rep η (holoMap (turnStrip k) p) := fun η p hp => rep_turnSections η hp
  exact exists_changeConjugation hc.isChartFamily hc'.isChartFamily hO hg hgc hT hsη hsξ' hab hab'
    hc0 hc0' hξ hξ' hsq (fun p hp => turnedFamily_trianglePoint hk0 hp) h0 hW
    (fun η => coe_turnSections η) hΛ hinv ⟨B', hB'⟩ Q₀ hQ₀

end FloerTheory.RectangleSigns

end
