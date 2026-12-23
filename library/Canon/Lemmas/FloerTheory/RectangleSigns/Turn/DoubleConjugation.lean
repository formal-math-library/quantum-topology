/-
The linearised equation along a rectangle and along the rectangle turned twice.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Space
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ChangedEquation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleReading

/-!
# The double turn conjugates the linearised equations

At a rectangle and the rectangle turned twice, read in two chart families at one height, the
derivatives of the equations in the sections are conjugate.  On the sections the isomorphism is the
derivative of the change of charts times the value at the doubly turned point, and on the
right-hand sides this times the factor of the change of variable.

## Main results

* `FloerTheory.RectangleSigns.exists_doubleTurnConjugation`: **the conjugation**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The double turn on the right-hand sides** for a field of structures. -/
theorem exists_doubleFields {d : ℕ} {H : ℝ} (hH : 0 < H)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : Punctured.IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) :
    ∃ Q : RectangleE d H ≃L[ℝ] RectangleE d H, ∀ f,
      ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
        conjAction (A (holoMap (doubleTurn H) x))
          (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) x)
          (f (holoMap (doubleTurn H) x)) := by
  have hmaps := (isEndShift_doubleTurn hH).mapsTo_interior
  have hAT : Punctured.IsPuncturedTerm fun x => A (holoMap (doubleTurn H) x) - Gauge.mulI d :=
    ⟨hA.continuousOn.comp
      ((continuousOn_holoMap_doubleTurn hH).mono Punctured.interior_strip_subset) hmaps,
      hA.bounded.choose, fun x hx => hA.bounded.choose_spec _ (hmaps hx)⟩
  exact ⟨doubleFields hH hAT hA (fun x hx => hsq _ (hmaps hx)) hsq fun _ _ => rfl,
    fun f => coeFn_doubleFields hH hAT hA (fun x hx => hsq _ (hmaps hx)) hsq (fun _ _ => rfl) f⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d} {H : ℝ}
  {x y z v x₂ y₂ z₂ v₂ : SymmetricProductSpace S d}
  {M M₂ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}

/-- **The double turn conjugates the linearised equations** along a rectangle and along the
rectangle turned twice, at one height.  A section goes to the one with the same tangent vectors at
the doubly turned points, and a right-hand side is carried by the same maps and the factor of the
change of variable. -/
theorem exists_doubleTurnConjugation (hh : 1 / 5 ≤ H)
    (hS : IsRectangleSpace a b c e J x y z v M)
    (hS₂ : IsRectangleSpace c e a b (turnedFamily (turnedFamily J)) x₂ y₂ z₂ v₂ M₂)
    {ξ ξ' : RectangleW d hh} (hr : IsRectangleReading a b c e J q hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading c e a b (turnedFamily (turnedFamily J)) (turnPair (turnPair q)) hh
      Φ' Ψ' 0 ξ') :
    ∃ (P : RectangleW d hh ≃L[ℝ] RectangleW d hh) (Q : RectangleE d H ≃L[ℝ] RectangleE d H),
      (∀ η, Q (sliceLinearization J hh Φ 0 ξ η) =
        sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ' (P η)) ∧
      (∀ η, ∀ p ∈ interior strip,
        GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p) (Punctured.rep (P η) p) =
          GLUB.fibreDeriv Φ
            (holoMap (doubleTurn H) p, Punctured.rep ξ (holoMap (doubleTurn H) p))
            (Punctured.rep η (holoMap (doubleTurn H) p))) ∧
      ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun p =>
        (GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p)).inverse (GLUB.fibreDeriv Φ
          (holoMap (doubleTurn H) p, Punctured.rep ξ (holoMap (doubleTurn H) p))
          (conjAction (rectangleLead H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (holoMap (doubleTurn H) p) ((0, 0), Punctured.rep ξ (holoMap (doubleTurn H) p)))
            (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) p)
            (f (holoMap (doubleTurn H) p)))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hδ, -⟩ := id hr
  obtain ⟨x', y', z', v', V, V', W, W', ρ, ρ', R, R', O, g, hc, hc', hO, hg, hgc, hξ, hξ',
    hsq, hsη, hsξ', h0, hT, hinv, B', hB'⟩ := exists_doubledReading hh hr hr'
  obtain ⟨R₁, hab⟩ := hS.coeff x' y' z' v' H hh Φ Ψ V W ρ R hc
  obtain ⟨R₂, hab'⟩ := hS₂.coeff z' v' x' y' H hh Φ' Ψ' V' W' ρ' R' hc'
  have hH := pos_of_fifth_le hh
  have hc0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius H) (bandRadius H) :=
    ⟨trivial, abs_lt.1 hδ⟩
  obtain ⟨hA, hA2⟩ := isPuncturedTerm_lead hab hc0 hξ
  obtain ⟨Q₀, hQ₀⟩ := exists_doubleFields hH hA hA2
  exact exists_changeConjugation hc.isChartFamily hc'.isChartFamily hO hg hgc hT hsη hsξ' hab hab'
    hc0 hc0 hξ hξ' hsq (fun p hp => turnedFamily_twice_trianglePoint hH hp) h0
    (isWeightChange_doubleTurn hH) (fun η => coe_doubleSections η)
    (fun η p hp => rep_doubleSections η hp) hinv ⟨B', hB'⟩ Q₀ hQ₀

end FloerTheory.RectangleSigns

end
