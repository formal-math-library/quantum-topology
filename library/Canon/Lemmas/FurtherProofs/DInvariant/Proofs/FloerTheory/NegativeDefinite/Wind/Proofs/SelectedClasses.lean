import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.RankOne

/-!
# Classes selected by their Chern value

On the triple of a pushed frame let the classes of triangles be sorted by their Chern values on a
domain of nonzero square, values that splicing of discs keeps.  Two classes of one value, with
their first and third vertices joined by discs, then differ by discs at any two of the basepoints,
which is the hypothesis under which the maps move along the basepoints.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.differByDiscs_of_selection`: the
  hypothesis. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Winding FloerAnalysis.BasepointChange

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w ε : ℝ} {hε : 0 < ε}

/-- **Classes of one Chern value differ by discs at two basepoints of a pushed frame.** -/
theorem differByDiscs_of_selection (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a)
    (hi : i ≤ a) (ht : 0 < t) (hε' : ε < 1 / 2) (hr : ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε
      (by linarith) (3 / 10)))
    (hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m))
    (hi' : pushPoint F w a i ∈ offTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)))
    {P : S → ℤ} {qP : ℤ}
    (hqP : HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m) P P qP) (hne : qP ≠ 0)
    {θ : SymmetricProductSpace S (t + 1)}
    (hθ : θ ∈ torus (range ∘ (h.frame ha hm).meridianSystem) ∩
      torus (range ∘ (h.frame ha hm).middleSystem hε (by linarith)))
    (κ : ∀ x v, TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε (by linarith))) x θ v → ℤ)
    (hκ : ∀ x v ψ, HasTriangleChernPairing (pushPoint F w a m) ψ P (κ x v ψ))
    (hκ₁ : ∀ x x' v φ (ψ : TriangleClass _ _ _ x' θ v),
      κ x v (spliceFirst φ ψ) = κ x' v ψ)
    (hκ₂ : ∀ x v (φ : WhitneyClass _ _ θ θ) ψ, κ x v (spliceSecond φ ψ) = κ x v ψ)
    (hκ₃ : ∀ x v' v (ψ : TriangleClass _ _ _ x θ v') φ,
      κ x v (spliceThird ψ φ) = κ x v' ψ)
    {x₀ x v₀ v : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ torus (range ∘ (h.frame ha hm).lower) ∩
      torus (range ∘ (h.frame ha hm).meridianSystem))
    (hx₀ : x₀ ∈ torus (range ∘ (h.frame ha hm).lower) ∩
      torus (range ∘ (h.frame ha hm).meridianSystem))
    (hjoin : Nonempty (WhitneyClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem)) x x₀))
    (hjoin' : Nonempty (WhitneyClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).middleSystem hε (by linarith))) v₀ v))
    {ψ₀ : TriangleClass _ _ _ x₀ θ v₀} {ψ : TriangleClass _ _ _ x θ v}
    (he : κ x v ψ = κ x₀ v₀ ψ₀) :
    DifferByDiscs (range ∘ (h.frame ha hm).lower) (range ∘ (h.frame ha hm).meridianSystem)
      (range ∘ (h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m)
      (pushPoint F w a i) ψ₀ ψ := by
  have := hT.1.connectedSpace
  obtain ⟨_, _, _, _, _, _, hP, -, -⟩ := id hqP
  obtain ⟨φ₁⟩ := hjoin
  obtain ⟨φ₃⟩ := hjoin'
  let φ₂ : WhitneyClass (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε (by linarith))) θ θ :=
    Quot.mk _ ⟨ContinuousMap.const _ θ,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hθ.1, fun _ _ _ => hθ.2⟩⟩
  refine differByDiscs_of_pairing (by omega) hT hi' (hT.hasQuadraticIndex (by omega))
    ⟨_, _, _, hP⟩
    (fun R _ q q' hq hq' e => eq_zero_at_pushPoint_of_pairing h ha hm hi hε' hr hg hT hqP hne
      hq hq' e) hx hx₀ φ₁ φ₂ φ₃ (hκ _ _ _) ?_
  rw [hκ₃, hκ₁, hκ₂, ← he]
  exact hκ _ _ _

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
