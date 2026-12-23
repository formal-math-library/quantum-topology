import Canon.Lemmas.FloerApplications.Signs.Triangle.BetaComplement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.Proofs.DomainHalving

/-!
# Matching two given systems on a closed connected surface

There half an even domain of a loop is that of a loop up to a constant, whatever the genus and
the number of circles, so the ratio of two systems is one on loops with one parity everywhere.
Two systems of the first two pairs then carry a system for triangles after a change of both on
the classes alone that reach further points, one in each block of the middle family.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.eq_one_of_parity`: characters are one on loops with one
  parity everywhere.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.WhitneyPath FloerAnalysis
  FloerAnalysis.Orientation

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [T2Space (SymmetricProductSpace S d)] in
/-- A multiplicative sign that is one on constant domains is one on loops with one parity
everywhere. -/
theorem eq_one_of_parity (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    {χ : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄,
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hmul : ∀ ⦃x y z : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (y : SymmetricProductSpace S d) z), χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hconst : ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) x) (F : S → ℤ) (k : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ F →
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b), F p = k) → χ (x := x) (y := x) φ = 1)
    (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) x)
    (F : S → ℤ) (e : ℤ) (hF : IsDomain (range ∘ a) (range ∘ b) φ F)
    (he : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), (2 : ℤ) ∣ F p - e) :
    χ (x := x) (y := x) φ = 1 :=
  character_eq_one_of_parity hmul x (hconst x)
    (fun H k hH => exists_isDomain_half_of_closed ha hb hab hH) hF he

end FurtherProofs.DInvariant.FarFloer.Signs

end
