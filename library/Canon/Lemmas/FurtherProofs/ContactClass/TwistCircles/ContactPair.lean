/-
Diagrams with slowly climbing upper circles are contact diagrams.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.SlowStrip

/-!
# Contact diagrams with slowly climbing upper circles

A diagram of an open book with the climbing arcs as lower circles and slowly climbing arcs as upper
circles is a contact diagram of the structures that the book supports.

## Main results

* `FurtherProofs.ContactClass.IsSlowHeight.isContactPair`
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ : ℝ}
  {d : ℕ} {F : Fin d → ℝ × ℝ → M} {κ ε k : ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {H : ℝ → M ≃ₜ M}

/-- **Contact diagrams with slowly climbing upper circles.** -/
theorem IsSlowHeight.isContactPair (hs : IsSlowHeight κ ε k)
    (hα : Manifold3.IsSupportingOpenBook o α L ρ) (hH : IsPageTurn L ρ H)
    (hF : IsStripSystem ρ T δ F)
    (hdisc : Nonempty (↥(({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, slowArc (F i) κ ε k) ≃ₜ
      Metric.ball (0 : ℂ) 1)) {θ : S → M} {a b : Fin d → Circle → S} {z : S} {p : Fin d → S}
    (hD : IsComplexHeegaardDiagram (-o) d 1 {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
      {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ b i) (fun _ => θ z) θ)
    (hsph : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ a) ∩ torus (range ∘ b) → ∀ z, u z = u 0)
    (ha : ∀ i, range (θ ∘ a i) = climbingArc (F i) ∪ H π '' climbingArc (F i))
    (hb : ∀ i, range (θ ∘ b i) = slowArc (F i) κ ε k ∪ H π ⁻¹' slowArc (F i) κ ε k)
    (hz : θ z ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (hp : ∀ i, θ (p i) = F i (crossTime (crossHeight κ ε k), stripHeight (crossHeight κ ε k))) :
    IsContactPair o α θ {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
      {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} a b z p where
  isDiagram := hD
  sphere_eq_const := hsph
  isContactDiagram _ _ _ _ _ := by
    refine ⟨n, L, ρ, hα, rfl, rfl, H, fun i => F i ∘ slowCoord κ ε k, p, hH,
      isArcBasis_slowCoord hs hF hdisc, fun i => ?_, fun i => ?_, ⟨hz.1, fun hw => hz.2 ?_⟩,
      fun i => ?_, rfl⟩
    · rw [hs.arc_comp]
      exact hb i
    · rw [hs.push_comp]
      exact ha i
    · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨i, _, hs.slowCoord_mem hq, he⟩
    · refine (hp i).trans ?_
      show _ = F i (slowCoord κ ε k (1 / 2, 0))
      rw [slowCoord, add_zero, crossShift_half, hs.slowGap_crossTime, add_zero, ← hs.crossAngle_eq,
        ← crossHeight]

end FurtherProofs.ContactClass
