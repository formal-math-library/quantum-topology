/-
Periodic domains and maps to the circle dual to them.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Orientation.Torsor.Proofs.DualityCutting
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Orientation.Torsor.Proofs.DualityLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinAdmissible.DualLift

/-!
# Periodic domains and maps to the circle

On a diagram with one basepoint each family of circles bounds a system of discs off which every
map to the circle has a real lift.  So a map is dual to a domain as soon as on the surface it has
lifts off the two families with the domain as their difference.  It follows that every map is
dual to a periodic domain, unique up to a constant, that every periodic domain has a dual map,
and that products of maps go with sums of domains.  This is the correspondence of periodic
domains with `H¹(Y; ℤ)` of Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Proposition 2.15.

## Main results

* `FloerAnalysis.Orientation.isDual_of_surface_lifts`: duality is seen on the surface.
-/

open Set Function Topology Metric Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Orientation

open HeegaardFloer HeegaardFloer.HasChernPairing Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}

omit [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Both families of circles leave the surface preconnected. -/
private theorem isPreconnected_off (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) :
    IsPreconnected ((H₁ ∩ H₂) \ circleSet α) ∧ IsPreconnected ((H₁ ∩ H₂) \ circleSet β) :=
  ⟨h.isHeegaardDiagram.lower_connected.isPreconnected,
    h.isHeegaardDiagram.upper_connected.isPreconnected⟩

/-- **Disc systems off which every map to the circle has a lift.** -/
theorem exists_discSystems (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) :
    ∃ F₁ F₂ : Fin (g + 1 - 1) → closedBall (0 : ℂ) 1 → M,
      IsDiscSystem H₁ H₂ α F₁ ∧ IsDiscSystem H₂ H₁ β F₂ ∧
      ∀ θ : C(M, Circle), ∃ f₁ f₂ : M → ℝ,
        ContinuousOn f₁ (H₁ \ ⋃ i, range (F₁ i)) ∧ ContinuousOn f₂ (H₂ \ ⋃ i, range (F₂ i)) ∧
        (∀ y ∈ H₁ \ ⋃ i, range (F₁ i), θ y = Circle.exp (2 * π * f₁ y)) ∧
        ∀ y ∈ H₂ \ ⋃ i, range (F₂ i), θ y = Circle.exp (2 * π * f₂ y) := by
  obtain ⟨⟨P⟩, ⟨Q⟩⟩ := exists_cuttingMaps o h.isHeegaardDiagram h.transverse (h.basepoint_mem 0)
  obtain ⟨F₁, hF₁, l₁⟩ := exists_isDiscSystem_lift (H' := H₂) P rfl h.lower_isEmbedding
  obtain ⟨F₂, hF₂, l₂⟩ := exists_isDiscSystem_lift (H' := H₁) Q (inter_comm _ _) h.upper_isEmbedding
  refine ⟨F₁, F₂, hF₁, hF₂, fun θ => ?_⟩
  obtain ⟨f₁, hc₁, e₁⟩ := l₁ θ
  obtain ⟨f₂, hc₂, e₂⟩ := l₂ θ
  exact ⟨f₁, f₂, hc₁, hc₂, e₁, e₂⟩

/-- **Duality is seen on the surface**: a map with lifts there off the lower and off the upper
circles whose difference is the domain is dual to the domain. -/
theorem isDual_of_surface_lifts (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) (θ : C(M, Circle)) {φ : M → ℤ}
    {f₁ f₂ : M → ℝ} (hf₁ : ContinuousOn f₁ ((H₁ ∩ H₂) \ circleSet α))
    (hf₂ : ContinuousOn f₂ ((H₁ ∩ H₂) \ circleSet β))
    (e₁ : ∀ y ∈ (H₁ ∩ H₂) \ circleSet α, θ y = Circle.exp (2 * π * f₁ y))
    (e₂ : ∀ y ∈ (H₁ ∩ H₂) \ circleSet β, θ y = Circle.exp (2 * π * f₂ y))
    (hφ : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), f₁ y - f₂ y = φ y) :
    IsDual H₁ H₂ α β φ fun y => (θ y : ℂ) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hl⟩ := exists_discSystems o h
  obtain ⟨p₁, p₂, hc₁, hc₂, q₁, q₂⟩ := hl θ
  have hA : (H₁ ∩ H₂) \ circleSet α ⊆ H₁ \ ⋃ i, range (F₁ i) := fun q hq =>
    ⟨hq.1.1, SpinAdmissible.notMem_range_of_isDiscSystem hF₁ hq.1.2 hq.2⟩
  have hB : (H₁ ∩ H₂) \ circleSet β ⊆ H₂ \ ⋃ i, range (F₂ i) := fun q hq =>
    ⟨hq.1.2, SpinAdmissible.notMem_range_of_isDiscSystem hF₂ hq.1.1 hq.2⟩
  obtain ⟨a, ha, hae⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected (isPreconnected_off h).1
    (F := fun y => 2 * π * p₁ y) (G := fun y => 2 * π * f₁ y)
    (continuousOn_const.mul (hc₁.mono hA)) (continuousOn_const.mul hf₁)
    fun y hy => by rw [← q₁ y (hA hy), ← e₁ y hy]
  obtain ⟨c, hc, hce⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected (isPreconnected_off h).2
    (F := fun y => 2 * π * p₂ y) (G := fun y => 2 * π * f₂ y)
    (continuousOn_const.mul (hc₂.mono hB)) (continuousOn_const.mul hf₂)
    fun y hy => by rw [← q₂ y (hB hy), ← e₂ y hy]
  refine ⟨F₁, F₂, fun y => p₁ y - a / (2 * π), fun y => p₂ y - c / (2 * π), hF₁, hF₂,
    hc₁.sub continuousOn_const, hc₂.sub continuousOn_const, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine congrArg (fun z : Circle => (z : ℂ)) ?_
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.exp_sub, ha, div_one,
      q₁ y hy]
  · refine congrArg (fun z : Circle => (z : ℂ)) ?_
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.exp_sub, hc, div_one,
      q₂ y hy]
  · have h1 := hae y ⟨hy.1, fun h' => hy.2 (Or.inl h')⟩
    have h2 := hce y ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩
    rw [← hφ y hy, ← h1, ← h2]
    field_simp
    ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Orientation

end
