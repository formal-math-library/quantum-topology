/-
A diagram of a bordism to nothing is placed exactly at the middle level of a height.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.HeightTransport
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.NodeSmoothing
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.PlacedTransport
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.BorderedSides.NodeModel

/-!
# Diagrams as middle levels

A diagram over a pointed matched circle of genus one with arcs at the middle angles, which
represents a bordism to nothing with parametrised boundary, is placed exactly below the middle
level of a height with one maximum on that bordism.

Route: the diagram carried over by a diffeomorphism of the bordisms, and the
parametrisation slid along the boundary.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedSides.Proofs.Realise`.

## Main results

* `FloerTheory.BorderedSides.exists_middle_of_represents`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BorderedFloer Canon
open FloerTheory.BorderedSides

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedSides

/-- **A represented diagram is realised at a middle level.** -/
theorem exists_middle_of_represents {Z : PointedMatchedCircle 1}
    {M N : BordismB.ClosedOrientedManifold 2} [IsEmpty N.carrier] (W : BordismB M N)
    {H : AnalyticBorderedDiagram Z} {φ : Z.Surface → W.carrier}
    (hH : H.Represents W.orientation φ)
    (hang : ∀ q, H.angle q = -PointedMatchedCircle.midAngle q)
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] {ι : P → W.carrier}
    (hι : Sutured.EndFlow.IsInteriorModel (n := 3) ι) :
    ∃ (f : W.carrier → ℝ) (v : ∀ y : W.carrier, TangentSpace (𝓡∂ 3) y) (δ low high : ℝ)
      (top : W.carrier) (c : ℝ) (e : H.Surface → P),
      IsTopHeight W f v δ low high top ∧ c ∈ Ioo low high ∧
        IsPlaced H W.orientation φ ι {y | f (ι y) < c} e ∧
        IsExact H ι {y | f (ι y) < c} e := by
  obtain ⟨M₀, N₀, W₀, hN₀, f, v, δ, low, high, c, top, ψ, htop, hc, hrep, hplace⟩ :=
    exists_node H hang
  obtain ⟨q, Φ, ε, hε, ho, hΦ, K, hK0, hK1, hKr⟩ := exists_diffeomorph_of_represents hrep hH
  obtain ⟨v', δ', htop'⟩ := exists_isTopHeight_map htop Φ q hε hΦ
  have hι₀ : Sutured.EndFlow.IsInteriorModel (n := 3) (Φ.symm ∘ ι) := by
    refine ⟨fun y => (hι.isLocalDiffeomorph y).comp (K := 𝓡∂ 3) (P := W₀.carrier)
      (Φ.symm.isLocalDiffeomorph (ι y)),
      Φ.symm.toHomeomorph.isOpenEmbedding.comp hι.isOpenEmbedding, ?_⟩
    rw [range_comp, hι.range_eq]
    exact Brouwer.image_interior_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) Φ.symm.toHomeomorph
  obtain ⟨e, hpl, hex⟩ := hplace P (Φ.symm ∘ ι) hι₀
  have hback : (Φ : W₀.carrier → W.carrier) ∘ (Φ.symm ∘ ι) = ι :=
    funext fun y => Φ.apply_symm_apply (ι y)
  have hpl' := hpl.transport Φ ho
  have hex' := hex.transport Φ.toHomeomorph
  rw [show (Φ.toHomeomorph : W₀.carrier → W.carrier) = Φ from rfl, hback] at hex'
  rw [hback] at hpl'
  refine ⟨f ∘ Φ.symm, v', δ', low, high, Φ top, c, e, htop', hc,
    hpl'.of_slide K hK0 hK1 fun p => ?_, hex'⟩
  rintro ⟨y, -, hy⟩
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hι.mem_interior y)
    (hy ▸ hKr (mem_range_self p))

end FloerTheory.BorderedSides

end FurtherProofs.ImmersedCurves
