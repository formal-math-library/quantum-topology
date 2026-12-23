/-
Products of the plane and a two-sphere with three cone points, over which flat connections are
rigid.
-/
import Canon.Lemmas.Analysis.IncreasingEmbedding
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidParts
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFourfold

/-!
# Tubes round lines of vertices

A bundle of quaternion algebras over the product of the plane and the two-sphere with three cone
points is twisted at the singular points.  Then flat connections are rigid there.

## Main results

* `FurtherProofs.WebHomology.Turnover.isRigidOver_target`: the plane.
* `FurtherProofs.WebHomology.Turnover.isRigidOver_image`: rectangles.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Filter

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open TightWeb Orbifold Orbifold.OrbifoldSpace

instance : SimplyConnectedSpace
    (Cover (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (ℝ × ℝ × Turnover)) :=
  have : SimplyConnectedSpace (Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover)) := inferInstance
  SimplyConnectedSpace.prod (X := ℝ) (Y := Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {TS : MetricFrame (𝓡 2) Turnover 2} {k : OpenPartialHomeomorph (ℝ × ℝ × Turnover) M}

/-- **Flat connections are rigid** over the product of the plane and the two-sphere with three cone
points, if the fibres are twisted at the singular points. -/
theorem isRigidOver_target (hk : k.source = univ) (hT : TS.cylinder.cylinder.IsPositive T k)
    (hF : ∀ p : ℝ × ℝ × Turnover, (lift p.2.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F.toMetricBundle.IsTwistedAt (k p)) : F.IsRigidOver k.target := by
  obtain ⟨T₁, F₁, -, h1⟩ := F.exists_carried hT.symm hk
  obtain ⟨T₂, F₂, h2, h3⟩ := QuaternionBundle.exists_isIdentification_of_agreesAlong h1.symm hk
  exact (isFourfold_plane fun p hp => MetricBundle.IsCovered.isTwistedAt h2.symm (mem_univ p)
    (h1.symm.isCovered.isTwistedAt (hk ▸ mem_univ p) (hF p hp))).isRigidOver h3 hk

/-- **Flat connections are rigid** over the product of a rectangle and the two-sphere with three
cone points.  The sides of the rectangle are the ranges of increasing functions. -/
theorem isRigidOver_image {κ μ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 < deriv κ t)
    (hμ : ContDiff ℝ ∞ μ) (hμ' : ∀ t, 0 < deriv μ t) (hk : range κ ×ˢ range μ ×ˢ univ ⊆ k.source)
    (hT : TS.cylinder.cylinder.IsPositive T k) (hF : ∀ p ∈ range κ ×ˢ range μ ×ˢ univ,
      (lift p.2.2 : Cover (𝓡 2) Turnover) ∉ regular → F.toMetricBundle.IsTwistedAt (k p)) :
    F.IsRigidOver (k '' (range κ ×ˢ range μ ×ˢ univ)) := by
  obtain ⟨σ, hσ, rfl, hσr, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
  obtain ⟨τ, hτ, rfl, hτr, hτ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hμ hμ'
  have h1 := (MetricBundle.AgreesAlong.refl (MetricBundle.trivial TS ℝ)).prod (τ := τ)
    hμ.contDiffOn hτ' fun t _ => hμ' t
  have h2 := h1.prod (τ := σ) hκ.contDiffOn hσ' fun t _ => hκ' t
  have hs : ((σ.prod (τ.prod (.refl Turnover))).trans k).source = univ :=
    eq_univ_of_forall fun p => ⟨⟨hσ ▸ mem_univ _, hτ ▸ mem_univ _, mem_univ _⟩,
      hk ⟨mem_range_self _, mem_range_self _, mem_univ _⟩⟩
  convert isRigidOver_target hs (h2.isPositive.trans hT) fun p hp =>
    hF (σ p.1, τ p.2.1, p.2.2) ⟨mem_range_self _, mem_range_self _, mem_univ _⟩ hp using 1
  rw [← OpenPartialHomeomorph.image_source_eq_target, hs]
  ext x
  constructor
  · rintro ⟨p, ⟨⟨s, hs⟩, ⟨t, ht⟩, -⟩, rfl⟩
    exact ⟨(s, t, p.2.2), mem_univ _, congrArg k (Prod.ext hs (Prod.ext ht rfl))⟩
  · rintro ⟨p, -, rfl⟩
    exact ⟨_, ⟨mem_range_self _, mem_range_self _, mem_univ _⟩, rfl⟩

end FurtherProofs.WebHomology.Turnover
