import Canon.Manifold.FundamentalCycle

/-!
# The choices in the amplitudes of Dijkgraaf–Witten theory

The state spaces and the amplitudes of the gauge theory twisted by a `3`-cocycle are given by
sums over classes of path transports and by values on fundamental cycles.  This file proves that
the terms do not depend on the choices.
-/

open AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The negative of a fundamental cycle is a fundamental cycle for the opposite orientation. -/
theorem IsFundamentalCycle.neg {o : Manifold.Orientation I M} {n : ℕ} {z : singularChain M n}
    (hz : IsFundamentalCycle o z) : IsFundamentalCycle (-o) (-z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨h1, ?_, fun x hx => ?_⟩
  · rw [map_neg]
    exact Submodule.neg_mem _ h2
  · obtain ⟨p, b, t₀, τ, w, u, c, h4, h5, h6, h7, h8, h9, h10⟩ := h3 x hx
    refine ⟨p, b, t₀, τ, -w, -u, -c, h4, ?_, h6, h7, h8, Submodule.neg_mem _ h9, ?_⟩
    · rcases h5 with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact Or.inr ⟨hb.trans (neg_neg (o.toFun x)).symm, by rw [hc]⟩
      · exact Or.inl ⟨hb, by rw [hc, neg_neg]⟩
    · rw [map_neg, h10, Finsupp.single_neg]
      abel

end FurtherProofs.DInvariant.Manifold
