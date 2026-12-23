/-
Hyperbolic links are those whose complement has a complete hyperbolic metric of finite volume.
-/
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.Hyperbolic.StructureMetric

/-!
# Hyperbolic links and metrics

* `Knot.Link.isHyperbolic_iff_metric`: a link in the 3-sphere is hyperbolic if and only if its
  complement has a complete metric of finite volume that is hyperbolic near each point.
-/

open Metric MeasureTheory
open scoped Manifold ENNReal MeasureTheory

namespace Knot.Link

/-- **Hyperbolic links.**  A link in the 3-sphere is hyperbolic if and only if its complement is
homeomorphic to a complete connected metric space of finite volume in which every point is the
centre of a ball isometric to a ball of hyperbolic 3-space.  The volume of the metric space is its
three-dimensional Hausdorff measure. -/
theorem isHyperbolic_iff_metric {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    L.IsHyperbolic ↔
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y),
        Nonempty (L.complement ≃ₜ Y) ∧ CompleteSpace Y ∧ ConnectedSpace Y ∧
        μHE[3] (Set.univ : Set Y) < ⊤ ∧
        ∀ y : Y, ∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → Hyperbolic.UpperHalfSpace,
          (∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (f a) (f b) = dist a b) ∧
            f '' ball y ε = ball (f y) ε := by
  constructor
  · rintro ⟨S, -, hS⟩
    obtain ⟨Y, i₁, i₂, i₃, he, hc, hn, hv, hY⟩ :=
      Hyperbolic.CompleteStructure.exists_volume_eq_iff_metric.1 ⟨S, rfl⟩
    exact ⟨Y, i₁, i₂, i₃, he, hc, hn, hv.trans_lt hS, hY⟩
  · rintro ⟨Y, i₁, i₂, i₃, he, hc, hn, hv, hY⟩
    obtain ⟨S, hS⟩ := Hyperbolic.CompleteStructure.exists_volume_eq_iff_metric.2
      ⟨Y, i₁, i₂, i₃, he, hc, hn, rfl, hY⟩
    refine ⟨S, ?_, hS.trans_lt hv⟩
    -- seen from a point of the link, the complement is an open subset of 3-space
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let st := stereographic' 3 (L 0 0)
    have hsub : (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆
        st.source := fun x hx => by
      rw [show st.source = {L 0 0}ᶜ from stereographic'_source _]
      exact fun h => (L.mem_complement x).1 hx 0 0 (Set.mem_singleton_iff.1 h).symm
    let c : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
    exact S.Γ_le_orientationPreserving_of_isOpenEmbedding (c.toHomeomorph.isOpenEmbedding.comp
      (st.isOpenEmbedding_restrict.comp (Topology.IsOpenEmbedding.inclusion hsub
        (L.complement.2.preimage continuous_subtype_val))))

end Knot.Link
