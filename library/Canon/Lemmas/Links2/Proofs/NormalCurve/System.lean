import Canon.Lemmas.Surface.NormalCurve
import Canon.Published2.NormalCurve.Basic

/-!
# Normal curve systems

The proofs on quantum traces of triangulated surfaces have their own words for smooth curve systems
in normal position with respect to an ideal triangulation.  They agree with the official ones.

## Main results

* `Published2.Links.NormalCurve.isCurveSystem_iff`: curve systems.
* `Published2.Links.NormalCurve.isEdgeTransverse_iff`: transversality to the edges.
* `Published2.Links.NormalCurve.hasNoReturn_iff`: curves without returning pieces.
* `Published2.Links.NormalCurve.isNormalSystem_iff`: normal curve systems.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.Links.NormalCurve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}

/-- A family of closed curves on a surface is a curve system in the sense of the proofs exactly when
it is an official one. -/
theorem isCurveSystem_iff [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {γ : Fin n → ℝ → S} :
    Surface.IsCurveSystem γ ↔ Published2.NormalCurve.IsCurveSystem (𝓡∂ 2) γ := by
  have hv : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t ≠ 0 ↔
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t (1 : ℝ) ≠ 0 := fun i t =>
    not_congr ⟨fun h => by rw [h]; rfl, fun h => ContinuousLinearMap.ext_ring h⟩
  exact ⟨fun h => ⟨inferInstance, h.1, h.2, fun i t => (hv i t).1 (h.3 i t), h.5, h.4⟩,
    fun h => ⟨h.2, h.3, fun i t => (hv i t).2 (h.4 i t), h.6, h.5⟩⟩

/-- A curve crosses the edges of an ideal triangulation transversally in the sense of the proofs
exactly when it is transverse to the triangulation. -/
theorem isEdgeTransverse_iff [IsManifold (𝓡∂ 2) ∞ S] {T : Surface.IdealTriangulation S F E}
    {γ : ℝ → S} : T.IsEdgeTransverse γ ↔ Published2.NormalCurve.IsTransverse (𝓡∂ 2) T γ :=
  forall_comm

/-- A curve has no returning piece in the sense of the proofs exactly when it has no turn-back. -/
theorem hasNoReturn_iff [IsManifold (𝓡∂ 2) ∞ S] {T : Surface.IdealTriangulation S F E}
    {γ : ℝ → S} : T.HasNoReturn γ ↔ Published2.NormalCurve.HasNoReturn T γ := by
  constructor
  · rintro h f k a b η ⟨hab, hη, hγ, hpos, hk⟩
    exact h f k (fun t => η t) a b hab (continuous_subtype_val.comp_continuousOn hη)
      (fun t ht => ⟨(η t).2, hγ t ht⟩) hpos hk.1 hk.2
  · intro h f k y a b hab hy hγ hpos hka hkb
    choose hmem hval using hγ
    have ha := left_mem_Icc.2 hab.le
    classical
    set η : ℝ → Surface.idealTriangle := fun t =>
      if ht : t ∈ Icc a b then ⟨y t, hmem t ht⟩ else ⟨y a, hmem a ha⟩ with hη
    have hv : ∀ t (ht : t ∈ Icc a b), η t = ⟨y t, hmem t ht⟩ := fun t ht => dif_pos ht
    refine h f k a b η ⟨hab, ?_, fun t ht => by rw [hv t ht]; exact hval t ht,
      fun t ht i => by rw [hv t (Ioo_subset_Icc_self ht)]; exact hpos t ht i, ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
        (hy.congr fun t ht => congrArg Subtype.val (hv t ht))
    · rw [hv a ha, hv b (right_mem_Icc.2 hab.le)]
      exact ⟨hka, hkb⟩

/-- A family of closed curves on a triangulated surface is a normal curve system in the sense of the
proofs exactly when it is an official one. -/
theorem isNormalSystem_iff [IsManifold (𝓡∂ 2) ∞ S] {T : Surface.IdealTriangulation S F E} {n : ℕ}
    {γ : Fin n → ℝ → S} :
    T.IsNormalSystem γ ↔ Published2.NormalCurve.IsNormalSystem (𝓡∂ 2) T γ :=
  ⟨fun h => ⟨isCurveSystem_iff.1 h.1, h.2, fun i => isEdgeTransverse_iff.1 (h.3 i),
      fun i => hasNoReturn_iff.1 (h.4 i)⟩,
    fun h => ⟨isCurveSystem_iff.2 h.1, h.2, fun i => isEdgeTransverse_iff.2 (h.3 i),
      fun i => hasNoReturn_iff.2 (h.4 i)⟩⟩

end Published2.Links.NormalCurve
