/-
Diffeomorphisms near a homeomorphism of a compact surface with boundary.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.FurtherTheorems.FibredClass.CollarNear
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.CurveNear
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NearInterior
import Canon.Lemmas.TopManifold.Boundary

/-!
# Homeomorphisms of surfaces are near diffeomorphisms

A homeomorphism of a compact smooth surface with boundary is joined to a diffeomorphism by an
isotopy as small as wanted.

Route: first the boundary curves and a collar, then the interior.

## Main results

* `FurtherTheorems.FibredClass.exists_diffeomorph_isotopy_dist_lt`
-/

open Set Function Metric Manifold Topology
open scoped Manifold ContDiff Topology unitInterval

namespace FurtherTheorems.FibredClass

variable {W : Type} [MetricSpace W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W]

/-- **Diffeomorphisms near a homeomorphism of a surface.**  A homeomorphism of a compact surface
with boundary is joined to a diffeomorphism by an isotopy that stays as near to it as wanted. -/
theorem exists_diffeomorph_isotopy_dist_lt (b : W ≃ₜ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : W ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W) (F : C(I × W, W)), (∀ s, Bijective fun x => F (s, x)) ∧
      (∀ x, F (0, x) = b x) ∧ (∀ x, F (1, x) = Φ x) ∧ ∀ s x, dist (F (s, x)) (b x) < ε := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    BoundaryChart.boundaryChartedSpace 2 W
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary W) := BoundaryChart.isManifold_boundary 2 W
  have : CompactSpace ((𝓡∂ 2).boundary W) := compactSpace_boundary
  obtain ⟨c, hcl, hcinj, hc0, -, -⟩ := exists_collar_boundary (F := W)
  have hc : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hcl.contMDiff.continuous hcinj hcl.isOpenMap
  have hmem : ∀ e : W ≃ₜ W, ∀ x, x ∈ (𝓡∂ 2).boundary W ↔ e x ∈ (𝓡∂ 2).boundary W := fun e x => by
    rw [← TopManifold.boundary_eq_modelBoundary,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding]
  -- near the boundary
  obtain ⟨G, hGb, hG0, hG1, hGε⟩ := exists_isotopy_curve_near (b.subtype (hmem b)) (half_pos hε)
  obtain ⟨s₀, hs₀, F, hFb, hF0, hFε, hF1⟩ := exists_isotopy_collar_near hc b hGb
    (fun z => by rw [hc0, hc0, hG0]; rfl) (half_pos hε) fun s z => by
      rw [hc0, hc0]
      exact hGε s z
  let b₁ : W ≃ₜ W := (isHomeomorph_iff_continuous_bijective.2
    ⟨F.continuous.comp (Continuous.prodMk_right 1), hFb 1⟩).homeomorph
  let O : Set W := c '' {p | halfLineCoord p.1 < s₀}
  have hO : IsOpen O := hc.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hbO : (𝓡∂ 2).boundary W ⊆ O := fun x hx =>
    ⟨(halfLineMk 0, ⟨x, hx⟩), by simpa using hs₀, hc0 _⟩
  have hreg : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ b₁ x := by
    rintro _ ⟨⟨r, z⟩, hr, rfl⟩
    have hB : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
        (c ∘ Prod.map id fun w => G (1, w)) (r, z) :=
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph r).prodMap
        (hG1 z)).comp (K := 𝓡∂ 2) (P := W) (hcl _)
    refine isLocalDiffeomorphAt_of_comp_right (hcl (r, z))
      (isLocalDiffeomorphAt_congr_of_eventuallyEq hB ?_)
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hr] with q hq
    exact (hF1 q.1 q.2 hq).symm
  -- the interior
  have hA : IsClosed ((𝓡∂ 2).boundary W) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  obtain ⟨O₁, hO₁, hbO₁, hO₁O⟩ := normal_exists_closure_subset hA hO hbO
  have hplane : ∀ x, x ∉ (𝓡∂ 2).boundary W →
      ∃ e : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) W ℂ ∞, x ∈ e.source := fun x hx => by
    let L := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
    have he : chartAt (EuclideanHalfSpace 2) x ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ W :=
      IsManifold.chart_mem_maximalAtlas x
    refine ⟨(interiorFlatChart _ he).trans L.toDiffeomorph.toPartialDiffeomorph, ?_, mem_univ _⟩
    show x ∈ (interiorFlatChart _ he).source
    rw [interiorFlatChart_source]
    exact ⟨mem_chart_source _ x, ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx⟩
  obtain ⟨f, ⟨H⟩, hfd⟩ := exists_isotopy_localDiffeomorphAt (J := 𝓡∂ 2) b₁ (K := closure O₁)
    (C := O₁ᶜ) isClosed_closure (fun x hx => hreg x (hO₁O hx)) hO₁.isClosed_compl.isCompact
    (fun x hx => hplane x fun h => hx (hbO₁ h))
    (fun x hx => hplane _ fun h => hx (hbO₁ ((hmem b₁ x).2 h))) (half_pos hε)
  have hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f := fun x => hfd x (by
    by_cases h : x ∈ O₁
    exacts [.inl (subset_closure h), .inr h])
  let P : C(W, W) → Prop := fun g => Bijective g ∧ ∀ x, dist (g x) (b x) < ε
  have h₁ : (b : C(W, W)).HomotopicWith b₁ P :=
    ⟨{ toContinuousMap := F
       map_zero_left := hF0
       map_one_left := fun _ => rfl
       prop' := fun s => ⟨hFb s, fun x => (hFε s x).trans (half_lt_self hε)⟩ }⟩
  have h₂ : (b₁ : C(W, W)).HomotopicWith f P :=
    ⟨{ toHomotopy := H.toHomotopy
       prop' := fun s => ⟨(H.prop s).1, fun x => (dist_triangle _ (b₁ x) _).trans_lt <|
        (add_lt_add ((H.prop s).2 x) (hFε 1 x)).trans_eq (add_halves ε)⟩ }⟩
  obtain ⟨K⟩ := h₁.trans h₂
  exact ⟨hd.diffeomorphOfBijective f.bijective, K.toContinuousMap, fun s => (K.prop s).1,
    K.map_zero_left, K.map_one_left, fun s => (K.prop s).2⟩

end FurtherTheorems.FibredClass
