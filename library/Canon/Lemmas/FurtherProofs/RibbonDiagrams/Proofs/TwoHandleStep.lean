/-
A two-handle between connected three-manifolds is a surgery step between diagrams of them.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.TwoHandleTrace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.SystemDiagrams
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.SurgeryChain

/-!
# Two-handles as surgery steps

A framed knot in a connected three-manifold has a tube with tunnels whose surface carries a diagram
of the manifold and one of the surgery: the cores of the tunnels with the meridian of the knot, or
with its framing.

## Main results

* `FurtherProofs.RibbonDiagrams.exists_isSurgeryStep_of_isOrientedDehnSurgery`: surgeries.
* `FurtherProofs.RibbonDiagrams.exists_isSurgeryStep_of_hasTwoHandles`: bordisms of one
  two-handle.
-/

open FurtherProofs.DInvariant

noncomputable section

open Set Function Manifold3
open scoped Manifold ContDiff Real

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Surgery
open HeegaardFloer (velocity)
open HeegaardFloer.CurveFamily (Crosses)
open FloerNaturality (systemDiagram)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}

/-- The cores with the meridian, and with the longitude, are systems when they do not separate. -/
theorem isSystem_of_frame (F : TriangleFrame S t)
    (hm : IsPreconnected (⋃ k, range (F.meridianSystem k))ᶜ)
    (hl : IsPreconnected (⋃ k, range (F.coreLongitude k))ᶜ) :
    IsSystem {F.base} F.lower ∧ IsSystem {F.base} F.meridianSystem ∧
      IsSystem {F.base} F.coreLongitude := by
  have hbase : F.base ∉ circleSet F.meridianSystem ∪ circleSet F.coreLongitude := by
    rw [← F.circleSet_coarseSystem]
    exact F.base_notMem_coarse
  have hoff : ∀ {c : Fin (t + 1) → Circle → S}, F.base ∉ circleSet c →
      ∀ i, Disjoint (range (c i)) {F.base} := fun h i =>
    disjoint_singleton_right.2 fun hi => h (mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨⟨F.lower_isSmoothEmbedding, F.lower_disjoint, hoff F.base_notMem, F.lower_isPreconnected⟩,
    ⟨F.isSmoothEmbedding_meridianSystem, F.disjoint_meridianSystem, hoff fun h => hbase (.inl h),
      hm⟩, ⟨fun k => ?_, F.isCurveFamily_coreLongitude.disjoint, hoff fun h => hbase (.inr h), hl⟩⟩
  induction k using Fin.lastCases with
  | last =>
    simp only [TriangleFrame.coreLongitude, Fin.snoc_last]
    exact F.isSmoothEmbedding_longitude
  | cast i =>
    simp only [TriangleFrame.coreLongitude, Fin.snoc_castSucc]
    exact (F.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp

/-- The longitude is exchanged for the meridian. -/
theorem isDualExchange_of_frame (F : TriangleFrame S t)
    (hl : IsSystem {F.base} F.coreLongitude) (hm : IsSystem {F.base} F.meridianSystem) :
    IsDualExchange {F.base} F.coreLongitude F.meridianSystem := by
  refine ⟨hl, hm, Fin.last t, fun i hi => ?_, ⟨F.torus (0, 0), ?_⟩, fun s u h => ?_⟩
  · revert hi
    refine Fin.lastCases (fun h => absurd rfl h) (fun i _ => ?_) i
    simp [TriangleFrame.coreLongitude, TriangleFrame.meridianSystem]
  · simp only [TriangleFrame.coreLongitude, TriangleFrame.meridianSystem, Fin.snoc_last,
      F.range_longitude, F.range_meridian]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩)
    rintro _ ⟨⟨u, rfl⟩, v, h⟩
    obtain ⟨⟨m, hm⟩, n, hn⟩ :=
      F.torus_injective _ (F.meridian_mem_cross v) _ (F.longitude_mem_cross u) h
    simp only [zero_sub, sub_zero] at hm hn
    have hu : u = 0 + ((-m : ℤ) : ℝ) := by
      push_cast
      linarith
    have := F.torus_periodic (0, 0) (-m) 0
    simp only [Int.cast_zero, add_zero] at this
    rw [mem_singleton_iff, hu, ← this]
  · have h1 : F.meridianSystem (Fin.last t) u = graphCircle F.longitudeChart 0 s := by
      simpa [TriangleFrame.coreLongitude] using h.symm
    have h2 := F.crosses_meridian_longitude (Fin.last t) u s h1
    simp only [TriangleFrame.coreLongitude, Fin.snoc_last]
    intro h0
    apply h2
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
    linarith

/-- **A surgery on a framed knot is a surgery step** between diagrams of the two manifolds. -/
theorem exists_isSurgeryStep_of_isOrientedDehnSurgery {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} (hT : T.PreservesOrientation M.orientation)
    (h₀ : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation) :
    ∃ A B, IsBasedDiagramOf M A ∧ IsBasedDiagramOf N B ∧ IsSurgeryStep A B := by
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S, _, _, _, _, _, _, oS, Φ, a₀, θ₀, R, F, hφ, hH, h, hoS,
    hΦ, hS, H, hFr, hαD, -⟩ := exists_triangleFrame (oY := M.orientation) hT
  obtain ⟨F₀⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := -1) (s := 0) h₀ (by norm_num)
  have F₃ := Filling.meridian (oY := M.orientation) hT
  have hRp := H.pos
  have hmer : ∀ v : ℝ, ((0 : ℝ), v) ∈ cross R := fun v =>
    mem_cross.2 (Or.inl ⟨0, by simpa using hRp⟩)
  have hlon : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross R := fun u =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hRp⟩)
  -- the meridian
  obtain ⟨hr₀, hf₀⟩ := H.image_curve_eq F₀.det (f := fun _ => -θ₀) (c := fun v => ((0 : ℝ), v))
    (σ := fun θ => ((0 : ℝ), (a₀ - θ) / (2 * π))) hmer
    ((Surjective.range_comp (f := fun θ : ℝ => (a₀ - θ) / (2 * π))
      (fun v => ⟨a₀ - v * (2 * π), by field_simp; ring⟩) fun v => ((0 : ℝ), v)))
    (fun θ => by
      simp only [slopePoint, torusPlane, torusCoord]
      congr 1
      refine Prod.ext ?_ ?_
      · push_cast
        field_simp
        ring
      · push_cast
        congr 1
        simp)
  rw [← F.range_meridian] at hr₀
  obtain ⟨hp₀, hD₀⟩ := H.upperSystem h hφ F₀ continuous_const (hgt := fun _ => 0)
    (fun _ => continuous_const) (fun _ _ => rfl) (a := 1 / 2) (by norm_num) (by norm_num)
    (fun _ _ => by simp)
    (by simpa [TriangleFrame.meridianSystem] using
      (F.isSmoothEmbedding_meridianSystem (Fin.last n)).contMDiff.continuous)
    hr₀ hf₀
  -- the longitude
  obtain ⟨hr₃, hf₃⟩ := H.image_curve_eq F₃.det (f := fun _ => a₀) (c := fun u => (u, (0 : ℝ)))
    (σ := fun θ => ((θ - θ₀) / (2 * π), (0 : ℝ))) hlon
    ((Surjective.range_comp (f := fun θ : ℝ => (θ - θ₀) / (2 * π))
      (fun u => ⟨θ₀ + u * (2 * π), by field_simp; ring⟩) fun u => (u, (0 : ℝ))))
    (fun θ => by
      simp only [slopePoint, torusPlane, torusCoord]
      congr 1
      refine Prod.ext ?_ ?_
      · push_cast
        ring
      · push_cast
        congr 2
        field_simp
        ring)
  rw [← F.range_longitude] at hr₃
  obtain ⟨hp₃, hD₃⟩ := H.upperSystem h hφ F₃ continuous_const (hgt := fun _ => 0)
    (fun _ => continuous_const) (fun _ _ => rfl) (a := 1 / 2) (by norm_num) (by norm_num)
    (fun _ _ => by simp) F.isSmoothEmbedding_longitude.contMDiff.continuous hr₃ hf₃
  obtain ⟨hl, hm, hc⟩ := isSystem_of_frame F hp₀ hp₃
  have hoff : ∀ {c : Fin (n + 1) → Circle → S}, IsSystem {F.base} c → F.base ∉ ⋃ k, range (c k) :=
    fun hc h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hc.disjoint_avoid i) hi rfl
  have hx := F.crosses_lower_axes
  refine ⟨systemDiagram hS n.succ_pos hl hc hx.2, systemDiagram hS n.succ_pos hl hm hx.1,
    ⟨inferInstance, rfl, _, _, _, h.isComplexDiagram F₃ hφ hH hoS hΦ F.lower_isSmoothEmbedding
      hc.isSmoothEmbedding F.lower_disjoint hc.disjoint F.lower_isPreconnected hp₃ hαD hD₃ hx.2
      fun e => e.elim (hoff hl) (hoff hc)⟩,
    ⟨inferInstance, rfl, _, _, _, h.isComplexDiagram F₀ hφ hH hoS hΦ F.lower_isSmoothEmbedding
      hm.isSmoothEmbedding F.lower_disjoint hm.disjoint F.lower_isPreconnected hp₀ hαD hD₀ hx.1
      fun e => e.elim (hoff hl) (hoff hm)⟩, ?_⟩
  have hw : range (fun _ : Fin 1 => F.base) = {F.base} := range_const
  exact ⟨rfl, Diffeomorph.refl _ _ _, F.coreLongitude, F.meridianSystem,
    isOrientationPreservingOn_refl (systemDiagram hS n.succ_pos hl hm hx.1), image_id _, .refl _ _,
    .refl _ _, hw.symm ▸ isDualExchange_of_frame F hc hm, .refl _ _⟩

/-- **A bordism of one two-handle is a surgery step** between diagrams of its ends. -/
theorem exists_isSurgeryStep_of_hasTwoHandles {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] (W : BordismB M N)
    (h : HasTwoHandles W 1) :
    ∃ A B, IsBasedDiagramOf M A ∧ IsBasedDiagramOf N B ∧ IsSurgeryStep A B := by
  obtain ⟨K, T, hT, hN, -⟩ := FloerTheory.NegativeDefinite.exists_trace_of_hasTwoHandles W h
  exact exists_isSurgeryStep_of_isOrientedDehnSurgery hT hN

end FurtherProofs.RibbonDiagrams

end
