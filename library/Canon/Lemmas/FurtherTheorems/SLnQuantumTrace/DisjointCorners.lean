/-
Corner arcs of disjoint ideal triangles.
-/
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.CornerArc
import Canon.Lemmas.QuantumTrace.FaceCutBase
import Canon.Lemmas.Skein.StatedSummand
import Canon.FurtherTheorems.SLnQuantumTrace

/-!
# Corner arcs of disjoint ideal triangles

On a surface that is cut into ideal triangles none of whose sides are glued, the corner arcs at the
boundary punctures are the arcs around the corners of the triangles.

## Main results

* `Skein.IsSummand.isOrientedCorner`, `Skein.IsSummand.isOrientedCorner_retraction`: charts at the
  boundary punctures of a summand.
* `FurtherTheorems.SLnQuantumTrace.exists_isSimpleArc_of_isCornerArc`: corner arcs go around corners.
* `FurtherTheorems.SLnQuantumTrace.exists_isCornerArc_of_injective`: every corner has corner arcs.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein

noncomputable section

namespace Skein.IsSummand

variable {S S₁ : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {j : S₁ → S} {r : S → S₁}

/-- The inclusion of a summand is a closed embedding. -/
theorem isClosedEmbedding (h : IsSummand o₁ o j r) : Topology.IsClosedEmbedding j :=
  ⟨⟨h.isInducing, h.injective⟩, h.isClopen_range.isClosed⟩

/-- The standard curve does not pass through the origin. -/
theorem ne_zero_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve) : x ≠ 0 := by
  rintro rfl
  have hx' : 4 * (0 : ℝ) = 1 - (0 : ℝ) ^ 2 := hx
  norm_num at hx'

/-- A chart at a boundary puncture of a summand is one of the surface. -/
theorem isOrientedCorner (h : IsSummand o₁ o j r) {ψ : EuclideanHalfSpace 2 → S₁}
    (hψ : IsOrientedCorner o₁ ψ) : IsOrientedCorner o (j ∘ ψ) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hψ
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨h.contMDiff.comp_contMDiffOn c1, fun x hx => ?_, h.isClosedEmbedding.comp c3,
    fun x hx => h.mem_boundary_iff.trans (c4 x hx), ?_⟩
  · exact (h.preserves (ψ x)).comp (c2 x hx) (h.contMDiff.mdifferentiableAt (by simp))
      ((c1.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)).mdifferentiableAt (by simp))
  · rintro ⟨ψ', hψ', himg⟩
    have h0 : ψ' 0 ∈ range j := by
      obtain ⟨x, hx⟩ : cornerCurve.Nonempty := ⟨halfPlanePt 0 1, by
        change 4 * (halfPlanePt 0 1).1 0 = 1 - (halfPlanePt 0 1).1 1 ^ 2
        rw [halfPlanePt_val_zero, halfPlanePt_val_one]
        norm_num⟩
      obtain ⟨y, -, hy⟩ := himg.subset (mem_image_of_mem ψ' hx)
      exact forall_mem_of_isClopen hψ'.1.continuous h.isClopen_range (x₀ := x) ⟨_, hy⟩ 0
    obtain ⟨ψ₁, hψ₁, rfl⟩ := h.exists_isOrientedHalfDisc hψ' h0
    rw [image_comp, image_comp] at himg
    exact c5 ⟨ψ₁, hψ₁, h.injective.image_injective himg⟩

/-- A chart at a boundary puncture one of whose points lies in a summand is one of the summand. -/
theorem isOrientedCorner_retraction (h : IsSummand o₁ o j r) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedCorner o ψ) {x : EuclideanHalfSpace 2} (hx : x ≠ 0) (hxj : ψ x ∈ range j) :
    IsOrientedCorner o₁ (r ∘ ψ) ∧ ∀ y ≠ 0, j (r (ψ y)) = ψ y := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hψ
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hmem : ∀ y ≠ 0, ψ y ∈ range j := fun y hy => by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, max (max (x.1 0) |x.1 1|) (max (y.1 0) |y.1 1|) < c := exists_gt _
    simp only [max_lt_iff] at hc
    have hc0 : 0 < c := (abs_nonneg _).trans_lt hc.1.2
    exact ((PuncturedHalfPlane.isPreconnected_setOf_ne_zero_and_lt hc0).image ψ
      (c1.continuousOn.mono fun z hz => hz.1)).subset_isClopen h.isClopen_range
      ⟨ψ x, mem_image_of_mem ψ ⟨hx, hc.1⟩, hxj⟩ (mem_image_of_mem ψ ⟨hy, hc.2⟩)
  have hret : ∀ y ≠ 0, j (r (ψ y)) = ψ y := fun y hy => by
    obtain ⟨z, hz⟩ := hmem y hy
    rw [← hz, h.leftInverse]
  refine ⟨⟨h.contMDiff_retraction.comp_contMDiffOn c1, fun y hy => ?_, ?_, fun y hy => ?_, ?_⟩,
    hret⟩
  · obtain ⟨z, hz⟩ := hmem y hy
    have h1 : o.PreservesAt o₁ r (ψ y) := hz ▸ h.preservesAt_retraction z
    exact h1.comp (c2 y hy) (h.contMDiff_retraction.mdifferentiableAt (by simp))
      ((c1.contMDiffAt (isOpen_compl_singleton.mem_nhds hy)).mdifferentiableAt (by simp))
  · refine (h.isClosedEmbedding.of_comp_iff).1 ?_
    convert c3 using 1
    exact funext fun y => hret y y.2.2
  · rw [← h.mem_boundary_iff]
    change j (r (ψ y)) ∈ _ ↔ _
    rw [hret y hy]
    exact c4 y hy
  · rintro ⟨ψ', hψ', himg⟩
    refine c5 ⟨j ∘ ψ', hψ'.mapEmbedding (h.isMarkedEmbedding univ), ?_⟩
    rw [image_comp, himg, ← image_comp]
    exact image_congr fun y hy => hret y (ne_zero_of_mem_cornerCurve hy)

end Skein.IsSummand

namespace FurtherTheorems.SLnQuantumTrace

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {n : ℕ} {F E : Type*}
  {τ : IdealTriangulation D F E}

/-- **Every corner has corner arcs**, in both directions and with any two states. -/
theorem exists_isCornerArc_of_injective (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (a : Fin 3) (s t : Fin n) :
    ∃ W W' : FramedWeb (𝓡∂ 2) D n, IsCornerArc o s t W ∧
        W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t ∧
      IsCornerArc o s t W' ∧
        W'.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s := by
  obtain ⟨χ, hχ⟩ := τ.exists_isFaceMapFamily ModelTriangle.triangulation.{0}
  obtain ⟨c, hc⟩ := τ.exists_forall_faceMap_eq_of_injective ModelTriangle.triangulation.{0} hinj
  have h := hχ.isSummand_of_injective hτ ModelTriangle.isSmooth_triangulation hinj hc f
  obtain ⟨ψ, hψ, h0, h1⟩ := exists_isOrientedCorner.{0} a
  have h0' : (χ f ∘ ψ) (halfPlanePt 0 (-1)) ∈ τ.edgeSet (τ.side f a) := by
    rw [← hχ.image_edgeSet f a]
    exact mem_image_of_mem _ h0
  have h1' : (χ f ∘ ψ) (halfPlanePt 0 1) ∈ τ.edgeSet (τ.side f (a + 2)) := by
    rw [← hχ.image_edgeSet f (a + 2)]
    exact mem_image_of_mem _ h1
  obtain ⟨W, W', hW, hs, hW', hs'⟩ := exists_isSimpleArc (h.isOrientedCorner hψ) s t one_ne_zero
  refine ⟨W, W', ⟨_, h.isOrientedCorner hψ, hW, .inl ?_⟩,
    isSimpleArc_mono (singleton_subset_iff.2 h0') (singleton_subset_iff.2 h1') hs,
    ⟨_, h.isOrientedCorner hψ, hW', .inr ?_⟩,
    isSimpleArc_mono (singleton_subset_iff.2 h1') (singleton_subset_iff.2 h0') hs'⟩
  · rwa [sep_cornerCurve.1, sep_cornerCurve.2, image_singleton, image_singleton]
  · rwa [sep_cornerCurve.1, sep_cornerCurve.2, image_singleton, image_singleton]

/-- **Corner arcs go around corners.** -/
theorem exists_isSimpleArc_of_isCornerArc (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) {s t : Fin n}
    {W : FramedWeb (𝓡∂ 2) D n} (hW : IsCornerArc o s t W) : ∃ (f : F) (a : Fin 3),
      W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t ∨
        W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s := by
  obtain ⟨ψ, hψ, -, hs⟩ := hW
  obtain ⟨χ, hχ⟩ := τ.exists_isFaceMapFamily ModelTriangle.triangulation.{0}
  obtain ⟨c, hc⟩ := τ.exists_forall_faceMap_eq_of_injective ModelTriangle.triangulation.{0} hinj
  have h := fun f => hχ.isSummand_of_injective hτ ModelTriangle.isSmooth_triangulation hinj hc f
  have hne : ∀ e : ℝ, e ≠ 0 → halfPlanePt 0 e ≠ 0 := fun e he => halfPlanePt_zero_ne_zero he
  obtain ⟨f, y, hy⟩ := τ.exists_faceMap_eq (ψ (halfPlanePt 0 1))
  obtain ⟨hψ', hret⟩ := (h f).isOrientedCorner_retraction hψ (hne 1 one_ne_zero)
    ⟨ModelTriangle.triangulation.{0}.faceMap () y, (hχ f y).trans hy⟩
  obtain ⟨k, h0, h1⟩ := exists_mem_edgeSet hψ'
  have h0' : ψ (halfPlanePt 0 (-1)) ∈ τ.edgeSet (τ.side f k) := by
    rw [← hχ.image_edgeSet f k, ← hret _ (hne _ (by norm_num))]
    exact mem_image_of_mem _ h0
  have h1' : ψ (halfPlanePt 0 1) ∈ τ.edgeSet (τ.side f (k + 2)) := by
    rw [← hχ.image_edgeSet f (k + 2), ← hret _ (hne _ one_ne_zero)]
    exact mem_image_of_mem _ h1
  rw [sep_cornerCurve.1, sep_cornerCurve.2, image_singleton, image_singleton] at hs
  exact ⟨f, k, hs.imp (isSimpleArc_mono (singleton_subset_iff.2 h0') (singleton_subset_iff.2 h1'))
    (isSimpleArc_mono (singleton_subset_iff.2 h1') (singleton_subset_iff.2 h0'))⟩

end FurtherTheorems.SLnQuantumTrace
