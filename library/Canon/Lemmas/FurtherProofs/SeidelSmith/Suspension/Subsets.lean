/-
The two subsets of the suspension are straight.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Bend
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.StraightProduct

/-!
# The two subsets of the suspension

The second subset of the suspension is the image of a product under a diffeomorphism, and near the
corners it is a product.  So the two subsets are a straight pair if the subsets of the manifold are
one at both times.

## Main results

* `SeidelSmith.isStraightPair_suspension`: the subsets of the suspension are a straight pair.
* `SeidelSmith.isClosed_restingSet`, `SeidelSmith.isClosed_movingSet`: they are closed.
-/

open Set HeegaardFloer FloerAnalysis Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Suspension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {F F' : ℝ → M → M}
  {L₀ L₁ : Set M}

/-- A smooth motion over the pairs of points of the planes is a smooth map of the suspension. -/
theorem contMDiff_sheared
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F)) :
    ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞
      fun p : M × PlanePair => (F (bend p.2) p.1, p.2) :=
  contMDiff_toJoined.comp (((hF.comp ((contMDiff_bend.comp contMDiff_snd).prodMk
    contMDiff_fst)).prodMk contMDiff_snd).comp contMDiff_ofJoined)

/-- The second subset is the preimage of a product under the inverse motion. -/
theorem movingSet_eq_preimage (hF : IsExactMotion (d := d) ι F F' L₁) :
    movingSet F L₁ = (fun p : M × PlanePair => (F' (bend p.2) p.1, p.2)) ⁻¹'
      (L₁ ×ˢ (unitCircle ×ˢ unitCircle)) := by
  ext p
  refine ⟨fun ⟨h₁, h₂, m, hm, h⟩ => ⟨?_, h₁, h₂⟩, fun ⟨h, h₁, h₂⟩ =>
    ⟨h₁, h₂, _, h, hF.rightInverse _ _⟩⟩
  change F' (bend p.2) p.1 ∈ L₁
  rwa [← h, hF.leftInverse]

/-- **The two subsets of the suspension are a straight pair.** -/
theorem isStraightPair_suspension [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    (hF : IsExactMotion (d := d) ι F F' L₁)
    (h₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁)) (h₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁)) :
    IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁) where
  flattened_fst := isFlattened_prod h₀.flattened_fst
    (isStraightPair_plane.prod isStraightPair_plane).flattened_fst
  flattened_snd := by
    have hL : GLUB.IsFlattened (d := d) L₁ := by
      have h := isFlattened_preimage (g := F 0) (g' := F' 0)
        (hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
        (hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id)) (hF.leftInverse 0)
        (hF.rightInverse 0) h₀.flattened_snd
      rwa [preimage_image_eq _ (hF.leftInverse 0).injective] at h
    rw [movingSet_eq_preimage hF]
    exact isFlattened_preimage (contMDiff_sheared hF.contMDiff_inv) (contMDiff_sheared hF.contMDiff)
      (fun p => Prod.ext (hF.rightInverse _ _) rfl) (fun p => Prod.ext (hF.leftInverse _ _) rfl)
      (isFlattened_prod hL (isStraightPair_plane.prod isStraightPair_plane).flattened_snd)
  exists_chart := by
    rintro ⟨m, ζ⟩ ⟨⟨hm, hζ⟩, hζ₁, hζ₂, hm'⟩
    obtain ⟨b, rfl⟩ : ∃ b, ζ = corners b := by
      have h : ∀ z ∈ realLine ∩ unitCircle, ∃ b, z = corner b := fun z hz => by
        rw [realLine_inter_unitCircle] at hz
        rcases hz with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨b₁, h₁⟩ := h _ ⟨hζ.1, hζ₁⟩
      obtain ⟨b₂, h₂⟩ := h _ ⟨hζ.2, hζ₂⟩
      exact ⟨(b₁, b₂), Prod.ext h₁ h₂⟩
    -- nothing moves near the corner
    obtain ⟨r, hr, hb⟩ : ∃ r, IsStraightPair (d := d) L₀ (F r '' L₁) ∧
        ∀ᶠ ζ in 𝓝 (corners b), bend ζ = r := by
      by_cases h : b = (true, false)
      · exact ⟨1, h₁, by simpa [h] using eventually_bend_eq b⟩
      · exact ⟨0, h₀, by simpa [h] using eventually_bend_eq b⟩
    obtain ⟨U, hU, hUo, hUb⟩ := eventually_nhds_iff.1 hb
    obtain ⟨c, hc, hxc, hc0, hcT⟩ := (hr.prod (isStraightPair_plane.prod
      isStraightPair_plane)).exists_chart (m, corners b)
        ⟨⟨hm, hζ⟩, by rwa [← hU _ hUb], hζ₁, hζ₂⟩
    refine ⟨c.restrOpen (Prod.snd ⁻¹' U) (hUo.preimage continuous_snd),
      OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ⟨hxc, hUb⟩, hc0,
      fun q hq => ⟨(hcT q hq.1).1, Iff.trans ?_ (hcT q hq.1).2⟩⟩
    · exact (contMDiffOn_of_mem_maximalAtlas hc).mono fun z hz => hz.1
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun z hz => hz.1
    · change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
      rw [hU _ hq.2]
      tauto

/-- The first subset is closed. -/
theorem isClosed_restingSet (h : IsClosed L₀) : IsClosed (restingSet L₀) :=
  h.prod (isClosed_realLine.prod isClosed_realLine)

/-- The second subset is closed. -/
theorem isClosed_movingSet (hF : IsExactMotion (d := d) ι F F' L₁) (h : IsClosed L₁) :
    IsClosed (movingSet F L₁) := by
  rw [movingSet_eq_preimage hF]
  exact (h.prod (isClosed_unitCircle.prod isClosed_unitCircle)).preimage
    (contMDiff_sheared hF.contMDiff_inv).continuous

end Suspension

end SeidelSmith
