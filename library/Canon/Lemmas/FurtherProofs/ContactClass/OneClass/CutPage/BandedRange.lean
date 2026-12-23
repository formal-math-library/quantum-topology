/-
Embeddings of surfaces onto the disc with bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedPlane
import Canon.Lemmas.Surface.InteriorModelUnoriented

/-!
# Embeddings onto the disc with bands

The open disc with bands is connected.  So an embedding of a compact surface that carries the
boundary onto the edge of the disc with bands is onto the disc with bands.

## Main results

* `ContactClass.BandedPlane.isPreconnected_pos`: the open disc with bands is connected.
* `ContactClass.BandedPlane.range_eq`: the embedding is onto.
-/

open Set Function Filter Complex FarFloer.Contact.BandedDisc
open scoped Topology ContDiff Manifold

noncomputable section

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- The profile is positive on the ray to a point where it is. -/
theorem profile_smul_pos {ζ : ℂ} (h5 : normSq ζ < 5) (h0 : 0 < profile d ζ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < profile d (s • ζ) := by
  rcases hs.2.eq_or_lt with rfl | h1
  · rwa [one_smul]
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rwa [smul_zero]
  have h2 := rayProfile_lt (d := d) hζ hs.1 h1 (by linarith)
  rw [one_smul] at h2
  exact ((nonneg_rayProfile_iff.2 h0.le).trans_lt h2).trans_le (rayProfile_le d _)

/-- **The open disc with bands is connected.** -/
theorem BandedPlane.isPreconnected_pos (B : BandedPlane e Y) :
    IsPreconnected {y | 0 < B.height y} := by
  have hdisc : ∀ ζ, normSq ζ < 5 → 0 < profile d ζ → ∃ t ⊆ {y | 0 < B.height y},
      B.disc 0 ∈ t ∧ B.disc ζ ∈ t ∧ IsPreconnected t := by
    intro ζ h5 h0
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, normSq (s • ζ) < 5 := fun s hs => by
      rw [normSq_real_smul]
      have := pow_le_one₀ (n := 2) hs.1 hs.2
      nlinarith [normSq_nonneg ζ]
    refine ⟨(fun s : ℝ => B.disc (s • ζ)) '' Icc 0 1, ?_, ⟨0, by simp, by simp⟩,
      ⟨1, by simp, by simp⟩, isPreconnected_Icc.image _ fun s hs => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [mem_ofPred_eq, B.height_disc _ (h1 s hs)]
      exact profile_smul_pos h5 h0 hs
    · exact (ContinuousAt.comp (f := fun s : ℝ => s • ζ)
        (B.isLocalDiffeomorphAt_disc _ (h1 s hs)).contMDiffAt.continuousAt
        (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  refine isPreconnected_of_forall (B.disc 0) fun y hy => ?_
  rcases B.exists_eq y with ⟨ζ, h5, rfl⟩ | ⟨i, z, hz, rfl⟩
  · exact hdisc ζ h5 (by rwa [mem_ofPred_eq, B.height_disc ζ h5] at hy)
  · rw [mem_ofPred_eq, B.height_strip i z hz] at hy
    have hstrip : ∀ w ∈ band d, w.im ≠ 0 → 0 < bandProfile d w → ∃ t ⊆ {y | 0 < B.height y},
        B.disc 0 ∈ t ∧ B.strip i w ∈ t ∧ IsPreconnected t := fun w hw h0 hp => by
      have h5 := normSq_gluePoint_lt e i hw h0
      rw [← (B.disc_eq_strip_iff _ h5 i w hw).2 ⟨h0, rfl⟩]
      exact hdisc _ h5 (by rwa [profile_gluePoint e i hw])
    rcases eq_or_ne z.im 0 with h0 | h0
    · let w : ℝ → ℂ := fun t => z + t * I
      have hw : ∀ t ∈ Icc (0 : ℝ) (1 / 2), w t ∈ band d ∧ 0 < bandProfile d (w t) := fun t ht => by
        have h1 : (w t).re = z.re := by simp [w]
        have h2 : (w t).im = t := by simp [w, h0]
        refine ⟨⟨by rw [h1]; exact hz.1, by rw [h2, abs_of_nonneg ht.1]; linarith [ht.2]⟩, ?_⟩
        rw [bandProfile, h0] at hy
        rw [bandProfile, h1, h2]
        nlinarith [sq_nonneg t]
      have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
      obtain ⟨t, ht, ht0, ht1, htp⟩ := hstrip (w (1 / 2)) (hw _ h2).1 (by simp [w, h0]) (hw _ h2).2
      refine ⟨t ∪ (fun s => B.strip i (w s)) '' Icc 0 (1 / 2), union_subset ht ?_, Or.inl ht0,
        Or.inr ⟨0, by norm_num, by simp [w]⟩, htp.union _ ht1 ⟨1 / 2, h2, rfl⟩
          (isPreconnected_Icc.image _ fun s hs => ?_)⟩
      · rintro _ ⟨s, hs, rfl⟩
        rw [mem_ofPred_eq, B.height_strip i _ (hw s hs).1]
        exact (hw s hs).2
      · exact (ContinuousAt.comp (f := w) (B.isLocalDiffeomorphAt_strip i _
          (hw s hs).1).contMDiffAt.continuousAt (by fun_prop)).continuousWithinAt
    · exact hstrip z hz h0 hy

/-- **An embedding of a compact surface onto the edge is onto the disc with bands.** -/
theorem BandedPlane.range_eq [T2Space Y] (B : BandedPlane e Y) {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P] [T2Space P]
    [ConnectedSpace P] {φ : P → Y} (hφ : Continuous φ)
    (h0 : ∀ p, B.height (φ p) = 0 ↔ p ∈ (𝓡∂ 2).boundary P) (h1 : {y | B.height y = 0} ⊆ range φ)
    (h2 : ∀ p ∈ (𝓡∂ 2).interior P, map φ (𝓝 p) = 𝓝 (φ p)) {p₀ : P}
    (hp₀ : 0 < B.height (φ p₀)) : range φ = {y | 0 ≤ B.height y} := by
  have hh : Continuous fun p => B.height (φ p) := B.contMDiff_height.continuous.comp hφ
  have hi : ∀ p, p ∈ (𝓡∂ 2).interior P ↔ B.height (φ p) ≠ 0 := fun p => by
    rw [Ne, h0, ← ModelWithCorners.compl_interior, notMem_compl_iff]
  have hc : IsPreconnected ((𝓡∂ 2).interior P) :=
    isPreconnected_iff_preconnectedSpace.2
      (Manifold.connectedSpace_interior (J := 𝓡∂ 2)).toPreconnectedSpace
  have hpos : ∀ p ∈ (𝓡∂ 2).interior P, 0 < B.height (φ p) := by
    refine hc.subset_left_of_subset_union (isOpen_lt continuous_const hh)
      (isOpen_lt hh continuous_const) ?_ (fun p hp => ((hi p).1 hp).lt_or_gt.symm)
      ⟨p₀, (hi p₀).2 hp₀.ne', hp₀⟩
    exact disjoint_left.2 fun p hp hp' =>
      lt_asymm (show 0 < B.height (φ p) from hp) (show B.height (φ p) < 0 from hp')
  have ho : IsOpen (φ '' (𝓡∂ 2).interior P) := isOpen_iff_mem_nhds.2 fun y ⟨p, hp, hpy⟩ => by
    rw [← hpy, ← h2 p hp]
    exact image_mem_map (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds hp)
  have hsub : {y | 0 < B.height y} ⊆ φ '' (𝓡∂ 2).interior P := by
    refine B.isPreconnected_pos.subset_left_of_subset_union ho
      (isCompact_range hφ).isClosed.isOpen_compl ?_ (fun y hy => ?_)
      ⟨φ p₀, hp₀, p₀, (hi p₀).2 hp₀.ne', rfl⟩
    · exact disjoint_left.2 fun y hy hy' => hy' (image_subset_range _ _ hy)
    · by_cases h3 : y ∈ range φ
      · obtain ⟨p, rfl⟩ := h3
        exact Or.inl ⟨p, (hi p).2 (ne_of_gt hy), rfl⟩
      · exact Or.inr h3
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨p, rfl⟩
    by_cases hp : p ∈ (𝓡∂ 2).interior P
    · exact (hpos p hp).le
    · exact (not_not.1 (mt (hi p).2 hp)).ge
  · rcases (show 0 ≤ B.height y from hy).eq_or_lt with h3 | h3
    · exact h1 h3.symm
    · exact image_subset_range _ _ (hsub h3)

end ContactClass
