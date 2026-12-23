/-
Room about finitely many round balls and spheres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Data

/-!
# Room about round balls

Finitely many round balls of radius one half in open sets, or disjoint, stay so with a slightly
larger radius, and an open set about a round sphere holds a shell about it.

## Main results

* `HandleCalculus.Calculus.exists_radius_subset`
* `HandleCalculus.Calculus.exists_radius_pairwise`
* `HandleCalculus.Calculus.exists_shell_subset`
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {F : Type*} [TopologicalSpace F] {κ : Type*} [Finite κ] {f : κ → E3 → F}

/-- Balls in open sets stay in them with a slightly larger radius. -/
theorem exists_radius_subset (hf : ∀ k, Continuous (f k)) {O : κ → Set F} (hO : ∀ k, IsOpen (O k))
    (h : ∀ k, f k '' closedBall 0 (1 / 2) ⊆ O k) :
    ∃ R : ℝ, 1 / 2 < R ∧ R ≤ 1 ∧ ∀ k, f k '' closedBall 0 R ⊆ O k := by
  have hk : ∀ k, ∀ᶠ R in 𝓝 (1 / 2 : ℝ), f k '' closedBall 0 R ⊆ O k := fun k => by
    obtain ⟨R, hR, -, hd⟩ := exists_radius (hf k) (hO k).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (h k))
    exact eventually_of_mem (Iio_mem_nhds hR) fun R' hR' =>
      (image_mono (closedBall_subset_closedBall hR'.le)).trans (disjoint_compl_right_iff_subset.1 hd)
  obtain ⟨R, ⟨hR, hR1⟩, hR'⟩ :=
    ((((eventually_all.2 hk).and (eventually_lt_nhds (by norm_num : (1 / 2 : ℝ) < 1))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (1 / 2 : ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨R, hR', hR1.le, hR⟩

/-- Disjoint balls stay disjoint with a slightly larger radius. -/
theorem exists_radius_pairwise [T2Space F] (hf : ∀ k, Continuous (f k))
    (h : Pairwise fun k k' => Disjoint (f k '' closedBall 0 (1 / 2)) (f k' '' closedBall 0 (1 / 2))) :
    ∃ R : ℝ, 1 / 2 < R ∧ R ≤ 1 ∧
      Pairwise fun k k' => Disjoint (f k '' closedBall 0 R) (f k' '' closedBall 0 R) := by
  have hsep : ∀ p : {p : κ × κ // p.1 ≠ p.2},
      SeparatedNhds (f p.1.1 '' closedBall 0 (1 / 2)) (f p.1.2 '' closedBall 0 (1 / 2)) := fun p =>
    SeparatedNhds.of_isCompact_isCompact ((isCompact_closedBall _ _).image (hf _))
      ((isCompact_closedBall _ _).image (hf _)) (h p.2)
  choose U V hU hV hUs hVs hUV using hsep
  obtain ⟨R₁, hR₁, hR₁', h₁⟩ := exists_radius_subset (f := fun p => f p.1.1) (fun p => hf _) hU hUs
  obtain ⟨R₂, hR₂, -, h₂⟩ := exists_radius_subset (f := fun p => f p.1.2) (fun p => hf _) hV hVs
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, (min_le_left _ _).trans hR₁', fun k k' hkk => ?_⟩
  exact (hUV ⟨(k, k'), hkk⟩).mono
    ((image_mono (closedBall_subset_closedBall (min_le_left _ _))).trans (h₁ ⟨(k, k'), hkk⟩))
    ((image_mono (closedBall_subset_closedBall (min_le_right _ _))).trans (h₂ ⟨(k, k'), hkk⟩))

omit [Finite κ] in
/-- An open set about a round sphere holds a shell about it. -/
theorem exists_shell_subset {g : E3 → F} (hg : Continuous g) {O : Set F} (hO : IsOpen O)
    (h : g '' sphere 0 (1 / 2) ⊆ O) :
    ∃ δ > 0, ∀ (v : S2) (u : ℝ), |u| ≤ δ → g ((1 / 2 + u) • (v : E3)) ∈ O := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : E3) (1 / 2)).exists_cthickening_subset_open
    (hO.preimage hg) (image_subset_iff.1 h)
  refine ⟨δ, hδ, fun v u hu => hsub (mem_cthickening_of_dist_le _ ((1 / 2 : ℝ) • (v : E3)) _ _ ?_ ?_)⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 v.2]
    norm_num
  · rw [dist_eq_norm, ← sub_smul, add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 v.2,
      mul_one]
    exact hu

end HandleCalculus.Calculus

end
