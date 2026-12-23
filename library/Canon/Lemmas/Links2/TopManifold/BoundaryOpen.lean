/-
Injective maps between manifolds with boundary that keep the boundary are open.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Invariance of domain for manifolds with boundary

A continuous injective map between `n`-manifolds with boundary that sends boundary points to
boundary points and interior points to interior points is open. At an interior point this is
invariance of domain. At a boundary point the expression of the map in charts of the half-space is
doubled by reflection in the bounding hyperplane, and invariance of domain applies again.

## Main results

* `Published2.isOpenMap_of_preimage_boundary`: such a map is open.
-/

open Set Topology Filter TopManifold

namespace Published2

variable {n : ℕ} [NeZero n]

/-- The fold of `ℝⁿ` onto the closed half-space by reflection in the bounding hyperplane. -/
private noncomputable def fold (y : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace n :=
  ⟨setZeroth y |y 0|, by rw [setZeroth_apply_zero]; exact abs_nonneg _⟩

private theorem continuous_fold :
    Continuous (fold : EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace n) := by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin n) => y 0 := by fun_prop
  exact continuous_setZeroth.comp (continuous_id.prodMk h0.abs)

private theorem fold_coe (y : EuclideanHalfSpace n) : fold y.1 = y := by
  refine Subtype.ext ?_
  show setZeroth y.1 |y.1 0| = y.1
  rw [abs_of_nonneg y.2, setZeroth_self]

/-- A continuous injective map between `n`-manifolds with boundary is open if it sends exactly the
boundary points to boundary points. Of the source only the charts are needed. -/
theorem isOpenMap_of_preimage_boundary {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (hN : ∀ x : N, (∃ Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) ∨
      ∃ Φ : OpenPartialHomeomorph N (EuclideanHalfSpace n), x ∈ Φ.source ∧ (Φ x).1 0 = 0)
    (hM : IsTopologicalManifold n M) {f : N → M} (hf : Continuous f)
    (hinj : Function.Injective f) (hb : f ⁻¹' boundary n M = boundary n N) : IsOpenMap f := by
  refine IsOpenMap.of_nhds_le fun x s hs => ?_
  obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.1 (mem_map.1 hs)
  rcases hN x with ⟨Φ, hx⟩ | ⟨Φ, hx, hx0⟩
  · have hU : IsOpen (Φ.target ∩ Φ.symm ⁻¹' V) := Φ.symm.isOpen_inter_preimage hVo
    have h := (isOpen_image_and_exists_chart_of_injOn hM hU (f := f ∘ Φ.symm)
      (hf.comp_continuousOn (Φ.continuousOn_symm.mono inter_subset_left))
      fun a ha b hb h => Φ.symm.injOn ha.1 hb.1 (hinj h)).1
    refine mem_of_superset (h.mem_nhds ⟨Φ x, ⟨Φ.map_source hx, ?_⟩, ?_⟩) ?_
    · rw [mem_preimage, Φ.left_inv hx]
      exact hxV
    · exact congrArg f (Φ.left_inv hx)
    · rintro _ ⟨y, hy, rfl⟩
      exact hVs hy.2
  have hfx : f x ∈ boundary n M := by
    rw [← mem_preimage, hb]
    exact ⟨Φ, hx, hx0⟩
  obtain ⟨Ψ, hΨ, -⟩ := hfx
  set W : Set (EuclideanSpace ℝ (Fin n)) :=
    fold ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' (V ∩ f ⁻¹' Ψ.source)) with hW
  have hWo : IsOpen W :=
    (Φ.symm.isOpen_inter_preimage (hVo.inter (Ψ.open_source.preimage hf))).preimage continuous_fold
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => (Ψ (f (Φ.symm (fold y)))).1 with hG
  have hG0 : ∀ y, 0 ≤ G y 0 := fun y => (Ψ (f (Φ.symm (fold y)))).2
  have hGz : ∀ y ∈ W, (G y 0 = 0 ↔ y 0 = 0) := fun y hy => by
    have h1 : f (Φ.symm (fold y)) ∈ boundary n M ↔ G y 0 = 0 :=
      mem_boundary_iff_of_mem_source Ψ hy.2.2
    have h2 : Φ.symm (fold y) ∈ boundary n N ↔ (Φ (Φ.symm (fold y))).1 0 = 0 :=
      mem_boundary_iff_of_mem_source Φ (Φ.map_target hy.1)
    rw [← h1, ← mem_preimage, hb, h2, Φ.right_inv hy.1]
    show setZeroth y |y 0| 0 = 0 ↔ _
    rw [setZeroth_apply_zero, abs_eq_zero]
  have hGc : ContinuousOn G W :=
    continuous_subtype_val.comp_continuousOn (Ψ.continuousOn.comp
      (hf.comp_continuousOn (Φ.continuousOn_symm.comp continuous_fold.continuousOn
        fun y hy => hy.1)) fun y hy => hy.2.2)
  have hGi : ∀ y ∈ W, ∀ z ∈ W, G y = G z → fold y = fold z := fun y hy z hz h =>
    Φ.symm.injOn hy.1 hz.1 (hinj (Ψ.injOn hy.2.2 hz.2.2 (Subtype.ext h)))
  set H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => if 0 ≤ y 0 then G y else setZeroth (G y) (-G y 0) with hH
  have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin n) => y 0 := by fun_prop
  have hHc : ContinuousOn H W := by
    refine ContinuousOn.if (fun y hy => ?_) (hGc.mono inter_subset_left)
      (ContinuousOn.mono ?_ inter_subset_left)
    · have hy0 : y 0 = 0 := (frontier_le_subset_eq continuous_const hc0 hy.2).symm
      rw [(hGz y hy.1).2 hy0, neg_zero, ← (hGz y hy.1).2 hy0, setZeroth_self]
    · exact continuous_setZeroth.comp_continuousOn
        (hGc.prodMk (hc0.comp_continuousOn hGc).neg)
  have hpos : ∀ y, 0 ≤ y 0 → H y = G y := fun y h => if_pos h
  have hneg : ∀ y, ¬ 0 ≤ y 0 → H y = setZeroth (G y) (-G y 0) := fun y h => if_neg h
  have hneg0 : ∀ y ∈ W, ¬ 0 ≤ y 0 → H y 0 < 0 := fun y hy h => by
    rw [hneg y h, setZeroth_apply_zero, neg_lt_zero]
    exact lt_of_le_of_ne (hG0 y) fun h0 => h ((hGz y hy).1 h0.symm).ge
  have hfold : ∀ y z : EuclideanSpace ℝ (Fin n), fold y = fold z → (0 ≤ y 0 ↔ 0 ≤ z 0) →
      y = z := fun y z h hs => by
    have h1 : setZeroth y |y 0| = setZeroth z |z 0| := congrArg Subtype.val h
    have h2 : |y 0| = |z 0| := by
      simpa only [setZeroth_apply_zero] using congrFun (congrArg (fun p => p.ofLp) h1) 0
    have h3 : y 0 = z 0 := by
      by_cases hy : 0 ≤ y 0
      · rwa [abs_of_nonneg hy, abs_of_nonneg (hs.1 hy)] at h2
      · rw [abs_of_neg (not_le.1 hy), abs_of_neg (not_le.1 (mt hs.2 hy))] at h2
        exact neg_injective h2
    have h4 := congrArg (fun p => setZeroth p (y 0)) h1
    simp only [setZeroth_setZeroth] at h4
    rwa [setZeroth_self, h3, setZeroth_self] at h4
  have hHi : InjOn H W := by
    intro y hy z hz h
    by_cases h1 : 0 ≤ y 0 <;> by_cases h2 : 0 ≤ z 0
    · rw [hpos y h1, hpos z h2] at h
      exact hfold y z (hGi y hy z hz h) (iff_of_true h1 h2)
    · exact absurd (h ▸ hpos y h1 ▸ hG0 y) (not_le.2 (hneg0 z hz h2))
    · exact absurd (h.symm ▸ hpos z h2 ▸ hG0 z) (not_le.2 (hneg0 y hy h1))
    · rw [hneg y h1, hneg z h2] at h
      have h0 : G y 0 = G z 0 := by
        simpa only [setZeroth_apply_zero, neg_inj] using congrFun (congrArg (fun p => p.ofLp) h) 0
      have h' := congrArg (fun p => setZeroth p (G y 0)) h
      simp only [setZeroth_setZeroth] at h'
      rw [setZeroth_self, h0, setZeroth_self] at h'
      exact hfold y z (hGi y hy z hz h') (iff_of_false h1 h2)
  have hopen : IsOpen (H '' W) := Brouwer.isOpen_image_of_injOn hWo hHc hHi
  have hmem : (Ψ (f x)).1 ∈ H '' W := by
    have hfx : fold (Φ x).1 = Φ x := fold_coe _
    refine ⟨(Φ x).1, ?_, ?_⟩
    · rw [hW, mem_preimage, hfx]
      refine ⟨Φ.map_source hx, ?_⟩
      rw [mem_preimage, Φ.left_inv hx]
      exact ⟨hxV, hΨ⟩
    · rw [hpos _ hx0.ge]
      simp only [hG, hfx, Φ.left_inv hx]
  have hnhds : Ψ.source ∩ Ψ ⁻¹' (Subtype.val ⁻¹' (H '' W)) ∈ 𝓝 (f x) :=
    (Ψ.isOpen_inter_preimage (hopen.preimage continuous_subtype_val)).mem_nhds ⟨hΨ, hmem⟩
  refine mem_of_superset hnhds ?_
  rintro z ⟨hz, y, hy, hyz⟩
  have hy0 : 0 ≤ y 0 := by
    by_contra h
    exact absurd (hyz ▸ (Ψ z).2) (not_le.2 (hneg0 y hy h))
  rw [hpos y hy0] at hyz
  rw [← Ψ.injOn hy.2.2 hz (Subtype.ext hyz)]
  exact hVs hy.2.1

end Published2
