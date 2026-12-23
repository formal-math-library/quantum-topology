/-
Horoballs that are disjoint from their images.
-/
import Canon.Lemmas.Links.Hyperbolic.Busemann
import Canon.Published.Hyperbolic.FixedAtInfinity

/-!
# Horoballs that are disjoint from their images

Let the images of some horoballs under a group of isometries of hyperbolic space be pairwise
disjoint or equal. If the group acts cocompactly outside these images, the stabilizer of the centre
of each horoball acts cocompactly on the horosphere that bounds it.

## Main results

* `Published.Hyperbolic.exists_ball_subset_horoball`: balls in a horoball next to its horosphere.
* `Published.Hyperbolic.exists_isCompact_horosphere`: the action on the horosphere.
-/

noncomputable section

open Filter Hyperbolic Metric Set Topology

namespace Published.Hyperbolic

variable {n : ℕ}

/-- Each point at infinity is carried to `∞` by an isometry. -/
theorem exists_boundaryMap_eq_infty (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, boundaryMap g p = OnePoint.infty := by
  induction p using OnePoint.rec with
  | infty => exact ⟨1, boundaryMap_one _⟩
  | coe a => exact ⟨inversion a 1 one_pos, boundaryMap_inversion_center a one_pos⟩

/-- The Busemann function changes by at most the distance. -/
theorem busemann_le_add_dist (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x y : HalfSpaceModel n) :
    busemann p o x ≤ busemann p o y + dist x y :=
  le_of_tendsto_of_tendsto' (tendsto_busemann p o x)
    ((tendsto_busemann p o y).add_const (dist x y)) fun z => by
      linarith [dist_triangle x y z]

/-- Horoballs at different points at infinity are different. -/
theorem eq_of_horoball_eq {p q : OnePoint (EuclideanSpace ℝ (Fin n))} {o o' : HalfSpaceModel n}
    (h : horoball p o = horoball q o') : p = q := by
  by_contra hpq
  obtain ⟨c, hc, hle⟩ := exists_le_horoLevel_mul hpq
  obtain ⟨x, hx⟩ := exists_horoLevel_lt p (lt_min (horoLevel_pos p o)
    (div_pos hc (horoLevel_pos q o')))
  have h1 : horoLevel q x < horoLevel q o' :=
    mem_horoball_iff.1 (h.subset (mem_horoball_iff.2 (hx.trans_le (min_le_left _ _))))
  have h2 := (lt_div_iff₀ (horoLevel_pos q o')).1 (hx.trans_le (min_le_right _ _))
  exact ((hle x).trans (mul_le_mul_of_nonneg_left h1.le (horoLevel_pos p x).le)).not_gt h2

/-- Next to each point of a horosphere there are balls of a given radius in its horoball. -/
theorem exists_ball_subset_horoball {p : OnePoint (EuclideanSpace ℝ (Fin n))}
    {o x : HalfSpaceModel n} (hx : x ∈ horosphere p o) {r : ℝ} (hr : 0 < r) :
    ∃ c, dist c x ≤ r ∧ ball c r ⊆ horoball p o := by
  obtain ⟨g, hg⟩ := exists_boundaryMap_eq_infty p
  have hx' : (g x).height = (g o).height := by
    rw [← mem_horosphere_infty, ← hg, ← image_horosphere]
    exact mem_image_of_mem g hx
  have hh : 0 < (g x).height := (g x).2
  have hc : 0 < Real.exp r * (g x).height := mul_pos (Real.exp_pos r) hh
  set c := point (base (g x)) (Real.exp r * (g x).height) hc with hcdef
  refine ⟨g.symm c, ?_, fun y hy => ?_⟩
  · have h1 : dist (g.symm c) x = dist c (g x) := by rw [← g.dist_eq, g.apply_symm_apply]
    have h2 : point (base (g x)) (g x).height hh = g x :=
      ext_point (base_point _ _) (height_point _ _)
    have h3 := cosh_dist_point (base (g x)) (base (g x)) hc hh
    rw [h2, sub_self, norm_zero] at h3
    have h4 : Real.cosh (dist c (g x)) = Real.cosh r := by
      rw [hcdef, h3, Real.cosh_eq, Real.exp_neg]
      have := Real.exp_pos r
      field_simp
      ring
    rw [h1, ← abs_of_nonneg dist_nonneg, ← abs_of_pos hr]
    exact Real.cosh_le_cosh.1 h4.le
  · have h1 : dist c (g y) < r := by
      rw [← g.apply_symm_apply c, g.dist_eq, dist_comm]
      exact hy
    have h2 := HalfSpaceModel.height_mul_exp_neg_dist_le c (g y)
    rw [hcdef, height_point, ← hcdef] at h2
    have h3 : (g o).height < (g y).height := by
      refine lt_of_lt_of_le ?_ h2
      rw [mul_right_comm, ← Real.exp_add, ← hx', lt_mul_iff_one_lt_left hh, Real.one_lt_exp_iff]
      linarith
    rw [← mem_horoball_infty, ← hg, ← image_horoball, g.injective.mem_set_image] at h3
    exact h3

/-- Let the images of some horoballs under a group of isometries be pairwise disjoint or equal. If
the group acts cocompactly outside these images, then the stabilizer of the centre of each horoball
acts cocompactly on its horosphere. -/
theorem exists_isCompact_horosphere {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {ι : Type*} {p : ι → OnePoint (EuclideanSpace ℝ (Fin n))} {o : ι → HalfSpaceModel n}
    (h : ∀ i j, ∀ γ ∈ Γ, (γ '' horoball (p i) (o i) ∩ horoball (p j) (o j)).Nonempty →
      i = j ∧ γ '' horoball (p i) (o i) = horoball (p i) (o i))
    {K : Set (HalfSpaceModel n)} (hK : IsCompact K)
    (hcov : ∀ x, ∃ γ ∈ Γ, γ x ∈ K ∪ ⋃ i, horoball (p i) (o i)) (i : ι) :
    ∃ L, IsCompact L ∧
      ∀ x ∈ horosphere (p i) (o i), ∃ γ ∈ stabilizerAtInfinity Γ (p i), γ x ∈ L := by
  set B := horoball (p i) (o i) with hB
  have hstab : ∀ γ ∈ Γ, (γ '' B ∩ B).Nonempty → γ ∈ stabilizerAtInfinity Γ (p i) :=
    fun γ hγ hne => ⟨hγ, by
      have h1 := (h i i γ hγ hne).2
      rw [image_horoball] at h1
      exact eq_of_horoball_eq h1⟩
  have hS : ∀ x ∈ horosphere (p i) (o i), ∃ γ ∈ Γ, γ x ∈ K := fun x hx => by
    obtain ⟨γ, hγ, hγK | hγB⟩ := hcov x
    · exact ⟨γ, hγ, hγK⟩
    · exfalso
      obtain ⟨j, hj⟩ := mem_iUnion.1 hγB
      have hj0 : busemann (p j) (o j) (γ x) < 0 := hj
      obtain ⟨c, hcx, hc⟩ := exists_ball_subset_horoball hx (half_pos (neg_pos.2 hj0))
      have hcB : c ∈ B := hc (mem_ball_self (half_pos (neg_pos.2 hj0)))
      have h1 : γ c ∈ horoball (p j) (o j) := by
        have h2 := busemann_le_add_dist (p j) (o j) (γ c) (γ x)
        rw [γ.dist_eq] at h2
        change busemann _ _ _ < 0
        linarith
      obtain ⟨rfl, h2⟩ := h i j γ hγ ⟨γ c, mem_image_of_mem _ hcB, h1⟩
      rw [← h2, γ.injective.mem_set_image] at hj
      exact (show busemann _ _ _ < 0 from hj).ne hx
  obtain ⟨t, -, htf, ht⟩ := (hK.cthickening (r := 1)).finite_cover_balls (e := 1 / 2) (by norm_num)
  have hch : ∀ y, ∃ γ ∈ Γ, ∀ δ ∈ Γ, ∀ c, dist c y < 1 / 2 → ball c 1 ⊆ δ '' B →
      (δ '' B ∩ γ '' B).Nonempty := fun y => by
    by_cases hy : ∃ δ ∈ Γ, ∃ c, dist c y < 1 / 2 ∧ ball c 1 ⊆ δ '' B
    · obtain ⟨γ, hγ, c, hcy, hc⟩ := hy
      refine ⟨γ, hγ, fun δ _ d hdy hd => ⟨d, hd (mem_ball_self one_pos), hc ?_⟩⟩
      rw [mem_ball]
      linarith [dist_triangle_right d c y]
    · exact ⟨1, Γ.one_mem, fun δ hδ c hcy hc => (hy ⟨δ, hδ, c, hcy, hc⟩).elim⟩
  choose g hg hgB using hch
  refine ⟨⋃ y ∈ t, (g y).symm '' K, htf.isCompact_biUnion fun y _ =>
    hK.image (g y).symm.continuous, fun x hx => ?_⟩
  obtain ⟨γ, hγ, hγK⟩ := hS x hx
  obtain ⟨c, hcx, hc⟩ := exists_ball_subset_horoball hx one_pos
  obtain ⟨y, hy, hcy⟩ := mem_iUnion₂.1 (ht (mem_cthickening_of_dist_le (γ c) (γ x) 1 K hγK
    (by rwa [γ.dist_eq])))
  have h1 : ball (γ c) 1 ⊆ γ '' B := by
    rw [← IsometryEquiv.image_ball]
    exact image_mono hc
  obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, hwz⟩ := hgB y γ hγ _ hcy h1
  refine ⟨(g y)⁻¹ * γ, hstab _ (Γ.mul_mem (Γ.inv_mem (hg y)) hγ) ⟨w, ⟨z, hz, ?_⟩, hw⟩,
    mem_iUnion₂.2 ⟨y, hy, γ x, hγK, rfl⟩⟩
  rw [IsometryEquiv.mul_apply, ← hwz]
  exact (g y).symm_apply_apply w

end Published.Hyperbolic

end
