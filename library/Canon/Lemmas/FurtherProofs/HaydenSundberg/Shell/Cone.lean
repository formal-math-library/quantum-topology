/-
Cones in the four-ball over subsets of the sphere, and how to move their apices.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.SplitCap
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Attach
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Shift

/-!
# Radial cones

The cone over a part of the upper half of the sphere, with its apex in the centre of the ball,
forms a split cap with a flat disc in the lower half: its apex can be raised.  The flat disc itself
is a radial cone, up to a homeomorphism that fixes the sphere.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.radialCone K`, `FurtherProofs.HaydenSundberg.lowerDisc`.
* `FurtherProofs.HaydenSundberg.isSplitCap_radialCone_union`: the split cap.
* `FurtherProofs.HaydenSundberg.isSplitCap_of_carries`: the images of split caps.
* `FurtherProofs.HaydenSundberg.carries_radialCone_lowerDisc`: the flat disc as a cone.
-/

open Set Metric Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The radii of the ball to the points of `K`. -/
def radialCone (K : Set S3) : Set B4 := rayPoint '' K ×ˢ univ

theorem rayPoint_mem_radialCone {K : Set S3} {p : S3 × unitInterval} :
    rayPoint p ∈ radialCone K ↔ p.1 ∈ K ∨ p.2 = 0 ∧ K.Nonempty := by
  constructor
  · rintro ⟨q, ⟨hq, -⟩, h⟩
    rcases rayPoint_eq_iff.1 h with rfl | ⟨-, h⟩
    exacts [.inl hq, .inr ⟨h, _, hq⟩]
  · rintro (h | ⟨h, u, hu⟩)
    exacts [⟨p, ⟨h, mem_univ _⟩, rfl⟩, ⟨(u, 0), ⟨hu, mem_univ _⟩, rayPoint_eq_iff.2 (.inr ⟨rfl, h⟩)⟩]

/-- The flat disc in the lower half of the ball. -/
def lowerDisc : Set B4 := {x | (x : E4) 3 = -1 / 2 ∧ (x : E4) 2 = 0}

/-- The upward unit vector. -/
private theorem norm_poleAxis_one : ‖poleAxis 1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [poleAxis]

private theorem norm_add_le_shift (x : E4) {s : ℝ} (hs : 0 < s) :
    ‖x + s • poleAxis 1‖ ≤ ‖x‖ + s := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_poleAxis_one, mul_one, Real.norm_of_nonneg hs.le]

/-- **The raised apex.**  The apex of a cone in the upper half of the ball goes to the middle of the
half axis, while the flat disc rests. -/
private theorem exists_raise : ∃ G : B4 ≃ₜ B4,
    (∀ u : S3, 0 < (u : E4) 3 → ∀ r : unitInterval,
      (G (rayPoint (u, r)) : E4) = (1 - (r : ℝ)) • poleAxis (1 / 2) + (r : ℝ) • (u : E4)) ∧
      ∀ x ∈ lowerDisc, G x = x := by
  obtain ⟨G, hG⟩ := exists_shift norm_poleAxis_one
    (m := fun x : E4 => 1 / 2 * max 0 (min (1 - ‖x‖) (1 + 4 * x 3))) (by fun_prop)
    (fun x hx => by
      rw [hx, max_eq_left ((min_le_left _ _).trans (sub_self (1 : ℝ)).le), mul_zero])
    fun x s hs _ _ => by
      have h1 := norm_add_le_shift x hs
      have h3 : (x + s • poleAxis 1) 3 = x 3 + s := by simp [poleAxis]
      have h2 : max 0 (min (1 - ‖x‖) (1 + 4 * x 3)) ≤
          max 0 (min (1 - ‖x + s • poleAxis 1‖) (1 + 4 * (x + s • poleAxis 1) 3)) + s := by
        rw [h3, ← sub_le_iff_le_add]
        rcases le_total (min (1 - ‖x‖) (1 + 4 * x 3)) 0 with h | h
        · rw [max_eq_left h]
          exact le_max_of_le_left (by linarith)
        · rw [max_eq_right h]
          refine le_max_of_le_right (le_min ?_ ?_)
          · linarith [min_le_left (1 - ‖x‖) (1 + 4 * x 3)]
          · linarith [min_le_right (1 - ‖x‖) (1 + 4 * x 3)]
      linarith
  refine ⟨G, fun u hu r => ?_, fun x hx => Subtype.ext ?_⟩
  · have h1 : ((rayPoint (u, r) : B4) : E4) 3 = r * (u : E4) 3 := rfl
    have h2 : 0 ≤ (r : ℝ) * (u : E4) 3 := mul_nonneg r.2.1 hu.le
    rw [hG, norm_rayPoint, h1, min_eq_left (by linarith [r.2.1]),
      max_eq_right (by linarith [r.2.2])]
    ext i
    fin_cases i <;> simp [rayPoint, poleAxis]
    ring
  · rw [hG, hx.1, max_eq_left (min_le_of_right_le (by norm_num)), mul_zero, zero_smul, add_zero]

/-- Homeomorphisms of the ball carry split caps to split caps. -/
theorem isSplitCap_of_carries {β : S3 ≃ₜ S3} {T T' : Set B4} (h : Carries β T T')
    (hT : IsSplitCap (Subtype.val '' T)) : IsSplitCap (Subtype.val '' T') := by
  obtain ⟨-, f, M, M', hM, hM', hf⟩ := hT
  obtain ⟨H, -, hH⟩ := h
  refine ⟨by rintro _ ⟨x, -, rfl⟩; exact x.2, H.symm.trans f, M, M', hM, hM', ?_⟩
  rw [← hf, preimage_image_eq _ Subtype.val_injective, preimage_image_eq _ Subtype.val_injective]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨H.symm x, (hH _).2 (by rwa [H.apply_symm_apply]), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨H x, (hH x).1 hx, by simp⟩

/-- **Split caps.**  The cone over a connected part of the upper half of the sphere and the flat disc
form a split cap. -/
theorem isSplitCap_radialCone_union {K : Set S3} (hK : IsClosed K) (hK' : IsConnected K)
    (h : ∀ u ∈ K, 0 < (u : E4) 3) : IsSplitCap (Subtype.val '' (radialCone K ∪ lowerDisc)) := by
  obtain ⟨G, hG, hG'⟩ := exists_raise
  obtain ⟨h1, h2, h3⟩ := isConnected_flatRim (a := -1 / 2) (by norm_num)
  refine ⟨by rintro _ ⟨x, -, rfl⟩; exact x.2, G, flatRim (-1 / 2), Subtype.val '' K,
    ⟨h1, h2, fun x hx => ⟨hx.1, by rw [hx.2.1]; norm_num⟩⟩,
    ⟨(hK.isCompact.image continuous_subtype_val).isClosed,
      hK'.image _ continuous_subtype_val.continuousOn, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.1 u.2, h u hu⟩
  · rw [preimage_image_eq _ Subtype.val_injective, image_union, union_comm, h3]
    congr 1
    · ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [hG' x hx]
        exact ⟨mem_closedBall_zero_iff.1 x.2, hx⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, hx', congrArg Subtype.val (hG' _ hx')⟩
    · rw [convexJoin_singleton_left]
      ext x
      simp only [mem_iUnion₂, segment_eq_image, mem_image]
      constructor
      · rintro ⟨_, ⟨⟨u, r⟩, ⟨hu, -⟩, rfl⟩, rfl⟩
        exact ⟨u, ⟨u, hu, rfl⟩, r, r.2, (hG u (h u hu) r).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, r, hr, rfl⟩
        exact ⟨_, ⟨(u, ⟨r, hr⟩), ⟨hu, mem_univ _⟩, rfl⟩, hG u (h u hu) ⟨r, hr⟩⟩

/-- **The flat disc as a cone.** -/
theorem carries_radialCone_lowerDisc :
    Carries (Homeomorph.refl S3) (radialCone {u | (u : E4) 3 = -1 / 2 ∧ (u : E4) 2 = 0})
      lowerDisc := by
  obtain ⟨G, hG⟩ := exists_shift norm_poleAxis_one (m := fun x : E4 => (‖x‖ - 1) / 2) (by fun_prop)
    (fun x hx => by rw [hx, sub_self, zero_div]) fun x s hs _ _ => by
      have h := norm_sub_le (x + s • poleAxis 1) (s • poleAxis 1)
      rw [add_sub_cancel_right, norm_smul, norm_poleAxis_one, mul_one,
        Real.norm_of_nonneg hs.le] at h
      linarith
  refine ⟨G, fun u => Subtype.ext ?_, fun x => ?_⟩
  · rw [hG, ← rayPoint_one, norm_rayPoint, Icc.coe_one, sub_self, zero_div, zero_smul, add_zero,
      rayPoint_one]
    rfl
  · obtain ⟨⟨u, r⟩, rfl⟩ := surjective_rayPoint x
    have h3 : (G (rayPoint (u, r)) : E4) 3 = r * (u : E4) 3 + (r - 1) / 2 := by
      rw [hG, norm_rayPoint]
      simp [rayPoint, poleAxis]
    have h2 : (G (rayPoint (u, r)) : E4) 2 = r * (u : E4) 2 := by
      rw [hG, norm_rayPoint]
      simp [rayPoint, poleAxis]
    have h0 : {u : S3 | (u : E4) 3 = -1 / 2 ∧ (u : E4) 2 = 0}.Nonempty := by
      obtain ⟨u, hu, hu3, hu2⟩ := (isConnected_flatRim (a := -1 / 2) (by norm_num)).2.1.nonempty
      exact ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, hu3, hu2⟩
    rw [rayPoint_mem_radialCone]
    change (u : E4) 3 = -1 / 2 ∧ (u : E4) 2 = 0 ∨ r = 0 ∧ _ ↔
      (G (rayPoint (u, r)) : E4) 3 = -1 / 2 ∧ (G (rayPoint (u, r)) : E4) 2 = 0
    rw [h3, h2]
    constructor
    · rintro (⟨h, h'⟩ | ⟨rfl, -⟩)
      · rw [h, h']
        constructor <;> ring
      · norm_num
    · rintro ⟨h, h'⟩
      rcases eq_or_ne r 0 with rfl | hr
      · exact .inr ⟨rfl, h0⟩
      · have hr' : (r : ℝ) ≠ 0 := fun h => hr (Subtype.ext h)
        exact .inl ⟨mul_left_cancel₀ hr' (by linarith), (mul_eq_zero.1 h').resolve_left hr'⟩

end FurtherProofs.HaydenSundberg
