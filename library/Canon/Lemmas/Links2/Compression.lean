/-
The surface that surgery along a disc gives is the surface less a curve, with two points added.
-/
import Canon.Published2.Compression

/-!
# The two halves of the annulus under surgery along a disc

Let the chart `Φ` thicken a disc with rim in the surface `S`.  The rim cuts the annulus
`∂D × [-1, 1]` into two halves, and surgery replaces each half by a disc.  This file writes down
the map that carries a half, without the rim, onto the disc without its centre, and its inverse.

## Main results

* `Published2.Compression.radialCutHomeomorph`: the homeomorphism from the surface without the rim
  to the surface after surgery without the two centres, along the radii of the two discs.
* `Published2.Compression.radialCutHomeomorph_of_notMem`: it changes nothing outside the thickened
  disc.
-/

open Metric Set

noncomputable section

namespace Published2.Compression

variable {M : Type*} [TopologicalSpace M] {S : Set M} {Φ : OpenPartialHomeomorph M (ℂ × ℝ)}

/-- A map is continuous on a set `X` if it is continuous on the part in a closed set `K` and on the
part outside an open set `U` whose points in `X` all lie in `K`. -/
theorem continuousOn_of_inter_diff {N : Type*} [TopologicalSpace N] {f : M → N} {X K U : Set M}
    (hK : IsClosed K) (hU : IsOpen U) (hXU : X ∩ U ⊆ K) (h₁ : ContinuousOn f (X ∩ K))
    (h₂ : ContinuousOn f (X \ U)) : ContinuousOn f X := by
  intro x hx
  have hX : X = X ∩ K ∪ X \ U := by
    ext y
    constructor
    · intro hy
      by_cases hyU : y ∈ U
      · exact Or.inl ⟨hy, hXU ⟨hy, hyU⟩⟩
      · exact Or.inr ⟨hy, hyU⟩
    · rintro (hy | hy) <;> exact hy.1
  rw [hX]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hxK : x ∈ K
    · exact h₁ x ⟨hx, hxK⟩
    · exact continuousWithinAt_of_notMem_closure fun h =>
        hxK (closure_minimal inter_subset_right hK h)
  · by_cases hxU : x ∈ U
    · exact continuousWithinAt_of_notMem_closure fun h =>
        closure_minimal (fun y hy => hy.2) hU.isClosed_compl h hxU
    · exact h₂ x ⟨hx, hxU⟩

/-- The solid cylinder that the chart `Φ` shows: its points over the closed unit disc at heights
between `-1` and `1`. -/
def cylinder (Φ : OpenPartialHomeomorph M (ℂ × ℝ)) : Set M :=
  Φ.source ∩ Φ ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The map from the surface less the rim of the disc to the surface after surgery: the point
`(z, t)` of the annulus goes to the point `|t| z` of the disc at height `t / |t|`, and the points
outside the solid cylinder stay where they are. The values at its other points are never used. -/
def cutMap (Φ : OpenPartialHomeomorph M (ℂ × ℝ)) (x : M) : M :=
  open Classical in
  if x ∈ cylinder Φ then Φ.symm (|(Φ x).2| • (Φ x).1, (Φ x).2 / |(Φ x).2|) else x

/-- The map back: the point `z ≠ 0` of the disc at height `s = ±1` goes to the point
`(z / |z|, s |z|)` of the annulus, and the points outside the solid cylinder stay where they are.
The values at its other points, such as the centres of the two discs, are never used. -/
def capMap (Φ : OpenPartialHomeomorph M (ℂ × ℝ)) (x : M) : M :=
  open Classical in
  if x ∈ cylinder Φ then Φ.symm (‖(Φ x).1‖⁻¹ • (Φ x).1, (Φ x).2 * ‖(Φ x).1‖) else x

/-- The solid cylinder is the image of its model under the inverse of the chart. -/
theorem IsThickenedDisc.cylinder_eq (h : IsThickenedDisc S Φ) :
    cylinder Φ = Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  (Φ.symm_image_eq_source_inter_preimage h.cylinder_subset).symm

/-- In a Hausdorff space the solid cylinder is closed. -/
theorem IsThickenedDisc.isClosed_cylinder [T2Space M] (h : IsThickenedDisc S Φ) :
    IsClosed (cylinder Φ) := by
  rw [h.cylinder_eq]
  exact (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (Φ.continuousOn_symm.mono h.cylinder_subset)).isClosed

/-- The chart maps a point with coordinates in the solid cylinder back into the cylinder. -/
theorem IsThickenedDisc.symm_mem_cylinder (h : IsThickenedDisc S Φ) {p : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Φ.symm p ∈ cylinder Φ ∧ Φ (Φ.symm p) = p := by
  have ht := h.cylinder_subset hp
  exact ⟨⟨Φ.map_target ht, by rwa [mem_preimage, Φ.right_inv ht]⟩, Φ.right_inv ht⟩

/-- Coordinates of a point of the solid cylinder on the surface, off the rim of the disc. -/
theorem IsThickenedDisc.coords_left (h : IsThickenedDisc S Φ) {x : M}
    (hx : x ∈ S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) (hc : x ∈ cylinder Φ) :
    ‖(Φ x).1‖ = 1 ∧ 0 < |(Φ x).2| ∧ |(Φ x).2| ≤ 1 := by
  have h1 : ‖(Φ x).1‖ = 1 := (h.mem_iff x hc.1).1 hx.1
  refine ⟨h1, abs_pos.2 fun h0 => hx.2 ⟨Φ x, ⟨by simpa using h1, h0⟩, Φ.left_inv hc.1⟩, ?_⟩
  exact abs_le.2 hc.2.2

/-- Coordinates of a point of the solid cylinder on the surface after surgery, off the centres of
the two discs. -/
theorem IsThickenedDisc.coords_right (h : IsThickenedDisc S Φ) {x : M}
    (hx : x ∈ surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})) (hc : x ∈ cylinder Φ) :
    |(Φ x).2| = 1 ∧ 0 < ‖(Φ x).1‖ ∧ ‖(Φ x).1‖ ≤ 1 := by
  have h1 : ‖(Φ x).1‖ ≤ 1 := by simpa using hc.2.1
  have h2 : (Φ x).2 = -1 ∨ (Φ x).2 = 1 := by
    rcases hx.1 with hS | ⟨p, hp, rfl⟩
    · by_contra hne
      rw [not_or] at hne
      refine hS.2 ⟨Φ x, ⟨?_, ?_⟩, Φ.left_inv hc.1⟩
      · simpa using (h.mem_iff x hc.1).1 hS.1
      · exact ⟨lt_of_le_of_ne hc.2.2.1 (Ne.symm hne.1), lt_of_le_of_ne hc.2.2.2 hne.2⟩
    · have hp' : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
        refine ⟨hp.1, ?_⟩
        rcases hp.2 with h | h <;> rw [h] <;> norm_num
      rw [(h.symm_mem_cylinder hp').2]
      exact hp.2
  refine ⟨?_, norm_pos_iff.2 fun h0 => hx.2 ⟨Φ x, ⟨h0, h2⟩, Φ.left_inv hc.1⟩, h1⟩
  rcases h2 with h | h <;> simp [h]

/-- The map to the surface after surgery, in coordinates. -/
theorem cutMap_of_mem {x : M} (hx : x ∈ cylinder Φ) :
    cutMap Φ x = Φ.symm (|(Φ x).2| • (Φ x).1, (Φ x).2 / |(Φ x).2|) := by
  classical exact if_pos hx

/-- The map to the surface after surgery fixes the points outside the solid cylinder. -/
theorem cutMap_of_notMem {x : M} (hx : x ∉ cylinder Φ) : cutMap Φ x = x := by
  classical exact if_neg hx

/-- The map back, in coordinates. -/
theorem capMap_of_mem {x : M} (hx : x ∈ cylinder Φ) :
    capMap Φ x = Φ.symm (‖(Φ x).1‖⁻¹ • (Φ x).1, (Φ x).2 * ‖(Φ x).1‖) := by
  classical exact if_pos hx

/-- The map back fixes the points outside the solid cylinder. -/
theorem capMap_of_notMem {x : M} (hx : x ∉ cylinder Φ) : capMap Φ x = x := by
  classical exact if_neg hx

/-- The image of a point of the annulus off the rim has coordinates in the solid cylinder. -/
theorem cut_mem {z : ℂ} {t : ℝ} (hz : ‖z‖ = 1) (h0 : 0 < |t|) (h1 : |t| ≤ 1) :
    ((|t| • z, t / |t|) : ℂ × ℝ) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  refine ⟨by simpa [hz] using h1, abs_le.1 ?_⟩
  rw [abs_div, abs_abs, div_self h0.ne']

/-- The image of a point of one of the two discs off its centre has coordinates in the solid
cylinder. -/
theorem cap_mem {z : ℂ} {t : ℝ} (ht : |t| = 1) (h0 : 0 < ‖z‖) (h1 : ‖z‖ ≤ 1) :
    ((‖z‖⁻¹ • z, t * ‖z‖) : ℂ × ℝ) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, abs_le.1 ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · rw [abs_mul, ht, one_mul, abs_norm]
    exact h1

/-- The first map lands in the surface after surgery, off the centres of the two discs. -/
theorem IsThickenedDisc.mapsTo_cutMap (h : IsThickenedDisc S Φ) :
    MapsTo (cutMap Φ) (S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0}))
      (surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})) := by
  intro x hx
  by_cases hc : x ∈ cylinder Φ
  · obtain ⟨h1, h2, h3⟩ := h.coords_left hx hc
    have hm := cut_mem h1 h2 h3
    have hs : (Φ x).2 / |(Φ x).2| = -1 ∨ (Φ x).2 / |(Φ x).2| = 1 := by
      rcases lt_or_gt_of_ne (abs_pos.1 h2) with h | h
      · exact Or.inl (by rw [abs_of_neg h, div_neg, div_self h.ne])
      · exact Or.inr (by rw [abs_of_pos h, div_self h.ne'])
    rw [cutMap_of_mem hc]
    refine ⟨Or.inr ⟨_, ⟨hm.1, hs⟩, rfl⟩, ?_⟩
    rintro ⟨p, hp, he⟩
    have hp' : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [hp.1]
        simp
      · rcases hp.2 with h | h <;> rw [h] <;> norm_num
    have := Φ.symm.injOn (h.cylinder_subset hp') (h.cylinder_subset hm) he
    have h0 : |(Φ x).2| • (Φ x).1 = 0 := by
      rw [← hp.1, this]
    rcases smul_eq_zero.1 h0 with h0 | h0
    · exact h2.ne' h0
    · rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  · rw [cutMap_of_notMem hc]
    refine ⟨Or.inl ⟨hx.1, ?_⟩, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact hc (h.symm_mem_cylinder ⟨sphere_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩).1
    · rintro ⟨p, hp, rfl⟩
      refine hc (h.symm_mem_cylinder ⟨?_, ?_⟩).1
      · rw [hp.1]
        simp
      · rcases hp.2 with h | h <;> rw [h] <;> norm_num

/-- The second map lands in the surface, off the rim of the disc. -/
theorem IsThickenedDisc.mapsTo_capMap (h : IsThickenedDisc S Φ) :
    MapsTo (capMap Φ) (surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1}))
      (S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) := by
  intro x hx
  by_cases hc : x ∈ cylinder Φ
  · obtain ⟨h1, h2, h3⟩ := h.coords_right hx hc
    have hm := cap_mem h1 h2 h3
    have hq := h.symm_mem_cylinder hm
    rw [capMap_of_mem hc]
    refine ⟨(h.mem_iff _ hq.1.1).2 ?_, ?_⟩
    · rw [hq.2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne']
    · rintro ⟨p, hp, he⟩
      have hp' : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
        refine ⟨sphere_subset_closedBall hp.1, ?_⟩
        rw [hp.2]
        norm_num
      have := Φ.symm.injOn (h.cylinder_subset hp') (h.cylinder_subset hm) he
      have h0 : (Φ x).2 * ‖(Φ x).1‖ = 0 := by
        rw [← show p.2 = 0 from hp.2, this]
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rw [h0, abs_zero] at h1
        exact zero_ne_one h1
      · exact h2.ne' h0
  · rw [capMap_of_notMem hc]
    rcases hx.1 with hS | ⟨p, hp, rfl⟩
    · refine ⟨hS.1, ?_⟩
      rintro ⟨p, hp, rfl⟩
      refine hc (h.symm_mem_cylinder ⟨sphere_subset_closedBall hp.1, ?_⟩).1
      rw [hp.2]
      norm_num
    · refine absurd (h.symm_mem_cylinder ⟨hp.1, ?_⟩).1 hc
      rcases hp.2 with h | h <;> rw [h] <;> norm_num

/-- The second map undoes the first. -/
theorem IsThickenedDisc.capMap_cutMap (h : IsThickenedDisc S Φ) {x : M}
    (hx : x ∈ S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) : capMap Φ (cutMap Φ x) = x := by
  by_cases hc : x ∈ cylinder Φ
  · obtain ⟨h1, h2, h3⟩ := h.coords_left hx hc
    have hq := h.symm_mem_cylinder (cut_mem h1 h2 h3)
    rw [cutMap_of_mem hc, capMap_of_mem hq.1, hq.2]
    have hn : ‖|(Φ x).2| • (Φ x).1‖ = |(Φ x).2| := by
      rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_abs]
    rw [hn, smul_smul, inv_mul_cancel₀ h2.ne', one_smul, div_mul_cancel₀ _ h2.ne']
    exact Φ.left_inv hc.1
  · rw [cutMap_of_notMem hc, capMap_of_notMem hc]

/-- The first map undoes the second. -/
theorem IsThickenedDisc.cutMap_capMap (h : IsThickenedDisc S Φ) {x : M}
    (hx : x ∈ surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})) : cutMap Φ (capMap Φ x) = x := by
  by_cases hc : x ∈ cylinder Φ
  · obtain ⟨h1, h2, h3⟩ := h.coords_right hx hc
    have hq := h.symm_mem_cylinder (cap_mem h1 h2 h3)
    rw [capMap_of_mem hc, cutMap_of_mem hq.1, hq.2]
    have hn : |(Φ x).2 * ‖(Φ x).1‖| = ‖(Φ x).1‖ := by rw [abs_mul, h1, one_mul, abs_norm]
    rw [hn, smul_smul, mul_inv_cancel₀ h2.ne', one_smul, mul_div_cancel_right₀ _ h2.ne']
    exact Φ.left_inv hc.1
  · rw [capMap_of_notMem hc, cutMap_of_notMem hc]

/-- The first map is continuous. -/
theorem IsThickenedDisc.continuousOn_cutMap [T2Space M] (h : IsThickenedDisc S Φ) :
    ContinuousOn (cutMap Φ) (S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) := by
  refine continuousOn_of_inter_diff h.isClosed_cylinder
    (Φ.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo : IsOpen (univ ×ˢ Ioo (-1 : ℝ) 1)))
    ?_ ?_ ?_
  · rintro x ⟨hx, hxs, -, ht⟩
    refine ⟨hxs, ?_, Ioo_subset_Icc_self ht⟩
    simpa using ((h.mem_iff x hxs).1 hx.1).le
  · have hc : ContinuousOn (fun p : ℂ × ℝ => ((|p.2| • p.1, p.2 / |p.2|) : ℂ × ℝ))
        {p | p.2 ≠ 0} := by
      refine ContinuousOn.prodMk (by fun_prop) ?_
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => abs_ne_zero.2 hp
    refine ContinuousOn.congr (f := fun x => Φ.symm (|(Φ x).2| • (Φ x).1, (Φ x).2 / |(Φ x).2|))
      ?_ fun x hx => cutMap_of_mem hx.2
    refine Φ.continuousOn_symm.comp (hc.comp (Φ.continuousOn.mono fun x hx => hx.2.1) ?_) ?_
    · intro x hx
      exact abs_pos.1 (h.coords_left hx.1 hx.2).2.1
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := h.coords_left hx.1 hx.2
      exact h.cylinder_subset (cut_mem h1 h2 h3)
  · refine continuousOn_id.congr fun x hx => ?_
    by_cases hc : x ∈ cylinder Φ
    · have ht : |(Φ x).2| = 1 := by
        refine le_antisymm (abs_le.2 hc.2.2) (not_lt.1 fun hlt => hx.2 ⟨hc.1, mem_univ _, ?_⟩)
        exact abs_lt.1 hlt
      rw [cutMap_of_mem hc, ht, one_smul, div_one]
      exact Φ.left_inv hc.1
    · exact cutMap_of_notMem hc

/-- The second map is continuous. -/
theorem IsThickenedDisc.continuousOn_capMap [T2Space M] (h : IsThickenedDisc S Φ) :
    ContinuousOn (capMap Φ) (surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})) := by
  refine continuousOn_of_inter_diff h.isClosed_cylinder
    (Φ.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ : IsOpen (ball (0 : ℂ) 1 ×ˢ univ)))
    ?_ ?_ ?_
  · rintro x ⟨hx, hxs, hz, -⟩
    rcases hx.1 with hS | ⟨p, hp, rfl⟩
    · exact absurd ((h.mem_iff x hxs).1 hS.1) (mem_ball_zero_iff.1 hz).ne
    · refine (h.symm_mem_cylinder ⟨hp.1, ?_⟩).1
      rcases hp.2 with h | h <;> rw [h] <;> norm_num
  · have hc : ContinuousOn (fun p : ℂ × ℝ => ((‖p.1‖⁻¹ • p.1, p.2 * ‖p.1‖) : ℂ × ℝ))
        {p | p.1 ≠ 0} := by
      have hn : ContinuousOn (fun p : ℂ × ℝ => ‖p.1‖⁻¹) {p | p.1 ≠ 0} :=
        ContinuousOn.inv₀ (by fun_prop) fun p hp => norm_ne_zero_iff.2 hp
      exact (hn.smul continuousOn_fst).prodMk (by fun_prop)
    refine ContinuousOn.congr
      (f := fun x => Φ.symm (‖(Φ x).1‖⁻¹ • (Φ x).1, (Φ x).2 * ‖(Φ x).1‖)) ?_
      fun x hx => capMap_of_mem hx.2
    refine Φ.continuousOn_symm.comp (hc.comp (Φ.continuousOn.mono fun x hx => hx.2.1) ?_) ?_
    · intro x hx
      exact norm_pos_iff.1 (h.coords_right hx.1 hx.2).2.1
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := h.coords_right hx.1 hx.2
      exact h.cylinder_subset (cap_mem h1 h2 h3)
  · refine continuousOn_id.congr fun x hx => ?_
    by_cases hc : x ∈ cylinder Φ
    · have hz : ‖(Φ x).1‖ = 1 := by
        refine le_antisymm (by simpa using hc.2.1) (not_lt.1 fun hlt => hx.2 ⟨hc.1, ?_, mem_univ _⟩)
        simpa using hlt
      rw [capMap_of_mem hc, hz, inv_one, one_smul, mul_one]
      exact Φ.left_inv hc.1
    · exact capMap_of_notMem hc

/-- The homeomorphism from the surface `S` without the rim of a thickened disc to the surface after
surgery without the centres of the two new discs that carries a point `(z, t)` of the annulus to the
point `|t| z` of the disc at height `t / |t|` and leaves all other points where they are. -/
def radialCutHomeomorph [T2Space M] (h : IsThickenedDisc S Φ) :
    ↥(S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0})) ≃ₜ
      ↥(surgery S Φ \ Φ.symm '' ({(0 : ℂ)} ×ˢ {-1, 1})) where
  toFun := h.mapsTo_cutMap.restrict
  invFun := h.mapsTo_capMap.restrict
  left_inv x := Subtype.ext (h.capMap_cutMap x.2)
  right_inv x := Subtype.ext (h.cutMap_capMap x.2)
  continuous_toFun := h.continuousOn_cutMap.mapsToRestrict h.mapsTo_cutMap
  continuous_invFun := h.continuousOn_capMap.mapsToRestrict h.mapsTo_capMap

/-- The homeomorphism along the radii changes nothing outside the thickened disc. -/
theorem radialCutHomeomorph_of_notMem [T2Space M] (h : IsThickenedDisc S Φ)
    {x : ↥(S \ Φ.symm '' (sphere (0 : ℂ) 1 ×ˢ {0}))}
    (hx : (x : M) ∉ Φ.symm '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    (radialCutHomeomorph h x : M) = x := by
  rw [← h.cylinder_eq] at hx
  exact cutMap_of_notMem hx

end Published2.Compression
