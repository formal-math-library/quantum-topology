/-
An open face together with one of its open facets.
-/
import Canon.Lemmas.Lie.CompactStrata.Faces

/-!
# A face and a facet form a half space

Let `y` be a point of a closed face of dimension one less than the face.  Measured from `y`, a
point of the closed face is a point of the direction of the facet plus a multiple `s ≥ 0` of one
transversal vector.  The conditions for the point to lie in the open face or in the open facet
cut out of this half space a bounded open convex neighbourhood of the origin, and moving points
along their rays identifies this neighbourhood with the whole space.

## Main results

* `LieStrata.exists_radial_homeomorph`: a bounded open convex neighbourhood of the origin is
  homeomorphic to the space along the rays.
* `LieStrata.IsCompactFrame.exists_homeomorph_openFace_union_facet`: an open face with an open
  facet is a half space whose boundary is the facet.
-/

open Module LieAlgebra Metric Topology

noncomputable section

namespace LieStrata

/-- A bounded open convex neighbourhood of the origin is homeomorphic to the whole space by a map
that multiplies each point by a positive number. -/
theorem exists_radial_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hc : Convex ℝ C) (ho : IsOpen C) (h0 : (0 : E) ∈ C) (hb : Bornology.IsBounded C) :
    ∃ h : C ≃ₜ E, ∀ x : C, ∃ c : ℝ, 0 < c ∧ h x = c • (x : E) := by
  have hC₀ : C ∈ 𝓝 (0 : E) := ho.mem_nhds h0
  have hB₀ : ball (0 : E) 1 ∈ 𝓝 (0 : E) := ball_mem_nhds _ one_pos
  have hCb := NormedSpace.isVonNBounded_of_isBounded ℝ hb
  have hBb := NormedSpace.isVonNBounded_ball ℝ E (1 : ℝ)
  let e := gaugeRescaleHomeomorph C (ball 0 1) hc hC₀ hCb (convex_ball 0 1) hB₀ hBb
  have he : e '' C = ball 0 1 := by
    have h := image_gaugeRescaleHomeomorph_interior hc hC₀ hCb (convex_ball 0 1) hB₀ hBb
    rwa [ho.interior_eq, isOpen_ball.interior_eq] at h
  refine ⟨(e.image C).trans ((Homeomorph.setCongr he).trans Homeomorph.unitBall.symm),
    fun x => ?_⟩
  have hmem : e x ∈ ball (0 : E) 1 := he ▸ Set.mem_image_of_mem e x.2
  have hval : (Homeomorph.unitBall (E := E)).symm ⟨e x, hmem⟩ =
      (√(1 - ‖e x‖ ^ 2))⁻¹ • e x := Homeomorph.unitBall_symm_apply _
  have hpos : 0 < (√(1 - ‖e x‖ ^ 2))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (e x), mem_ball_zero_iff.1 hmem]))
  show ∃ c : ℝ, 0 < c ∧ (Homeomorph.unitBall (E := E)).symm ⟨e x, hmem⟩ = c • (x : E)
  rw [hval]
  rcases eq_or_ne (x : E) 0 with hx | hx
  · exact ⟨_, hpos, by rw [hx, show e 0 = 0 from gaugeRescale_zero _ _]⟩
  · refine ⟨_ * (gauge C x / gauge (ball 0 1) (x : E)), mul_pos hpos (div_pos
      ((gauge_pos (absorbent_nhds_zero hC₀) hCb).2 hx)
      ((gauge_pos (absorbent_nhds_zero hB₀) hBb).2 hx)), ?_⟩
    rw [show e x = _ from gaugeRescale_def _ _ (x : E), smul_smul]

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)

/-- Where a root is not integral, its value is strictly between `-1` and `1`, with floor `-1` or
`0`. -/
theorem floor_cases {α : Dual ℝ (ι → ℝ)} (hα : α ∈ hF.alcoveSystem.roots) {x : ι → ℝ}
    (hx : x ∈ hF.alcoveSystem.alcove) (hnot : ¬∃ k : ℤ, α x = k) :
    (⌊α x⌋ = 0 ∧ 0 < α x ∧ α x < 1) ∨ (⌊α x⌋ = -1 ∧ -1 < α x ∧ α x < 0) := by
  obtain ⟨h1, h2⟩ := hF.mem_Icc_of_mem_alcove hα hx
  have h1' := lt_of_le_of_ne h1 fun e => hnot ⟨-1, by simpa using e.symm⟩
  have h2' := lt_of_le_of_ne h2 fun e => hnot ⟨1, by simpa using e⟩
  rcases lt_or_gt_of_ne (fun e => hnot ⟨0, by simpa using e⟩ : α x ≠ 0) with h | h
  · exact Or.inr ⟨Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, h1', h⟩
  · exact Or.inl ⟨Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, h, h2'⟩

/-- The values of a root at two points of the alcove where it is not integral have one floor. -/
theorem floor_eq_floor {α : Dual ℝ (ι → ℝ)} (hα : α ∈ hF.alcoveSystem.roots) {x z : ι → ℝ}
    (hx : x ∈ hF.alcoveSystem.alcove) (hz : z ∈ hF.alcoveSystem.alcove)
    (hxn : ¬∃ k : ℤ, α x = k) (hzn : ¬∃ k : ℤ, α z = k) : ⌊α x⌋ = ⌊α z⌋ := by
  have hsign := hF.mul_nonneg_of_mem_alcove hα hx hz
  rcases hF.floor_cases hα hx hxn with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;>
    rcases hF.floor_cases hα hz hzn with ⟨h', h1', h2'⟩ | ⟨h', h1', h2'⟩ <;>
    first | omega | nlinarith

/-- An integral value of a root on the alcove is an end of the interval of a nonintegral one. -/
theorem eq_floor_or_eq {α : Dual ℝ (ι → ℝ)} (hα : α ∈ hF.alcoveSystem.roots) {x z : ι → ℝ}
    (hx : x ∈ hF.alcoveSystem.alcove) (hz : z ∈ hF.alcoveSystem.alcove)
    (hxn : ¬∃ k : ℤ, α x = k) {j : ℤ} (hj : α z = j) : j = ⌊α x⌋ ∨ j = ⌊α x⌋ + 1 := by
  obtain ⟨h1, h2⟩ := hF.mem_Icc_of_mem_alcove hα hz
  have hsign := hF.mul_nonneg_of_mem_alcove hα hx hz
  rw [hj] at h1 h2 hsign
  have hj1 : -1 ≤ j := by exact_mod_cast h1
  have hj2 : j ≤ 1 := by exact_mod_cast h2
  rcases hF.floor_cases hα hx hxn with ⟨h, h3, h4⟩ | ⟨h, h3, h4⟩
  · have : 0 ≤ j := by exact_mod_cast (nonneg_of_mul_nonneg_right hsign h3)
    omega
  · have : (j : ℝ) ≤ 0 := by nlinarith
    have : j ≤ 0 := by exact_mod_cast this
    omega

/-- The bounds on a root around a point: the values of the differences from the point. -/
def facetBounds (y : ι → ℝ) (α : Dual ℝ (ι → ℝ)) : Set ℝ :=
  {t | ((∃ k : ℤ, α y = k) → t ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (¬(∃ k : ℤ, α y = k) → α y + t ∈ Set.Ioo (⌊α y⌋ : ℝ) (⌊α y⌋ + 1))}

/-- **An open face with an open facet is a half space.** -/
theorem exists_homeomorph_openFace_union_facet {x₀ y : ι → ℝ}
    (hx₀ : x₀ ∈ hF.alcoveSystem.alcove) (hy : y ∈ hF.closedFace x₀)
    (hdim : hF.faceDim y + 1 = hF.faceDim x₀) :
    ∃ h : ↥(hF.openFace x₀ ∪ hF.openFace y) ≃ₜ hF.faceDir y × Set.Ici (0 : ℝ),
      ∀ x : ↥(hF.openFace x₀ ∪ hF.openFace y),
        (x : ι → ℝ) ∈ hF.openFace y ↔ ((h x).2 : ℝ) = 0 := by
  classical
  set R := hF.alcoveSystem.roots with hR
  have hyA := hy.1
  have hle : hF.faceDir y ≤ hF.faceDir x₀ := fun v hv β hβ ⟨k, hk⟩ =>
    hv β hβ ⟨k, hy.2 β hβ k hk⟩
  -- a root integral at `y` only
  obtain ⟨α, hα, hαy, hαx⟩ : ∃ α ∈ R, (∃ k : ℤ, α y = k) ∧ ¬∃ k : ℤ, α x₀ = k := by
    by_contra h
    push Not at h
    have h' : hF.faceDir x₀ ≤ hF.faceDir y := fun v hv β hβ ⟨k, hk⟩ =>
      hv β hβ (h β hβ ⟨k, hk⟩)
    have h2 : hF.faceDim x₀ ≤ hF.faceDim y := Submodule.finrank_mono h'
    omega
  obtain ⟨k, hk⟩ := hαy
  set w := x₀ - y with hwdef
  have hw : w ∈ hF.faceDir x₀ := fun β hβ ⟨j, hj⟩ => by
    rw [map_sub, hy.2 β hβ j hj, hj, sub_self]
  have hαw : α w ≠ 0 := fun h => hαx ⟨k, by rw [map_sub, hk, sub_eq_zero] at h; exact h⟩
  -- the facet direction is the kernel of `α` in the face direction
  have hker : hF.faceDir y = hF.faceDir x₀ ⊓ LinearMap.ker α := by
    refine Submodule.eq_of_le_of_finrank_le (fun v hv => ⟨hle hv, hv α hα ⟨k, hk⟩⟩) ?_
    have hlt : hF.faceDir x₀ ⊓ LinearMap.ker α < hF.faceDir x₀ :=
      lt_of_le_of_ne inf_le_left fun h =>
        hαw (LinearMap.mem_ker.1 ((SetLike.ext_iff.1 h w).2 hw).2)
    have h2 : finrank ℝ (hF.faceDir x₀ ⊓ LinearMap.ker α : Submodule ℝ (ι → ℝ)) < hF.faceDim x₀ :=
      Submodule.finrank_lt_finrank_of_lt hlt
    show finrank ℝ (hF.faceDir x₀ ⊓ LinearMap.ker α : Submodule ℝ (ι → ℝ)) ≤ hF.faceDim y
    omega
  let T : hF.faceDir y × ℝ →ₗ[ℝ] (ι → ℝ) :=
    (hF.faceDir y).subtype.coprod (LinearMap.toSpanSingleton ℝ _ w)
  have hT : ∀ p, T p = (p.1 : ι → ℝ) + p.2 • w := fun _ => rfl
  have hαT : ∀ p, α (T p) = p.2 * α w := fun p => by
    rw [hT, map_add, map_smul, p.1.2 α hα ⟨k, hk⟩, zero_add, smul_eq_mul]
  have hTinj : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    have h1 : p.2 = 0 := by
      have h := hαT p
      rw [LinearMap.mem_ker.1 hp, map_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hαw
    refine Prod.ext (Subtype.ext ?_) h1
    simpa [hT, h1] using LinearMap.mem_ker.1 hp
  -- the neighbourhood of the origin
  set C : Set (hF.faceDir y × ℝ) := {p | ∀ β ∈ R, β (T p) ∈ facetBounds y β} with hCdef
  have hC : C = ⋂ β ∈ R, (β.comp T) ⁻¹' facetBounds y β := by
    ext p
    simp [hCdef]
  have hJ : ∀ β : Dual ℝ (ι → ℝ), facetBounds y β =
      if ∃ j : ℤ, β y = j then Set.Ioo (-1 : ℝ) 1
      else Set.Ioo ((⌊β y⌋ : ℝ) - β y) ((⌊β y⌋ : ℝ) + 1 - β y) := fun β => by
    ext t
    by_cases h : ∃ j : ℤ, β y = j
    · simp [facetBounds, h]
    · simp only [facetBounds, h, if_false, Set.mem_ofPred_eq, false_implies, not_false_eq_true,
        forall_true_left, true_and, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hopen : IsOpen C := by
    rw [hC]
    refine isOpen_biInter_finset fun β _ => IsOpen.preimage
      (β.comp T).continuous_of_finiteDimensional ?_
    rw [hJ]
    split_ifs <;> exact isOpen_Ioo
  have hconv : Convex ℝ C := by
    rw [hC]
    refine convex_iInter₂ fun β _ => Convex.linear_preimage ?_ _
    rw [hJ]
    split_ifs <;> exact convex_Ioo _ _
  have h0 : (0 : hF.faceDir y × ℝ) ∈ C := fun β _ => by
    rw [map_zero, map_zero]
    refine ⟨fun _ => ⟨neg_one_lt_zero, one_pos⟩, fun h => ?_⟩
    rw [add_zero]
    exact ⟨lt_of_le_of_ne (Int.floor_le _) fun e => h ⟨_, e.symm⟩, Int.lt_floor_add_one _⟩
  have hbdd : Bornology.IsBounded C := by
    let S : hF.faceDir y × ℝ →ₗ[ℝ] (ι → ℝ) :=
      (LinearMap.pi fun i => hF.alcoveSystem.simple i).comp T
    have hS : LinearMap.ker S = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro p hp
      rw [← Submodule.mem_bot ℝ, ← hTinj, LinearMap.mem_ker]
      exact hF.alcoveSystem.eq_zero_of_simple fun i => congr_fun (LinearMap.mem_ker.1 hp) i
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith S hS
    refine isBounded_iff_forall_norm_le.2 ⟨K, fun p hp => ?_⟩
    have h1 : ‖S p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      show |hF.alcoveSystem.simple i (T p)| ≤ 1
      have hm := hp _ (hF.alcoveSystem.simple_mem i)
      rw [hJ] at hm
      rw [abs_le]
      split_ifs at hm with hi
      · exact ⟨hm.1.le, hm.2.le⟩
      · have := Int.floor_le (hF.alcoveSystem.simple i y)
        have := Int.lt_floor_add_one (hF.alcoveSystem.simple i y)
        constructor <;> linarith [hm.1, hm.2]
    calc ‖p‖ = dist p 0 := (dist_zero_right p).symm
      _ ≤ K * dist (S p) (S 0) := hK.le_mul_dist p 0
      _ ≤ K * 1 := by rw [map_zero, dist_zero_right]; gcongr
      _ = K := mul_one _
  -- the points over the half space
  have hmemT : ∀ p, y + T p - x₀ ∈ hF.faceDir x₀ := fun p => by
    have h : y + T p - x₀ = (p.1 : ι → ℝ) + (p.2 • w - w) := by rw [hT, hwdef]; abel
    rw [h]
    exact add_mem (hle p.1.2) (sub_mem (Submodule.smul_mem _ _ hw) hw)
  have hzero : ∀ p, p.2 = 0 → (y + T p ∈ hF.openFace x₀ ∪ hF.openFace y ↔ p ∈ C) := by
    intro p hp
    have hTp : T p = (p.1 : ι → ℝ) := by rw [hT, hp, zero_smul, add_zero]
    have hnot : y + T p ∉ hF.openFace x₀ := fun h =>
      hαx ⟨k, (h.2 α hα k).1 (by rw [map_add, hαT, hp, zero_mul, add_zero, hk])⟩
    rw [Set.mem_union, or_iff_right hnot, hTp, hF.add_mem_openFace_iff hyA p.1.2]
    refine ⟨fun h β hβ => ⟨fun hi => ?_, fun hi => hTp ▸ h β hβ hi⟩,
      fun h β hβ hi => hTp ▸ (h β hβ).2 hi⟩
    rw [hTp, p.1.2 β hβ hi]
    exact ⟨neg_one_lt_zero, one_pos⟩
  have hpos : ∀ p, 0 < p.2 → (y + T p ∈ hF.openFace x₀ ∪ hF.openFace y ↔ p ∈ C) := by
    intro p hp
    have hnot : y + T p ∉ hF.openFace y := fun h => by
      have h1 := (h.2 α hα k).2 hk
      rw [map_add, hαT, hk, add_eq_left] at h1
      exact (mul_eq_zero.1 h1).elim hp.ne' hαw
    rw [Set.mem_union, or_iff_left hnot, show y + T p = x₀ + (y + T p - x₀) by abel,
      hF.add_mem_openFace_iff hx₀ (hmemT p)]
    -- the conditions agree root by root
    have key : ∀ β ∈ R, (¬∃ j : ℤ, β x₀ = j) →
        (β x₀ + β (y + T p - x₀) ∈ Set.Ioo (⌊β x₀⌋ : ℝ) (⌊β x₀⌋ + 1) ↔
          β (T p) ∈ facetBounds y β) := by
      intro β hβ hβx
      rw [hJ, map_sub, add_sub_cancel, map_add]
      split_ifs with hi
      · obtain ⟨j, hj⟩ := hi
        have hval : β (T p) = p.2 * (β x₀ - j) := by
          rw [hT, map_add, map_smul, p.1.2 β hβ ⟨j, hj⟩, zero_add, hwdef, map_sub, hj,
            smul_eq_mul]
        rw [hj, hval]
        have hlt := lt_of_le_of_ne (Int.floor_le (β x₀)) fun e => hβx ⟨_, e.symm⟩
        have hlt' := Int.lt_floor_add_one (β x₀)
        rcases hF.eq_floor_or_eq hβ hx₀ hyA hβx hj with rfl | rfl
        · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
        · push_cast
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
      · rw [hF.floor_eq_floor hβ hx₀ hyA hβx hi]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    refine ⟨fun h β hβ => ?_, fun h β hβ hβx => (key β hβ hβx).2 (h β hβ)⟩
    by_cases hβx : ∃ j : ℤ, β x₀ = j
    · obtain ⟨j, hj⟩ := hβx
      have hi : ∃ j : ℤ, β y = j := ⟨j, hy.2 β hβ j hj⟩
      rw [hT, map_add, map_smul, p.1.2 β hβ hi, hw β hβ ⟨j, hj⟩, smul_zero, add_zero]
      exact ⟨fun _ => ⟨neg_one_lt_zero, one_pos⟩, fun h => absurd hi h⟩
    · exact (key β hβ hβx).1 (h β hβ hβx)
  have hiff : ∀ p, 0 ≤ p.2 → (y + T p ∈ hF.openFace x₀ ∪ hF.openFace y ↔ p ∈ C) := fun p hp =>
    hp.lt_or_eq.elim (hpos p) fun h => hzero p h.symm
  -- the coordinates of a point
  have hclosed : ∀ x ∈ hF.openFace x₀ ∪ hF.openFace y, x - y ∈ hF.faceDir x₀ := by
    intro x hx
    rcases hx with hx | hx
    · have h : x - y = (x - x₀) + w := by rw [hwdef]; abel
      rw [h]
      exact add_mem (hF.sub_mem_faceDir (hF.openFace_subset_closedFace _ hx)) hw
    · exact hle (hF.sub_mem_faceDir (hF.openFace_subset_closedFace _ hx))
  let s : (ι → ℝ) → ℝ := fun x => α (x - y) / α w
  have hv : ∀ x ∈ hF.openFace x₀ ∪ hF.openFace y, x - y - s x • w ∈ hF.faceDir y := fun x hx => by
    rw [hker]
    refine ⟨sub_mem (hclosed x hx) (Submodule.smul_mem _ _ hw), ?_⟩
    simp [s, hαw]
  have hs : ∀ x ∈ hF.openFace x₀ ∪ hF.openFace y, 0 ≤ s x := by
    intro x hx
    show 0 ≤ α (x - y) / α w
    rw [hwdef, map_sub, map_sub, hk]
    rcases hx with hx | hx
    · have hxn : ¬∃ j : ℤ, α x = j := fun ⟨j, hj⟩ => hαx ⟨j, (hx.2 α hα j).1 hj⟩
      have hfl := hF.floor_eq_floor hα hx.1 hx₀ hxn hαx
      have h1 := Int.floor_le (α x)
      have h2 := Int.lt_floor_add_one (α x)
      have h3 := Int.floor_le (α x₀)
      have h4 := Int.lt_floor_add_one (α x₀)
      rw [hfl] at h1 h2
      rcases hF.eq_floor_or_eq hα hx₀ hyA hαx hk with rfl | rfl
      · exact div_nonneg (by linarith) (by linarith)
      · push_cast
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rw [(hx.2 α hα k).2 hk, sub_self, zero_div]
  have hTs : ∀ (x : ι → ℝ) (hx : x ∈ hF.openFace x₀ ∪ hF.openFace y),
      y + T (⟨_, hv x hx⟩, s x) = x := fun x hx => by
    rw [hT]
    simp
  obtain ⟨h, hh⟩ := exists_radial_homeomorph hconv hopen h0 hbdd
  have hsign : ∀ p : C, 0 ≤ (p : hF.faceDir y × ℝ).2 ↔ 0 ≤ (h p).2 := fun p => by
    obtain ⟨c, hc, hp⟩ := hh p
    rw [hp, Prod.smul_snd, smul_eq_mul, mul_nonneg_iff_of_pos_left hc]
  have hmemC : ∀ x : ↥(hF.openFace x₀ ∪ hF.openFace y),
      (⟨(x : ι → ℝ) - y - s x • w, hv x x.2⟩, s x) ∈ C := fun x =>
    (hiff _ (hs x x.2)).1 (by rw [hTs x x.2]; exact x.2)
  let t : ↥(hF.openFace x₀ ∪ hF.openFace y) ≃ₜ {p : C // 0 ≤ (p : hF.faceDir y × ℝ).2} :=
    { toFun := fun x => ⟨⟨_, hmemC x⟩, hs x x.2⟩
      invFun := fun p => ⟨y + T (p.1 : hF.faceDir y × ℝ), (hiff _ p.2).2 p.1.2⟩
      left_inv := fun x => Subtype.ext (hTs x x.2)
      right_inv := fun p => by
        refine Subtype.ext (Subtype.ext ?_)
        have h1 : s (y + T (p.1 : hF.faceDir y × ℝ)) = (p.1 : hF.faceDir y × ℝ).2 := by
          simp only [s, add_sub_cancel_left, hαT, mul_div_assoc, div_self hαw, mul_one]
        refine Prod.ext (Subtype.ext ?_) h1
        show y + T (p.1 : hF.faceDir y × ℝ) - y - _ • w = _
        rw [h1, hT]
        abel
      continuous_toFun := by
        have hsc : Continuous fun x : ↥(hF.openFace x₀ ∪ hF.openFace y) => s x :=
          (α.continuous_of_finiteDimensional.comp
            (continuous_subtype_val.sub continuous_const)).div_const _
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ hsc) hmemC) _
        exact ((continuous_subtype_val.sub continuous_const).sub
          (hsc.smul continuous_const)).subtype_mk _
      continuous_invFun := (continuous_const.add (T.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
  let u : {q : hF.faceDir y × ℝ // 0 ≤ q.2} ≃ₜ hF.faceDir y × Set.Ici (0 : ℝ) :=
    { toFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun q => ⟨(q.1, q.2), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨t.trans ((h.subtype hsign).trans u), fun x => ?_⟩
  show (x : ι → ℝ) ∈ hF.openFace y ↔ (h ⟨_, hmemC x⟩).2 = 0
  obtain ⟨c, hc, hp⟩ := hh ⟨_, hmemC x⟩
  rw [hp, Prod.smul_snd, smul_eq_mul, mul_eq_zero, or_iff_right hc.ne']
  show (x : ι → ℝ) ∈ hF.openFace y ↔ α ((x : ι → ℝ) - y) / α w = 0
  rw [div_eq_zero_iff, or_iff_left hαw, map_sub, sub_eq_zero, hk]
  refine ⟨fun hx => (hx.2 α hα k).2 hk, fun hx => x.2.resolve_left fun h => ?_⟩
  exact hαx ⟨k, (h.2 α hα k).1 hx⟩

end IsCompactFrame

end LieStrata
