/-
The faces of the alcove as cells.
-/
import Canon.Lemmas.Lie.CompactStrata.Strata
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The cells of the alcove

The direction of a face is the space on which the roots with integral values on the face vanish.
An open face is a bounded convex open subset of the affine space through it with this direction,
so it is homeomorphic to the direction; the boundary of a face consists of faces of smaller
dimension.  Hence the skeleta of the alcove are closed, and so are the parts of the group over
them; in a layer of a fixed dimension each stratum is open.

## Main results

* `LieStrata.IsCompactFrame.exists_homeomorph_openFace`: an open face is a cell.
* `LieStrata.IsCompactFrame.faceDim_lt`: the boundary has smaller dimension.
* `LieStrata.IsCompactFrame.isClosed_skeleton`: skeleta are closed.
* `LieStrata.IsCompactFrame.exists_isOpen_inter_layer`: open faces are open in their layer.
* `LieStrata.IsCompactFrame.exists_homeomorph_stratum`: a stratum is cosets times a cell.
-/

open Module LieAlgebra Metric Topology

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)

/-- The direction of the face of a point: the common kernel of the roots with integral values at
the point. -/
def faceDir (x₀ : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ α ∈ hF.alcoveSystem.roots, (∃ k : ℤ, α x₀ = k) → α v = 0}
  zero_mem' := fun α _ _ => map_zero α
  add_mem' := fun hv hw α hα hk => by rw [map_add, hv α hα hk, hw α hα hk, add_zero]
  smul_mem' := fun c v hv α hα hk => by rw [map_smul, hv α hα hk, smul_zero]

/-- The dimension of the face of a point. -/
def faceDim (x₀ : ι → ℝ) : ℕ :=
  finrank ℝ (hF.faceDir x₀)

/-- The points of the alcove whose faces have dimension at most `p`. -/
def skeleton (p : ℕ) : Set (ι → ℝ) :=
  {x | x ∈ hF.alcoveSystem.alcove ∧ hF.faceDim x ≤ p}

/-- The values of a root on the alcove lie between `-1` and `1`. -/
theorem mem_Icc_of_mem_alcove {α : Dual ℝ (ι → ℝ)} (hα : α ∈ hF.alcoveSystem.roots)
    {x : ι → ℝ} (hx : x ∈ hF.alcoveSystem.alcove) : α x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := hx.2 _ (hF.alcoveSystem.neg_mem α hα)
  rw [LinearMap.neg_apply] at h1
  exact ⟨by linarith, hx.2 α hα⟩

/-- A root does not change its sign on the alcove. -/
theorem mul_nonneg_of_mem_alcove {α : Dual ℝ (ι → ℝ)} (hα : α ∈ hF.alcoveSystem.roots)
    {x y : ι → ℝ} (hx : x ∈ hF.alcoveSystem.alcove) (hy : y ∈ hF.alcoveSystem.alcove) :
    0 ≤ α x * α y := by
  obtain ⟨w, hw, hαw⟩ := hF.alcoveSystem.exists_eq_sum α hα
  have hval : ∀ z, α z = ∑ i, w i * hF.alcoveSystem.simple i z := fun z => by
    conv_lhs => rw [hαw]
    simp
  rw [hval x, hval y]
  rcases hw with h | h
  · exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hx.1 i))
      (Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hy.1 i))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (hx.1 i))
      (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (hy.1 i))

/-- A point of an open face has this face. -/
theorem openFace_eq_of_mem {x₀ x : ι → ℝ} (hx : x ∈ hF.openFace x₀) :
    hF.openFace x = hF.openFace x₀ :=
  Set.ext fun y => and_congr_right fun _ => forall_congr' fun α => forall_congr' fun hα =>
    forall_congr' fun k => by rw [hx.2 α hα k]

/-- A point of an open face has the direction of the face. -/
theorem faceDir_eq_of_mem {x₀ x : ι → ℝ} (hx : x ∈ hF.openFace x₀) :
    hF.faceDir x = hF.faceDir x₀ :=
  Submodule.ext fun v => forall_congr' fun α => forall_congr' fun hα => by
    rw [exists_congr fun k => hx.2 α hα k]

/-- A point of an open face has the dimension of the face. -/
theorem faceDim_eq_of_mem {x₀ x : ι → ℝ} (hx : x ∈ hF.openFace x₀) :
    hF.faceDim x = hF.faceDim x₀ := by
  rw [faceDim, faceDim, hF.faceDir_eq_of_mem hx]

/-- The closed face lies in the affine space through the point with the direction of the face. -/
theorem sub_mem_faceDir {x₀ x : ι → ℝ} (hx : x ∈ hF.closedFace x₀) :
    x - x₀ ∈ hF.faceDir x₀ := fun α hα ⟨k, hk⟩ => by
  rw [map_sub, hx.2 α hα k hk, hk, sub_self]

/-- A translate of a point in the direction of its face is in the open face exactly when the
other roots stay between the same integers. -/
theorem add_mem_openFace_iff {x₀ v : ι → ℝ} (hx₀ : x₀ ∈ hF.alcoveSystem.alcove)
    (hv : v ∈ hF.faceDir x₀) :
    x₀ + v ∈ hF.openFace x₀ ↔ ∀ α ∈ hF.alcoveSystem.roots, (¬∃ k : ℤ, α x₀ = k) →
      α x₀ + α v ∈ Set.Ioo (⌊α x₀⌋ : ℝ) (⌊α x₀⌋ + 1) := by
  have hne : ∀ {α : Dual ℝ (ι → ℝ)}, (¬∃ k : ℤ, α x₀ = k) → ∀ k : ℤ, α x₀ ≠ k :=
    fun h k hk => h ⟨k, hk⟩
  constructor
  · intro h α hα hnot
    obtain ⟨h1, h2⟩ := hF.mem_Icc_of_mem_alcove hα hx₀
    obtain ⟨h3, h4⟩ := hF.mem_Icc_of_mem_alcove hα h.1
    have hsign := hF.mul_nonneg_of_mem_alcove hα hx₀ h.1
    have hx : ∀ k : ℤ, α (x₀ + v) ≠ k := fun k hk => hne hnot k ((h.2 α hα k).1 hk)
    rw [← map_add]
    have h1' := lt_of_le_of_ne h1 fun e => hne hnot (-1) (by simpa using e.symm)
    have h2' := lt_of_le_of_ne h2 fun e => hne hnot 1 (by simpa using e)
    have h3' := lt_of_le_of_ne h3 fun e => hx (-1) (by simpa using e.symm)
    have h4' := lt_of_le_of_ne h4 fun e => hx 1 (by simpa using e)
    rcases lt_or_gt_of_ne (show α x₀ ≠ 0 by simpa using hne hnot 0) with hneg | hpos
    · have hf : ⌊α x₀⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hxneg : α (x₀ + v) < 0 := lt_of_le_of_ne (by nlinarith) (by simpa using hx 0)
      rw [hf]
      constructor <;> push_cast <;> linarith
    · have hf : ⌊α x₀⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hxpos : 0 < α (x₀ + v) :=
        lt_of_le_of_ne (by nlinarith) (fun e => hx 0 (by simpa using e.symm))
      rw [hf]
      constructor <;> push_cast <;> linarith
  · intro h
    have hval : ∀ α ∈ hF.alcoveSystem.roots, (∃ k : ℤ, α x₀ = k) → α (x₀ + v) = α x₀ :=
      fun α hα hk => by rw [map_add, hv α hα hk, add_zero]
    refine ⟨⟨fun i => ?_, fun α hα => ?_⟩, fun α hα k => ?_⟩
    · have hmem := hF.alcoveSystem.simple_mem i
      by_cases hk : ∃ k : ℤ, hF.alcoveSystem.simple i x₀ = k
      · exact (hx₀.1 i).trans_eq (hval _ hmem hk).symm
      · rw [map_add]
        have h0 : (0 : ℝ) ≤ (⌊hF.alcoveSystem.simple i x₀⌋ : ℝ) := by
          exact_mod_cast Int.floor_nonneg.2 (hx₀.1 i)
        exact h0.trans (h _ hmem hk).1.le
    · by_cases hk : ∃ k : ℤ, α x₀ = k
      · exact (hval α hα hk).trans_le (hx₀.2 α hα)
      · rw [map_add]
        have h1 : (⌊α x₀⌋ : ℝ) < 1 :=
          (Int.floor_le _).trans_lt (lt_of_le_of_ne (hx₀.2 α hα) fun e => hk ⟨1, by simpa using e⟩)
        have h2 : ⌊α x₀⌋ ≤ 0 := by
          have : ⌊α x₀⌋ < 1 := by exact_mod_cast h1
          omega
        have h3 : (⌊α x₀⌋ : ℝ) ≤ 0 := by exact_mod_cast h2
        linarith [(h α hα hk).2]
    · by_cases hk : ∃ j : ℤ, α x₀ = j
      · rw [hval α hα hk]
      · refine iff_of_false (fun e => ?_) (hne hk k)
        rw [map_add] at e
        obtain ⟨h1, h2⟩ := h α hα hk
        rw [e] at h1 h2
        have : ⌊α x₀⌋ < k := by exact_mod_cast h1
        have : k < ⌊α x₀⌋ + 1 := by exact_mod_cast h2
        omega

/-- **An open face is a cell**: it is homeomorphic to its direction. -/
theorem exists_homeomorph_openFace {x₀ : ι → ℝ} (hx₀ : x₀ ∈ hF.alcoveSystem.alcove) :
    Nonempty (hF.openFace x₀ ≃ₜ hF.faceDir x₀) := by
  set s : Set (hF.faceDir x₀) := {v | x₀ + (v : ι → ℝ) ∈ hF.openFace x₀} with hs
  have hopen : IsOpen s := by
    have h : s = ⋂ α ∈ hF.alcoveSystem.roots, {v : hF.faceDir x₀ | (¬∃ k : ℤ, α x₀ = k) →
        α x₀ + α (v : ι → ℝ) ∈ Set.Ioo (⌊α x₀⌋ : ℝ) (⌊α x₀⌋ + 1)} := by
      ext v
      simp only [hs, Set.mem_ofPred_eq, Set.mem_iInter]
      exact hF.add_mem_openFace_iff hx₀ v.2
    rw [h]
    refine isOpen_biInter_finset fun α _ => ?_
    by_cases hk : ∃ k : ℤ, α x₀ = k
    · simp [hk]
    · simp only [hk, not_false_eq_true, forall_true_left]
      exact isOpen_Ioo.preimage
        (continuous_const.add (α.continuous_of_finiteDimensional.comp continuous_subtype_val))
  have hconv : Convex ℝ s :=
    ((hF.convex_openFace x₀).translate_preimage_right x₀).linear_preimage (hF.faceDir x₀).subtype
  have hbdd : Bornology.IsBounded s := by
    obtain ⟨C, hC⟩ := hF.alcoveSystem.isCompact_alcove.isBounded.exists_norm_le
    refine (isBounded_iff_forall_norm_le).2 ⟨C + ‖x₀‖, fun v hv => ?_⟩
    have h1 := hC _ hv.1
    calc ‖v‖ = ‖(x₀ + (v : ι → ℝ)) - x₀‖ := by rw [add_sub_cancel_left]; rfl
      _ ≤ ‖x₀ + (v : ι → ℝ)‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ C + ‖x₀‖ := by gcongr
  have hne : (interior s).Nonempty :=
    ⟨0, by rw [hopen.interior_eq, hs]; simpa using hF.mem_openFace_self hx₀⟩
  obtain ⟨e, he, -, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hbdd
  rw [hopen.interior_eq] at he
  have hmem : ∀ x : hF.openFace x₀, (⟨(x : ι → ℝ) - x₀,
      hF.sub_mem_faceDir (hF.openFace_subset_closedFace x₀ x.2)⟩ : hF.faceDir x₀) ∈ s := fun x =>
    show x₀ + ((x : ι → ℝ) - x₀) ∈ hF.openFace x₀ by rw [add_sub_cancel]; exact x.2
  let t : hF.openFace x₀ ≃ₜ s :=
    { toFun := fun x => ⟨_, hmem x⟩
      invFun := fun v => ⟨x₀ + ((v : hF.faceDir x₀) : ι → ℝ), v.2⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel x₀ x)
      right_inv := fun v => Subtype.ext (Subtype.ext (add_sub_cancel_left x₀ _))
      continuous_toFun :=
        ((continuous_subtype_val.sub continuous_const).subtype_mk _).subtype_mk hmem
      continuous_invFun := (continuous_const.add
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  exact ⟨t.trans ((e.image s).trans ((Homeomorph.setCongr he).trans Homeomorph.unitBall.symm))⟩

/-- **The boundary of a face has smaller dimension.** -/
theorem faceDim_lt {x₀ x : ι → ℝ} (hx : x ∈ hF.closedFace x₀) (hne : x ∉ hF.openFace x₀) :
    hF.faceDim x < hF.faceDim x₀ := by
  obtain ⟨α, hα, k, hk⟩ : ∃ α ∈ rootForms b, ∃ k : ℤ, ¬(α x = k ↔ α x₀ = k) := by
    by_contra h
    push Not at h
    exact hne ⟨hx.1, h⟩
  have hxk : α x = k := by
    by_contra h
    exact hk (iff_of_false h fun e => h (hx.2 α hα k e))
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun v hv β hβ ⟨j, hj⟩ =>
    hv β hβ ⟨j, hx.2 β hβ j hj⟩) fun h => ?_)
  have h1 := hF.sub_mem_faceDir hx
  rw [← h] at h1
  have h2 := h1 α hα ⟨k, hxk⟩
  rw [map_sub, hxk, sub_eq_zero] at h2
  exact hk (iff_of_true hxk h2.symm)

/-- The dimension on a closed face is at most that of the face. -/
theorem faceDim_le {x₀ x : ι → ℝ} (hx : x ∈ hF.closedFace x₀) :
    hF.faceDim x ≤ hF.faceDim x₀ := by
  by_cases h : x ∈ hF.openFace x₀
  · exact (hF.faceDim_eq_of_mem h).le
  · exact (hF.faceDim_lt hx h).le

/-- There are only finitely many closed faces. -/
theorem finite_closedFace : (hF.closedFace '' hF.alcoveSystem.alcove).Finite := by
  classical
  -- the root and value pairs at a point
  let P : (ι → ℝ) → Finset (Dual ℝ (ι → ℝ) × ℤ) := fun x =>
    (hF.alcoveSystem.roots ×ˢ Finset.Icc (-1 : ℤ) 1).filter fun p => p.1 x = p.2
  refine Set.Finite.subset (Set.Finite.image (fun Q => {x | x ∈ hF.alcoveSystem.alcove ∧
      ∀ p ∈ Q, p.1 x = ((p.2 : ℤ) : ℝ)})
    (hF.alcoveSystem.roots ×ˢ Finset.Icc (-1 : ℤ) 1).powerset.finite_toSet) ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  refine ⟨P x₀, Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
  ext x
  refine and_congr_right fun _ => ⟨fun h α hα k hk => ?_, fun h p hp => ?_⟩
  · refine h (α, k) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hα, ?_⟩, hk⟩)
    have h1 := hF.mem_Icc_of_mem_alcove hα hx₀
    rw [hk, Set.mem_Icc] at h1
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    exact h p.1 (Finset.mem_product.1 hp1).1 p.2 hp2

/-- A point lies in its closed face. -/
theorem mem_closedFace_self {x₀ : ι → ℝ} (hx₀ : x₀ ∈ hF.alcoveSystem.alcove) :
    x₀ ∈ hF.closedFace x₀ :=
  hF.openFace_subset_closedFace x₀ (hF.mem_openFace_self hx₀)

/-- A skeleton is the union of the closed faces of its points. -/
theorem skeleton_eq_biUnion (p : ℕ) :
    hF.skeleton p = ⋃ C ∈ hF.closedFace '' hF.skeleton p, C := by
  refine subset_antisymm (fun x (hx : x ∈ hF.skeleton p) =>
    Set.mem_biUnion (Set.mem_image_of_mem hF.closedFace hx) (hF.mem_closedFace_self hx.1))
    (Set.iUnion₂_subset ?_)
  rintro _ ⟨y, hy, rfl⟩ x hx
  exact ⟨hx.1, (hF.faceDim_le hx).trans hy.2⟩

/-- **The skeleta are closed.** -/
theorem isClosed_skeleton (p : ℕ) : IsClosed (hF.skeleton p) := by
  rw [hF.skeleton_eq_biUnion]
  refine (hF.finite_closedFace.subset
    (Set.image_mono fun x (hx : x ∈ hF.skeleton p) => hx.1)).isClosed_biUnion ?_
  rintro _ ⟨y, -, rfl⟩
  exact (hF.isCompact_closedFace y).isClosed

/-- The part of the group over a skeleton is closed. -/
theorem isClosed_preimage_skeleton (p : ℕ) :
    IsClosed (hF.alcovePoint ⁻¹' hF.skeleton p) :=
  (hF.isClosed_skeleton p).preimage hF.continuous_alcovePoint

/-- **An open face is open in the points whose faces have its dimension.** -/
theorem exists_isOpen_inter_layer (x₀ : ι → ℝ) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧
      U ∩ {x | x ∈ hF.alcoveSystem.alcove ∧ hF.faceDim x = hF.faceDim x₀} = hF.openFace x₀ := by
  set Y : Set (ι → ℝ) :=
    {y | y ∈ hF.alcoveSystem.alcove ∧ hF.faceDim y = hF.faceDim x₀ ∧ y ∉ hF.openFace x₀}
  refine ⟨(⋃ C ∈ hF.closedFace '' Y, C)ᶜ, ?_, ?_⟩
  · refine ((hF.finite_closedFace.subset (Set.image_mono fun y hy => hy.1)).isClosed_biUnion
      ?_).isOpen_compl
    rintro _ ⟨y, -, rfl⟩
    exact (hF.isCompact_closedFace y).isClosed
  ext x
  constructor
  · rintro ⟨hxU, hx, hdim⟩
    by_contra hxf
    exact hxU (Set.mem_biUnion ⟨x, ⟨hx, hdim, hxf⟩, rfl⟩ (hF.mem_closedFace_self hx))
  · intro hx
    refine ⟨fun hmem => ?_, hx.1, hF.faceDim_eq_of_mem hx⟩
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hmem
    obtain ⟨_, ⟨y, ⟨hy, hdim, hyf⟩, rfl⟩, hxy⟩ := hmem
    have hxo : x ∈ hF.openFace y := by
      by_contra h
      exact absurd (hF.faceDim_lt hxy h) (by rw [hdim, hF.faceDim_eq_of_mem hx]; exact lt_irrefl _)
    rw [← hF.openFace_eq_of_mem hx, hF.openFace_eq_of_mem hxo] at hyf
    exact hyf (hF.mem_openFace_self hy)

/-- A stratum is open in the part of the group over the faces of its dimension. -/
theorem isOpen_stratum_inter_layer (x₀ : ι → ℝ) :
    IsOpen (Subtype.val ⁻¹' (hF.alcovePoint ⁻¹' hF.openFace x₀) :
      Set {g : G // hF.faceDim (hF.alcovePoint g) = hF.faceDim x₀}) := by
  obtain ⟨U, hU, hUeq⟩ := hF.exists_isOpen_inter_layer x₀
  convert (hU.preimage hF.continuous_alcovePoint).preimage continuous_subtype_val using 1
  ext ⟨g, hg⟩
  rw [← hUeq]
  exact ⟨fun h => h.1, fun h => ⟨h, hF.alcovePoint_mem g, hg⟩⟩

/-- The dimension of a face is at most the rank. -/
theorem faceDim_le_card (x₀ : ι → ℝ) : hF.faceDim x₀ ≤ Fintype.card ι :=
  (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card ℝ).le

/-- The last skeleton is the alcove. -/
theorem skeleton_card : hF.skeleton (Fintype.card ι) = hF.alcoveSystem.alcove :=
  Set.ext fun _ => and_iff_left (hF.faceDim_le_card _)

/-- The origin is a vertex. -/
theorem faceDim_zero : hF.faceDim 0 = 0 := by
  rw [faceDim, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  exact fun v hv => hF.alcoveSystem.eq_zero_of_simple fun i =>
    hv _ (hF.alcoveSystem.simple_mem i) ⟨0, by simp⟩

/-- A regular point of the alcove has a face of full dimension. -/
theorem faceDim_eq_card {x₀ : ι → ℝ}
    (hreg : ∀ α ∈ hF.alcoveSystem.roots, ∀ k : ℤ, α x₀ ≠ k) :
    hF.faceDim x₀ = Fintype.card ι := by
  have h : hF.faceDir x₀ = ⊤ :=
    eq_top_iff.2 fun v _ α hα ⟨k, hk⟩ => absurd hk (hreg α hα k)
  rw [faceDim, h, finrank_top, finrank_fintype_fun_eq_card]

/-- **A stratum is the product of the cosets and a cell.** -/
theorem exists_homeomorph_stratum {x₀ : ι → ℝ} (hx₀ : x₀ ∈ hF.alcoveSystem.alcove) :
    Nonempty (Quotient (hF.cosetSetoid x₀) × hF.faceDir x₀ ≃ₜ
      hF.alcovePoint ⁻¹' hF.openFace x₀) := by
  obtain ⟨e⟩ := hF.exists_homeomorph_openFace hx₀
  exact ⟨((Homeomorph.refl _).prodCongr e.symm).trans (hF.stratumHomeomorph x₀)⟩

end IsCompactFrame

end LieStrata
