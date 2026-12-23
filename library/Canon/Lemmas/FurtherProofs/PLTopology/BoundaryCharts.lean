import Canon.Lemmas.FurtherProofs.PLTopology.BoxBicollar
import Canon.Lemmas.StatementNotions.PLTopology.HalfSpace

/-!
# Charts at the boundary

Near a boundary point a compact piecewise-linear manifold is a half box around it, and the distance
from the centre of the box extends to a piecewise-linear function on the manifold.

## Main definitions

* `PLTopology.BoundaryChart V`: half boxes at the boundary of `V`.

## Main results

* `PLTopology.exists_boundaryChart`: every boundary point is the centre of one.
-/

open Set Filter Topology PLBlob
open DefectTQFT (IsPiecewiseAffine)
open scoped Manifold

noncomputable section

namespace PLTopology

variable {k : ℕ}

/-! ### Half boxes -/

/-- The half box of radius one around the origin. -/
abbrev halfBox (k : ℕ) : Manifold (k + 1) := box (corner (-1) 0) (corner 1 1) (corner_lt one_pos)

theorem mem_halfBox_iff {u : Fin (k + 1) → ℝ} :
    u ∈ (halfBox k).carrier ↔ 0 ≤ u 0 ∧ ‖u‖ ≤ 1 := by
  rw [mem_Icc_corner, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ]
  simp only [Real.norm_eq_abs, and_assoc]
  exact and_congr_right fun h ↦ by rw [abs_of_nonneg h]

/-- A half box of radius one at the boundary of a manifold, with the distance from its centre. -/
structure BoundaryChart (V : Manifold (k + 1)) where
  /-- The embedding of the half box. -/
  toFun : halfBox k → V
  isPL_toFun : IsPL toFun
  injective : Function.Injective toFun
  /-- The distance from the centre, which is one outside of the half box. -/
  radius : V → ℝ
  isPL_radius : PL.IsPLMap 𝓘(ℝ, ℝ) radius
  radius_apply : ∀ u, radius (toFun u) = ‖(u : Fin (k + 1) → ℝ)‖
  radius_of_notMem : ∀ v ∉ range toFun, radius v = 1

variable {V : Manifold (k + 1)}

/-- A piecewise-linear function on an embedded half box that is one at radius one extends by one, if
the points of radius less than one are interior in the manifold. -/
theorem exists_extend_one {γ : halfBox k → V} (hγ : IsPL γ) (hinj : Function.Injective γ)
    (hc : IsClosed {v | ∀ u, γ u = v → 1 ≤ ‖(u : Fin (k + 1) → ℝ)‖}) {g : (Fin (k + 1) → ℝ) → ℝ}
    (hg : IsPiecewiseAffine g) (h1 : ∀ u : halfBox k, 1 ≤ ‖u.1‖ → g u = 1) :
    ∃ h : V → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) h ∧ (∀ u, h (γ u) = g u) ∧ ∀ v ∉ range γ, h v = 1 := by
  classical
  let h (v : V) : ℝ := if hv : ∃ u, γ u = v then g hv.choose else 1
  have h2 (u) : h (γ u) = g u := by
    have hu : ∃ u', γ u' = γ u := ⟨u, rfl⟩
    simp only [h, dif_pos hu, hinj hu.choose_spec]
  have h3 {v} (hv : v ∉ range γ) : h v = 1 := dif_neg hv
  obtain ⟨e, he⟩ := exists_plHomeo_range hγ hinj
  refine ⟨h, isPL_of_isClosed_union (Q := univ) (f := fun v ↦ ⟨h v, trivial⟩)
    ((isCompact_range hγ.continuous).image continuous_subtype_val).isClosed
    (hc.isCompact.image continuous_subtype_val).isClosed
    (Subtype.coe_image_subset _ _) (Subtype.coe_image_subset _ _) (fun v hv ↦ ?_) ?_ ?_, h2,
    fun _ ↦ h3⟩
  · by_cases h : (⟨v, hv⟩ : V) ∈ range γ
    · exact .inl ⟨_, h, rfl⟩
    · exact .inr ⟨⟨v, hv⟩, fun u hu ↦ absurd ⟨u, hu⟩ h, rfl⟩
  · have hn : IsPL fun u : halfBox k ↦ (⟨g u, trivial⟩ : (univ : Set ℝ)) :=
      isPL_of_isPiecewiseAffine hg (mapsTo_univ _ _)
    refine (isPL_iff_val fun x ↦ ?_).1 (hn.comp e.symm.isPL)
    obtain ⟨u, rfl⟩ := EquivLike.surjective e x
    rw [Function.comp_apply, e.symm_apply_apply, ← h2]
    exact congrArg h (Subtype.ext (he u).symm)
  · refine (isPL_iff_val fun x ↦ ?_).1 (isPL_of_affine
      (f := fun _ ↦ (⟨1, trivial⟩ : (univ : Set ℝ))) continuous_const (AffineMap.const ℝ _ 1)
        fun _ ↦ rfl)
    obtain ⟨_, v, hv, rfl⟩ := x
    by_cases hv' : v ∈ range γ
    · obtain ⟨u, rfl⟩ := hv'
      exact (h1 u (hv u rfl)).symm.trans (h2 u).symm
    · exact (h3 hv').symm

/-- An embedded half box is a chart if its points of radius less than one are interior in the
manifold. -/
theorem exists_boundaryChart_of_isClosed {γ : halfBox k → V} (hγ : IsPL γ)
    (hinj : Function.Injective γ)
    (hc : IsClosed {v | ∀ u, γ u = v → 1 ≤ ‖(u : Fin (k + 1) → ℝ)‖}) :
    ∃ C : BoundaryChart V, C.toFun = γ :=
  let ⟨h, hh, h1, h2⟩ := exists_extend_one hγ hinj hc isPiecewiseAffine_norm fun u hu ↦
    (mem_halfBox_iff.1 u.2).2.antisymm hu
  ⟨⟨γ, hγ, hinj, h, hh, h1, h2⟩, rfl⟩

/-- Every boundary point is the centre of a half box. -/
theorem exists_boundaryChart {z : V} (hz : z ∈ V.rim) :
    ∃ C : BoundaryChart V, C.radius z = 0 := by
  obtain ⟨p, hgerm⟩ := exists_sameGerm_halfSpace z
  have hp0 : p 0 = 0 := (mem_boundarySet_halfSpace_iff hgerm.symm.choose_spec.choose_spec.mem).1
    ((mem_boundarySet_iff_of_sameGerm hgerm).1 (mem_rim_iff.1 hz))
  obtain ⟨B, hBV, D, hDH, hB, hD, e, hzB, rfl⟩ := sameGerm_iff.1 hgerm
  have hS := mem_nhdsWithin_germ hDH hBV e.symm (e ⟨z, hzB⟩) hD (by simpa using hB)
  set p : Fin (k + 1) → ℝ := (e ⟨z, hzB⟩ : Fin (k + 1) → ℝ) with hp
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhdsWithin_iff.1 hS
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hmem {w : Fin (k + 1) → ℝ} (h0 : 0 ≤ w 0) (h1 : dist w p ≤ r) :
      ∃ h : w ∈ D, D ∈ 𝓝[halfSpace k] w ∧ B ∈ 𝓝[V.carrier] (e.symm ⟨w, h⟩ : Fin V.ambientDim → ℝ) :=
    hεS ⟨Metric.mem_ball.2 (h1.trans_lt (half_lt_self hε)), h0⟩
  have hu (u : halfBox k) : 0 ≤ (p + r • u.1) 0 ∧ dist (p + r • u.1) p ≤ r := by
    obtain ⟨h0, h1⟩ := mem_halfBox_iff.1 u.2
    refine ⟨?_, ?_⟩
    · rw [Pi.add_apply, hp0, zero_add]
      exact mul_nonneg hr.le h0
    · rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le h1
  let a (u : halfBox k) : D := ⟨p + r • u.1, (hmem (hu u).1 (hu u).2).choose⟩
  have ha : IsPL a := isPL_of_affine (by fun_prop)
    (AffineMap.const ℝ _ p + (r • LinearMap.id).toAffineMap) fun u ↦ rfl
  let γ : halfBox k → V := inclusion hBV ∘ e.symm ∘ a
  have hγ : IsPL γ := (isPL_inclusion hBV).comp (e.symm.isPL.comp ha)
  have hinj : Function.Injective γ := (inclusion_injective hBV).comp
    ((EquivLike.injective e.symm).comp fun u v h ↦ Subtype.ext <| by
      have := congrArg Subtype.val h
      exact smul_right_injective _ hr.ne' (add_left_cancel this))
  have heγ (u) (h : (γ u : Fin V.ambientDim → ℝ) ∈ B) :
      dist (e ⟨γ u, h⟩ : Fin (k + 1) → ℝ) p = r * ‖(u : Fin (k + 1) → ℝ)‖ := by
    have : (⟨γ u, h⟩ : B) = e.symm (a u) := rfl
    rw [this, e.apply_symm_apply, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
  have hcont : Continuous fun b : B ↦ dist (e b : Fin (k + 1) → ℝ) p := by fun_prop
  obtain ⟨C, hC⟩ := exists_boundaryChart_of_isClosed hγ hinj <| by
    refine ⟨isOpen_iff_mem_nhds.2 fun v hv ↦ ?_⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hv
    obtain ⟨u, rfl, hu1⟩ := hv
    have hBu : B ∈ 𝓝[V.carrier] (γ u : Fin V.ambientDim → ℝ) :=
      (hmem (hu u).1 (hu u).2).choose_spec.2
    have hγB : (γ u : Fin V.ambientDim → ℝ) ∈ B := mem_of_mem_nhdsWithin (γ u).2 hBu
    have hO : Subtype.val '' {b : B | dist (e b : Fin (k + 1) → ℝ) p < r} ∈
        𝓝[V.carrier] (γ u : Fin V.ambientDim → ℝ) := by
      rw [nhdsWithin_eq_of_subset hBV hBu]
      refine mem_nhds_subtype_iff_nhdsWithin.1 ((isOpen_lt hcont continuous_const).mem_nhds
        (x := ⟨_, hγB⟩) ?_)
      exact (heγ u hγB).trans_lt (mul_lt_of_lt_one_right hr hu1)
    refine Filter.mem_of_superset (preimage_coe_mem_nhds_subtype.2 hO) ?_
    rintro ⟨_, _⟩ ⟨b, hb, rfl⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le]
    let w : Fin (k + 1) → ℝ := r⁻¹ • ((e b : Fin (k + 1) → ℝ) - p)
    have hw : p + r • w = e b := by simp [w, smul_smul, mul_inv_cancel₀ hr.ne']
    have hw1 : ‖w‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm, inv_mul_lt_one₀ hr]
      exact hb
    have hw0 : 0 ≤ w 0 := by
      have : 0 ≤ (e b : Fin (k + 1) → ℝ) 0 := hDH (e b).2
      simpa [w, hp0] using mul_nonneg (inv_nonneg.2 hr.le) this
    refine ⟨⟨w, mem_halfBox_iff.2 ⟨hw0, hw1.le⟩⟩, Subtype.ext ?_, hw1⟩
    have : a ⟨w, mem_halfBox_iff.2 ⟨hw0, hw1.le⟩⟩ = e b := Subtype.ext hw
    simp [γ, this]
  refine ⟨C, ?_⟩
  have h0 : (0 : Fin (k + 1) → ℝ) ∈ (halfBox k).carrier := mem_halfBox_iff.2 (by simp)
  have h1 : a ⟨0, h0⟩ = e ⟨z, hzB⟩ := Subtype.ext (by simp [a, hp])
  have h2 : C.toFun ⟨0, h0⟩ = z := by simp [hC, γ, h1]
  rw [← h2, C.radius_apply, norm_zero]

namespace BoundaryChart

variable (C : BoundaryChart V)

theorem continuous_radius : Continuous C.radius :=
  continuous_subtype_val.comp (IsPL.continuous (f := fun v ↦ (⟨C.radius v, trivial⟩ : (univ : Set ℝ)))
    C.isPL_radius)

theorem mem_range_of_radius_ne {v : V} (h : C.radius v ≠ 1) : v ∈ range C.toFun := by
  by_contra hv
  exact h (C.radius_of_notMem v hv)

/-- The boundary points in a half box are those at the bottom. -/
theorem toFun_mem_rim_iff {u : halfBox k} (hu : ‖(u : Fin (k + 1) → ℝ)‖ < 1) :
    C.toFun u ∈ V.rim ↔ u.1 0 = 0 := by
  have h : u ∈ (halfBox k).rim ↔ u.1 0 = 0 := by
    rw [mem_rim_box_iff, exists_eq_corner_iff]
    refine or_iff_left ?_
    rintro (h | ⟨j, hj⟩)
    · have := (norm_le_pi_norm u.1 0).trans_lt hu
      rw [h, norm_one] at this
      exact lt_irrefl _ this
    · exact ((norm_le_pi_norm u.1 j.succ).trans_lt hu).ne hj
  rw [← h]
  refine ⟨fun h ↦ Manifold.mem_range_incl_iff.2 (mem_boundary_of_injective C.isPL_toFun.continuous
    C.injective (Manifold.mem_range_incl_iff.1 h)), mem_rim_of_mem_nhds C.isPL_toFun C.injective ?_⟩
  refine Filter.mem_of_superset ((isOpen_lt C.continuous_radius continuous_const).mem_nhds
    ((C.radius_apply u).trans_lt hu)) fun v hv ↦ C.mem_range_of_radius_ne (ne_of_lt hv)

end BoundaryChart

end PLTopology

end
