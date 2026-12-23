/-
Radial collars in the unit ball of four-space and the ball of half the radius.
-/
import Canon.Lemmas.FoamCategories.Ball.UnitBallManifold
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Radial collars

The halving map of the unit ball of `ℝ⁴` and the maps `(p, t) ↦ (a + b t) • p` from the product of
the sphere and an interval onto spherical shells of the ball.

## Main definitions

* `FoamCat.UnitBall.half`: the halving map.
* `FoamCat.UnitBall.radialCollar a b`: the radial map with radius `a + b t` at height `t`.
-/

open Set Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FoamCat.UnitBall

/-- The map that halves the radius. -/
def half (x : Pt) : Pt :=
  retract ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)))

/-- The norm of half a point of the ball. -/
theorem norm_half_smul (x : Pt) :
    ‖(1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))‖ = ‖(x : EuclideanSpace ℝ (Fin 4))‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- The value of the halving map. -/
theorem coe_half (x : Pt) :
    (half x : EuclideanSpace ℝ (Fin 4)) = (1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)) :=
  coe_retract (by rw [norm_half_smul]; linarith [norm_val_le x])

/-- The halving map is smooth. -/
theorem contMDiff_half : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ half :=
  contMDiffOn_retract.comp_contMDiff
    (((contDiff_const_smul (1 / 2 : ℝ)).contMDiff).comp contMDiff_val) fun x =>
      mem_closedBall_zero_iff.2 (show ‖(1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 by
        rw [norm_half_smul]; linarith [norm_val_le x])

/-- The halving map is injective. -/
theorem half_injective : Function.Injective half := fun x y h => by
  have := congrArg (fun q : Pt => (q : EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_half] at this
  exact val_injective (smul_right_injective (EuclideanSpace ℝ (Fin 4))
    (by norm_num : (1 / 2 : ℝ) ≠ 0) this)

/-- Halving, on the space. -/
def halfLinear : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (1 / 2 : ℝ) (by norm_num))

/-- The differential of the halving map, read in the space. -/
theorem dVal_mfderiv_half (x : Pt) (v : TangentSpace (𝓡∂ 4) x) :
    dVal (half x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) half x v) = (1 / 2 : ℝ) • dVal x v := by
  have h1 := mfderiv_comp x ((contMDiff_val (half x)).mdifferentiableAt (by simp))
    ((contMDiff_half x).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x (halfLinear.differentiableAt.mdifferentiableAt (x := val x))
    ((contMDiff_val x).mdifferentiableAt (by simp))
  have e : val ∘ half = halfLinear ∘ val := funext coe_half
  rw [e] at h1
  have h := DFunLike.congr_fun (h1.symm.trans h2) v
  refine h.trans ?_
  show mfderiv (𝓡 4) (𝓡 4) halfLinear (val x) (dVal x v) = _
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  rfl

/-- The differential of the halving map is bijective. -/
theorem bijective_mfderiv_half (x : Pt) :
    Function.Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) half x) := by
  have hi : Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) half x) := fun v w h => by
    have := congrArg (dVal (half x)) h
    erw [dVal_mfderiv_half, dVal_mfderiv_half] at this
    exact (bijective_mfderiv_val x).1
      (smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by norm_num : (1 / 2 : ℝ) ≠ 0) this)
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡∂ 4) (𝓡∂ 4) half x
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩

/-- The halving map preserves the orientation. -/
theorem preserves_half : orientation.Preserves orientation half := by
  have hA : (Orientation.euclidean 4).Preserves (Orientation.euclidean 4) halfLinear :=
    Orientation.euclidean_preserves_of_det_pos halfLinear (by
      have : (halfLinear.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
          (1 / 2 : ℝ) • LinearMap.id := rfl
      rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
  have e : val ∘ half = halfLinear ∘ val := funext coe_half
  have hc : ContMDiff (𝓡∂ 4) (𝓡 4) 1 (val ∘ half) :=
    (contMDiff_val.comp contMDiff_half).of_le (by simp)
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (val ∘ half) x) := fun x => by
    rw [mfderiv_comp x ((contMDiff_val (half x)).mdifferentiableAt (by simp))
      ((contMDiff_half x).mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_val (half x)).comp (bijective_mfderiv_half x)
  have hp : orientation.Preserves (Orientation.euclidean 4) (val ∘ half) := by
    intro x
    rw [e]
    exact (hA (val x)).comp (Orientation.preserves_comap _ _ _ _ x)
      halfLinear.differentiableAt.mdifferentiableAt
      ((contMDiff_val x).mdifferentiableAt (by simp))
  have h := (Orientation.eq_comap_of_preserves hc hb hp).trans
    (Orientation.comap_comp (Orientation.euclidean 4) val half (contMDiff_val.of_le (by simp))
      bijective_mfderiv_val (contMDiff_half.of_le (by simp)) bijective_mfderiv_half hc hb).symm
  intro x
  have := Orientation.preserves_comap orientation half (contMDiff_half.of_le (by simp))
    bijective_mfderiv_half x
  rwa [← show orientation = orientation.comap half (contMDiff_half.of_le (by simp))
    bijective_mfderiv_half from h] at this

/-- The halving map carries the open ball onto the open ball of half the radius. -/
theorem image_half_interior :
    half '' (𝓡∂ 4).interior Pt = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2} := by
  have hint : ∀ q : Pt, q ∈ (𝓡∂ 4).interior Pt ↔ ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1 := fun q => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
    show ¬ (𝓡∂ 4).IsBoundaryPoint q ↔ _
    rw [isBoundaryPoint_iff]
    exact ⟨fun h => (norm_val_le q).lt_of_ne h, fun h => h.ne⟩
  ext q
  simp only [mem_image, hint, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [coe_half, norm_half_smul]
    linarith
  · intro hq
    have h2 : ‖(2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
      rw [norm_smul, Real.norm_two]
      linarith
    refine ⟨retract ((2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4))), ?_, val_injective ?_⟩
    · rwa [coe_retract h2.le]
    · show (half (retract ((2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)))) : EuclideanSpace ℝ (Fin 4)) = q
      rw [coe_half, coe_retract h2.le, smul_smul]
      norm_num

/-- The halving map carries the sphere onto the sphere of half the radius. -/
theorem image_half_boundary :
    half '' (𝓡∂ 4).boundary Pt = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2} := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    show ‖(half y : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2
    rw [coe_half, norm_half_smul, (isBoundaryPoint_iff y).1 hy]
  · intro (hq : ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2)
    have h2 : ‖(2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      rw [norm_smul, Real.norm_two, hq]
      norm_num
    refine ⟨retract ((2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4))), (isBoundaryPoint_iff _).2 ?_,
      val_injective ?_⟩
    · rwa [coe_retract h2.le]
    · show (half (retract ((2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)))) : EuclideanSpace ℝ (Fin 4)) = q
      rw [coe_half, coe_retract h2.le, smul_smul]
      norm_num

/-- The halving map lands in the interior. -/
theorem range_half_subset : range half ⊆ (𝓡∂ 4).interior Pt := by
  rintro _ ⟨x, rfl⟩
  rw [← ModelWithCorners.compl_boundary]
  intro h
  have := (isBoundaryPoint_iff _).1 h
  rw [coe_half, norm_half_smul] at this
  linarith [norm_val_le x]

variable {a b : ℝ}

/-- The radial map with radius `a + b t` at height `t`. -/
def radialCollar (a b : ℝ) (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) : Pt :=
  retract ((a + b * q.2) • (q.1 : EuclideanSpace ℝ (Fin 4)))

/-- The norm of a radial point. -/
theorem norm_radial (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (p : EuclideanSpace ℝ (Fin 4))‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, mem_sphere_zero_iff_norm.1 p.2, mul_one]

/-- The value of the radial map where its radius lies in the unit interval. -/
theorem coe_radialCollar {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}
    (h0 : 0 ≤ a + b * q.2) (h1 : a + b * q.2 ≤ 1) :
    (radialCollar a b q : EuclideanSpace ℝ (Fin 4)) = (a + b * q.2) • (q.1 : EuclideanSpace ℝ (Fin 4)) :=
  coe_retract (by rw [norm_radial q.1 h0]; exact h1)

/-- Its norm there. -/
theorem norm_radialCollar {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}
    (h0 : 0 ≤ a + b * q.2) (h1 : a + b * q.2 ≤ 1) :
    ‖(radialCollar a b q : EuclideanSpace ℝ (Fin 4))‖ = a + b * q.2 := by
  rw [coe_radialCollar h0 h1, norm_radial q.1 h0]

/-- The radial map is injective where its radius is positive and at most one. -/
theorem injOn_radialCollar {J : Set ℝ} (hb : b ≠ 0)
    (hJ : ∀ t ∈ J, 0 < a + b * t ∧ a + b * t ≤ 1) :
    InjOn (radialCollar a b) (univ ×ˢ J) := by
  intro q hq q' hq' h
  obtain ⟨h0, h1⟩ := hJ _ hq.2
  obtain ⟨h0', h1'⟩ := hJ _ hq'.2
  have hv := congrArg (fun x : Pt => (x : EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_radialCollar h0.le h1, coe_radialCollar h0'.le h1'] at hv
  have hn := congrArg norm hv
  rw [norm_radial q.1 h0.le, norm_radial q'.1 h0'.le] at hn
  rw [← hn] at hv
  exact Prod.ext (Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin 4)) h0.ne' hv))
    (mul_left_cancel₀ hb (add_left_cancel hn))

/-- The radial map carries a product onto the shell of those radii. -/
theorem image_radialCollar {J : Set ℝ} (hJ : ∀ t ∈ J, 0 < a + b * t ∧ a + b * t ≤ 1) :
    radialCollar a b '' (univ ×ˢ J) =
      {q : Pt | ∃ t ∈ J, ‖(q : EuclideanSpace ℝ (Fin 4))‖ = a + b * t} := by
  ext q
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨t, ht, norm_radialCollar (hJ t ht).1.le (hJ t ht).2⟩
  · rintro ⟨t, ht, hq⟩
    have hne : ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≠ 0 := by rw [hq]; exact (hJ t ht).1.ne'
    refine ⟨(⟨‖(q : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (q : EuclideanSpace ℝ (Fin 4)), ?_⟩, t),
      ⟨mem_univ _, ht⟩, val_injective ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
    · refine (coe_radialCollar (hJ t ht).1.le (hJ t ht).2).trans ?_
      show (a + b * t) • (‖(q : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (q : EuclideanSpace ℝ (Fin 4))) = _
      rw [← hq, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- The radial map into the space. -/
def radialMap (a b : ℝ) (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  (a + b * q.2) • (q.1 : EuclideanSpace ℝ (Fin 4))

/-- It is smooth. -/
theorem contMDiff_radialMap : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (radialMap a b) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)

/-- The radial map is smooth where its radius lies in the unit interval. -/
theorem contMDiffOn_radialCollar {J : Set ℝ} (hJ : ∀ t ∈ J, 0 < a + b * t ∧ a + b * t ≤ 1) :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (radialCollar a b) (univ ×ˢ J) :=
  contMDiffOn_retract.comp contMDiff_radialMap.contMDiffOn fun q hq =>
    mem_closedBall_zero_iff.2
      (show ‖(a + b * q.2) • (q.1 : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 by
        rw [norm_radial q.1 (hJ _ hq.2).1.le]; exact (hJ _ hq.2).2)

/-- The differential of the radial map into the space, in product directions. -/
theorem mfderiv_radialMap (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (t : ℝ)
    (v : TangentSpace (𝓡 3) p) (s : ℝ) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (radialMap a b) (p, t) (v, s) =
      (a + b * t) • mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) p v +
        (b * s) • (p : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : MDifferentiableAt (𝓡 3) (𝓡 4)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 4)
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (a + b * t) • (z : EuclideanSpace ℝ (Fin 4)))
      p ((a + b * t) • mfderiv (𝓡 3) (𝓡 4) Subtype.val p) := hι.hasMFDerivAt.const_smul _
  have h2 : HasFDerivAt (fun r : ℝ => (a + b * r) • (p : EuclideanSpace ℝ (Fin 4)))
      ((b • ContinuousLinearMap.id ℝ ℝ).smulRight (p : EuclideanSpace ℝ (Fin 4))) t :=
    (((hasFDerivAt_id t).const_mul b).const_add a).smul_const _
  rw [mfderiv_prod_eq_add_comp ((contMDiff_radialMap (p, t)).mdifferentiableAt (by simp)),
    show mfderiv (𝓡 3) (𝓡 4) (fun z => radialMap a b (z, t)) p = _ from h1.mfderiv,
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun z => radialMap a b (p, z)) t = _ from h2.hasMFDerivAt.mfderiv]
  rfl

/-- On the product the differential of the radial collar, read in the space, is that of the radial
map into the space. -/
theorem dVal_mfderivWithin_radialCollar {J : Set ℝ} (hJ : ∀ t ∈ J, 0 < a + b * t ∧ a + b * t ≤ 1)
    (hJu : UniqueDiffOn ℝ J) {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} (ht : t ∈ J)
    (v : TangentSpace (𝓡 3) p) (s : ℝ) :
    dVal (radialCollar a b (p, t))
      (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (radialCollar a b) (univ ×ˢ J) (p, t) (v, s)) =
      (a + b * t) • mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) p v +
        (b * s) • (p : EuclideanSpace ℝ (Fin 4)) := by
  have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
      ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ×ˢ J) (p, t) :=
    (uniqueMDiffWithinAt_univ _).prod
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hJu t ht))
  have h := mfderiv_comp_mfderivWithin (p, t) ((contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiffOn_radialCollar hJ (p, t) ⟨mem_univ _, ht⟩).mdifferentiableWithinAt (by simp)) hu
  have e : mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (val ∘ radialCollar a b) (univ ×ˢ J) (p, t) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (radialMap a b) (p, t) := by
    rw [mfderivWithin_congr (f₁ := val ∘ radialCollar a b) (f := radialMap a b)
      (fun q hq => coe_radialCollar (hJ _ hq.2).1.le (hJ _ hq.2).2)
      (coe_radialCollar (q := (p, t)) (hJ _ ht).1.le (hJ _ ht).2),
      mfderivWithin_eq_mfderiv hu ((contMDiff_radialMap (p, t)).mdifferentiableAt (by simp))]
  rw [e] at h
  exact ((DFunLike.congr_fun h (v, s)).symm).trans (mfderiv_radialMap p t v s)

/-- On the product the differential of the radial collar is bijective. -/
theorem bijective_mfderivWithin_radialCollar {J : Set ℝ} (hb : b ≠ 0)
    (hJ : ∀ t ∈ J, 0 < a + b * t ∧ a + b * t ≤ 1) (hJu : UniqueDiffOn ℝ J)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ} (hq : q ∈ univ ×ˢ J) :
    Function.Bijective
      (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (radialCollar a b) (univ ×ˢ J) q) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, t⟩ := q
  let D : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (radialCollar a b) (univ ×ˢ J) (p, t)
  have hi : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun ⟨v, s⟩ h => ?_
    have h' := (dVal_mfderivWithin_radialCollar hJ hJu hq.2 v s).symm.trans
      ((congrArg (dVal (radialCollar a b (p, t))) h).trans (map_zero _))
    let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) p
    have horth : inner ℝ (p : EuclideanSpace ℝ (Fin 4)) (ι v) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1
        ((range_mvfderiv_subtypeVal (n := 3) p).le ⟨v, rfl⟩)
    have h2 : (a + b * t) • ι v + (b * s) • (p : EuclideanSpace ℝ (Fin 4)) = 0 := h'
    have hs := congrArg (fun w => inner ℝ (p : EuclideanSpace ℝ (Fin 4)) w) h2
    simp only [inner_add_right, inner_smul_right, horth, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 p.2, inner_zero_right] at hs
    have hs0 : s = 0 := by
      rcases mul_eq_zero.1 (show b * s = 0 by simpa using hs) with h | h
      exacts [absurd h hb, h]
    rw [hs0, mul_zero, zero_smul, add_zero] at h2
    have hv : ι v = ι 0 := by
      rw [map_zero]
      exact (smul_eq_zero.1 h2).resolve_left (hJ t hq.2).1.ne'
    exact Prod.ext (injective_mvfderiv_subtypeVal_sphere (n := 3) p hv) hs0
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := D.toLinearMap)).1 hi⟩

end FoamCat.UnitBall

end
