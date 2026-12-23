/-
The corner map at a vertex of a web.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Rays
import Canon.Lemmas.FurtherProofs.TightWeb.Tripod

/-!
# The corner map at a vertex

At a vertex of a web the orbifold is the quotient of space by the even sign changes of the
coordinates.  The isometries which keep the tripod lift to isometries.

## Main definition

* `FurtherProofs.WebHomology.vertexMap`: the quotient map.

## Main results

* `FurtherProofs.WebHomology.vertexMap_eq_iff`: its fibres.
* `FurtherProofs.WebHomology.vertexMap_mem_tripod_iff`: its singular points.
* `FurtherProofs.WebHomology.exists_vertexMap_comp_eq`: lifts of isometries.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set GaugeAnalysis.WebAtlas InstantonWeb.FlatModel
open InstantonWeb (signGroup signAct IsFree)

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb

/-- The quotient of space by the even sign changes of the coordinates.  It carries the axes to the
standard tripod and is conformal across them. -/
def vertexMap (x : Space) : Space :=
  let y := corner x
  (‖y‖ / (2 * ‖y‖ - y 2)) • !₂[2 * y 2 - ‖y‖, √3 * y 0, -√3 * y 1]

/-- A map of the null cone that carries the directions of the conformal corner map to those of the
tripod. -/
def tilt : (ℝ × Space) →ₗ[ℝ] ℝ × Space where
  toFun a := (2 * a.1 - a.2 2, !₂[2 * a.2 2 - a.1, √3 * a.2 0, -√3 * a.2 1])
  map_add' a b := by
    refine Prod.ext (by simp; ring) (coord_ext fun k => ?_)
    fin_cases k <;> simp <;> ring
  map_smul' t a := by
    refine Prod.ext (by simp; ring) (coord_ext fun k => ?_)
    fin_cases k <;> simp <;> ring

/-- The inverse of `tilt`. -/
def untilt : (ℝ × Space) →ₗ[ℝ] ℝ × Space where
  toFun a := ((2 * a.1 + a.2 0) / 3, !₂[a.2 1 / √3, -a.2 2 / √3, (a.1 + 2 * a.2 0) / 3])
  map_add' a b := by
    refine Prod.ext (by simp; ring) (coord_ext fun k => ?_)
    fin_cases k <;> simp <;> ring
  map_smul' t a := by
    refine Prod.ext (by simp; ring) (coord_ext fun k => ?_)
    fin_cases k <;> simp <;> ring

theorem untilt_tilt (a : ℝ × Space) : untilt (tilt a) = a := by
  refine Prod.ext (by simp [tilt, untilt]; ring) (coord_ext fun k => ?_)
  fin_cases k <;> simp [tilt, untilt]
  ring

theorem tilt_untilt (a : ℝ × Space) : tilt (untilt a) = a := by
  refine Prod.ext (by simp [tilt, untilt]; ring) (coord_ext fun k => ?_)
  fin_cases k <;> simp [tilt, untilt] <;> field_simp
  ring

theorem tilt_future {x : Space} (hx : x ≠ 0) :
    0 < (tilt (‖x‖, x)).1 ∧ ‖(tilt (‖x‖, x)).2‖ = (tilt (‖x‖, x)).1 := by
  have h2 := (abs_le.1 (PiLp.norm_apply_le x 2)).2
  have h0 : 0 < 2 * ‖x‖ - x 2 := by linarith [norm_pos_iff.2 hx]
  refine ⟨h0, (sq_eq_sq₀ (norm_nonneg _) h0.le).1 ?_⟩
  have hr := norm_sq_eq x
  rw [norm_sq_eq]
  simp [sq3, tilt, mul_pow] at hr ⊢
  linear_combination -3 * hr

theorem untilt_future {x : Space} (hx : x ≠ 0) :
    0 < (untilt (‖x‖, x)).1 ∧ ‖(untilt (‖x‖, x)).2‖ = (untilt (‖x‖, x)).1 := by
  have h2 := (abs_le.1 (PiLp.norm_apply_le x 0)).1
  have h0 : 0 < (2 * ‖x‖ + x 0) / 3 := by linarith [norm_pos_iff.2 hx]
  refine ⟨h0, (sq_eq_sq₀ (norm_nonneg _) h0.le).1 ?_⟩
  have hr := norm_sq_eq x
  rw [norm_sq_eq]
  simp [sq3, untilt, div_pow] at hr ⊢
  linear_combination -(1 / 3) * hr

/-- The radial extension of `tilt`: the corner map is its composite with `corner`. -/
def tiltHomeomorph : Space ≃ₜ Space where
  toFun := radial tilt
  invFun := radial untilt
  left_inv := radial_left_inverse untilt_tilt fun _ => tilt_future
  right_inv := radial_left_inverse tilt_untilt fun _ => untilt_future
  continuous_toFun := continuous_radial fun _ => tilt_future
  continuous_invFun := continuous_radial fun _ => untilt_future

theorem norm_vertexMap (x : Space) : ‖vertexMap x‖ = ‖x‖ ^ 2 :=
  (norm_radial (fun _ => tilt_future) _).trans ((norm_corner x).trans (norm_sq_eq x).symm)

theorem surjective_vertexMap : Function.Surjective vertexMap :=
  tiltHomeomorph.surjective.comp surjective_corner

theorem isOpenMap_vertexMap : IsOpenMap vertexMap :=
  tiltHomeomorph.isOpenMap.comp isOpenMap_corner

theorem isProperMap_vertexMap : IsProperMap vertexMap :=
  tiltHomeomorph.isProperMap.comp isProperMap_corner

/-- The fibres are the orbits of the even sign changes. -/
theorem vertexMap_eq_iff (x y : Space) :
    vertexMap x = vertexMap y ↔ ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), y = signAct s x :=
  tiltHomeomorph.injective.eq_iff.trans (corner_eq_iff x y)

theorem isLocalDiffeomorphAt_vertexMap {x : Space}
    (hx : IsFree (Finset.univ : Finset (Fin 3)) x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ vertexMap x := by
  have h0 : corner x ≠ 0 := (corner_mem_recoveryDomain hx).1
  have h1 : IsDiffeoAt tiltHomeomorph (corner x) :=
    IsDiffeoAt.of_leftInverse (g := tiltHomeomorph.symm)
      (smoothNear_radial (fun _ => tilt_future) h0)
      (smoothNear_radial (fun _ => untilt_future) fun h => h0 (norm_eq_zero.1
        ((norm_radial (fun _ => tilt_future) _).symm.trans (norm_eq_zero.2 h)))).differentiableAt
      (.of_forall tiltHomeomorph.symm_apply_apply)
  obtain ⟨e, he, hxe, hs, ht⟩ := (h1.comp (isDiffeoAt_corner hx)).exists_chart
  exact ⟨⟨e.toPartialEquiv, e.open_source, e.open_target,
    contMDiffOn_iff_contDiffOn.2 fun y hy =>
      ((hs y hy).smooth.contDiffAt.congr_of_eventuallyEq (.of_forall he)).contDiffWithinAt,
    contMDiffOn_iff_contDiffOn.2 fun y hy => (ht y hy).smooth.contDiffAt.contDiffWithinAt⟩,
    hxe, fun y _ => (he y).symm⟩

theorem tip_eq (k : Fin 3) :
    tip k = ![!₂[1, 0, 0], !₂[-1 / 2, √3 / 2, 0], !₂[-1 / 2, -(√3 / 2), 0]] k := by
  have h1 : 2 * Real.pi * (1 : ℕ) / 3 = Real.pi - Real.pi / 3 := by push_cast; ring
  have h2 : 2 * Real.pi * (2 : ℕ) / 3 = Real.pi / 3 + Real.pi := by push_cast; ring
  fin_cases k
  · simp [tip]
  · simp only [tip, Fin.mk_one, h1, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three, neg_div]
    rfl
  · simp only [tip, Fin.reduceFinMk, h2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three, neg_div]
    rfl

/-- The corner map in terms of the tips of the tripod. -/
theorem vertexMap_eq (x : Space) : vertexMap x =
    (2 * ‖x‖ ^ 2 / (‖x‖ ^ 4 + ∑ l, x l ^ 4)) •
      (∑ l, (x l ^ 2 * (2 * ‖x‖ ^ 2 - x l ^ 2)) • tip l +
        (2 * √3 * ‖x‖ * ∏ l, x l) • EuclideanSpace.single 2 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vertexMap, corner_zero]
  have hW := cW_pos hx
  have hm := sq3_pos hx
  have h1 : 2 * ‖corner x‖ - corner x 2 = sq3 x * (cW x + 2 * cq x ^ 2) / cW x := by
    rw [norm_corner]
    simp [corner]
    field_simp
    ring
  have h2 : ‖x‖ ^ 4 + ∑ l, x l ^ 4 = (cW x + 2 * cq x ^ 2) / 2 := by
    rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, norm_sq_eq, Fin.sum_univ_three]
    simp only [sq3, cW, cA, cB, cq]
    ring
  have hD : 0 < cW x + 2 * cq x ^ 2 := by positivity
  rw [vertexMap, h1, h2, norm_corner, norm_sq_eq]
  refine coord_ext fun k => ?_
  fin_cases k
  · simp [corner, tip_eq, Fin.sum_univ_three]
    field_simp
    simp only [sq3, cW, cA, cB, cq]
    ring
  · simp [corner, tip_eq, Fin.sum_univ_three]
    field_simp
    simp only [sq3, cA, cB]
    ring
  · simp [corner, tip_eq, Fin.sum_univ_three, Fin.prod_univ_three]
    field_simp
    ring

/-- The corner map is homogeneous of degree two. -/
theorem vertexMap_smul {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    vertexMap (t • x) = t ^ 2 • vertexMap x := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [vertexMap, corner_zero]
  have h1 : ∀ l, (t * x l) ^ 2 * (2 * (t * ‖x‖) ^ 2 - (t * x l) ^ 2) =
      t ^ 4 * (x l ^ 2 * (2 * ‖x‖ ^ 2 - x l ^ 2)) := fun l => by ring
  have h2 : 2 * √3 * (t * ‖x‖) * ∏ l, t * x l = t ^ 4 * (2 * √3 * ‖x‖ * ∏ l, x l) := by
    simp only [Fin.prod_univ_three]
    ring
  have h3 : (t * ‖x‖) ^ 4 + ∑ l, (t * x l) ^ 4 = t ^ 4 * (‖x‖ ^ 4 + ∑ l, x l ^ 4) := by
    simp only [Fin.sum_univ_three]
    ring
  simp only [vertexMap_eq, norm_smul, Real.norm_of_nonneg ht, PiLp.smul_apply, smul_eq_mul, h1, h2,
    h3, mul_smul (t ^ 4), ← Finset.smul_sum, ← smul_add]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

/-- The singular points lie over the tripod. -/
theorem vertexMap_mem_tripod_iff (x : Space) :
    vertexMap x ∈ tripod ↔ ¬ IsFree (Finset.univ : Finset (Fin 3)) x := by
  have haxis : ∀ (k : Fin 3) (t : ℝ),
      vertexMap (t • EuclideanSpace.single k 1) = t ^ 2 • tip k := fun k t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [vertexMap, corner_zero]
    have hp : ∏ l, (if l = k then t else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (k + 1)) (by simp)
    simp [vertexMap_eq, norm_smul, smul_smul, hp, (by decide : Even 4).pow_abs]
    congr 1
    field_simp
    ring
  refine ⟨fun h hx => ?_, fun h => ?_⟩
  · obtain ⟨k, t, ht, he⟩ := mem_tripod_iff_exists.1 h
    rw [← Real.sq_sqrt ht, ← haxis] at he
    obtain ⟨s, -, e⟩ := (vertexMap_eq_iff _ _).1 he.symm
    exact not_isFree_axis k (√t) ((isFree_signAct s).1 (e ▸ hx))
  · obtain ⟨k, hk⟩ := exists_axis_of_not_isFree h
    exact mem_tripod_iff_exists.2 ⟨k, x k ^ 2, sq_nonneg _, by rw [← haxis, ← hk]⟩

/-- **Isometries which keep the tripod** lift to isometries. -/
theorem exists_vertexMap_comp_eq {A : Space ≃ₗᵢ[ℝ] Space} (hA : A '' tripod = tripod) :
    ∃ B : Space ≃ₗᵢ[ℝ] Space, ∀ x, vertexMap (B x) = A (vertexMap x) := by
  have h : ∀ k, ∃ j, A (tip k) = tip j := fun k => by
    obtain ⟨j, t, ht, e⟩ := mem_tripod_iff_exists.1 (hA ▸ mem_image_of_mem A
      (mem_tripod_iff_exists.2 ⟨k, 1, zero_le_one, (one_smul ℝ _).symm⟩))
    have h1 := congrArg norm e
    rw [A.norm_map, norm_tip, norm_smul, norm_tip, mul_one, Real.norm_of_nonneg ht] at h1
    exact ⟨j, by rw [e, ← h1, one_smul]⟩
  choose σ hσ using h
  have hinj : Function.Injective σ := fun j k e =>
    tip_injective (A.injective (by rw [hσ, hσ, e]))
  let s := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  -- the normal of the plane of the tripod
  let n : Space := EuclideanSpace.single 2 1
  have hn : ∀ k, ⟪A n, tip k⟫ = 0 := fun k => by
    rw [← s.apply_symm_apply k, show tip (s (s.symm k)) = A (tip (s.symm k)) from (hσ _).symm,
      A.inner_map_map]
    simp [n, tip, EuclideanSpace.inner_single_left]
  obtain ⟨u, hu, hAn⟩ : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ A n = u • n := by
    have h0 := hn 0
    have h1 := hn 1
    have h2 : ‖A n‖ ^ 2 = 1 := by simp [n]
    rw [norm_sq_eq] at h2
    simp [tip_eq, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1
    simp [h0] at h1
    simp [sq3, h0, h1] at h2
    refine ⟨A n 2, h2, coord_ext fun k => ?_⟩
    fin_cases k <;> simp [n, h0, h1]
  obtain ⟨B, hB⟩ : ∃ B : Space ≃ₗᵢ[ℝ] Space, ∀ x l, B x (s l) = u * x l := by
    let P : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s
    have hP : ∀ x l, P x (s l) = x l := fun x l => by simp [P]
    rcases hu with rfl | rfl
    · exact ⟨P, by simp [hP]⟩
    · exact ⟨P.trans (.neg ℝ), by simp [hP]⟩
  have hu2 : u ^ 2 = 1 := by rcases hu with rfl | rfl <;> norm_num
  refine ⟨B, fun x => ?_⟩
  have h1 : ∑ l, B x l ^ 4 = ∑ l, x l ^ 4 := by
    rw [← s.sum_comp]
    exact Finset.sum_congr rfl fun l _ => by
      rw [hB]
      linear_combination (x l ^ 4) * (u ^ 2 + 1) * hu2
  have h2 : ∏ l, B x l = u * ∏ l, x l := by
    rw [← s.prod_comp]
    simp only [hB, Fin.prod_univ_three]
    linear_combination (u * x 0 * x 1 * x 2) * hu2
  have h3 : ∑ l, (B x l ^ 2 * (2 * ‖x‖ ^ 2 - B x l ^ 2)) • tip l =
      A (∑ l, (x l ^ 2 * (2 * ‖x‖ ^ 2 - x l ^ 2)) • tip l) := by
    rw [← s.sum_comp, map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [hB, mul_pow, hu2, one_mul, map_smul, hσ, Equiv.ofBijective_apply]
  rw [vertexMap_eq, vertexMap_eq, B.norm_map, h1, h2, h3, map_smul, map_add, map_smul, hAn,
    smul_smul, mul_assoc _ _ u, mul_comm _ u]

end FurtherProofs.WebHomology
