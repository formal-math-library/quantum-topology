/-
Framed little discs as embeddings of planes.
-/
import Canon.Published2.DiscEmbeddings.Round
import Canon.Lemmas.FactorizationHomology.MarkedTurn
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Framed little discs as embeddings of planes

* `isOrientedProjectiveIsometry_iff_complex`: in dimension two the projective isometries that
  preserve the orientation are the maps `z ↦ c + a z` with `a ≠ 0`.
* `framedDiscs`: a configuration of discs in the unit disc, given by centres, radii and angles, as
  an embedding of planes.
-/

open Metric Complex FactorizationHomology.Disk2Op FactorizationHomology.PlaneMap

noncomputable section

namespace Published2.DiscEmbeddings

/-- The plane. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The isometry `ℂ ≃ ℝ²` of the coordinates. -/
private abbrev coords : ℂ ≃ₗᵢ[ℝ] Plane := orthonormalBasisOneI.repr

/-- A linear isometry of the plane of positive determinant is the multiplication by a complex
number of absolute value one. -/
theorem exists_circle_of_det_pos (γ : Plane ≃ₗᵢ[ℝ] Plane)
    (h : 0 < LinearMap.det (γ.toLinearEquiv : Plane →ₗ[ℝ] Plane)) :
    ∃ a : Circle, ∀ p, coords.symm (γ p) = a * coords.symm p := by
  have hdet : LinearMap.det (((coords.trans γ).trans coords.symm).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.det (γ.toLinearEquiv : Plane →ₗ[ℝ] Plane) :=
    LinearMap.det_conj (γ.toLinearEquiv : Plane →ₗ[ℝ] Plane) coords.symm.toLinearEquiv
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex ((coords.trans γ).trans coords.symm)
  · refine ⟨a, fun p => ?_⟩
    have h2 : coords.symm (γ (coords (coords.symm p))) = a * coords.symm p :=
      LinearIsometryEquiv.congr_fun ha (coords.symm p)
    rwa [LinearIsometryEquiv.apply_symm_apply] at h2
  · exfalso
    rw [← hdet, ha] at h
    have h3 : ((conjLIE.trans (rotation a)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
        ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ).comp (conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) :=
      rfl
    rw [h3, LinearMap.det_comp, det_rotation, det_conjAe] at h
    norm_num at h

/-- The multiplication by a complex number of absolute value one has determinant one. -/
theorem det_rotation_conj (a : Circle) : LinearMap.det
    (((coords.symm.trans (rotation a)).trans coords).toLinearEquiv : Plane →ₗ[ℝ] Plane) = 1 :=
  (LinearMap.det_conj ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) coords.toLinearEquiv).trans
    (det_rotation a)

/-- **In dimension two** the projective isometries that preserve the orientation are the maps of
the open unit disc that are `z ↦ c + a z` in the complex coordinate, for complex numbers `c` and
`a ≠ 0`. -/
theorem isOrientedProjectiveIsometry_iff_complex (f : ball (0 : Plane) 1 → ball (0 : Plane) 1) :
    IsOrientedProjectiveIsometry f ↔
      ∃ c a : ℂ, a ≠ 0 ∧ ∀ w : ball (0 : Plane) 1, coords.symm (f w) = c + a * coords.symm w := by
  constructor
  · rintro ⟨γ, r, v, hγ, hr, hf⟩
    obtain ⟨a, ha⟩ := exists_circle_of_det_pos γ hγ
    refine ⟨coords.symm v, r * a, mul_ne_zero (by exact_mod_cast hr.ne') a.coe_ne_zero, fun w => ?_⟩
    rw [hf w, map_add, map_smul, ha, real_smul, mul_assoc]
  · rintro ⟨c, a, ha, hf⟩
    have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
    let u : Circle := ⟨a / ‖a‖, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk]
      simp [ha]⟩
    refine ⟨(coords.symm.trans (rotation u)).trans coords, ‖a‖, f ⟨0, by simp⟩,
      (det_rotation_conj u).symm ▸ one_pos, norm_pos_iff.2 ha, fun w => coords.symm.injective ?_⟩
    rw [hf w, map_add, map_smul, hf]
    have h1 : coords.symm (((coords.symm.trans (rotation u)).trans coords) w) =
        a / ‖a‖ * coords.symm w :=
      coords.symm_apply_apply _
    rw [h1, real_smul, ← mul_assoc, mul_div_cancel₀ _ hn]
    simp

/-! ### Configurations of discs -/

open OpenPartialHomeomorph in
/-- The disc with centre `v`, radius `r` and angle `θ` as a map of the plane, when the plane is
identified with the open unit disc by `x ↦ x / √(1 + ‖x‖²)`.  This is for discs in the unit disc,
with `0 < r` and `‖v‖ + r ≤ 1`; in general the points outside the unit disc go to `0`. -/
def discMap (v : Plane) (r θ : ℝ) (p : Plane) : Plane :=
  univUnitBall.symm (v + r • rot θ (univUnitBall p))

variable {v : Plane} {r θ : ℝ}

theorem univUnitBall_mem (p : Plane) : OpenPartialHomeomorph.univUnitBall p ∈ ball (0 : Plane) 1 :=
  OpenPartialHomeomorph.univUnitBall.map_source (Set.mem_univ p)

theorem disc_mem (hr : 0 < r) (h : ‖v‖ + r ≤ 1) {w : Plane} (hw : w ∈ ball (0 : Plane) 1) :
    v + r • rot θ w ∈ ball (0 : Plane) 1 := by
  rw [mem_ball_zero_iff] at hw ⊢
  calc ‖v + r • rot θ w‖ ≤ ‖v‖ + ‖r • rot θ w‖ := norm_add_le _ _
    _ = ‖v‖ + r * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le, norm_rot]
    _ < 1 := by nlinarith

/-- The disc, read in the open unit disc. -/
theorem univUnitBall_discMap (hr : 0 < r) (h : ‖v‖ + r ≤ 1) (p : Plane) :
    OpenPartialHomeomorph.univUnitBall (discMap v r θ p) =
      v + r • rot θ (OpenPartialHomeomorph.univUnitBall p) :=
  OpenPartialHomeomorph.univUnitBall.right_inv (disc_mem hr h (univUnitBall_mem p))

theorem contDiff_disc (v : Plane) (r θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun w : Plane => v + r • rot θ w :=
  contDiff_const.add ((contDiff_rot θ).const_smul r)

theorem contDiff_discMap (hr : 0 < r) (h : ‖v‖ + r ≤ 1) {n : ℕ∞} :
    ContDiff ℝ n (discMap v r θ) := by
  rw [← contDiffOn_univ]
  exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
    ((contDiff_disc v r θ).comp OpenPartialHomeomorph.contDiff_univUnitBall).contDiffOn
    fun p _ => disc_mem hr h (univUnitBall_mem p)

theorem injective_discMap (hr : 0 < r) (h : ‖v‖ + r ≤ 1) :
    Function.Injective (discMap v r θ) := fun p q hpq => by
  have h1 := congrArg OpenPartialHomeomorph.univUnitBall hpq
  rw [univUnitBall_discMap hr h, univUnitBall_discMap hr h, add_right_inj] at h1
  exact OpenPartialHomeomorph.univUnitBall.injOn (Set.mem_univ p) (Set.mem_univ q)
    (injective_rot θ (smul_right_injective _ hr.ne' h1))

/-- The Jacobian determinant of a map of the plane. -/
private abbrev jac (f : Plane → Plane) (p : Plane) : ℝ :=
  LinearMap.det (fderiv ℝ f p : Plane →ₗ[ℝ] Plane)

theorem jac_comp {f g : Plane → Plane} {p : Plane} (hg : DifferentiableAt ℝ g (f p))
    (hf : DifferentiableAt ℝ f p) : jac (g ∘ f) p = jac g (f p) * jac f p := by
  have h : (fderiv ℝ (g ∘ f) p : Plane →ₗ[ℝ] Plane) =
      (fderiv ℝ g (f p) : Plane →ₗ[ℝ] Plane).comp (fderiv ℝ f p : Plane →ₗ[ℝ] Plane) := by
    rw [fderiv_comp p hg hf]
    rfl
  change LinearMap.det (fderiv ℝ (g ∘ f) p : Plane →ₗ[ℝ] Plane) = _
  rw [h, LinearMap.det_comp]

/-- The Jacobian determinants of the identification of the plane with the unit disc have one
sign. -/
theorem jac_univUnitBall_mul_pos (p q : Plane) :
    0 < jac OpenPartialHomeomorph.univUnitBall p * jac OpenPartialHomeomorph.univUnitBall q := by
  have hc : Continuous (jac OpenPartialHomeomorph.univUnitBall) :=
    ContinuousLinearMap.continuous_det.comp
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).continuous_fderiv one_ne_zero)
  have h0 : ∀ x, jac OpenPartialHomeomorph.univUnitBall x ≠ 0 := fun x hx => by
    have h1 := jac_comp (p := x)
      (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn one_ne_zero
        _ (univUnitBall_mem x)).differentiableAt (isOpen_ball.mem_nhds (univUnitBall_mem x)))
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero x)
    have h2 : OpenPartialHomeomorph.univUnitBall.symm ∘ OpenPartialHomeomorph.univUnitBall =
        (id : Plane → Plane) :=
      funext fun y => OpenPartialHomeomorph.univUnitBall.left_inv (Set.mem_univ y)
    rw [hx, mul_zero, h2] at h1
    exact (det_fderiv_id_pos x).ne' h1
  by_contra h
  rcases lt_or_gt_of_ne (h0 p) with hp | hp <;> rcases lt_or_gt_of_ne (h0 q) with hq | hq
  · exact h (mul_pos_of_neg_of_neg hp hq)
  · obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, hp.le⟩ ⟨q, hq.le⟩
    exact h0 x hx
  · obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨q, hq.le⟩ ⟨p, hp.le⟩
    exact h0 x hx
  · exact h (mul_pos hp hq)

theorem jac_disc_pos (hr : 0 < r) (w : Plane) : 0 < jac (fun w : Plane => v + r • rot θ w) w := by
  have h1 : fderiv ℝ (fun w : Plane => v + r • rot θ w) w = r • fderiv ℝ (rot θ) w := by
    rw [fderiv_const_add, fderiv_fun_const_smul ((contDiff_rot θ (n := 1)).differentiable
      one_ne_zero w)]
  change 0 < LinearMap.det (fderiv ℝ (fun w : Plane => v + r • rot θ w) w : Plane →ₗ[ℝ] Plane)
  rw [h1, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, det_fderiv_rot]
  simp only [mul_one]
  positivity

theorem jac_discMap_pos (hr : 0 < r) (h : ‖v‖ + r ≤ 1) (p : Plane) : 0 < jac (discMap v r θ) p := by
  have hd : DifferentiableAt ℝ (discMap v r θ) p :=
    (contDiff_discMap hr h (n := 1)).differentiable one_ne_zero p
  have hu : ∀ x, DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall : Plane → Plane) x :=
    fun x => (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero x
  have h1 := jac_comp (p := p) (hu (discMap v r θ p)) hd
  have h2 := jac_comp (p := p) (((contDiff_disc v r θ (n := 1)).differentiable one_ne_zero)
    (OpenPartialHomeomorph.univUnitBall p)) (hu p)
  have h3 : (OpenPartialHomeomorph.univUnitBall : Plane → Plane) ∘ discMap v r θ =
      (fun w : Plane => v + r • rot θ w) ∘ OpenPartialHomeomorph.univUnitBall :=
    funext (univUnitBall_discMap hr h)
  rw [h3, h2] at h1
  have h4 := mul_pos (jac_disc_pos (v := v) (θ := θ) hr (OpenPartialHomeomorph.univUnitBall p))
    (jac_univUnitBall_mul_pos p (discMap v r θ p))
  rw [← mul_assoc, h1] at h4
  have h5 : 0 < jac (discMap v r θ) p *
      (jac OpenPartialHomeomorph.univUnitBall (discMap v r θ p)) ^ 2 := by
    nlinarith
  exact pos_of_mul_pos_left h5 (sq_nonneg _)

/-- The discs with centres `v i`, radii `r i` and angles `θ i`, pairwise disjoint in the open unit
disc, as an embedding of `m` planes in the plane. -/
def framedDiscs {m : ℕ} (v : Fin m → Plane) (r θ : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (h : ∀ i, ‖v i‖ + r i ≤ 1) (hd : ∀ i j, i < j → r i + r j ≤ dist (v i) (v j)) :
    PlanesEmbedding m 1 where
  index _ := 0
  map i := discMap (v i) (r i) (θ i)
  smooth i := contDiff_discMap (hr i) (h i)
  injective i := injective_discMap (hr i) (h i)
  positive i := jac_discMap_pos (hr i) (h i)
  apart i j hij _ p q hpq := by
    have h1 := congrArg OpenPartialHomeomorph.univUnitBall hpq
    rw [univUnitBall_discMap (hr i) (h i), univUnitBall_discMap (hr j) (h j)] at h1
    have h2 : ∀ k p, dist (v k)
        (v k + r k • rot (θ k) (OpenPartialHomeomorph.univUnitBall p)) < r k := fun k p => by
      rw [dist_self_add_right, norm_smul, norm_rot, Real.norm_of_nonneg (hr k).le]
      exact mul_lt_of_lt_one_right (hr k) (mem_ball_zero_iff.1 (univUnitBall_mem p))
    refine (hd i j hij).not_gt ?_
    calc dist (v i) (v j) ≤ _ := dist_triangle_right _ _
          (v i + r i • rot (θ i) (OpenPartialHomeomorph.univUnitBall p))
      _ < r i + r j := add_lt_add (h2 i p) (h1 ▸ h2 j q)

/-- The rotation of the plane by the angle `θ` as a linear isometry. -/
theorem exists_isometry_eq_rot (θ : ℝ) : ∃ γ : Plane ≃ₗᵢ[ℝ] Plane,
    0 < LinearMap.det (γ.toLinearEquiv : Plane →ₗ[ℝ] Plane) ∧ ∀ p, γ p = rot θ p := by
  let L : Plane →ₗᵢ[ℝ] Plane := ⟨(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] : Plane →ₗ[ℝ] Plane), fun p => by
      have h := congrFun (rot_eq_toEuclideanCLM θ) p
      exact (congrArg norm h.symm).trans (norm_rot θ p)⟩
  have hL : ∀ p, L.toLinearIsometryEquiv rfl p = rot θ p := fun p =>
    (congrFun (rot_eq_toEuclideanCLM θ) p).symm
  refine ⟨L.toLinearIsometryEquiv rfl, ?_, hL⟩
  have h1 : ((L.toLinearIsometryEquiv rfl).toLinearEquiv : Plane →ₗ[ℝ] Plane) =
      (fderiv ℝ (rot θ) 0 : Plane →ₗ[ℝ] Plane) := by
    rw [rot_eq_toEuclideanCLM, ContinuousLinearMap.fderiv]
    rfl
  rw [h1, det_fderiv_rot]
  exact one_pos

/-- **Configurations of discs are round embeddings**, when the plane is identified with the open
unit disc by `x ↦ x / √(1 + ‖x‖²)`. -/
theorem isRound_framedDiscs {m : ℕ} (v : Fin m → Plane) (r θ : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (h : ∀ i, ‖v i‖ + r i ≤ 1) (hd : ∀ i j, i < j → r i + r j ≤ dist (v i) (v j)) :
    IsRound Homeomorph.unitBall (framedDiscs v r θ hr h hd) := fun i => by
  obtain ⟨γ, hγ, hγθ⟩ := exists_isometry_eq_rot (θ i)
  refine ⟨γ, r i, ⟨v i, mem_ball_zero_iff.2 (by linarith [h i, hr i])⟩, hγ, hr i, fun w => ?_⟩
  have h1 := univUnitBall_discMap (θ := θ i) (hr i) (h i) (Homeomorph.unitBall.symm w)
  rw [hγθ]
  refine h1.trans ?_
  congr 3
  exact congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply w)

end Published2.DiscEmbeddings
