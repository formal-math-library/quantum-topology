/-
Maps of the half-space of dimension four given by maps of space.
-/
import Canon.Lemmas.Manifold.BoundaryLine
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Front

/-!
# The half-space behind the front face

The points of the half-space `ℝ⁴₊` are pairs of a depth `w ≥ 0`, the first coordinate, and a point
of space, the other three.  A map `ψ` of space gives the map `ψ × id` of the half-space, whose
Jacobian determinant is that of `ψ`, and the inversion in the unit sphere of `ℝ⁴` preserves the
half-space and is the inversion of space on its boundary.

## Main definitions

* `FurtherNotions.RelativeHandlebody.behind p w`: the point at the depth `|w|` behind `p`.
* `FurtherNotions.RelativeHandlebody.face x`: the projection to the boundary.
* `FurtherNotions.RelativeHandlebody.thicken ψ`: the map `ψ × id`.
* `FurtherNotions.RelativeHandlebody.halfInvert`: the inversion.

## Main results

* `FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace`: smoothness of maps into a half-space is
  smoothness in `ℝⁿ`.
* `FurtherNotions.RelativeHandlebody.contMDiffAt_of_ambient`,
  `FurtherNotions.RelativeHandlebody.preservesAt_of_ambient`: maps of a half-space that are given by
  maps of `ℝⁿ`.
-/

open Set Function Metric Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Maps of half-spaces -/

section Domain

variable {n : ℕ} [NeZero n]

/-- The inclusion of the half-space in Euclidean space is smooth. -/
theorem contMDiff_val_halfSpace {k : WithTop ℕ∞} :
    ContMDiff (𝓡∂ n) (𝓡 n) k fun x : EuclideanHalfSpace n => x.1 :=
  (𝓡∂ n).contMDiff

/-- The half-space of `ℝⁿ` is a smooth domain. -/
theorem isSmoothDomain_halfSpace :
    Manifold.IsSmoothDomain (𝓡∂ n) fun x : EuclideanHalfSpace n => x.1 where
  injective := Subtype.val_injective
  contMDiff := contMDiff_val_halfSpace
  lift J X _ _ f x hf := by
    refine contMDiffAt_iff_target.2 ⟨IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
    simpa [chartAt_self_eq] using hf

/-- The differential of the inclusion of the half-space is the identity. -/
theorem mfderiv_val_halfSpace (x : EuclideanHalfSpace n) :
    mfderiv (𝓡∂ n) (𝓡 n) (fun x : EuclideanHalfSpace n => x.1) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [((contMDiff_val_halfSpace (k := 1) x).mdifferentiableAt one_ne_zero).mfderiv]
  have hx : extChartAt (𝓡∂ n) x x ∈ range (𝓡∂ n) := mem_range_self _
  refine (fderivWithin_congr (f := id) (fun y hy => ?_) ?_).trans
    (fderivWithin_id ((𝓡∂ n).uniqueDiffOn _ hx))
  · simpa [chartAt_self_eq] using (𝓡∂ n).right_inv hy
  · simpa [chartAt_self_eq] using congrArg Subtype.val ((𝓡∂ n).left_inv x)

variable {f : EuclideanHalfSpace n → EuclideanHalfSpace n}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanHalfSpace n}

/-- A map of the half-space is smooth at a point near which it is given by a smooth map of `ℝⁿ`. -/
theorem contMDiffAt_of_ambient (hF : ContDiffAt ℝ ∞ F x.1) (h : ∀ᶠ z in 𝓝 x, (f z).1 = F z.1) :
    ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ f x :=
  isSmoothDomain_halfSpace.lift _ f x
    ((hF.contMDiffAt.comp x (contMDiff_val_halfSpace x)).congr_of_eventuallyEq h)

/-- Such a map preserves orientation when the Jacobian determinant is positive. -/
theorem preservesAt_of_ambient (hF : ContDiffAt ℝ ∞ F x.1) (h : ∀ᶠ z in 𝓝 x, (f z).1 = F z.1)
    (hdet : 0 < (fderiv ℝ F x.1).det) (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    (Manifold.Orientation.ofModel (𝓡∂ n) o).PreservesAt (Manifold.Orientation.ofModel (𝓡∂ n) o)
      f x := by
  have key : ∀ y : EuclideanHalfSpace n, (Manifold.Orientation.ofModel (𝓡∂ n) o).PreservesAt
      (Manifold.Orientation.ofModel (𝓡 n) o) (fun x : EuclideanHalfSpace n => x.1) y := by
    intro y
    refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
    · rw [mfderiv_val_halfSpace]
      rfl
    · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
        (Manifold.Orientation.map_refl_apply _)
  have hval : MDifferentiableAt (𝓡∂ n) (𝓡 n) (fun x : EuclideanHalfSpace n => x.1) x :=
    (contMDiff_val_halfSpace (k := 1) x).mdifferentiableAt one_ne_zero
  refine Manifold.Orientation.PreservesAt.of_comp_left (key (f x)) ?_
    ((contMDiff_val_halfSpace (k := 1) _).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_of_ambient hF h).mdifferentiableAt (by simp))
  exact (Manifold.Orientation.PreservesAt.ofModel_comp o (key x) hdet
    (hF.differentiableAt (by simp)) hval).congr_of_eventuallyEq (h.mono fun _ hz => hz.symm)

end Domain

/-! ### Coordinates of the half-space of dimension four -/

/-- The first coordinate and the other three. -/
def split : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0, !₂[y 1, y 2, y 3])
      map_add' := fun y z => by
        ext i
        · rfl
        · fin_cases i <;> rfl
      map_smul' := fun c y => by
        ext i
        · rfl
        · fin_cases i <;> rfl
      invFun := fun q => !₂[q.1, q.2 0, q.2 1, q.2 2]
      left_inv := fun y => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun q => by
        ext i
        · rfl
        · fin_cases i <;> rfl }

/-- The square of the norm is the sum of the squares of the norms of the two parts. -/
theorem norm_sq_eq_split (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = (split y).1 ^ 2 + ‖(split y).2‖ ^ 2 := by
  simp [split, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

/-- The projection of the half-space to its boundary. -/
def face (x : EuclideanHalfSpace 4) : Space :=
  (split x.1).2

/-- The point of the half-space at the depth `|w|` behind the boundary point `p`. -/
def behind (p : Space) (w : ℝ) : EuclideanHalfSpace 4 :=
  ⟨split.symm (|w|, p), abs_nonneg w⟩

/-- The projection to the boundary of the point behind `p` is `p`. -/
@[simp] theorem face_behind (p : Space) (w : ℝ) : face (behind p w) = p := by
  simp [face, behind]

/-- The point behind `p` has the depth `|w|`. -/
@[simp] theorem behind_apply_zero (p : Space) (w : ℝ) : (behind p w).1 0 = |w| :=
  rfl

/-- A point of the half-space lies behind its projection at its depth. -/
@[simp] theorem behind_face (x : EuclideanHalfSpace 4) : behind (face x) (x.1 0) = x := by
  refine Subtype.ext (split.injective ?_)
  rw [behind, split.apply_symm_apply, abs_of_nonneg x.2]
  rfl

/-- The points of the half-space are determined by their depth and their projection. -/
theorem ext_face {x y : EuclideanHalfSpace 4} (h : face x = face y) (h0 : x.1 0 = y.1 0) :
    x = y := by
  rw [← behind_face x, h, h0, behind_face]

/-- The square of the norm of the point behind `p`. -/
theorem norm_behind_sq (p : Space) (w : ℝ) : ‖(behind p w).1‖ ^ 2 = w ^ 2 + ‖p‖ ^ 2 := by
  rw [norm_sq_eq_split, behind, split.apply_symm_apply, sq_abs]

/-- At the depth `0` the point behind `p` has the norm of `p`. -/
theorem norm_behind_zero (p : Space) : ‖(behind p 0).1‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_behind_sq]
  ring

/-- The projection to the boundary does not increase the norm. -/
theorem norm_face_le (x : EuclideanHalfSpace 4) : ‖face x‖ ≤ ‖x.1‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_split x.1]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The map `ψ × id` of the half-space. -/
def thicken (ψ : Space → Space) (x : EuclideanHalfSpace 4) : EuclideanHalfSpace 4 :=
  behind (ψ (face x)) (x.1 0)

/-- The map `ψ × id` acts on the projection to the boundary by `ψ`. -/
@[simp] theorem face_thicken (ψ : Space → Space) (x : EuclideanHalfSpace 4) :
    face (thicken ψ x) = ψ (face x) :=
  face_behind _ _

/-- The map `ψ × id` preserves the depth. -/
@[simp] theorem thicken_apply_zero (ψ : Space → Space) (x : EuclideanHalfSpace 4) :
    (thicken ψ x).1 0 = x.1 0 :=
  abs_of_nonneg x.2

/-- The map of `ℝ⁴` that gives `thicken ψ`. -/
def thickenAmbient (ψ : Space → Space) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  split.symm ((split y).1, ψ (split y).2)

/-- On the half-space the map of `ℝ⁴` is `ψ × id`. -/
theorem val_thicken (ψ : Space → Space) (x : EuclideanHalfSpace 4) :
    (thicken ψ x).1 = thickenAmbient ψ x.1 :=
  congrArg (fun w => split.symm (w, ψ (face x))) (abs_of_nonneg x.2)

/-- The map of `ℝ⁴` is smooth where `ψ` is. -/
theorem contDiffAt_thickenAmbient {ψ : Space → Space} {y : EuclideanSpace ℝ (Fin 4)}
    (h : ContDiffAt ℝ ∞ ψ (split y).2) : ContDiffAt ℝ ∞ (thickenAmbient ψ) y :=
  split.symm.contDiff.contDiffAt.comp y ((contDiff_fst.comp split.contDiff).contDiffAt.prodMk
    (h.comp y (contDiff_snd.comp split.contDiff).contDiffAt))

/-- The Jacobian determinant of `ψ × id` is that of `ψ`. -/
theorem det_fderiv_thickenAmbient {ψ : Space → Space} {y : EuclideanSpace ℝ (Fin 4)}
    (h : DifferentiableAt ℝ ψ (split y).2) :
    (fderiv ℝ (thickenAmbient ψ) y).det = (fderiv ℝ ψ (split y).2).det := by
  have h1 : HasFDerivAt (fun q : ℝ × Space => (q.1, ψ q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ (split y).2)) (split y) :=
    (hasFDerivAt_id _).prodMap _ h.hasFDerivAt
  have h2 := split.symm.hasFDerivAt.comp y (h1.comp y split.hasFDerivAt)
  have h3 : fderiv ℝ (thickenAmbient ψ) y = _ := h2.fderiv
  rw [h3]
  have h4 := LinearMap.det_conj
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (fderiv ℝ ψ (split y).2 : Space →ₗ[ℝ] Space))
    split.symm.toLinearEquiv
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul] at h4
  exact h4

/-! ### The inversion of the half-space -/

/-- The Jacobian determinant of the inversion in the unit sphere is negative. -/
theorem det_fderiv_inversion_neg {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) :
    (fderiv ℝ (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1) y).det < 0 := by
  have hc : (0 : ℝ) < (1 / dist y 0) ^ 2 := by
    have := dist_pos.2 hy
    positivity
  rw [(EuclideanGeometry.hasFDerivAt_inversion hy).fderiv]
  change LinearMap.det ((1 / dist y 0) ^ 2 • ((ℝ ∙ (y - 0))ᗮ.reflection).toLinearMap) < 0
  rw [LinearMap.det_smul, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simpa using hy)]
  have := pow_pos hc (finrank ℝ (EuclideanSpace ℝ (Fin 4)))
  linarith

/-- The inversion of the half-space in the unit sphere. -/
def halfInvert (x : EuclideanHalfSpace 4) : EuclideanHalfSpace 4 :=
  ⟨EuclideanGeometry.inversion 0 1 x.1, by
    simpa [EuclideanGeometry.inversion] using mul_nonneg (inv_nonneg.2 (sq_nonneg _)) x.2⟩

/-- The inversion inverts the norm. -/
theorem norm_halfInvert (x : EuclideanHalfSpace 4) : ‖(halfInvert x).1‖ = ‖x.1‖⁻¹ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 4)) x.1 1
  simpa [halfInvert] using h

/-- The inversion is its own inverse. -/
@[simp] theorem halfInvert_halfInvert (x : EuclideanHalfSpace 4) : halfInvert (halfInvert x) = x :=
  Subtype.ext (EuclideanGeometry.inversion_inversion 0 one_ne_zero x.1)

/-- The inversion divides a point by the square of its norm. -/
theorem val_halfInvert (x : EuclideanHalfSpace 4) : (halfInvert x).1 = (‖x.1‖ ^ 2)⁻¹ • x.1 := by
  simp [halfInvert, EuclideanGeometry.inversion, dist_eq_norm]

/-- The inversion divides the projection to the boundary by the square of the norm of the point. -/
theorem face_halfInvert (x : EuclideanHalfSpace 4) :
    face (halfInvert x) = (‖x.1‖ ^ 2)⁻¹ • face x := by
  rw [face, val_halfInvert, map_smul]
  rfl

/-- On the boundary of the half-space the inversion is that of space. -/
theorem halfInvert_behind_zero (v : Space) : halfInvert (behind v 0) = behind (invert v) 0 := by
  refine ext_face ?_ ?_
  · rw [face_halfInvert, face_behind, face_behind, norm_behind_zero]
    simp [invert, EuclideanGeometry.inversion, dist_eq_norm]
  · rw [val_halfInvert]
    simp

end FurtherNotions.RelativeHandlebody

end
