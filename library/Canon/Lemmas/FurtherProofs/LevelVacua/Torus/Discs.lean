/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CappedCuts
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.HalfShift
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.InnerPoints

/-!
# Discs with marked points of the torus and of the sphere

The square `(a, b) × (0, 1)` is a disc of the torus and of the sphere.  A torus or a sphere with
marked points of its axis is the glueing of the surface with the centre for these points and of a
sphere.

## Main definitions and results

* `LevelVacua.squareChart`: the coordinates of the square.
* `LevelVacua.innerPair`: two points of the disc.
* `LevelVacua.exists_circleDisc`, `LevelVacua.exists_meridianDisc`: the discs.
* `LevelVacua.exists_circleTorusGlueing`, `LevelVacua.exists_meridianSphereGlueing`: the glueings.
* `LevelVacua.collapse_circleDisc`: the collapses onto the disc and onto the sphere commute.
-/

open Set Function Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

namespace LevelVacua

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The coordinates of the square `(a, b) × (0, 1)`, stretched by `L`. -/
def squareChart (a b L : ℝ) (x : E2) : E2 :=
  !₂[a + (b - a) * (1 / 2 + Real.arctan (2 * L * x 0) / Real.pi),
    1 / 2 - Real.arctan (L * x 1) / Real.pi]

/-- The coordinates reach the square only. -/
theorem squareChart_mem {a b : ℝ} (hab : a < b) (L : ℝ) (x : E2) :
    squareChart a b L x 0 ∈ Ioo a b ∧ squareChart a b L x 1 ∈ Ioo 0 1 := by
  have h : ∀ t, Real.arctan t / Real.pi ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := fun t => by
    rw [mem_Ioo, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t]
  obtain ⟨h₁, h₂⟩ := h (2 * L * x 0)
  obtain ⟨h₃, h₄⟩ := h (L * x 1)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [squareChart, Matrix.cons_val_zero, Matrix.cons_val_one]
  · nlinarith
  · nlinarith
  · linarith
  · linarith

/-- The coordinates are smooth. -/
theorem contDiff_squareChart (a b L : ℝ) : ContDiff ℝ ∞ (squareChart a b L) := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun x : E2 => x i := contDiff_euclidean.1 contDiff_id
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (contDiff_const.add
      (((contDiff_const.mul (h 0)).arctan).div_const _)))
  · exact contDiff_const.sub (((contDiff_const.mul (h 1)).arctan).div_const _)

/-- The differential of the coordinates keeps the first direction and turns the plane round. -/
theorem exists_mfderiv_squareChart {a b L : ℝ} (hab : a < b) (hL : 0 < L) (x : E2) :
    ∃ D : E2 ≃ₗ[ℝ] E2, (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (squareChart a b L) x v) ∧
      Module.Ray.map D (planeRay 0) = planeRay 0 ∧
      ∀ o : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)), Orientation.map _ D (-o) = o := by
  have hd := fun i => hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.1
    (((contDiff_squareChart a b L).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
      (s := univ)) i)
  have hπ := Real.pi_pos
  let p := (b - a) * (1 / (1 + (2 * L * x 0) ^ 2) * (2 * L) / Real.pi)
  let q := 1 / (1 + (L * x 1) ^ 2) * L / Real.pi
  have hp : 0 < p := mul_pos (sub_pos.2 hab) (by positivity)
  have hq : 0 < q := by positivity
  have g0 : HasDerivAt (fun t : ℝ => a + (b - a) * (1 / 2 + Real.arctan (2 * L * t) / Real.pi)) p
      (x 0) :=
    ((((((hasDerivAt_id (x 0)).const_mul (2 * L)).arctan.div_const Real.pi).const_add
      (1 / 2)).const_mul (b - a)).const_add a).congr_deriv (by simp [p])
  have g1 : HasDerivAt (fun t : ℝ => 1 / 2 - Real.arctan (L * t) / Real.pi) (-q) (x 1) :=
    ((((hasDerivAt_id (x 1)).const_mul L).arctan.div_const Real.pi).const_sub
      (1 / 2)).congr_deriv (by simp [q])
  have h0 := HasDerivAt.comp_hasFDerivAt (f := fun y : E2 => y 0) x g0
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have h1 := HasDerivAt.comp_hasFDerivAt (f := fun y : E2 => y 1) x g1
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hdet : p * -q - 0 * 0 < 0 := by nlinarith [mul_pos hp hq]
  have hD : ∀ v : E2, LinearEquiv.ofPlaneMatrix p 0 0 (-q) hdet.ne v =
      fderiv ℝ (squareChart a b L) x v := fun v => by
    rw [LinearEquiv.ofPlaneMatrix_apply]
    ext i
    fin_cases i
    · simpa using (DFunLike.congr_fun ((hd 0).unique h0) v).symm
    · simpa using (DFunLike.congr_fun ((hd 1).unique h1) v).symm
  rw [← mfderiv_eq_fderiv] at hD
  refine ⟨LinearEquiv.ofPlaneMatrix p 0 0 (-q) hdet.ne, hD, ?_, fun o => ?_⟩
  · have he : LinearEquiv.ofPlaneMatrix p 0 0 (-q) hdet.ne (polar 1 0) = p • polar 1 0 := by
      rw [LinearEquiv.ofPlaneMatrix_apply]
      ext i
      fin_cases i <;> simp [polar]
    refine (Module.Ray.map_apply _ _ _).trans ((ray_eq_iff _ _).2 ?_)
    rw [he]
    exact SameRay.sameRay_pos_smul_left _ hp
  · rw [Orientation.map_neg,
      (LinearEquiv.orientationMap_ofPlaneMatrix_eq_neg_iff _ _ _ _ hdet.ne o).2 hdet]
    exact neg_neg o

/-- The coordinates are local diffeomorphisms which turn the plane round. -/
theorem isLocalDiffeomorphAt_squareChart {a b L : ℝ} (hab : a < b) (hL : 0 < L) (x : E2) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (squareChart a b L) x ∧
      (-Orientation.euclidean 2).PreservesAt (Orientation.euclidean 2) (squareChart a b L) x := by
  obtain ⟨D, hD, -, hDo⟩ := exists_mfderiv_squareChart hab hL x
  exact ⟨isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => (contDiff_squareChart a b L).contMDiff y)
      ((funext hD : ⇑D = _) ▸ D.bijective),
    D, hD, (Orientation.reindex_finCongr_self _ _).trans (hDo _)⟩

/-- The coordinates are injective. -/
theorem injective_squareChart {a b L : ℝ} (hab : a < b) (hL : 0 < L) :
    Injective (squareChart a b L) := fun x y h => by
  have h0 := congrArg (fun z : E2 => z 0) h
  have h1 := congrArg (fun z : E2 => z 1) h
  simp only [squareChart, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have e0 := Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 (add_left_cancel
    (mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel h0))))
  have e1 := Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 (sub_right_injective h1))
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (by positivity) e0
  · exact mul_left_cancel₀ hL.ne' e1

/-- The centre of the square. -/
theorem squareChart_zero (a b L : ℝ) : squareChart a b L 0 = !₂[(a + b) / 2, 1 / 2] := by
  ext i
  fin_cases i
  · simp [squareChart]
    ring
  · simp [squareChart]

/-- The axis of the square. -/
theorem squareChart_of_mem_axis (a b L : ℝ) {x : E2} (hx : x 1 = 0) :
    squareChart a b L x = !₂[squareChart a b L x 0, 1 / 2] := by
  ext i
  fin_cases i
  · rfl
  · simp [squareChart, hx]

/-- Off the seam, the torus and the sphere have the same coordinates. -/
theorem collapse_proj_of_mem_Ioo {z : E2} (hz : z 0 ∈ Ioo 0 1) :
    FlatTorus.proj z ∉ range seam ∧ collapse (FlatTorus.proj z) = sphPt z := by
  refine ⟨fun h => ?_, (collapse_comp_proj_eventuallyEq hz.1 hz.2).eq_of_nhds⟩
  rw [range_seam] at h
  have h0 : FlatTorus.lift (FlatTorus.proj z) 0 = 0 := h
  rw [lift_proj_apply, Int.fract_eq_self.2 ⟨hz.1.le, hz.2⟩] at h0
  exact hz.1.ne' h0

/-- The two points of the disc, over `(3 a + b) / 4` and `(a + 3 b) / 4` when `L = 1`. -/
def innerPair : Finset E2 := by
  classical exact {!₂[-1 / 2, 0], !₂[1 / 2, 0]}

/-- The points of the pair. -/
theorem mem_innerPair {x : E2} : x ∈ innerPair ↔ x = !₂[-1 / 2, 0] ∨ x = !₂[1 / 2, 0] := by
  classical exact Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton)

/-- The pair lies in the disc, on its axis. -/
theorem norm_lt_of_mem_innerPair {x : E2} (hx : x ∈ innerPair) : ‖x‖ < 1 ∧ x 1 = 0 := by
  rcases mem_innerPair.1 hx with rfl | rfl <;> refine ⟨?_, rfl⟩ <;>
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two] <;> norm_num

/-- The three points of the sphere which caps the disc. -/
theorem exists_numbering_innerPair (κ : CapModel) :
    ∃ e : Fin 3 ≃ (κ.sphere innerPair).points, e 0 = κ.point innerPair ∧
      (e 1).1 = κ.opening !₂[-1 / 2, 0] ∧ (e 2).1 = κ.opening !₂[1 / 2, 0] := by
  have h : ∀ x ∈ innerPair, x ∈ ball (0 : E2) 1 := fun x hx =>
    mem_ball_zero_iff.2 (norm_lt_of_mem_innerPair hx).1
  have m₁ : (!₂[-1 / 2, 0] : E2) ∈ innerPair := mem_innerPair.2 (Or.inl rfl)
  have m₂ : (!₂[1 / 2, 0] : E2) ∈ innerPair := mem_innerPair.2 (Or.inr rfl)
  have h₁ : κ.opening !₂[-1 / 2, 0] ≠ standardPoint 1 0 := κ.bijOn_opening.mapsTo (h _ m₁)
  have h₂ : κ.opening !₂[1 / 2, 0] ≠ standardPoint 1 0 := κ.bijOn_opening.mapsTo (h _ m₂)
  have h₁₂ : κ.opening !₂[-1 / 2, 0] ≠ κ.opening !₂[1 / 2, 0] := fun he => by
    have := congrArg (fun x : E2 => x 0) (κ.bijOn_opening.injOn (h _ m₁) (h _ m₂) he)
    norm_num at this
  let f : Fin 3 → (κ.sphere innerPair).points :=
    ![κ.point innerPair, ⟨_, κ.mem_points_sphere.2 (Or.inr ⟨_, m₁, rfl⟩)⟩,
      ⟨_, κ.mem_points_sphere.2 (Or.inr ⟨_, m₂, rfl⟩)⟩]
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => ?_, fun ⟨y, hy⟩ => ?_⟩, rfl, rfl, rfl⟩
  · have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    exacts [rfl, (h₁ hij'.symm).elim, (h₂ hij'.symm).elim, (h₁ hij').elim, rfl, (h₁₂ hij').elim,
      (h₂ hij').elim, (h₁₂ hij'.symm).elim, rfl]
  · rcases κ.mem_points_sphere.1 hy with rfl | ⟨x, hx, rfl⟩
    · exact ⟨0, rfl⟩
    · rcases mem_innerPair.1 hx with rfl | rfl
      exacts [⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The two inner points lie over `(3 a + b) / 4` and `(a + 3 b) / 4`. -/
theorem image_innerPair (a b : ℝ) :
    innerPair.image (fun x => squareChart a b 1 x 0) = {(3 * a + b) / 4, (a + 3 * b) / 4} := by
  have h₁ : squareChart a b 1 !₂[-1 / 2, 0] 0 = (3 * a + b) / 4 := by
    have : 2 * 1 * (-1 / 2 : ℝ) = -1 := by norm_num
    simp only [squareChart, Matrix.cons_val_zero, this, Real.arctan_neg, Real.arctan_one]
    field_simp
    ring
  have h₂ : squareChart a b 1 !₂[1 / 2, 0] 0 = (a + 3 * b) / 4 := by
    have : 2 * 1 * (1 / 2 : ℝ) = 1 := by norm_num
    simp only [squareChart, Matrix.cons_val_zero, this, Real.arctan_one]
    field_simp
    ring
  ext t
  rw [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, ← h₁, ← h₂]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_innerPair.1 hx with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨_, mem_innerPair.2 (Or.inl rfl), rfl⟩, ⟨_, mem_innerPair.2 (Or.inr rfl), rfl⟩]

/-- The disc of the torus. -/
theorem exists_circleDisc {L : ℝ} (hL : 0 < L) :
    ∃ φ : CapChart (circleTorus ∅), ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x) := by
  refine ⟨{
    toFun := fun x => FlatTorus.proj (squareChart 0 1 L x)
    isLocalDiffeomorphAt := fun x _ => (isLocalDiffeomorphAt_squareChart one_pos hL x).1.comp
      (𝓡 2) _ (FlatTorus.isLocalDiffeomorph_proj ∞ _)
    injOn := fun x _ y _ h => ?_
    preservesAt := fun x _ => (FlatTorus.preserves_proj 2 _).comp
      (isLocalDiffeomorphAt_squareChart one_pos hL x).2
      ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      ((isLocalDiffeomorphAt_squareChart one_pos hL x).1.mdifferentiableAt (by simp))
    notMem_points := fun x _ h => ?_ }, fun x => rfl⟩
  · refine injective_squareChart one_pos hL ?_
    have hf : ∀ z i, Int.fract (squareChart 0 1 L z i) = squareChart 0 1 L z i := fun z i => by
      obtain ⟨h0, h1⟩ := squareChart_mem one_pos L z
      fin_cases i
      exacts [Int.fract_eq_self.2 ⟨h0.1.le, h0.2⟩, Int.fract_eq_self.2 ⟨h1.1.le, h1.2⟩]
    ext i
    rw [← hf x, ← hf y, ← lift_proj_apply, ← lift_proj_apply]
    exact congrArg (fun y => FlatTorus.lift y i) h
  · exact Finset.notMem_empty _ h

/-- The torus with points in the disc is the glueing of the torus with one point and a sphere. -/
theorem exists_circleTorusGlueing (κ : CapModel) {L : ℝ} (hL : 0 < L) {φ : CapChart (circleTorus ∅)}
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x)) {P : Finset E2} {M : Finset ℝ}
    (hP : ∀ x ∈ P, ‖x‖ < 1 ∧ x 1 = 0) (hM : M = P.image fun x => squareChart 0 1 L x 0)
    {p : (circleTorus {1 / 2}).points} :
    ∃ (c : _) (G : ((circleTorus {1 / 2}).union (κ.sphere P)).Glueing (sumInl _ _ p)
        (sumInr _ _ (κ.point P)) c (circleTorus M)),
      G.collapse = φ.collapse κ ∧ range G.seam = φ.toFun '' Metric.sphere 0 1 := by
  have h0 : φ.toFun 0 = FlatTorus.proj !₂[1 / 2, 1 / 2] :=
    (hφ 0).trans (congrArg FlatTorus.proj ((squareChart_zero 0 1 L).trans (by norm_num)))
  have hB : ∀ y, y ∈ (circleTorus {1 / 2}).points ↔ y = φ.toFun 0 := fun y => by
    refine mem_points_circleTorus.trans ⟨?_, fun h => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_singleton.1 ht]
      exact h0.symm
    · exact h0.symm.trans h.symm
  have hE : ∀ y, y ∉ (circleTorus ∅).points := fun y h => by
    obtain ⟨t, ht, -⟩ := mem_points_circleTorus.1 h
    exact Finset.notMem_empty t ht
  refine φ.exists_glueing_withPoints κ (P := P) (fun x hx => (hP x hx).1) (r := fun _ => planeRay 0)
    (fun y => rfl) (fun x _ => ?_) (B := (circleTorus {1 / 2}).points) (Y := (circleTorus M).points)
    (fun y => (hB y).trans (or_iff_left (hE y)).symm) (fun y => ?_) p ((hB _).1 p.2)
  · obtain ⟨D, hD, hDr, -⟩ := exists_mfderiv_squareChart one_pos hL x
    refine ⟨D, fun v => ?_, hDr⟩
    rw [show φ.toFun = FlatTorus.proj ∘ squareChart 0 1 L from funext hφ]
    refine Eq.trans ?_ (mfderiv_comp_apply x
      ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      ((isLocalDiffeomorphAt_squareChart one_pos hL x).1.mdifferentiableAt (by simp)) v).symm
    rw [FlatTorus.mfderiv_proj]
    exact hD v
  · refine Iff.trans ?_ (or_iff_left (hE y)).symm
    refine mem_points_circleTorus.trans ?_
    subst hM
    have h : ∀ x ∈ P, φ.toFun x = FlatTorus.proj !₂[squareChart 0 1 L x 0, 1 / 2] := fun x hx =>
      (hφ x).trans (congrArg FlatTorus.proj (squareChart_of_mem_axis 0 1 L (hP x hx).2))
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨x, hx, h x hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, Finset.mem_image_of_mem _ hx, (h x hx).symm⟩

/-- The marked points of the sphere. -/
theorem mem_points_meridianSphere {M : Finset ℝ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    y ∈ (meridianSphere M).points ↔ (y = north ∨ y = south) ∨ ∃ t ∈ M, sphPt !₂[t, 1 / 2] = y := by
  classical exact (mem_points_markedPoleSphere 0 _ _).trans (or_congr mem_poles Finset.mem_image)

/-- Spherical coordinates are local diffeomorphisms off the poles. -/
theorem isLocalDiffeomorphAt_sphPt {z : E2} (hz : z 0 ∈ Ioo 0 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ sphPt z := by
  obtain ⟨A, hA, -⟩ := preservesAt_sphPt hz.1 hz.2
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => contMDiff_sphPt y) ((funext hA : ⇑A = _) ▸ A.bijective)

/-- Discs of the sphere. -/
theorem exists_meridianDisc {M : Finset ℝ} {a b L : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hL : 0 < L) (hM : ∀ t ∈ M, 0 ≤ t ∧ t ≤ 1 ∧ t ∉ Ioo a b) :
    ∃ φ : CapChart (meridianSphere M), ∀ x, φ.toFun x = sphPt (squareChart a b L x) := by
  have hz : ∀ x, squareChart a b L x 0 ∈ Ioo 0 1 := fun x =>
    Ioo_subset_Ioo ha hb (squareChart_mem hab L x).1
  refine ⟨{
    toFun := fun x => sphPt (squareChart a b L x)
    isLocalDiffeomorphAt := fun x _ => (isLocalDiffeomorphAt_squareChart hab hL x).1.comp
      (𝓡 2) _ (isLocalDiffeomorphAt_sphPt (hz x))
    injOn := fun x _ y _ h => ?_
    preservesAt := fun x _ => (preservesAt_sphPt (hz x).1 (hz x).2).comp
      (isLocalDiffeomorphAt_squareChart hab hL x).2
      ((isLocalDiffeomorphAt_sphPt (hz x)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_squareChart hab hL x).1.mdifferentiableAt (by simp))
    notMem_points := fun x _ h => ?_ }, fun x => rfl⟩
  · obtain ⟨h0, n, hn⟩ := eq_of_sphPt_eq (hz x).1 (hz x).2 (hz y).1 (hz y).2 h
    obtain ⟨hx₀, hx₁⟩ := (squareChart_mem hab L x).2
    obtain ⟨hy₀, hy₁⟩ := (squareChart_mem hab L y).2
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast abs_lt.2 ⟨show (-1 : ℝ) < n by linarith, show (n : ℝ) < 1 by linarith⟩)
    refine injective_squareChart hab hL ?_
    ext i
    fin_cases i
    · exact h0.symm
    · exact (sub_eq_zero.1 (hn.trans Int.cast_zero)).symm
  · rcases mem_points_meridianSphere.1 h with (h | h) | ⟨t, ht, h⟩
    · exact sphPt_ne_north (hz x).1 (hz x).2 h
    · exact sphPt_ne_south (hz x).1 (hz x).2 h
    · obtain ⟨h0, h1, ht'⟩ := hM t ht
      rcases h0.eq_or_lt with rfl | h0
      · exact sphPt_ne_north (hz x).1 (hz x).2 (h.symm.trans (sphPt_of_fst_eq_zero rfl))
      rcases h1.eq_or_lt with rfl | h1
      · exact sphPt_ne_south (hz x).1 (hz x).2 (h.symm.trans (sphPt_of_fst_eq_one rfl))
      · have he : squareChart a b L x 0 = t := (eq_of_sphPt_eq h0 h1 (hz x).1 (hz x).2 h).1
        exact ht' (he ▸ (squareChart_mem hab L x).1)

/-- The differential of a map of the torus, read in the plane. -/
private theorem eq_mfderiv_of_comp_proj
    {f : FlatTorus 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {g : E2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {z : E2}
    (h : f ∘ FlatTorus.proj =ᶠ[nhds z] g) (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f (FlatTorus.proj z))
    {A : E2 ≃ₗ[ℝ] E2} (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) g z v) (v : E2) :
    A v = mfderiv (𝓡 2) (𝓡 2) f (FlatTorus.proj z) v := by
  have hc := mfderiv_comp_apply z hf
    ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero) v
  rw [FlatTorus.mfderiv_proj, h.mfderiv_eq] at hc
  exact (hA v).trans hc

/-- The direction of growing colatitude in spherical coordinates. -/
theorem meridianRay_sphPt {z : E2} (hz : z 0 ∈ Ioo 0 1) {A : E2 ≃ₗ[ℝ] E2}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) sphPt z v) :
    meridianRay (sphPt z) = Module.Ray.map A (planeRay 0) := by
  obtain ⟨hoff, hcol⟩ := collapse_proj_of_mem_Ioo hz
  have hinv : invFunOn collapse (range seam)ᶜ (sphPt z) = FlatTorus.proj z := by
    rw [← hcol]
    exact bijOn_collapse_compl_range_seam.injOn.leftInvOn_invFunOn hoff
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) collapse (FlatTorus.proj z) :=
    (contMDiffAt_collapse (by rwa [range_seam] at hoff)).mdifferentiableAt (by simp)
  rw [meridianRay, hinv, show collapseFrame (FlatTorus.proj z) = A from LinearEquiv.ext fun v =>
    (collapseFrame_apply hoff v).trans
      (eq_mfderiv_of_comp_proj (collapse_comp_proj_eventuallyEq hz.1 hz.2) hd hA v).symm]

/-- The directions of the marked spheres, at all points. -/
def poleRay (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  (markedPoleSphere 0 {y} meridianRay).ray
    ⟨y, (mem_points_markedPoleSphere _ _ _).2 (Or.inr (Finset.mem_singleton_self y))⟩

/-- The sphere with points in a disc is the glueing of the sphere with its centre and a sphere. -/
theorem exists_meridianSphereGlueing (κ : CapModel) {M M₁ M₂ : Finset ℝ} {a b L : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hL : 0 < L) {φ : CapChart (meridianSphere M)}
    (hφ : ∀ x, φ.toFun x = sphPt (squareChart a b L x)) {P : Finset E2}
    (hP : ∀ x ∈ P, ‖x‖ < 1 ∧ x 1 = 0) (h₁ : M₁ = insert ((a + b) / 2) M)
    (h₂ : M₂ = M ∪ P.image fun x => squareChart a b L x 0)
    {p : (meridianSphere M₁).points} (hp : p.1 = sphPt !₂[(a + b) / 2, 1 / 2]) :
    ∃ (c : _) (G : ((meridianSphere M₁).union (κ.sphere P)).Glueing (sumInl _ _ p)
        (sumInr _ _ (κ.point P)) c (meridianSphere M₂)),
      G.collapse = φ.collapse κ ∧ range G.seam = φ.toFun '' Metric.sphere 0 1 := by
  have hz : ∀ x, squareChart a b L x 0 ∈ Ioo 0 1 := fun x =>
    Ioo_subset_Ioo ha hb (squareChart_mem hab L x).1
  have h0 : φ.toFun 0 = sphPt !₂[(a + b) / 2, 1 / 2] :=
    (hφ 0).trans (congrArg sphPt (squareChart_zero a b L))
  have hB : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      y ∈ (meridianSphere M₁).points ↔ y = φ.toFun 0 ∨ y ∈ (meridianSphere M).points := fun y => by
    subst h₁
    refine mem_points_meridianSphere.trans (Iff.trans ?_
      (or_congr (Iff.of_eq (congrArg (y = ·) h0.symm)) mem_points_meridianSphere.symm))
    rw [Finset.exists_mem_insert, or_left_comm, eq_comm]
  have hY : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, y ∈ (meridianSphere M₂).points ↔
      (∃ x ∈ P, φ.toFun x = y) ∨ y ∈ (meridianSphere M).points := fun y => by
    subst h₂
    have h : ∀ x ∈ P, φ.toFun x = sphPt !₂[squareChart a b L x 0, 1 / 2] := fun x hx =>
      (hφ x).trans (congrArg sphPt (squareChart_of_mem_axis a b L (hP x hx).2))
    refine mem_points_meridianSphere.trans (Iff.trans ?_
      (or_congr Iff.rfl mem_points_meridianSphere.symm))
    constructor
    · rintro (hy | ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inl hy)
      · rcases Finset.mem_union.1 ht with ht | ht
        · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
          exact Or.inl ⟨x, hx, h x hx⟩
    · rintro (⟨x, hx, rfl⟩ | hy | ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx), (h x hx).symm⟩
      · exact Or.inl hy
      · exact Or.inr ⟨t, Finset.mem_union_left _ ht, rfl⟩
  refine φ.exists_glueing_withPoints κ (P := P) (fun x hx => (hP x hx).1) (r := poleRay)
    (fun y => rfl) (fun x _ => ?_) (B := (meridianSphere M₁).points)
    (Y := (meridianSphere M₂).points) hB hY p (hp.trans h0.symm)
  · obtain ⟨D, hD, hDr, -⟩ := exists_mfderiv_squareChart hab hL x
    obtain ⟨A, hA, -⟩ := preservesAt_sphPt (hz x).1 (hz x).2
    refine ⟨D.trans A, fun v => ?_, ?_⟩
    · rw [show φ.toFun = sphPt ∘ squareChart a b L from funext hφ]
      refine Eq.trans ?_ (mfderiv_comp_apply x (contMDiff_sphPt.mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_squareChart hab hL x).1.mdifferentiableAt (by simp)) v).symm
      exact (hA _).trans (congrArg _ (hD v))
    · have hr : poleRay (sphPt (squareChart a b L x)) = Module.Ray.map A (planeRay 0) :=
        (ray_markedPoleSphere_of_notMem_poles _ _ _ _ fun h => (mem_poles.1 h).elim
          (sphPt_ne_north (hz x).1 (hz x).2) (sphPt_ne_south (hz x).1 (hz x).2)).trans
            (meridianRay_sphPt (hz x) hA)
      refine Eq.trans ?_ ((congrArg (Module.Ray.map A) hDr).trans
        (hr.symm.trans (congrArg poleRay (hφ x)).symm))
      induction planeRay 0 using Module.Ray.ind with
      | h v hv => rfl

/-- The collapses onto the capped disc and onto the sphere commute. -/
theorem collapse_circleDisc (κ : CapModel) {L : ℝ} {φ : CapChart (circleTorus ∅)}
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x)) {ψ : CapChart (meridianSphere ∅)}
    (hψ : ∀ x, ψ.toFun x = sphPt (squareChart 0 1 L x)) {y : FlatTorus 2} (hy : y ∉ range seam) :
    ψ.collapse κ (collapse y) = Sum.map collapse id (φ.collapse κ y) := by
  have h : ∀ x, FlatTorus.proj (squareChart 0 1 L x) ∉ range seam ∧
      collapse (FlatTorus.proj (squareChart 0 1 L x)) = sphPt (squareChart 0 1 L x) := fun x =>
    collapse_proj_of_mem_Ioo (squareChart_mem one_pos L x).1
  refine φ.collapse_carry κ (ψ := ψ) (g := collapse) (funext fun x => ?_) ?_
    bijOn_collapse_compl_range_seam.injOn hy
  · exact (hψ x).trans ((congrArg collapse (hφ x)).trans (h x).2).symm
  · rintro _ ⟨x, -, rfl⟩
    exact (hφ x).symm ▸ (h x).1

end LevelVacua

end
