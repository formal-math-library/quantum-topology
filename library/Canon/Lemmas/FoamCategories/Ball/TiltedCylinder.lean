/-
The cylinder over a link, turned more the higher it is, as a morphism of linked balls.
-/
import Canon.Lemmas.FoamCategories.Ball.CollarMap
import Canon.Lemmas.FoamCategories.Ball.PlaneTurn
import Canon.Lemmas.FoamCategories.Ball.RadialCylinder
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.Knot.Cobordism.Charts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The tilted cylinder

The radial annuli over a link, followed by the turn of the plane of the coordinates `0` and `2` by
an angle that grows with the radius, are a morphism of the unit ball with the link to the unit
ball with the turned link.  It is the track of the turned link placed in the shell, and it is not
symmetric in the height.

## Main definitions and results

* `FoamCat.BallCobordism.tilted K`: the morphism.
* `FoamCat.BallCobordism.stereoInv_mem_tilted_iff`: at each height it is the turned link.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat

namespace UnitBall

open PlaneTurn

/-- The tilt, on the space: the turn by the angle of the square of the radius. -/
def tiltSpace (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  turn (m := 1) (σ * angleSq (‖x‖ ^ 2)) x

/-- The tilt of the ball. -/
def tiltFun (σ : ℝ) (x : Pt) : Pt := retract (tiltSpace σ (val x))

/-- Its value. -/
theorem coe_tiltFun (σ : ℝ) (x : Pt) :
    (tiltFun σ x : EuclideanSpace ℝ (Fin 4)) = turn (m := 1) (σ * angleSq (‖val x‖ ^ 2)) (val x) :=
  coe_retract (by rw [tiltSpace, norm_turn]; exact norm_val_le x)

/-- It is smooth. -/
theorem contMDiff_tiltFun (σ : ℝ) : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (tiltFun σ) := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
      ((σ * angleSq (‖x‖ ^ 2), x) : ℝ × EuclideanSpace ℝ (Fin 4)) :=
    (contDiff_const.mul (contDiff_angleSq.comp (contDiff_norm_sq ℝ))).prodMk contDiff_id
  have hd : ContDiff ℝ ∞ (tiltSpace σ) := by
    unfold tiltSpace
    have e := (contDiff_turn (m := 1)).comp h
    simpa only [Function.comp_def] using e
  have hm : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x : Pt => tiltSpace σ (val x) :=
    hd.contMDiff.comp contMDiff_val
  have hmem : ∀ x : Pt, tiltSpace σ (val x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => mem_closedBall_zero_iff.2 ((norm_turn _ _).trans_le (norm_val_le x))
  exact contMDiffOn_retract.comp_contMDiff hm hmem

/-- The two tilts cancel. -/
theorem tiltFun_neg (σ : ℝ) (x : Pt) : tiltFun σ (tiltFun (-σ) x) = x :=
  val_injective (by
    rw [coe_tiltFun, coe_tiltFun, norm_turn, neg_mul, turn_turn_neg])

/-- The tilt as a diffeomorphism. -/
def tilt : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt where
  toFun := tiltFun 1
  invFun := tiltFun (-1)
  left_inv x := by simpa using tiltFun_neg (-1) x
  right_inv := tiltFun_neg 1
  contMDiff_toFun := contMDiff_tiltFun 1
  contMDiff_invFun := contMDiff_tiltFun (-1)

/-- Its value. -/
theorem coe_tilt (x : Pt) :
    (tilt x : EuclideanSpace ℝ (Fin 4)) = turn (m := 1) (angleSq (‖val x‖ ^ 2)) (val x) :=
  (coe_tiltFun 1 x).trans (by rw [one_mul])

/-- The tilt keeps the norm. -/
theorem norm_tilt (x : Pt) : ‖val (tilt x)‖ = ‖val x‖ := by
  show ‖(tilt x : EuclideanSpace ℝ (Fin 4))‖ = _
  rw [coe_tilt, norm_turn]

/-- Its differentials are injective. -/
theorem injective_mfderiv_tilt (x : Pt) : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) tilt x) :=
  (tilt.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- It fixes the ball of half the radius. -/
theorem tilt_eq_self {x : Pt} (h : ‖val x‖ ≤ 1 / 2) : tilt x = x := by
  refine val_injective ?_
  show (tilt x : EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_tilt, show angleSq (‖val x‖ ^ 2) = 0 from
    Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (val x)]), turn_zero]

/-- It carries the radial sets to themselves. -/
theorem image_tilt_norm (P : ℝ → Prop) :
    tilt '' {q : Pt | P ‖(q : EuclideanSpace ℝ (Fin 4))‖} =
      {q : Pt | P ‖(q : EuclideanSpace ℝ (Fin 4))‖} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show P ‖val (tilt x)‖
    rw [norm_tilt]
    exact hx
  · intro hy
    exact ⟨tilt.symm y, show P ‖val (tilt.symm y)‖ by
      rw [← norm_tilt (tilt.symm y), tilt.apply_symm_apply]; exact hy, tilt.apply_symm_apply y⟩

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The tilt carries the link in the sphere to the turned link. -/
theorem tilt_link (i : Fin n) (s : ℝ) :
    tilt (link (family K 0) i s) = link (family K 1) i s := by
  refine val_injective ?_
  show (tilt (link (family K 0) i s) : EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_tilt, show val (link (family K 0) i s) =
    (Knot.stereoInv (family K 0 i s) : EuclideanSpace ℝ (Fin 4)) from rfl,
    norm_eq_of_mem_sphere, one_pow, show angleSq 1 = 1 from
      Real.smoothTransition.one_of_one_le (by norm_num), family_apply,
    angle_of_le (t := 0) (by norm_num), turn_zero]
  show _ = (Knot.stereoInv (family K 1 i s) : EuclideanSpace ℝ (Fin 4))
  rw [family_apply, angle_of_ge (t := 1) (by norm_num), stereoInv_turn]

/-- Below the sphere of half the radius the link is fixed. -/
theorem tilt_half (x : Pt) : tilt (half x) = half x :=
  tilt_eq_self (show ‖(half x : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 / 2 by
    rw [coe_half, norm_half_smul]; linarith [norm_val_le x])

/-- A point of the sphere turned. -/
def turnSphere (θ : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨turn (m := 1) θ p, mem_sphere_zero_iff_norm.2 ((norm_turn _ _).trans (norm_eq_of_mem_sphere p))⟩

/-- Turning commutes with the projection. -/
theorem turnSphere_stereoInv (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    turnSphere θ (Knot.stereoInv x) = Knot.stereoInv (turn (m := 0) θ x) :=
  Subtype.ext (stereoInv_turn θ x).symm

/-- In radial coordinates the tilt turns the point of the sphere by the angle of the height. -/
theorem tilt_radialCollar (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    tilt (radialCollar (1 / 2) (1 / 2) (p, t)) =
      radialCollar (1 / 2) (1 / 2) (turnSphere (angle t) p, t) := by
  obtain ⟨hr0, hr1⟩ := shell_radius ht
  refine val_injective ?_
  show (tilt (radialCollar (1 / 2) (1 / 2) (p, t)) : EuclideanSpace ℝ (Fin 4)) =
    (radialCollar (1 / 2) (1 / 2) (turnSphere (angle t) p, t) : EuclideanSpace ℝ (Fin 4))
  rw [coe_tilt, norm_radialCollar hr0.le hr1, coe_radialCollar hr0.le hr1,
    coe_radialCollar hr0.le hr1, map_smul]
  dsimp only [turnSphere]
  rw [angle_eq ht.1, show (1 + t) / 2 = 1 / 2 + 1 / 2 * t by ring]

end UnitBall

namespace BallCobordism

open UnitBall PlaneTurn

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The surface of the tilted cylinder. -/
def tiltedSurface : OrientedSurface (𝓡∂ 4) UnitBall.Pt :=
  (radialSurface (family K 0)).mapImmersion tilt tilt.contMDiff tilt.injective
    injective_mfderiv_tilt

/-- The tilt keeps the shell. -/
theorem image_tilt_shell :
    tilt '' (half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ = (half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ := by
  rw [compl_image_half_interior]
  exact image_tilt_norm (1 / 2 ≤ ·)

/-- The tilt keeps the sphere. -/
theorem image_tilt_boundary :
    tilt '' (𝓡∂ 4).boundary UnitBall.Pt = (𝓡∂ 4).boundary UnitBall.Pt := by
  rw [show (𝓡∂ 4).boundary UnitBall.Pt = _ from Set.ext UnitBall.isBoundaryPoint_iff]
  exact image_tilt_norm (· = 1)

/-- The tilt fixes the sphere of half the radius. -/
theorem image_tilt_half (s : Set UnitBall.Pt) : tilt '' (half '' s) = half '' s := by
  rw [← image_comp]
  exact image_congr fun x _ => tilt_half x

/-- The tilted surface is collared at the sphere. -/
theorem isCollaredAlong_tilted_outer :
    IsCollaredAlong (half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ ((𝓡∂ 4).boundary UnitBall.Pt)
      (fun i t => link (family K 1) i t) (-1) (tiltedSurface K) := by
  have h0 : IsCollaredAlong (half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ
      ((𝓡∂ 4).boundary UnitBall.Pt) (fun i t => link (family K 0) i t) (-1)
      (radialSurface (family K 0)) := (radial (family K 0)).collar_outer'
  have h := IsCollaredAlong.map h0 (fun i => (link (family K 0)).contMDiff i) tilt
    injective_mfderiv_tilt
  rw [image_tilt_shell, image_tilt_boundary] at h
  simp only [tilt_link] at h
  exact h

/-- The tilted surface is collared at the inner sphere. -/
theorem isCollaredAlong_tilted_inner :
    IsCollaredAlong (half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ
      (half '' (𝓡∂ 4).boundary UnitBall.Pt) (fun i t => half (link (family K 0) i t)) 1
      (tiltedSurface K) := by
  have h0 : IsCollaredAlong (half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ
      (half '' (𝓡∂ 4).boundary UnitBall.Pt) (fun i t => half (link (family K 0) i t)) 1
      (radialSurface (family K 0)) := (radial (family K 0)).collar_inner'
  have h := IsCollaredAlong.map h0
    (fun i => contMDiff_half.comp ((link (family K 0)).contMDiff i)) tilt injective_mfderiv_tilt
  rw [image_tilt_shell, image_tilt_half] at h
  simp only [tilt_half] at h
  exact h

/-- The tilted surface lies in the shell. -/
theorem tiltedSurface_subset :
    (tiltedSurface K).carrier ⊆ (half '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ :=
  (image_mono (range_annuliMap_subset (family K 0))).trans image_tilt_shell.le

/-- The tilted cylinder: the radial cylinder followed by the tilt. -/
def tilted : BallCobordism (BallLink.unitBall (family K 0)) (BallLink.unitBall (family K 1)) where
  embedding := half
  contMDiff_embedding' := contMDiff_half
  injective_embedding' := half_injective
  preserves_embedding' := preserves_half
  range_subset_interior' := range_half_subset
  surface := tiltedSurface K
  surface_subset' := tiltedSurface_subset K
  boundary_eq' := by
    show tilt '' (annuliMap (family K 0) '' _) = _
    rw [image_annuliMap_boundary, image_union]
    congr 1
    · ext y
      simp only [Knot.Link.carrier, mem_image, mem_iUnion, Set.mem_range]
      exact ⟨fun ⟨x, ⟨i, s, e⟩, h⟩ => ⟨i, s, by rw [← h, ← e, tilt_link]⟩,
        fun ⟨i, s, e⟩ => ⟨_, ⟨i, s, rfl⟩, (tilt_link K i s).trans e⟩⟩
    · exact image_tilt_half _
  collar_outer' := isCollaredAlong_tilted_outer K
  collar_inner' := isCollaredAlong_tilted_inner K

/-- A point of the radial coordinates lies on the tilted cylinder when, turned back by the angle
of its height, it lies over the link. -/
theorem radialCollar_mem_tilted_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    radialCollar (1 / 2) (1 / 2) (p, t) ∈ (tilted K).surface.carrier ↔
      ∃ i s, Knot.stereoInv (family K 0 i s) = turnSphere (-angle t) p := by
  have e : radialCollar (1 / 2) (1 / 2) (p, t) =
      tilt (radialCollar (1 / 2) (1 / 2) (turnSphere (-angle t) p, t)) := by
    rw [tilt_radialCollar _ ht]
    exact congrArg (fun z => radialCollar (1 / 2) (1 / 2) (z, t))
      (Subtype.ext (turn_turn_neg _ _).symm)
  rw [e]
  exact (tilt.injective.mem_set_image).trans (radialCollar_mem_annuli_iff _ _ ht)

/-- At each height the tilted cylinder is the link turned by the angle of that height. -/
theorem stereoInv_mem_tilted_iff (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    radialCollar (1 / 2) (1 / 2) (Knot.stereoInv x, t) ∈ (tilted K).surface.carrier ↔
      x ∈ (family K t).carrier := by
  rw [radialCollar_mem_tilted_iff K _ ht, turnSphere_stereoInv, mem_family_iff]
  refine exists_congr fun i => exists_congr fun s => ?_
  rw [Knot.stereoInv_injective.eq_iff, family_apply, angle_of_le (t := 0) (by norm_num), turn_zero]

end BallCobordism

end FoamCat

end
