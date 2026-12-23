/-
Coordinates of a linked ball: isotopies and regions.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls
import Canon.Lemmas.FurtherNotions.LinkedBalls.ShellMaps

/-!
# Linked balls in coordinates

A linked ball is the closed unit ball of `ℝ⁴` in suitable coordinates, and for a given cobordism
they can be chosen so that the inner ball is that of half the radius.  Then the region between the
two spheres is the shell.

## Main definitions and results

* `FurtherNotions.LinkedBalls.coord P`, `FurtherNotions.LinkedBalls.point P`: the coordinates and their
  inverse.
* `FurtherNotions.LinkedBalls.exists_isotopy_of_family`: isotopies of the space that keep the ball.
* `FurtherNotions.LinkedBalls.region f`: the region of a cobordism.
* `FurtherNotions.LinkedBalls.uniqueMDiffOn_region`: derivatives within it are unique.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter Manifold FoamCat

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X Y : BallLink} (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)

/-- The coordinates of a point. -/
def coord (y : Y.space) : E4 := UnitBall.val (P.symm y)

/-- The point with given coordinates. -/
def point (x : E4) : Y.space := P (UnitBall.retract x)

/-- Coordinates have norm at most one. -/
theorem norm_coord_le (y : Y.space) : ‖coord P y‖ ≤ 1 := UnitBall.norm_val_le _

/-- The point with given coordinates has them. -/
theorem coord_point {x : E4} (hx : ‖x‖ ≤ 1) : coord P (point P x) = x := by
  rw [coord, point, P.symm_apply_apply]
  exact UnitBall.coe_retract hx

/-- Coordinates are injective. -/
theorem injective_coord : Injective (coord P) := fun _ _ h =>
  P.symm.injective (UnitBall.val_injective h)

/-- A point is known by its coordinates. -/
theorem point_coord (y : Y.space) : point P (coord P y) = y :=
  injective_coord P (coord_point P (norm_coord_le P y))

/-- Coordinates are smooth. -/
theorem contMDiff_coord : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (coord P) :=
  UnitBall.contMDiff_val.comp P.symm.contMDiff

/-- The inverse of the coordinates is smooth on the ball. -/
theorem contMDiffOn_point : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ (point P) (closedBall 0 1) :=
  P.contMDiff.comp_contMDiffOn UnitBall.contMDiffOn_retract

/-- The differential of the coordinates is bijective. -/
theorem bijective_mfderiv_coord (y : Y.space) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (coord P) y) := by
  rw [show coord P = UnitBall.val ∘ P.symm from rfl,
    mfderiv_comp y ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
      ((P.symm.contMDiff y).mdifferentiableAt (by simp))]
  exact (UnitBall.bijective_mfderiv_val _).comp
    (P.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective

/-- On the shell the inverse of the coordinates has a bijective differential. -/
theorem exists_hasMFDerivWithinAt_point {x : E4} (hx : x ∈ shell) :
    ∃ A : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡∂ 4) (point P x), Bijective A ∧
      HasMFDerivWithinAt (𝓡 4) (𝓡∂ 4) (point P) shell x A := by
  have hb : shell ⊆ closedBall (0 : E4) 1 := fun y hy => mem_closedBall_zero_iff.2 hy.2
  have hd : MDifferentiableWithinAt (𝓡 4) (𝓡∂ 4) (point P) shell x :=
    ((contMDiffOn_point P).mono hb x hx).mdifferentiableWithinAt (by simp)
  refine ⟨mfderivWithin (𝓡 4) (𝓡∂ 4) (point P) shell x, ?_, hd.hasMFDerivWithinAt⟩
  have hu : UniqueMDiffWithinAt (𝓡 4) shell x :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_shell x hx)
  have h := mfderiv_comp_mfderivWithin (I'' := 𝓡 4) (g := coord P) x
    ((contMDiff_coord P _).mdifferentiableAt (by simp)) hd hu
  have e : mfderivWithin (𝓡 4) (𝓡 4) (coord P ∘ point P) shell x =
      mfderivWithin (𝓡 4) (𝓡 4) id shell x :=
    mfderivWithin_congr (fun y hy => coord_point P hy.2) (coord_point P hx.2)
  rw [e, mfderivWithin_id hu] at h
  let A : E4 →L[ℝ] E4 := mfderivWithin (𝓡 4) (𝓡∂ 4) (point P) shell x
  have hinj : Injective A := fun v w hvw =>
    (DFunLike.congr_fun h v).trans ((congrArg (mfderiv (𝓡∂ 4) (𝓡 4) (coord P) (point P x))
      hvw).trans (DFunLike.congr_fun h w).symm)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩

/-- **Isotopies in coordinates.**  A family of diffeomorphisms of the space that keeps the unit
ball is an isotopy of the linked ball. -/
theorem exists_isotopy_of_family {O : Set E4} {Θ : ℝ → E4 → E4} (h : IsSupportedFamily O Θ)
    (hb : ∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) :
    ∃ ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space, IsIsotopyFixing ∅ ψ ∧
      ∀ t y, coord P (ψ t y) = Θ t (coord P y) := by
  obtain ⟨Θ', hΘ', hi⟩ := h.exists_inverse
  have hb' : ∀ t x, ‖Θ' t x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun t x => by
    rw [← hb t (Θ' t x), (hi t x).2]
  -- a family that keeps the ball, on the linked ball
  have key : ∀ {F : ℝ → E4 → E4}, IsSupportedFamily O F → (∀ t x, ‖F t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × Y.space =>
        point P (F q.1 (coord P q.2))) ∧
      ∀ t y, coord P (point P (F t (coord P y))) = F t (coord P y) := fun {F} hF hFb => by
    have hle : ∀ t (y : Y.space), ‖F t (coord P y)‖ ≤ 1 := fun t y =>
      (hFb t _).2 (norm_coord_le P y)
    exact ⟨(contMDiffOn_point P).comp_contMDiff (hF.1.contMDiff.comp (contMDiff_fst.prodMk_space
      ((contMDiff_coord P).comp contMDiff_snd))) fun q => mem_closedBall_zero_iff.2 (hle q.1 q.2),
      fun t y => coord_point P (hle t y)⟩
  have hat : ∀ {G : ℝ × Y.space → Y.space},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ G → ∀ t,
        ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => G (t, y) :=
    fun hG t => hG.comp (contMDiff_const.prodMk contMDiff_id)
  let ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space := fun t =>
    { toFun := fun y => point P (Θ t (coord P y))
      invFun := fun y => point P (Θ' t (coord P y))
      left_inv := fun y => injective_coord P (by
        rw [(key hΘ' hb').2, (key h hb).2, (hi t _).1])
      right_inv := fun y => injective_coord P (by
        rw [(key h hb).2, (key hΘ' hb').2, (hi t _).2])
      contMDiff_toFun := hat (key h hb).1 t
      contMDiff_invFun := hat (key hΘ' hb').1 t }
  exact ⟨ψ, ⟨(key h hb).1, fun y => injective_coord P (((key h hb).2 0 y).trans (h.2.1 _)),
    fun _ _ hy => hy.elim⟩, (key h hb).2⟩

variable {framed : Bool}

/-- The region of a cobordism: the outer ball without the interior of the inner one. -/
def region (f : BallCobordism X Y framed) : Set Y.space :=
  (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ

variable {P}

/-- In coordinates in which the inner ball is that of half the radius the region is the shell. -/
theorem region_eq_image {f : BallCobordism X Y framed} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
    (h : ∀ q, P (UnitBall.half q) = f.embedding (Q q)) : region f = point P '' shell := by
  ext y
  refine (FloerLinks.Ball.nested_norms h y).1.trans ⟨fun hy => ?_, ?_⟩
  · exact ⟨coord P y, ⟨hy, norm_coord_le P y⟩, point_coord P y⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.1.trans_eq (congrArg norm (coord_point P hx.2)).symm

/-- Derivatives within the region of a cobordism are unique. -/
theorem uniqueMDiffOn_region (f : BallCobordism X Y framed) :
    UniqueMDiffOn (𝓡∂ 4) (region f) := by
  obtain ⟨P, Q, -, -, h⟩ := FloerLinks.Ball.exists_nested_diffeomorph f
  rw [region_eq_image h]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨A, hA, hd⟩ := exists_hasMFDerivWithinAt_point P hx
  exact (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_shell x hx)).image_denseRange
    hd hA.2.denseRange

end FurtherNotions.LinkedBalls

end
