/-
The cyclic cover of the exterior of a belt with a solid torus turned into it.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EquivariantGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.BeltCover

/-!
# The cover surface

A solid torus with coordinates `(z, b)`, `|z| < 1`, is glued to the cover of the exterior of a
belt by sending `z ≠ 0` to the point with disc coordinate `hyperbolicRadius |z| b u ^ q` and root
`u`, the direction of `z`.  The roots of unity `ζ` act on the solid torus by `(ζ z, ζ ^ (-q) b)`.
The result is a closed 3-manifold with a free smooth action when the exterior is connected and
`q` is prime to `p`.

## Main definitions and results

* `Knot.CassonGordon.turnChart`: the coordinates of the gluing.
* `Knot.CassonGordon.Belt.Surface`: the glued manifold, with its action.
-/

open Set Function Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery

/-- The point of the belt of a point of the solid torus off the core. -/
def turnPoint (q : ℤ) (x : ℂ × Circle) : ℂ × Circle :=
  ((hyperbolicRadius ‖x.1‖ : ℂ) * ((x.2 * Complex.circleArg x.1 ^ q : Circle) : ℂ),
    Complex.circleArg x.1)

/-- The point of the solid torus of a point of the belt outside its unit part. -/
def turnBack (q : ℤ) (y : ℂ × Circle) : ℂ × Circle :=
  (((‖y.1‖ - ‖y.1‖⁻¹ : ℝ) : ℂ) * (y.2 : ℂ), Complex.circleArg y.1 * (y.2 ^ q)⁻¹)

/-- The radius of a turned point. -/
theorem norm_turnPoint_fst (q : ℤ) (x : ℂ × Circle) :
    ‖(turnPoint q x).1‖ = hyperbolicRadius ‖x.1‖ := by
  rw [turnPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hyperbolicRadius_pos _).le]

/-- A turned point off the core is outside the unit part. -/
theorem one_lt_norm_turnPoint (q : ℤ) {x : ℂ × Circle} (hx : x.1 ≠ 0) :
    1 < ‖(turnPoint q x).1‖ := by
  rw [norm_turnPoint_fst]
  exact one_lt_hyperbolicRadius (norm_pos_iff.2 hx)

/-- The difference of a radius above one and its inverse is positive. -/
theorem sub_inv_pos_of_one_lt {R : ℝ} (h : 1 < R) : 0 < R - R⁻¹ :=
  sub_pos.2 ((inv_lt_one_of_one_lt₀ h).trans h)

/-- The radius of a point turned back. -/
theorem norm_turnBack_fst (q : ℤ) {y : ℂ × Circle} (hy : 1 < ‖y.1‖) :
    ‖(turnBack q y).1‖ = ‖y.1‖ - ‖y.1‖⁻¹ := by
  rw [turnBack, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (sub_inv_pos_of_one_lt hy).le]

/-- A point turned back is off the core. -/
theorem turnBack_fst_ne_zero (q : ℤ) {y : ℂ × Circle} (hy : 1 < ‖y.1‖) :
    (turnBack q y).1 ≠ 0 :=
  norm_pos_iff.1 ((norm_turnBack_fst q hy).symm ▸ sub_inv_pos_of_one_lt hy)

/-- Turning back undoes turning. -/
theorem turnBack_turnPoint (q : ℤ) (x : ℂ × Circle) :
    turnBack q (turnPoint q x) = x := by
  have hp : 0 < hyperbolicRadius ‖x.1‖ := hyperbolicRadius_pos _
  refine Prod.ext ?_ ?_
  · show ((‖(turnPoint q x).1‖ - ‖(turnPoint q x).1‖⁻¹ : ℝ) : ℂ) * _ = _
    rw [norm_turnPoint_fst, hyperbolicRadius_sub_inv]
    exact Complex.norm_mul_circleArg x.1
  · show Complex.circleArg (turnPoint q x).1 * ((turnPoint q x).2 ^ q)⁻¹ = _
    rw [turnPoint, Complex.circleArg_ofReal_mul_coe hp, mul_inv_cancel_right]

/-- Turning undoes turning back. -/
theorem turnPoint_turnBack (q : ℤ) {y : ℂ × Circle} (hy : 1 < ‖y.1‖) :
    turnPoint q (turnBack q y) = y := by
  have harg : Complex.circleArg (turnBack q y).1 = y.2 :=
    Complex.circleArg_ofReal_mul_coe (sub_inv_pos_of_one_lt hy) y.2
  rw [turnPoint, harg, norm_turnBack_fst q hy,
    hyperbolicRadius_sub_inv_self (zero_lt_one.trans hy)]
  refine Prod.ext ?_ rfl
  show (‖y.1‖ : ℂ) * ((Complex.circleArg y.1 * (y.2 ^ q)⁻¹ * y.2 ^ q : Circle) : ℂ) = y.1
  rw [inv_mul_cancel_right, Complex.norm_mul_circleArg]

/-- Turning commutes with the roots of unity. -/
theorem turnPoint_rot (q : ℤ) (ζ : Circle) {x : ℂ × Circle} (hx : x.1 ≠ 0) :
    turnPoint q ((ζ : ℂ) * x.1, ζ ^ (-q) * x.2) = ((turnPoint q x).1, ζ * (turnPoint q x).2) := by
  have ha : Complex.circleArg ((ζ : ℂ) * x.1) = ζ * Complex.circleArg x.1 := by
    rw [Complex.circleArg_mul (Circle.coe_ne_zero _) hx, Complex.circleArg_coe]
  rw [turnPoint, turnPoint, norm_mul, Circle.norm_coe, one_mul, ha]
  refine Prod.ext (congrArg (fun c : Circle => (hyperbolicRadius ‖x.1‖ : ℂ) * (c : ℂ)) ?_) rfl
  show ζ ^ (-q) * x.2 * (ζ * Complex.circleArg x.1) ^ q = x.2 * Complex.circleArg x.1 ^ q
  rw [mul_zpow, zpow_neg, mul_mul_mul_comm, inv_mul_cancel, one_mul]

/-- The gluing of the solid torus in coordinates. -/
def turnChart (q : ℤ) :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) (ℂ × Circle) (ℂ × Circle) ∞ where
  toFun := turnPoint q
  invFun := turnBack q
  source := {x | x.1 ≠ 0}
  target := {y | 1 < ‖y.1‖}
  map_source' _ hx := one_lt_norm_turnPoint q hx
  map_target' _ hy := turnBack_fst_ne_zero q hy
  left_inv' x _ := turnBack_turnPoint q x
  right_inv' _ hy := turnPoint_turnBack q hy
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_lt continuous_const continuous_fst.norm
  contMDiffOn_toFun x hx := by
    have hfst : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ Prod.fst x := contMDiffAt_fst
    have harg : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 1) ∞
        (fun x : ℂ × Circle => Complex.circleArg x.1) x :=
      (Complex.contMDiffAt_circleArg hx).comp x hfst
    have hr : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (fun x : ℂ × Circle => (hyperbolicRadius ‖x.1‖ : ℂ)) x :=
      (ContDiffAt.contMDiffAt (f := fun w : ℂ => (hyperbolicRadius ‖w‖ : ℂ))
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x.1
          (contDiff_hyperbolicRadius.contDiffAt.comp x.1 (contDiffAt_norm ℝ hx)))).comp x hfst
    refine (ContMDiffAt.prodMk ?_ harg).contMDiffWithinAt
    exact (ContDiff.contMDiff (f := fun p : ℂ × ℂ => p.1 * p.2)
      (contDiff_fst.mul contDiff_snd)).contMDiffAt.comp x (hr.prodMk_space
        ((Manifold.contMDiff_circle_coe _).comp x
          ((contMDiffAt_snd.mul ((Torus.contMDiff_circle_zpow q _).comp x harg)))))
  contMDiffOn_invFun y hy := by
    have hy0 : y.1 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hy)
    have hfst : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ Prod.fst y := contMDiffAt_fst
    have hr : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (fun y : ℂ × Circle => ((‖y.1‖ - ‖y.1‖⁻¹ : ℝ) : ℂ)) y :=
      (ContDiffAt.contMDiffAt (f := fun w : ℂ => ((‖w‖ - ‖w‖⁻¹ : ℝ) : ℂ))
        (Complex.ofRealCLM.contDiff.contDiffAt.comp y.1
          ((contDiffAt_norm ℝ hy0).sub
            ((contDiffAt_norm ℝ hy0).inv (norm_ne_zero_iff.2 hy0))))).comp y hfst
    refine (ContMDiffAt.prodMk ?_ ?_).contMDiffWithinAt
    · exact (ContDiff.contMDiff (f := fun p : ℂ × ℂ => p.1 * p.2)
        (contDiff_fst.mul contDiff_snd)).contMDiffAt.comp y (hr.prodMk_space
          ((Manifold.contMDiff_circle_coe _).comp y contMDiffAt_snd))
    · exact ((Complex.contMDiffAt_circleArg hy0).comp y hfst).mul
        (((Torus.contMDiff_circle_zpow q _).comp y contMDiffAt_snd).inv)

namespace Belt

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] (p : ℕ) [NeZero p] (β : Belt N)

/-- The solid torus, as the open unit part of the lifted belt. -/
def tubePart : TopologicalSpace.Opens (RootSpace p β.angle) :=
  ⟨β.lift p '' (ball 0 1 ×ˢ univ),
    (β.isOpenEmbedding_lift p).isOpenMap _ (isOpen_ball.prod isOpen_univ)⟩

/-- A point of the solid torus from its coordinates. -/
def tubePoint (x : ℂ × Circle) (hx : ‖x.1‖ < 1) : ↥(β.tubePart p) :=
  ⟨β.lift p x, x, ⟨mem_ball_zero_iff.2 hx, mem_univ _⟩, rfl⟩

/-- The solid torus is not empty. -/
instance : Nonempty ↥(β.tubePart p) := ⟨β.tubePoint p (0, 1) (by norm_num)⟩

/-- The coordinates of a point of the solid torus. -/
def tubeCoord (y : ↥(β.tubePart p)) : ℂ × Circle := invFun (β.lift p) y.1

/-- The coordinates of a point with given coordinates. -/
@[simp]
theorem tubeCoord_tubePoint (x : ℂ × Circle) (hx : ‖x.1‖ < 1) :
    β.tubeCoord p (β.tubePoint p x hx) = x :=
  leftInverse_invFun (β.lift_injective p) x

/-- The coordinates lie in the open unit part and give the point back. -/
theorem tubeCoord_spec (y : ↥(β.tubePart p)) :
    ‖(β.tubeCoord p y).1‖ < 1 ∧ β.lift p (β.tubeCoord p y) = y.1 := by
  obtain ⟨_, ⟨x, hx, rfl⟩⟩ := y
  rw [tubeCoord, leftInverse_invFun (β.lift_injective p) x]
  exact ⟨mem_ball_zero_iff.1 hx.1, rfl⟩

/-- Points of the solid torus with equal coordinates are equal. -/
theorem tubeCoord_injective : Injective (β.tubeCoord p) := fun y y' h => Subtype.ext (by
  rw [← (β.tubeCoord_spec p y).2, ← (β.tubeCoord_spec p y').2, h])

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_tubeCoord :
    IsLocalDiffeomorph (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (β.tubeCoord p) := fun y => by
  refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (g := β.lift p)
    (β.isLocalDiffeomorph_lift p _) ?_ ?_
  · rw [show β.lift p ∘ β.tubeCoord p = Subtype.val from funext fun y =>
      (β.tubeCoord_spec p y).2]
    exact Manifold.isLocalDiffeomorph_subtype_val _ y
  · refine ((β.isOpenEmbedding_lift p).isInducing.continuous_iff.2 ?_).continuousAt
    rw [show β.lift p ∘ β.tubeCoord p = Subtype.val from funext fun y =>
      (β.tubeCoord_spec p y).2]
    exact continuous_subtype_val

/-- A rotated point of the solid torus stays in it. -/
theorem norm_rot_lt (ζ : Circle) (y : ↥(β.tubePart p)) :
    ‖(ζ : ℂ) * (β.tubeCoord p y).1‖ < 1 := by
  rw [norm_mul, Circle.norm_coe, one_mul]
  exact (β.tubeCoord_spec p y).1

/-- The rotation of the solid torus with weights `1` and `-q`. -/
def tubeRot (q : ℤ) (g : Multiplicative (ZMod p)) (y : ↥(β.tubePart p)) : ↥(β.tubePart p) :=
  β.tubePoint p ((ZMod.toCircle g.toAdd : ℂ) * (β.tubeCoord p y).1,
    ZMod.toCircle g.toAdd ^ (-q) * (β.tubeCoord p y).2) (β.norm_rot_lt p _ y)

/-- The coordinates of a rotated point. -/
@[simp]
theorem tubeCoord_tubeRot (q : ℤ) (g : Multiplicative (ZMod p)) (y : ↥(β.tubePart p)) :
    β.tubeCoord p (β.tubeRot p q g y) = ((ZMod.toCircle g.toAdd : ℂ) * (β.tubeCoord p y).1,
      ZMod.toCircle g.toAdd ^ (-q) * (β.tubeCoord p y).2) :=
  tubeCoord_tubePoint p β _ _

/-- The roots of unity act on the solid torus with weights `1` and `-q`. -/
@[reducible]
def tubeAction (q : ℤ) : MulAction (Multiplicative (ZMod p)) ↥(β.tubePart p) where
  smul g y := β.tubeRot p q g y
  one_smul y := β.tubeCoord_injective p (by
    show β.tubeCoord p (β.tubeRot p q 1 y) = _
    simp)
  mul_smul g h y := β.tubeCoord_injective p (by
    show β.tubeCoord p (β.tubeRot p q (g * h) y) =
      β.tubeCoord p (β.tubeRot p q g (β.tubeRot p q h y))
    simp only [tubeCoord_tubeRot, toAdd_mul, AddChar.map_add_eq_mul, mul_zpow, Circle.coe_mul,
      mul_assoc])

/-- The rotation of the solid torus is smooth. -/
theorem contMDiff_tubeAction (q : ℤ) (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (β.tubeRot p q g) := by
  have hR : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ fun x : ℂ × Circle =>
      ((ZMod.toCircle g.toAdd : ℂ) * x.1, ZMod.toCircle g.toAdd ^ (-q) * x.2) :=
    ((ContDiff.contMDiff (f := fun w : ℂ => (ZMod.toCircle g.toAdd : ℂ) * w)
      (contDiff_const.mul contDiff_id)).comp contMDiff_fst).prodMk
      (contMDiff_const.mul contMDiff_snd)
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : ↥(β.tubePart p) => (β.tubeRot p q g y).1 :=
    (β.isLocalDiffeomorph_lift p).contMDiff.comp
      (hR.comp (β.isLocalDiffeomorph_tubeCoord p).contMDiff)
  exact (IsLocalDiffeomorph.contMDiff_comp_iff_left
    (Manifold.isLocalDiffeomorph_subtype_val (β.tubePart p))
    (show Continuous (β.tubeRot p q g) from hval.continuous.subtype_mk _)).1 hval

variable [T2Space N]

/-- The roots of unity act on the cover of the exterior. -/
instance : MulAction (Multiplicative (ZMod p)) ↥(β.coverExterior p) where
  smul g y := ⟨g • y.1, y.2⟩
  one_smul y := Subtype.ext (one_smul _ y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

/-- The action on the cover of the exterior is smooth. -/
theorem contMDiff_smul_coverExterior (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : ↥(β.coverExterior p) → ↥(β.coverExterior p)) :=
  (IsLocalDiffeomorph.contMDiff_comp_iff_left
    (Manifold.isLocalDiffeomorph_subtype_val (β.coverExterior p))
    (show Continuous (g • · : ↥(β.coverExterior p) → ↥(β.coverExterior p)) from
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _)).1
      ((RootSpace.contMDiff_smul g).comp
        (Manifold.isLocalDiffeomorph_subtype_val (β.coverExterior p)).contMDiff)

variable (q : ℤ)

/-- The part of the solid torus off the core. -/
def puncturedTube : TopologicalSpace.Opens ↥(β.tubePart p) :=
  ⟨{y | (β.tubeCoord p y).1 ≠ 0}, isOpen_ne_fun
    (continuous_fst.comp (β.isLocalDiffeomorph_tubeCoord p).isLocalHomeomorph.continuous)
    continuous_const⟩

open Classical in
/-- The belt coordinates of the gluing, a fixed point on the core. -/
def turnCoord (y : ↥(β.tubePart p)) : ℂ × Circle :=
  if (β.tubeCoord p y).1 = 0 then (2, 1) else turnPoint q (β.tubeCoord p y)

omit [T2Space N] in
/-- The belt coordinates are outside the unit part. -/
theorem one_lt_norm_turnCoord (y : ↥(β.tubePart p)) : 1 < ‖(β.turnCoord p q y).1‖ := by
  unfold turnCoord
  split_ifs with h
  · norm_num
  · exact one_lt_norm_turnPoint q h

omit [T2Space N] in
/-- The belt coordinates off the core. -/
theorem turnCoord_of_ne {y : ↥(β.tubePart p)} (hy : (β.tubeCoord p y).1 ≠ 0) :
    β.turnCoord p q y = turnPoint q (β.tubeCoord p y) := if_neg hy

/-- The gluing map into the cover of the exterior. -/
def turnMap (y : ↥(β.tubePart p)) : ↥(β.coverExterior p) :=
  ⟨β.lift p (β.turnCoord p q y),
    (β.lift_mem_coverExterior_iff p _).2 (β.one_lt_norm_turnCoord p q y)⟩

/-- The gluing map is injective off the core. -/
theorem injOn_turnMap : InjOn (β.turnMap p q) (β.puncturedTube p) := fun y hy y' hy' h => by
  have h' := β.lift_injective p (congrArg Subtype.val h)
  rw [β.turnCoord_of_ne p q hy, β.turnCoord_of_ne p q hy'] at h'
  exact β.tubeCoord_injective p ((turnChart q).toPartialEquiv.injOn hy hy' h')

/-- The gluing map is a local diffeomorphism off the core. -/
theorem isLocalDiffeomorphAt_turnMap {y : ↥(β.tubePart p)} (hy : y ∈ β.puncturedTube p) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (β.turnMap p q) y := by
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y => β.lift p (turnPoint q (β.tubeCoord p y))) y :=
    IsLocalDiffeomorphAt.comp (𝓡 3) _ (g := β.lift p)
      (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℂ).prod (𝓡 1)) _ (g := turnPoint q)
        (β.isLocalDiffeomorph_tubeCoord p y)
        (⟨turnChart q, hy, fun _ _ => rfl⟩ : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1))
          (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (turnPoint q) (β.tubeCoord p y)))
      (β.isLocalDiffeomorph_lift p _)
  have he : (fun z => (β.turnMap p q z).1) =ᶠ[𝓝 y]
      fun z => β.lift p (turnPoint q (β.tubeCoord p z)) :=
    Filter.eventually_of_mem ((β.puncturedTube p).isOpen.mem_nhds hy) fun z hz =>
      congrArg (β.lift p) (β.turnCoord_of_ne p q hz)
  refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val _ _)
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 he.symm) ?_
  exact IsInducing.subtypeVal.continuousAt_iff.2
    (h1.contMDiffAt.continuousAt.congr he.symm)

/-- The gluing of the solid torus. -/
def turning : OpenGluing ↥(β.tubePart p) ↥(β.coverExterior p) :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (β.puncturedTube p) (β.turnMap p q)
    (β.injOn_turnMap p q) fun _ hy => β.isLocalDiffeomorphAt_turnMap p q hy).choose

/-- The domain of the gluing. -/
theorem turning_U : (β.turning p q).U = β.puncturedTube p :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (β.puncturedTube p) (β.turnMap p q)
    (β.injOn_turnMap p q) fun _ hy =>
      β.isLocalDiffeomorphAt_turnMap p q hy).choose_spec.1

/-- The gluing map. -/
theorem turning_σ : (β.turning p q).σ = β.turnMap p q :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (β.puncturedTube p) (β.turnMap p q)
    (β.injOn_turnMap p q) fun _ hy =>
      β.isLocalDiffeomorphAt_turnMap p q hy).choose_spec.2.2.1

/-- The image of the gluing. -/
theorem turning_V :
    ((β.turning p q).V : Set ↥(β.coverExterior p)) = β.turnMap p q '' β.puncturedTube p :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (β.puncturedTube p) (β.turnMap p q)
    (β.injOn_turnMap p q) fun _ hy =>
      β.isLocalDiffeomorphAt_turnMap p q hy).choose_spec.2.1

/-- The gluing is smooth. -/
theorem isSmooth_turning : (β.turning p q).IsSmooth (𝓡 3) ∞ :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (β.puncturedTube p) (β.turnMap p q)
    (β.injOn_turnMap p q) fun _ hy =>
      β.isLocalDiffeomorphAt_turnMap p q hy).choose_spec.2.2.2

/-- The point of the belt whose radius is below `hyperbolicRadius 1` is glued. -/
theorem exists_turnMap_eq {y : ↥(β.coverExterior p)} {w : ℂ × Circle}
    (hw : β.lift p w = y.1) (h : ‖w.1‖ < hyperbolicRadius 1) :
    ∃ z ∈ β.puncturedTube p, β.turnMap p q z = y ∧
      ‖(β.tubeCoord p z).1‖ = ‖w.1‖ - ‖w.1‖⁻¹ := by
  have h1 : 1 < ‖w.1‖ := (β.lift_mem_coverExterior_iff p w).1 (hw ▸ y.2)
  have hlt : ‖(turnBack q w).1‖ < 1 := by
    rw [norm_turnBack_fst q h1, ← hyperbolicRadius_sub_inv 1]
    have h0 := zero_lt_one.trans h1
    linarith [inv_anti₀ h0 h.le]
  refine ⟨β.tubePoint p _ hlt, ?_, Subtype.ext ?_, ?_⟩
  · show (β.tubeCoord p (β.tubePoint p _ hlt)).1 ≠ 0
    rw [tubeCoord_tubePoint]
    exact turnBack_fst_ne_zero q h1
  · show β.lift p (β.turnCoord p q _) = y.1
    rw [β.turnCoord_of_ne p q (by rw [tubeCoord_tubePoint]; exact turnBack_fst_ne_zero q h1),
      tubeCoord_tubePoint, turnPoint_turnBack q h1, hw]
  · rw [tubeCoord_tubePoint, norm_turnBack_fst q h1]

/-- The glued manifold. -/
@[reducible] def Surface : Type := (β.turning p q).Space

/-- It is a manifold. -/
instance : IsManifold (𝓡 3) ∞ (β.Surface p q) := OpenGluing.isManifold (β.isSmooth_turning p q)

/-- It is a manifold of class one. -/
instance : IsManifold (𝓡 3) 1 (β.Surface p q) := IsManifold.of_le (n := ∞) (by simp)

/-- It is Hausdorff. -/
instance : T2Space (β.Surface p q) := by
  refine OpenGluing.t2Space _ fun x y hx hy => ?_
  rw [β.turning_U p q] at hx
  replace hx : (β.tubeCoord p x).1 = 0 := not_not.1 hx
  set R := hyperbolicRadius (1 / 2) with hR
  have hK : IsClosed (β.lift p '' (closedBall 0 R ×ˢ univ)) :=
    (((isCompact_closedBall 0 R).prod isCompact_univ).image
      (β.isOpenEmbedding_lift p).continuous).isClosed
  refine ⟨{z | ‖(β.tubeCoord p z).1‖ < 1 / 4}, {z | z.1 ∉ β.lift p '' (closedBall 0 R ×ˢ univ)},
    isOpen_lt (continuous_fst.comp
      (β.isLocalDiffeomorph_tubeCoord p).isLocalHomeomorph.continuous).norm continuous_const,
    hK.isOpen_compl.preimage continuous_subtype_val, by simp [hx], ?_, ?_⟩
  · rintro ⟨w, ⟨hw, -⟩, he⟩
    refine hy ((β.turning_V p q).ge ?_)
    obtain ⟨z, hz, hzy, -⟩ := β.exists_turnMap_eq p q he
      ((mem_closedBall_zero_iff.1 hw).trans_lt (strictMono_hyperbolicRadius (by norm_num)))
    exact ⟨z, hz, hzy⟩
  · intro z hz hzU hmem
    rw [β.turning_U p q] at hzU
    refine hmem ?_
    rw [β.turning_σ p q]
    refine ⟨β.turnCoord p q z, ⟨?_, mem_univ _⟩, rfl⟩
    rw [mem_closedBall_zero_iff, β.turnCoord_of_ne p q hzU, norm_turnPoint_fst]
    refine strictMono_hyperbolicRadius.monotone ?_
    have : ‖(β.tubeCoord p z).1‖ < 1 / 4 := hz
    linarith

/-- It is compact. -/
instance [CompactSpace N] : CompactSpace (β.Surface p q) := by
  set R := hyperbolicRadius (1 / 2) with hR
  have hR1 : 1 < R := one_lt_hyperbolicRadius (by norm_num)
  let K₁ : Set ↥(β.tubePart p) := {z | ‖(β.tubeCoord p z).1‖ ≤ 1 / 2}
  let K₂ : Set ↥(β.coverExterior p) :=
    {z | RootSpace.proj z.1 ∉ β.map '' (ball 0 R ×ˢ univ)}
  have h₁ : IsCompact K₁ := by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert ((isCompact_closedBall (0 : ℂ) (1 / 2)).prod isCompact_univ).image
      (β.isOpenEmbedding_lift p).continuous using 1
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨β.tubeCoord p z, ⟨mem_closedBall_zero_iff.2 hz, mem_univ _⟩,
        (β.tubeCoord_spec p z).2⟩
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hx
      refine ⟨β.tubePoint p x (by linarith), ?_, rfl⟩
      show ‖(β.tubeCoord p (β.tubePoint p x _)).1‖ ≤ 1 / 2
      rw [tubeCoord_tubePoint]
      exact hx
  have h₂ : IsCompact K₂ := by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    have hcl : IsCompact (β.map '' (ball (0 : ℂ) R ×ˢ univ))ᶜ :=
      (β.isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_univ)).isClosed_compl.isCompact
    convert RootSpace.isCompact_preimage (N := p) β.angle.continuous hcl using 1
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hz
      refine ⟨⟨z, fun h => hz ?_⟩, hz, rfl⟩
      obtain ⟨w, ⟨hw, -⟩, he⟩ := h
      exact ⟨w, ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hR1), mem_univ _⟩,
        he⟩
  refine OpenGluing.compactSpace _ h₁ h₂ (fun x => ?_) fun y => ?_
  · refine or_iff_not_imp_left.2 fun hx => ?_
    replace hx : 1 / 2 < ‖(β.tubeCoord p x).1‖ := not_le.1 hx
    have hx0 : (β.tubeCoord p x).1 ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨(β.turning_U p q).ge hx0, ?_⟩
    rw [β.turning_σ p q]
    show RootSpace.proj (β.lift p _) ∉ _
    rw [proj_lift, β.turnCoord_of_ne p q hx0, β.isOpenEmbedding.injective.mem_set_image]
    rintro ⟨h, -⟩
    rw [mem_ball_zero_iff, norm_turnPoint_fst] at h
    exact (strictMono_hyperbolicRadius.monotone hx.le).not_gt h
  · refine or_iff_not_imp_left.2 fun hy => ?_
    obtain ⟨w, ⟨hw, -⟩, he⟩ := not_notMem.1 hy
    rw [mem_ball_zero_iff] at hw
    obtain ⟨v, hv⟩ := β.exists_lift_eq p (y := y.1) ⟨w, he⟩
    have hwv : v = w.1 := by
      have h := congrArg RootSpace.proj hv
      rw [proj_lift, ← he] at h
      exact congrArg Prod.fst (β.isOpenEmbedding.injective h)
    subst hwv
    obtain ⟨z, hz, hzy, hzn⟩ := β.exists_turnMap_eq p q hv
      (hw.trans (strictMono_hyperbolicRadius (by norm_num)))
    have hV : y ∈ (β.turning p q).V := (β.turning_V p q).ge ⟨z, hz, hzy⟩
    refine ⟨hV, ?_⟩
    have hτ : (β.turning p q).τ y = z := by
      rw [← hzy, ← β.turning_σ p q, (β.turning p q).τ_σ z ((β.turning_U p q).ge hz)]
    show ‖(β.tubeCoord p ((β.turning p q).τ y)).1‖ ≤ 1 / 2
    rw [hτ, hzn]
    have h1 : 1 < ‖w.1‖ := (β.lift_mem_coverExterior_iff p (w.1, y.1.root)).1 (hv.symm ▸ y.2)
    have h0 := zero_lt_one.trans h1
    linarith [inv_anti₀ h0 hw.le, hyperbolicRadius_sub_inv (1 / 2)]

/-- **It is connected.** -/
theorem preconnectedSpace_surface [PreconnectedSpace ↥β.exterior] :
    PreconnectedSpace (β.Surface p q) := by
  have := β.preconnectedSpace_coverExterior p
  let c : ↥(ball (0 : ℂ) 1 ×ˢ (univ : Set Circle)) → β.Surface p q :=
    fun x => (β.turning p q).inl (β.tubePoint p x.1 (mem_ball_zero_iff.1 x.2.1))
  have hc : IsPreconnected (range (β.turning p q).inl) := by
    have : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : PreconnectedSpace ↥(ball (0 : ℂ) 1 ×ˢ (univ : Set Circle)) :=
      isPreconnected_iff_preconnectedSpace.1
        ((convex_ball (0 : ℂ) 1).isPreconnected.prod isPreconnected_univ)
    have hr : range c = range (β.turning p q).inl := by
      refine Subset.antisymm (range_subset_iff.2 fun x => mem_range_self _) ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨β.tubeCoord p y, mem_ball_zero_iff.2 (β.tubeCoord_spec p y).1, mem_univ _⟩,
        congrArg (β.turning p q).inl (β.tubeCoord_injective p (tubeCoord_tubePoint p β _
          (β.tubeCoord_spec p y).1))⟩
    rw [← hr]
    exact isPreconnected_range ((β.turning p q).continuous_inl.comp
      (((β.isOpenEmbedding_lift p).continuous.comp continuous_subtype_val).subtype_mk _))
  refine ⟨?_⟩
  have hU : range (β.turning p q).inl ∪ range (β.turning p q).inr = univ :=
    eq_univ_of_forall fun z => by
      obtain ⟨x | y, rfl⟩ := (β.turning p q).surjective_proj z
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
  rw [← hU]
  let z₀ := β.tubePoint p ((1 / 2 : ℝ), 1) (by rw [Complex.norm_real]; norm_num)
  have hz₀ : z₀ ∈ (β.turning p q).U := (β.turning_U p q).ge (by
    show (β.tubeCoord p z₀).1 ≠ 0
    rw [tubeCoord_tubePoint]
    norm_num)
  exact hc.union ((β.turning p q).inl z₀) ⟨z₀, rfl⟩ ⟨_, (β.turning p q).inr_σ hz₀⟩
    (isPreconnected_range (β.turning p q).continuous_inr)

/-- The gluing commutes with the roots of unity. -/
theorem isEquivariantGluing_turning :
    let _ := β.tubeAction p q
    CassonGordon.IsEquivariantGluing (Multiplicative (ZMod p)) (β.turning p q) := by
  let _ := β.tubeAction p q
  have hmem : ∀ (g : Multiplicative (ZMod p)), ∀ y ∈ β.puncturedTube p,
      g • y ∈ β.puncturedTube p := fun g y hy => by
    show (β.tubeCoord p (β.tubeRot p q g y)).1 ≠ 0
    rw [tubeCoord_tubeRot]
    exact mul_ne_zero (Circle.coe_ne_zero _) hy
  refine ⟨fun g y hy => ?_, fun g y hy => ?_⟩
  · rw [β.turning_U p q] at hy ⊢
    exact hmem g y hy
  · rw [β.turning_U p q] at hy
    rw [β.turning_σ p q]
    refine Subtype.ext ?_
    show β.lift p _ = g • β.lift p _
    rw [β.turnCoord_of_ne p q (hmem g y hy), β.turnCoord_of_ne p q hy, β.smul_lift p]
    refine congrArg (β.lift p) ?_
    show turnPoint q (β.tubeCoord p (β.tubeRot p q g y)) = _
    rw [tubeCoord_tubeRot, turnPoint_rot q _ hy]

/-- The roots of unity act on the glued manifold. -/
instance : MulAction (Multiplicative (ZMod p)) (β.Surface p q) :=
  letI := β.tubeAction p q
  CassonGordon.gluedAction (β.isEquivariantGluing_turning p q)

/-- The action on the solid torus. -/
theorem smul_inl_turning (g : Multiplicative (ZMod p)) (y : ↥(β.tubePart p)) :
    g • (β.turning p q).inl y = (β.turning p q).inl (β.tubeRot p q g y) := rfl

/-- The action on the cover of the exterior. -/
theorem smul_inr_turning (g : Multiplicative (ZMod p)) (y : ↥(β.coverExterior p)) :
    g • (β.turning p q).inr y = (β.turning p q).inr (g • y) :=
  let _ := β.tubeAction p q
  CassonGordon.gluedSMul_inr (β.isEquivariantGluing_turning p q) g y

/-- The action is smooth. -/
theorem contMDiff_smul_surface (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : β.Surface p q → β.Surface p q) := by
  have hD := β.isSmooth_turning p q
  let _ := β.tubeAction p q
  refine OpenGluing.contMDiff_desc hD
    (f := fun y : ↥(β.tubePart p) => (β.turning p q).inl (g • y))
    (g := fun y : ↥(β.coverExterior p) => (β.turning p q).inr (g • y))
    (fun y hy => (β.turning p q).inl_eq_inr_iff.2
      ⟨(β.isEquivariantGluing_turning p q).smul_mem g y hy,
        (β.isEquivariantGluing_turning p q).σ_smul g y hy⟩) ?_ ?_
  · exact (OpenGluing.contMDiff_inl hD).comp (β.contMDiff_tubeAction p q g)
  · exact (OpenGluing.contMDiff_inr hD).comp (β.contMDiff_smul_coverExterior p g)

/-- The action is continuous. -/
instance : ContinuousConstSMul (Multiplicative (ZMod p)) (β.Surface p q) :=
  ⟨fun g => (β.contMDiff_smul_surface p q g).continuous⟩

/-- **The action is free.** -/
theorem eq_one_of_smul_eq_surface (hq : IsUnit ((q : ℤ) : ZMod p))
    {g : Multiplicative (ZMod p)} {y : β.Surface p q} (h : g • y = y) : g = 1 := by
  obtain ⟨x | x, rfl⟩ := (β.turning p q).surjective_proj y
  swap
  · change g • (β.turning p q).inr x = (β.turning p q).inr x at h
    rw [β.smul_inr_turning p q] at h
    exact RootSpace.eq_one_of_smul_eq
      (congrArg Subtype.val ((β.turning p q).inr_injective h))
  change g • (β.turning p q).inl x = (β.turning p q).inl x at h
  rw [β.smul_inl_turning p q] at h
  have h' := congrArg (fun z => (β.tubeCoord p z).2) ((β.turning p q).inl_injective h)
  simp only [tubeCoord_tubeRot, mul_eq_right] at h'
  rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, ← AddChar.map_zero_eq_one
    (ZMod.toCircle (N := p))] at h'
  have e := ZMod.injective_toCircle h'
  rw [Int.cast_neg, neg_mul, neg_eq_zero, hq.mul_right_eq_zero] at e
  exact Multiplicative.toAdd.injective e

end Belt

end FurtherProofs.RationalSurgery.Knot.CassonGordon
