/-
The annulus as a planar surface with one hole.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The annulus

The fundamental group of the annulus is infinite cyclic by the winding number, the clockwise outer
loop has winding number `-1`, is freely homotopic to the clockwise boundary of the hole, and is a
standard system.  Every free class is the class of a based loop and has a winding number.
-/

open Real Metric
open scoped unitInterval

noncomputable section

namespace GoldmanTuraev.Annulus

open PlanarSurface

/-- The annulus between the circles of radius `1/2` and `1`. -/
def annulus : PlanarSurface 1 where
  centre := 0
  radius := 1
  holeCentre _ := 0
  holeRadius _ := 1 / 2
  baseAngle := 0
  radius_pos := one_pos
  holeRadius_pos _ := by norm_num
  subset_ball _ := closedBall_subset_ball (by norm_num)
  disjoint i j h := absurd (Subsingleton.elim i j) h

theorem zero_notMem_annulus : (0 : EuclideanSpace ℝ (Fin 2)) ∉ annulus.carrier :=
  fun h => h.2 (Set.mem_iUnion.2 ⟨0, mem_ball_self (annulus.holeRadius_pos 0)⟩)

/-- The plane as the complex plane. -/
def toC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem toC_circlePoint (r a : ℝ) :
    toC (circlePoint 0 r a) = r • (Circle.exp a : ℂ) := by
  rw [circlePoint, zero_add, map_smul]
  congr 1
  refine toC.symm.injective ?_
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext i
  fin_cases i <;>
    simp [toC, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem mem_annulus {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulus.carrier ↔ ‖x‖ ≤ 1 ∧ 1 / 2 ≤ ‖x‖ := by
  simp [carrier, annulus]

theorem toC_ne_zero (x : annulus.carrier) : toC x ≠ 0 := by
  rw [map_ne_zero_iff _ toC.injective]
  exact fun h => zero_notMem_annulus (h ▸ x.2)

/-- The radial projection of the annulus to the circle. -/
def radial : C(annulus.carrier, Circle) where
  toFun x := ⟨‖toC x‖⁻¹ • toC x, by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [inv_mul_cancel₀ (norm_ne_zero_iff.2 fun h => zero_notMem_annulus (h ▸ x.2))]⟩
  continuous_toFun := by
    have hi : Continuous fun x : annulus.carrier => ‖toC x‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x => norm_ne_zero_iff.2 (toC_ne_zero x)
    exact Continuous.subtype_mk (hi.smul (by fun_prop)) _

/-- The unit circle in the annulus. -/
def unitCircle : C(Circle, annulus.carrier) :=
  ⟨fun z => ⟨toC.symm z, mem_annulus.2 (by
    rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]; norm_num)⟩, by fun_prop⟩

/-- The identity of the annulus is homotopic to the radial projection to the unit circle. -/
def radialHomotopy : (ContinuousMap.id annulus.carrier).Homotopy (unitCircle.comp radial) where
  toFun p := ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹) •
      (p.2 : EuclideanSpace ℝ (Fin 2)), mem_annulus.2 (by
    obtain ⟨h1, h2⟩ := mem_annulus.1 p.2.2
    have ht := p.1.2
    rw [Set.mem_Icc] at ht
    have hp : (0 : ℝ) < ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
      have := inv_nonneg.2 hp.le
      nlinarith [mul_nonneg ht.1 this]), add_mul, mul_assoc, inv_mul_cancel₀ hp.ne']
    constructor <;> nlinarith)⟩
  continuous_toFun := by
    have hi : Continuous fun p : I × annulus.carrier =>
        ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹ :=
      Continuous.inv₀ (continuous_subtype_val.comp continuous_snd).norm fun p =>
        norm_ne_zero_iff.2 fun h => zero_notMem_annulus (h ▸ p.2.2)
    fun_prop
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by
    show ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * ‖(x : EuclideanSpace ℝ (Fin 2))‖⁻¹) •
        (x : EuclideanSpace ℝ (Fin 2)) =
      toC.symm (‖toC x‖⁻¹ • toC (x : EuclideanSpace ℝ (Fin 2)))
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]
    simp)

/-- The winding number around the hole of the annulus. -/
def winding : annulus.Pi →* Multiplicative ℤ where
  toFun g := Circle.fundamentalGroupEquiv _ (FundamentalGroup.map radial annulus.basePoint g.unop)
  map_one' := by rw [MulOpposite.unop_one, map_one, map_one]
  map_mul' a b := by rw [MulOpposite.unop_mul, map_mul, map_mul, mul_comm]

theorem winding_injective : Function.Injective winding := by
  intro a b h
  refine MulOpposite.unop_injective ?_
  have h' := (Circle.fundamentalGroupEquiv _).injective h
  have hid : ∀ g : FundamentalGroup annulus.carrier annulus.basePoint,
      FundamentalGroup.map (ContinuousMap.id annulus.carrier) annulus.basePoint g = g :=
    fun g => by
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      rfl
  have hcomp : ∀ g : FundamentalGroup annulus.carrier annulus.basePoint,
      FundamentalGroup.map (unitCircle.comp radial) annulus.basePoint g =
        FundamentalGroup.map unitCircle (radial annulus.basePoint)
          (FundamentalGroup.map radial annulus.basePoint g) :=
    fun g => by
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      rfl
  have key := fun g => FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy radialHomotopy
    annulus.basePoint g
  refine (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (radialHomotopy.evalAt annulus.basePoint)).injective ?_
  rw [← hid a.unop, ← hid b.unop, ← key, ← key, hcomp, hcomp, h']

/-- The clockwise outer loop has winding number `-1`. -/
theorem winding_outerLoop : winding annulus.outerLoop = Multiplicative.ofAdd (-1) := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => -2 * π * t, by fun_prop⟩
    (fun t => ?_) (-1)).2 (by simp)
  refine Circle.ext ?_
  show (Circle.exp (-2 * π * t) : ℂ) =
    ‖toC (circlePoint 0 1 (0 - 2 * π * t))‖⁻¹ • toC (circlePoint 0 1 (0 - 2 * π * t))
  rw [toC_circlePoint]
  simp [Complex.norm_exp]

/-- The clockwise outer loop generates the group of the annulus freely. -/
theorem annulus_lift_bijective :
    Function.Bijective (FreeGroup.lift ![annulus.outerLoop]) := by
  let back : Multiplicative ℤ →* FreeGroup (Fin 1) := zpowersHom _ (FreeGroup.of 0)⁻¹
  have hback : back.comp (winding.comp (FreeGroup.lift ![annulus.outerLoop])) =
      MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i
    simp [back, winding_outerLoop, zpowersHom_apply]
  refine ⟨fun a b h => ?_, fun g => ?_⟩
  · have h' := congrArg (fun x => back (winding x)) h
    exact (DFunLike.congr_fun hback a).symm.trans (h'.trans (DFunLike.congr_fun hback b))
  · refine ⟨(FreeGroup.of 0) ^ (-Multiplicative.toAdd (winding g)), winding_injective ?_⟩
    rw [map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero, map_zpow, winding_outerLoop]
    apply Multiplicative.toAdd.injective
    simp

/-- A clockwise circle shrinking from the outer circle of the annulus to the hole. -/
def shrinkingCircle : C(I × I, annulus.carrier) where
  toFun p := ⟨circlePoint 0 (1 - (p.1 : ℝ) / 2) (0 - 2 * π * p.2), by
    have h := dist_circlePoint 0 (1 - (p.1 : ℝ) / 2) (0 - 2 * π * p.2)
      (by linarith [p.1.2.2, p.1.2.1])
    rw [dist_zero_right] at h
    rw [mem_annulus, h]
    constructor <;> linarith [p.1.2.2, p.1.2.1]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold circlePoint
    fun_prop

/-- The clockwise outer loop of the annulus is freely homotopic to the clockwise boundary of the
hole. -/
theorem classOf_outerLoop : annulus.classOf annulus.outerLoop = annulus.holeClass 0 := by
  refine Quotient.sound (FundamentalGroup.homotopic_of_square shrinkingCircle (fun s => ?_)
    (fun t => ?_) fun t => ?_)
  · exact Subtype.ext (by simp [shrinkingCircle, circlePoint])
  · rw [Goldman.circleMapOfLoop_exp]
    refine Subtype.ext ?_
    show circlePoint 0 1 (0 - 2 * π * t) = circlePoint 0 (1 - ((0 : I) : ℝ) / 2) (0 - 2 * π * t)
    simp
  · refine Subtype.ext ?_
    show (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) •
        !₂[(Circle.exp (2 * π * t) : ℂ).re, -(Circle.exp (2 * π * t) : ℂ).im] =
      circlePoint 0 (1 - ((1 : I) : ℝ) / 2) (0 - 2 * π * t)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num [circlePoint]

/-- The clockwise outer loop is a standard system of the annulus. -/
theorem isStandardSystem : annulus.IsStandardSystem ![annulus.outerLoop] :=
  ⟨annulus_lift_bijective, fun i => by fin_cases i; exact classOf_outerLoop, by simp⟩

/-- The winding number of a free class of the annulus. -/
def turns : Goldman.FreeLoopClass annulus.carrier → Multiplicative ℤ :=
  Quotient.lift (fun c => Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (radial.comp c) _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))))
    fun _ _ h => Circle.fundamentalGroupEquiv_map_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl radial).comp h) _ _

/-- The winding number of the class of a based loop is that of the loop. -/
theorem turns_classOf (g : annulus.Pi) : turns (annulus.classOf g) = winding g := by
  obtain ⟨L, hL⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.unop)
  obtain rfl : g = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) := by
    rw [hL]
    rfl
  have hpt : ∀ t : I, (radial.comp (Goldman.circleMapOfLoop L))
      (Circle.exp (0 + (1 : ℤ) * t * (2 * π))) = radial (L t) := fun t => by
    show radial (Goldman.circleMapOfLoop L _) = _
    rw [show (0 + ((1 : ℤ) : ℝ) * t * (2 * π)) = 2 * π * t by push_cast; ring,
      Goldman.circleMapOfLoop_exp]
  obtain ⟨Γ, hΓ⟩ := Circle.exists_lift_exp (L.map radial.continuous)
  set k := winding (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)))
  have hk : Γ 1 = Γ 0 + (Multiplicative.toAdd k : ℤ) * (2 * π) :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff (L.map radial.continuous) Γ hΓ _).1 rfl
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ (fun t => ?_) _).2 hk
  show Circle.exp (Γ t) = (radial.comp (Goldman.circleMapOfLoop L))
    (Circle.exp (0 + (1 : ℤ) * t * (2 * π)))
  rw [hΓ t, hpt t]
  rfl

/-- Every free class of the annulus is the class of a loop at the base point. -/
theorem classOf_surjective : Function.Surjective annulus.classOf := by
  intro c
  obtain ⟨p, a, rfl⟩ := Goldman.exists_freeClassOf_eq c
  have hpath : ∀ x : annulus.carrier, Joined x (unitCircle (radial x)) := fun x =>
    ⟨radialHomotopy.evalAt x⟩
  have hbp : Joined annulus.basePoint p :=
    (hpath annulus.basePoint).trans
      (((PathConnectedSpace.joined (radial annulus.basePoint) (radial p)).map
        unitCircle.continuous).trans (hpath p).symm)
  let q := Path.Homotopic.Quotient.mk hbp.somePath
  exact ⟨MulOpposite.op (FundamentalGroup.fromPath ((q.trans a).trans q.symm)),
    Goldman.freeClassOf_conj q a⟩

end GoldmanTuraev.Annulus

end
