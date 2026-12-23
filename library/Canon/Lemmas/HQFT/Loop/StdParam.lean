/-
The standard parametrisation of the circle `ℝ/ℤ` and the loop of a map of the circle.
-/
import Canon.AlgebraicTopology.HQFT.Loop
import Canon.Lemmas.HQFT.CircleModels

/-!
# The standard parametrisation of the circle

The circle `ℝ/ℤ` with a characteristic map `g` that sends `0` to the base point is a circle
X-manifold; the quotient map of the line is an oriented based parametrisation of it, and the loop
that it draws in the target is `s ↦ g s`, for `s` in `[0, 1]`.

## Main definitions

* `HQFT.Model.stdLoop`: the loop `s ↦ g s` of a map `g` of the circle.
* `HQFT.Model.stdParam`: the quotient map of the line as a parametrisation of the circle.

## Main statements

* `HQFT.Model.loopClass_stdParam`: the class of the standard parametrisation is the class of
  the loop of `g`.
* `HQFT.Model.mk_eq_mk_iff`: two loops have one class exactly when they are homotopic.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus Bordism.HQFTBridge FundamentalGroup

universe v

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The loop `s ↦ g s`, for `s` in `[0, 1]`, of a map `g` of the circle `ℝ/ℤ` that sends `0` to
`x`. -/
def stdLoop (g : C(Circ, X)) (hg : g 0 = x) : Path x x where
  toFun s := g ((s : ℝ) : Circ)
  continuous_toFun := g.continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
  source' := by
    show g (((0 : unitInterval) : ℝ) : Circ) = x
    rw [Set.Icc.coe_zero, coe_zero_circ, hg]
  target' := by
    show g (((1 : unitInterval) : ℝ) : Circ) = x
    rw [Set.Icc.coe_one, AddCircle.coe_period, hg]

theorem stdLoop_apply (g : C(Circ, X)) (hg : g 0 = x) (s : unitInterval) :
    stdLoop g hg s = g ((s : ℝ) : Circ) := rfl

/-- The quotient map of the line, as an oriented based parametrisation of the circle `ℝ/ℤ`. -/
def stdParam (g : C(Circ, X)) (hg : g 0 = x) : (circleX g hg).CircleParam where
  toFun t := (t : Circ)
  contMDiff t := (param_affine t).1
  periodic t := AddCircle.coe_add_period 1 t
  injOn := fun s hs t ht h => (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨one_pos⟩)
    (a := 0) (by simpa using hs) (by simpa using ht)).1 h
  surjective := QuotientAddGroup.mk_surjective
  basepoint_mem := coe_zero_circ
  orientation t := by
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : Circ)) t) 1 0
    rw [(param_affine t).2]
    simp [ContinuousLinearMap.toSpanSingleton_apply]

theorem stdParam_apply (g : C(Circ, X)) (hg : g 0 = x) (t : ℝ) :
    (stdParam g hg).toFun t = (t : Circ) := rfl

/-- The class of the standard parametrisation of the circle with characteristic map `g` is the
class of the loop of `g`. -/
theorem loopClass_stdParam (g : C(Circ, X)) (hg : g 0 = x) :
    (stdParam g hg).loopClass = Concat.mk (stdLoop g hg) := rfl

/-- Two loops have one class in the fundamental group exactly when they are homotopic. -/
theorem mk_eq_mk_iff {γ δ : Path x x} : Concat.mk γ = Concat.mk δ ↔ γ.Homotopic δ := by
  rw [Concat.mk, Concat.mk, MulOpposite.op_inj]
  constructor
  · intro h
    have h' := congrArg FundamentalGroup.toPath h
    exact Path.Homotopic.Quotient.exact h'
  · intro h
    rw [Path.Homotopic.Quotient.eq.2 h]

/-- The class of a parametrisation is the class of any loop that agrees with the loop it draws
in the target. -/
theorem loopClass_eq_mk {M : XManifold.{0} X x 1} (c : M.CircleParam) (γ : Path x x)
    (h : ∀ s : unitInterval, M.charMap (c.toFun s) = γ s) : c.loopClass = Concat.mk γ :=
  congrArg Concat.mk (Path.ext (funext h))

end HQFT.Model

end
