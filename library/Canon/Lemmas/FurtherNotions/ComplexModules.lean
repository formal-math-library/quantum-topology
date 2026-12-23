/-
Families of complex vector spaces are sheaves of modules over the complex functions.
-/
import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars

/-!
# Families of complex vector spaces as sheaves of modules

A family of vector spaces over a supermanifold is a sheaf of graded topological modules over the
functions.  Over the complex numbers these are the functions with complex values.  Such a sheaf is
the same as a family of real vector spaces whose sections may be multiplied by complex numbers, and
the same as a family of real vector spaces with a complex structure, an operator with square `-1`.

## Main definitions and results

* `FurtherNotions.FunctionAction 𝕜 V`: the ways to make the family `V` of real vector spaces a sheaf of
  modules over the functions with values in `𝕜`, the real or the complex numbers.
* `FurtherNotions.Scalars.exists_equiv_functionAction`: they are the multiplications by numbers.
* `FurtherNotions.Scalars.exists_equiv_complexStructure`: they are the complex structures, for the
  complex numbers.
-/

open TopologicalSpace Supermanifold ModuleSheaf
open scoped TensorProduct

noncomputable section

universe u

namespace FurtherNotions

variable {S : Supermanifold.{u}}

/-- A way to make the family `V` of real vector spaces a sheaf of `ℤ/2`-graded topological modules
over the functions with values in `𝕜`: these functions multiply its sections, and the real ones
among them do it as before. -/
@[ext]
structure FunctionAction (𝕜 : Type) [RCLike 𝕜] (V : ModuleSheaf S) where
  /-- The action of the functions. -/
  act : ∀ U, 𝕜 ⊗[ℝ] S.functions U →ₐ[ℝ] Module.End ℝ (V.sections U)
  act_one_tmul : ∀ U (a : S.functions U) x, act U (1 ⊗ₜ a) x = a • x
  continuous_act : ∀ U c,
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (functionsTopology S U) inferInstance) _
      fun p : S.functions U × V.sections U => act U (c ⊗ₜ p.1) p.2
  restrict_act : ∀ {U U' : Opens S.space} (h : U ≤ U') c a x,
    V.restrict h (act U' (c ⊗ₜ a) x) = act U (c ⊗ₜ S.restrict h a) (V.restrict h x)
  parity_act : ∀ U c a x,
    V.parity U (act U (c ⊗ₜ a) x) = act U (c ⊗ₜ (S.functions U).parity a) (V.parity U x)

namespace Scalars

variable {𝕜 : Type} [RCLike 𝕜] {V : ModuleSheaf S}

private theorem commute_smul (s : Scalars 𝕜 V) (U : Opens S.space) (c : 𝕜) (a : S.functions U) :
    Commute (s.app U c) (Algebra.lsmul ℝ ℝ (V.sections U) a) :=
  LinearMap.ext fun x => s.app_smul U c a x

private def act (s : Scalars 𝕜 V) (U : Opens S.space) :
    𝕜 ⊗[ℝ] S.functions U →ₐ[ℝ] Module.End ℝ (V.sections U) :=
  Algebra.TensorProduct.lift (s.app U) (Algebra.lsmul ℝ ℝ (V.sections U)) (s.commute_smul U)

private theorem act_tmul (s : Scalars 𝕜 V) (U : Opens S.space) (c : 𝕜) (a : S.functions U)
    (x : V.sections U) : s.act U (c ⊗ₜ a) x = s.app U c (a • x) := by
  rw [act, Algebra.TensorProduct.lift_tmul]
  rfl

/-- **Families of vector spaces over `𝕜` are sheaves of modules over the functions with values in
`𝕜`.**  A multiplication of the sections by numbers extends in exactly one way to one by functions
with values in `𝕜`, and every sheaf of modules over these functions arises so. -/
theorem exists_equiv_functionAction (V : ModuleSheaf S) :
    ∃ e : Scalars 𝕜 V ≃ FunctionAction 𝕜 V,
      ∀ s U c a x, (e s).act U (c ⊗ₜ a) x = s.app U c (a • x) := by
  have key (t : FunctionAction 𝕜 V) (U) (c : 𝕜) (a : S.functions U) (x : V.sections U) :
      t.act U (c ⊗ₜ a) x = t.act U (c ⊗ₜ 1) (a • x) := by
    rw [← t.act_one_tmul, ← Module.End.mul_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  refine ⟨{
    toFun := fun s => {
      act := s.act
      act_one_tmul := fun U a x => by rw [act_tmul, map_one]; rfl
      continuous_act := fun U c => ?_
      restrict_act := fun h c a x => ?_
      parity_act := fun U c a x => ?_ }
    invFun := fun t => {
      app := fun U => (t.act U).comp Algebra.TensorProduct.includeLeft
      continuous := fun U c => ?_
      natural := fun h c x => ?_
      app_smul := fun U c a x => ?_
      app_parity := fun U c x => ?_ }
    left_inv := fun s => ?_
    right_inv := fun t => ?_ }, fun s U c a x => s.act_tmul U c a x⟩
  · let := functionsTopology S U
    simp only [act_tmul]
    exact (s.continuous U c).comp (V.continuous_smul U)
  · rw [act_tmul, act_tmul, ← s.natural, V.restrict_smul]
  · rw [act_tmul, act_tmul, ← s.app_parity, V.parity_smul]
  · let := functionsTopology S U
    exact (t.continuous_act U c).comp (continuous_const.prodMk continuous_id)
  · have := t.restrict_act h c 1 x
    rw [map_one] at this
    exact this.symm
  · refine (key t U c a x).symm.trans ?_
    rw [← t.act_one_tmul]
    change _ = (t.act U (1 ⊗ₜ a) * t.act U (c ⊗ₜ 1)) x
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · have := t.parity_act U c 1 x
    rw [map_one] at this
    exact this.symm
  · refine Scalars.ext (funext fun U => AlgHom.ext fun c => LinearMap.ext fun x => ?_)
    exact (s.act_tmul U c 1 x).trans (by rw [one_smul])
  · refine FunctionAction.ext (funext fun U => Algebra.TensorProduct.ext' fun c a =>
      LinearMap.ext fun x => ?_)
    exact (act_tmul _ U c a x).trans (key t U c a x).symm

/-- **Families of complex vector spaces are families of real ones with a complex structure**, which
is the multiplication by the imaginary unit. -/
theorem exists_equiv_complexStructure (V : ModuleSheaf S) :
    ∃ e : Scalars ℂ V ≃ {J : Operator V V // ∀ U x, J.app U (J.app U x) = -x},
      ∀ s U x, (e s).1.app U x = s.app U Complex.I x := by
  have hI (s : Scalars ℂ V) (U) (x : V.sections U) :
      s.app U Complex.I (s.app U Complex.I x) = -x := by
    rw [← Module.End.mul_apply, ← map_mul, Complex.I_mul_I, map_neg, map_one]
    rfl
  refine ⟨{
    toFun := fun s => ⟨⟨fun U => s.app U Complex.I, fun U => s.continuous U _,
      fun h x => s.natural h _ x, fun U a x => s.app_smul U _ a x,
      fun U x => s.app_parity U _ x⟩, hI s⟩
    invFun := fun J => {
      app := fun U => Complex.liftAux (J.1.app U) (LinearMap.ext (J.2 U))
      continuous := fun U c =>
        (continuous_const_smul c.re).add ((J.1.continuous U).const_smul c.im)
      natural := fun {U U'} h c x => ?_
      app_smul := fun U c a x => ?_
      app_parity := fun U c x => ?_ }
    left_inv := fun s => Scalars.ext (funext fun U =>
      Complex.algHom_ext (Complex.liftAux_apply_I (s.app U Complex.I) (LinearMap.ext (hI s U))))
    right_inv := fun J => Subtype.ext (Operator.ext (funext fun U =>
      Complex.liftAux_apply_I (J.1.app U) (LinearMap.ext (J.2 U)))) }, fun s U x => rfl⟩
  · change c.re • V.restrict h x + c.im • J.1.app U (V.restrict h x) =
      V.restrict h (c.re • x + c.im • J.1.app U' x)
    rw [J.1.natural, map_add, map_smul, map_smul]
  · change c.re • a • x + c.im • J.1.app U (a • x) = a • (c.re • x + c.im • J.1.app U x)
    rw [J.1.map_smul, smul_add, smul_comm c.re, smul_comm c.im]
  · change c.re • V.parity U x + c.im • J.1.app U (V.parity U x) =
      V.parity U (c.re • x + c.im • J.1.app U x)
    rw [J.1.map_parity, map_add, map_smul, map_smul]

end Scalars

end FurtherNotions

end
