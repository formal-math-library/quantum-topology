import Canon.Other.Proofs.Category.CocontinuousLinear
import Canon.PrTensor.DeligneKelly

/-!
# Cocontinuous linear functors in two versions

The functors between linear categories that are linear and preserve small colimits are defined
twice in the library, and so are the functors of two variables with these properties in each
variable. The versions in the namespace `PrTensor` are those for the 2-category of locally
presentable categories over a field `k : Type u`: the categories have their objects in
`Type (u + 1)` and their morphisms in `Type u`. The versions in the namespace `Canon` allow any
commutative ring and any universes. For the categories of the first kind the two agree, whether
these are locally presentable or not.

## Main results

* `Published.Links.CocontinuousLinear.isCocontinuousLinear_iff`: the two notions of cocontinuous
  linear functor agree.
* `Published.Links.CocontinuousLinear.isCocontinuousBilinear_iff`: the two notions of functor of
  two variables that is cocontinuous and linear in each variable agree.
-/

open CategoryTheory

namespace Published.Links.CocontinuousLinear

universe u

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- **Cocontinuous linear functors in two versions.** A functor between linear categories over a
field `k : Type u`, with objects in `Type (u + 1)` and morphisms in `Type u`, satisfies
`Canon.IsCocontinuousLinear` exactly when it satisfies `PrTensor.IsCocontinuousLinear`. -/
theorem isCocontinuousLinear_iff (F : M ⥤ N) :
    Canon.IsCocontinuousLinear k F ↔ PrTensor.IsCocontinuousLinear k F :=
  ⟨fun h => ⟨h.additive, h.linear, h.preservesColimits⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Cocontinuous bilinear functors in two versions.** A functor of two variables between linear
categories over a field `k : Type u`, with objects in `Type (u + 1)` and morphisms in `Type u`,
satisfies `Canon.IsCocontinuousBilinear` exactly when it satisfies
`PrTensor.IsCocontinuousBilinear`. -/
theorem isCocontinuousBilinear_iff (T : M ⥤ N ⥤ P) :
    Canon.IsCocontinuousBilinear k T ↔ PrTensor.IsCocontinuousBilinear k T :=
  ⟨fun h => ⟨fun m => (isCocontinuousLinear_iff _).1 (h.cocontinuousLinear_left m),
    fun n => (isCocontinuousLinear_iff _).1 (h.cocontinuousLinear_right n)⟩,
  fun h => ⟨fun m => (isCocontinuousLinear_iff _).2 (h.1 m),
    fun n => (isCocontinuousLinear_iff _).2 (h.2 n)⟩⟩

end Published.Links.CocontinuousLinear
