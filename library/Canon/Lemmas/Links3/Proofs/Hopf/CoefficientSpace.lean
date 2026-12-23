import Canon.Lemmas.PolynomialRep.CoefficientSpace
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients

/-!
# Matrix coefficients of one module and of a class of modules

For a representation `ρ` of a monoid `G` the functions `g ↦ φ (ρ g)`, with `φ` a linear form on the
endomorphisms, form the space `Representation.coefficients ρ`. The space `O` of a ribbon Hopf
algebra `U` is the span of the matrix coefficients of all modules of its class. A linear form on `U`
is therefore in `O` when, as a function on the multiplicative monoid of `U`, it is in the span of
the spaces of these modules. In the same way the restrictions of `O` to a monoid that maps to `U`
form the span of the spaces of the modules as representations of this monoid.

## Main results

* `Published3.Links.CoefficientSpace.map_coefficientSpace`
* `Published3.Links.CoefficientSpace.mem_coefficientSpace_iff`
-/

namespace Published3.Links.CoefficientSpace

open Hopf

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- The restriction of the linear forms on `U` to a monoid that maps to `U`. -/
def restriction (k : Type u) {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {G : Type*}
    [Monoid G] (ι : G →* U) : Module.Dual k U →ₗ[k] (G → k) :=
  LinearMap.pi fun g => Module.Dual.eval k U (ι g)

/-- A finite-dimensional module over `U` as a representation of a monoid that maps to `U`. -/
def representation {G : Type*} [Monoid G] (ι : G →* U) (W : Hopf.FDRep k U) :
    Representation k G W.V :=
  (W.ρ : U →* Module.End k W.V).comp ι

/-- The restrictions of the elements of `O` to a monoid `G` that maps to `U` form the span of the
spaces of matrix coefficients of the modules of the class, as representations of `G`. -/
theorem map_coefficientSpace {G : Type*} [Monoid G] (ι : G →* U) :
    𝓡.coefficientSpace.map (restriction k ι) =
      ⨆ W : {W : Hopf.FDRep k U // 𝓡.category W}, (representation ι W.1).coefficients := by
  rw [RibbonCompletion.coefficientSpace, Submodule.map_iSup]
  refine iSup_congr fun W => ?_
  rw [← LinearMap.range_comp]
  rfl

/-- A linear form on `U` is in `O` exactly when, as a function on the multiplicative monoid of `U`,
it is in the span of the spaces of matrix coefficients of the modules of the class. -/
theorem mem_coefficientSpace_iff (f : Module.Dual k U) :
    f ∈ 𝓡.coefficientSpace ↔ ⇑f ∈ ⨆ W : {W : Hopf.FDRep k U // 𝓡.category W},
      (representation (MonoidHom.id U) W.1).coefficients := by
  have hinj : Function.Injective (restriction k (MonoidHom.id U)) := fun f g h =>
    LinearMap.ext fun x => congrFun h x
  rw [← map_coefficientSpace]
  exact (hinj.mem_set_image (s := 𝓡.coefficientSpace)).symm

end Published3.Links.CoefficientSpace
