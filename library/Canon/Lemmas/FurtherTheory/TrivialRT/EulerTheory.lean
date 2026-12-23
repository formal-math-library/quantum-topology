import Canon.DefectTQFT.TrivialRT.PointedTheory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.Nat.BinaryRec

/-!
# The trivial Reshetikhin–Turaev theory with Euler weights, without points

The restriction of the trivial theory to bordisms without points, from which its point defects and
the theory itself are built.

## Main definitions

* `DefectTQFT.IsEulerRTTheory Z ι`: the functor is this theory, in the coordinates `ι`.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DefectTQFT

open Ribbonisation

variable {k : Type u} [Field k]

/-- The symmetric monoidal functor `Z` is the trivial Reshetikhin–Turaev theory with Euler weights
and without points, and `ι` embeds the spaces in those of the ribbonisations: the image is that of
the idempotent of a cylinder, bordisms have the values of their ribbonisations, and products of
vectors are products of functions. -/
def IsEulerRTTheory (Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k) [Z.Braided]
    (ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z.obj X →ₗ[k] (EndColouring X.complex → k)) : Prop :=
  (∀ X μ, Function.Injective (ι X μ)) ∧
  (∀ X μ (W : DefectBordism X X) (d : Framing W.complex W.inMap W.outMap μ μ), W.toHom = 𝟙 X →
    LinearMap.range (ι X μ) = LinearMap.range (value d)) ∧
  (∀ X Y μ ν (W : DefectBordism X Y) (d : Framing W.complex W.inMap W.outMap μ ν) z,
    ι Y ν ((Z.map W.toHom).hom z) = value d (ι X μ z)) ∧
  ∀ X Y μ ν ρ a b c,
    AgreeAlong (M := X.complex) (M' := (X.tensor Y).complex) (Nat.bit false) μ a ρ c →
    AgreeAlong (M := Y.complex) (M' := (X.tensor Y).complex) (Nat.bit true) ν b ρ c →
      ∀ (y : Z.obj X) (z : Z.obj Y),
        ι (X.tensor Y) ρ ((Functor.LaxMonoidal.μ Z X Y).hom (y ⊗ₜ z)) c = ι X μ y a * ι Y ν z b

end DefectTQFT
