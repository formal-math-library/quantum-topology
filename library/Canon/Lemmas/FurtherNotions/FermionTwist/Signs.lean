import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreComponents
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# Twisted locally constant functions

Signs between near points that fit together describe a double covering of a space.  The functions on
the double covering that are locally constant and odd are functions on the space that are constant
up to these signs.

## Main definitions

* `FurtherNotions.SignSystem X`: signs between near points that fit together.
* `FurtherNotions.SignSystem.spinors τ p E s`: the functions with values in `E`, constant up to signs,
  on the fibre of `p` over `s`.
* `FurtherNotions.SignSystem.IsMap τ' τ φ σ`: a map that is compatible with the signs up to a change of
  signs `σ`.
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions

/-- Signs between the points of a space that fit together for points which are near. -/
structure SignSystem (X : Type*) [TopologicalSpace X] where
  /-- The sign between two points. -/
  sign : X → X → ℤˣ
  sign_self : ∀ x, sign x x = 1
  sign_mul : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, sign x z = sign x y * sign y z

namespace SignSystem

variable {X X' X'' S S' S'' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] (τ : SignSystem X) {τ' : SignSystem X'} {τ'' : SignSystem X''} (p : X → S)
  (E : Type*) [AddCommGroup E] [Module ℝ E] (s : S)

/-- The functions on the fibre of `p` over `s` with values in `E` that are constant near each point
up to the signs. -/
def spinors : Submodule ℝ ({x // p x = s} → E) where
  carrier := {h | ∀ x, ∀ᶠ y in 𝓝 x, h y = τ.sign x.1 y.1 • h x}
  zero_mem' _ := .of_forall fun _ => (smul_zero _).symm
  add_mem' ha hb x := by
    filter_upwards [ha x, hb x] with y h h'
    rw [Pi.add_apply, Pi.add_apply, h, h', smul_add]
  smul_mem' c _ ha x := by
    filter_upwards [ha x] with y h
    rw [Pi.smul_apply, Pi.smul_apply, h, smul_comm]

/-- The map `φ` is compatible with the signs of two spaces, if they are changed by the signs `σ`. -/
def IsMap (τ' : SignSystem X') (τ : SignSystem X) (φ : X' → X) (σ : X' → ℤˣ) : Prop :=
  Continuous φ ∧ ∀ x, ∀ᶠ y in 𝓝 x, σ y * τ.sign (φ x) (φ y) = τ'.sign x y * σ x

variable {τ p E s}

/-- The pullback of functions that are constant up to signs. -/
def IsMap.pull {φ : X' → X} {σ : X' → ℤˣ} (h : IsMap τ' τ φ σ) {p' : X' → S'} {f : S' → S}
    (hp : ∀ x, p (φ x) = f (p' x)) (t : S') : τ.spinors p E (f t) →ₗ[ℝ] τ'.spinors p' E t where
  toFun a := ⟨fun x => σ x.1 • a.1 ⟨φ x.1, (hp x.1).trans (congrArg f x.2)⟩, fun x => by
    have hφ : Continuous fun x : {x // p' x = t} => (⟨φ x.1, (hp x.1).trans (congrArg f x.2)⟩ :
      {x // p x = f t}) := (h.1.comp continuous_subtype_val).subtype_mk _
    filter_upwards [hφ.continuousAt.eventually (a.2 _),
      continuous_subtype_val.continuousAt.eventually (h.2 x.1)] with y h₁ h₂
    rw [h₁, smul_smul, smul_smul, h₂]⟩
  map_add' a b := Subtype.ext (funext fun x => smul_add _ _ _)
  map_smul' c a := Subtype.ext (funext fun x => smul_comm _ _ _)

end SignSystem

end FurtherNotions

end
