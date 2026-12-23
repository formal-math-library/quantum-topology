/-
Internal Homs of a monoidal category acting on itself, out of an object with a dual.
-/
import Canon.TensorCat.InternalHom
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Internal Homs out of an object with a dual

A monoidal category `C` acts on itself by its tensor product. If the object `g` has a dual `g'`,
then `l ⊗ g'` is an internal Hom from `g` to `l` (`Published3.dualHom`). For finite-dimensional
vector spaces its dimension is the product of those of `g` and `l`.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

universe v u

/-- The object `l ⊗ g'` is an internal Hom from `g` to `l` if `g'` is a dual of `g`. -/
def dualHom {C : Type u} [Category.{v} C] [MonoidalCategory C] (g g' : C) [ExactPairing g g']
    (l : C) : InternalHom C g l where
  obj := l ⊗ g'
  homEquiv Z := (tensorRightAdjunction g g').homEquiv Z l
  homEquiv_naturality f h := (tensorRightAdjunction g g').homEquiv_naturality_left f h

/-- The dimension of the internal Hom of finite-dimensional vector spaces. -/
theorem finrank_dualHom (k : Type u) [Field k] (V W : FGModuleCat.{u} k) :
    Module.finrank k (dualHom V (FGModuleCat.FGModuleCatDual k V) W).obj =
      Module.finrank k W * Module.finrank k V := by
  change Module.finrank k (TensorProduct k W (Module.Dual k V)) = _
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq]

end Published3
