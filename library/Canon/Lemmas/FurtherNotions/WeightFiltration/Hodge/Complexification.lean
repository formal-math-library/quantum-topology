/-
The complexification of a real vector space, as pairs of a real and an imaginary part.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Functor
import Mathlib.Analysis.Complex.Basic

/-!
# Complexification

The complexification of a real vector space `M` consists of the sums `u + i v` with `u` and `v` in
`M`.  It takes functorial real cochain complexes to complex ones.

## Main definitions

* `FurtherNotions.WeightFiltration.Complexification M`, with the maps
  `FurtherNotions.WeightFiltration.Complexification.map f` and the conjugation
  `FurtherNotions.WeightFiltration.Complexification.conj M`.
* `FurtherNotions.WeightFiltration.CochainFunctor.complexify F`
-/

noncomputable section

namespace FurtherNotions.WeightFiltration

universe u v

/-- The **complexification** of a real vector space `M`: the pairs `(u, v)`, read as `u + i v`. -/
def Complexification (M : Type u) : Type u := M × M

namespace Complexification

variable {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]

instance : AddCommGroup (Complexification M) := inferInstanceAs (AddCommGroup (M × M))

variable [Module ℝ M] [Module ℝ N]

instance : Module ℂ (Complexification M) where
  smul z x := (z.re • x.1 - z.im • x.2, z.re • x.2 + z.im • x.1)
  one_smul x := Prod.ext (by change (1 : ℝ) • x.1 - (0 : ℝ) • x.2 = x.1; simp)
    (by change (1 : ℝ) • x.2 + (0 : ℝ) • x.1 = x.2; simp)
  mul_smul z w x := Prod.ext
    (by
      change (z * w).re • x.1 - (z * w).im • x.2 =
        z.re • (w.re • x.1 - w.im • x.2) - z.im • (w.re • x.2 + w.im • x.1)
      rw [Complex.mul_re, Complex.mul_im]
      module)
    (by
      change (z * w).re • x.2 + (z * w).im • x.1 =
        z.re • (w.re • x.2 + w.im • x.1) + z.im • (w.re • x.1 - w.im • x.2)
      rw [Complex.mul_re, Complex.mul_im]
      module)
  smul_zero z := Prod.ext (by change z.re • (0 : M) - z.im • (0 : M) = 0; simp)
    (by change z.re • (0 : M) + z.im • (0 : M) = 0; simp)
  smul_add z x y := Prod.ext
    (by
      change z.re • (x.1 + y.1) - z.im • (x.2 + y.2) =
        z.re • x.1 - z.im • x.2 + (z.re • y.1 - z.im • y.2)
      module)
    (by
      change z.re • (x.2 + y.2) + z.im • (x.1 + y.1) =
        z.re • x.2 + z.im • x.1 + (z.re • y.2 + z.im • y.1)
      module)
  add_smul z w x := Prod.ext
    (by
      change (z.re + w.re) • x.1 - (z.im + w.im) • x.2 =
        z.re • x.1 - z.im • x.2 + (w.re • x.1 - w.im • x.2)
      module)
    (by
      change (z.re + w.re) • x.2 + (z.im + w.im) • x.1 =
        z.re • x.2 + z.im • x.1 + (w.re • x.2 + w.im • x.1)
      module)
  zero_smul x := Prod.ext (by change (0 : ℝ) • x.1 - (0 : ℝ) • x.2 = 0; simp)
    (by change (0 : ℝ) • x.2 + (0 : ℝ) • x.1 = 0; simp)

/-- The complexification of a linear map. -/
def map (f : M →ₗ[ℝ] N) : Complexification M →ₗ[ℂ] Complexification N where
  toFun x := (f x.1, f x.2)
  map_add' x y := Prod.ext (map_add f x.1 y.1) (map_add f x.2 y.2)
  map_smul' z x := Prod.ext
    (by change f (z.re • x.1 - z.im • x.2) = z.re • f x.1 - z.im • f x.2; simp)
    (by change f (z.re • x.2 + z.im • x.1) = z.re • f x.2 + z.im • f x.1; simp)

variable (M) in
/-- The **conjugation** `u + i v ↦ u - i v`. -/
def conj : Complexification M →ₛₗ[starRingEnd ℂ] Complexification M where
  toFun x := (x.1, -x.2)
  map_add' x y := Prod.ext rfl (neg_add x.2 y.2)
  map_smul' z x := Prod.ext
    (by
      change z.re • x.1 - z.im • x.2 = (starRingEnd ℂ z).re • x.1 - (starRingEnd ℂ z).im • -x.2
      simp)
    (by
      change -(z.re • x.2 + z.im • x.1) = (starRingEnd ℂ z).re • -x.2 + (starRingEnd ℂ z).im • x.1
      simp only [Complex.conj_re, Complex.conj_im]
      module)

/-- The conjugation is an involution. -/
theorem conj_conj (x : Complexification M) : conj M (conj M x) = x := Prod.ext rfl (neg_neg x.2)

/-- The conjugation commutes with the complexification of a linear map. -/
theorem conj_map (f : M →ₗ[ℝ] N) (x : Complexification M) : conj N (map f x) = map f (conj M x) :=
  Prod.ext rfl (map_neg f x.2).symm

end Complexification

open Module.Grassmannian

attribute [local instance] Module.Grassmannian.classicalTopology

namespace CochainFunctor

/-- The **complexification** of functorial real cochain complexes. -/
def complexify (F : CochainFunctor.{0, v} ℝ) : CochainFunctor.{0, v} ℂ where
  X S q := Complexification (F.X S q)
  d S q := Complexification.map (F.d S q)
  map hf q := Complexification.map (F.map hf q)
  d_d S q x := Prod.ext (F.d_d S q x.1) (F.d_d S q x.2)
  map_d hf q x := Prod.ext (F.map_d hf q x.1) (F.map_d hf q x.2)
  map_map hf hg hf' hg' h q x := Prod.ext (F.map_map hf hg hf' hg' h q x.1)
    (F.map_map hf hg hf' hg' h q x.2)

end CochainFunctor

end FurtherNotions.WeightFiltration
