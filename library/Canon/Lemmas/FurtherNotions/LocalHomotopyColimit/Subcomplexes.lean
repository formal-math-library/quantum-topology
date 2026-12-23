/-
Chain complexes of submodules of a module with a differential.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Subcomplexes of a module with a differential

## Main definitions

* `FurtherNotions.Subcomplex D`: the graded submodules that the differential `D` respects.
* `FurtherNotions.Subcomplex.complex L`: the chain complex of such submodules.
* `FurtherNotions.Subcomplex.functor L`: the diagram of an increasing family of them.
-/

open CategoryTheory

universe w v

noncomputable section

namespace FurtherNotions

variable {K : Type v} [CommRing K] {V : Type w} [AddCommGroup V] [Module K V]

/-- Graded submodules that a differential respects. -/
structure Subcomplex (D : V →ₗ[K] V) where
  /-- The submodule in degree `n`. -/
  part (n : ℕ) : Submodule K V
  map_part {n : ℕ} {v : V} (hv : v ∈ part (n + 1)) : D v ∈ part n
  map_map {n : ℕ} {v : V} (hv : v ∈ part n) : D (D v) = 0

namespace Subcomplex

variable {D : V →ₗ[K] V}

instance : Preorder (Subcomplex D) := Preorder.lift part

/-- The chain complex of graded submodules. -/
def complex (L : Subcomplex D) : ChainComplex (ModuleCat.{w} K) ℕ where
  X n := .of K (L.part n)
  d i j := if h : j + 1 = i then ModuleCat.ofHom
    (D.restrict fun _ hv => L.map_part (show _ ∈ L.part (j + 1) from h ▸ hv)) else 0
  shape _ _ h := dif_neg h
  d_comp_d' i j k hij hjk := by
    obtain rfl : j + 1 = i := hij
    obtain rfl : k + 1 = j := hjk
    rw [dif_pos rfl, dif_pos rfl]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (L.map_map v.2))

/-- The element of the module that an element of the complex is. -/
def val (L : Subcomplex D) (n : ℕ) : L.complex.X n →ₗ[K] V := (L.part n).subtype

theorem val_injective (L : Subcomplex D) (n : ℕ) : Function.Injective (L.val n) :=
  Subtype.val_injective

theorem val_mem (L : Subcomplex D) {n : ℕ} (v : L.complex.X n) : L.val n v ∈ L.part n :=
  v.2

theorem exists_val_eq (L : Subcomplex D) {n : ℕ} {v : V} (hv : v ∈ L.part n) :
    ∃ v', L.val n v' = v :=
  ⟨⟨v, hv⟩, rfl⟩

theorem val_d (L : Subcomplex D) {n : ℕ} (v : L.complex.X (n + 1)) :
    L.val n (L.complex.d (n + 1) n v) = D (L.val (n + 1) v) := by
  have h : L.complex.d (n + 1) n = ModuleCat.ofHom (D.restrict fun _ hv => L.map_part hv) :=
    dif_pos rfl
  rw [h]
  rfl

/-- The inclusion of chain complexes of graded submodules. -/
def incl {L L' : Subcomplex D} (h : L ≤ L') : L.complex ⟶ L'.complex where
  f n := ModuleCat.ofHom (Submodule.inclusion (h n))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    exact ModuleCat.hom_ext (LinearMap.ext fun v => L'.val_injective _
      ((L'.val_d _).trans (L.val_d v).symm))

/-- The diagram of an increasing family of graded submodules. -/
def functor {P : Type} [Preorder P] (L : P →o Subcomplex D) :
    P ⥤ ChainComplex (ModuleCat.{w} K) ℕ where
  obj x := (L x).complex
  map f := incl (L.monotone f.le)

end Subcomplex

end FurtherNotions

end
