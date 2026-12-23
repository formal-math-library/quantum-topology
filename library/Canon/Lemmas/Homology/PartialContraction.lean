import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Partial contractions of a module with a differential, on subquotients

This file contains linear algebra only.  A *differential module* is a module `C` with an
endomorphism `d`; the homology groups of interest are subquotients `(ker d ⊓ Z) / d W`, where no
grading is built in: gradings enter through the two submodules `Z` (where the cycles of interest
live) and `W` (where the chains bounding them live).

A linear map `f : C → C'` that commutes with the differentials and carries `Z` into `Z'` and `W`
into `W'` induces a map of these subquotients.  If a second map `g : C' → C` of the same kind
and endomorphisms `h`, `h'` satisfy `g f = 1 - (d h + h d)` and `f g = 1 - (d' h' + h' d')`, so
that `h` contracts the part of `C` that `f` forgets and `h'` the part of `C'` that `g` forgets,
and `h`, `h'` carry `Z` into `W` and `Z'` into `W'`, the induced maps are mutually inverse.  This
is the algebra behind the cancellation of an isomorphism between two summands of a complex
(Gaussian elimination).

## Main definitions and results

* `PartialContraction.subquotientMap`: the map induced on the subquotients `(ker d ⊓ Z) / d W`;
* `PartialContraction.subquotientEquiv`: two such maps whose composites move every cycle of `Z`
  (of `Z'`) by the differential of an element of `W` (of `W'`) induce inverse linear
  equivalences;
* `PartialContraction.subquotientEquivOfHomotopy`: the case in which the composites are the
  identity up to the homotopies `h`, `h'`.
-/

namespace PartialContraction

variable {R C C' : Type*} [Ring R] [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']

/-- A linear map commuting with the differentials and carrying `Z` into `Z'` carries the cycles
of `Z` to cycles of `Z'`. -/
theorem map_mem_cycles {d : C →ₗ[R] C} {d' : C' →ₗ[R] C'} {Z : Submodule R C}
    {Z' : Submodule R C'} {f : C →ₗ[R] C'} (hf : ∀ x, f (d x) = d' (f x))
    (hZ : ∀ x ∈ Z, f x ∈ Z') {x : C} (hx : x ∈ LinearMap.ker d ⊓ Z) :
    f x ∈ LinearMap.ker d' ⊓ Z' :=
  Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 (by
    rw [← hf, LinearMap.mem_ker.1 (Submodule.mem_inf.1 hx).1, map_zero]),
    hZ x (Submodule.mem_inf.1 hx).2⟩

/-- The map induced on the subquotients `(ker d ⊓ Z) / d W` by a linear map commuting with the
differentials and carrying `Z` into `Z'` and `W` into `W'`. -/
def subquotientMap (d : C →ₗ[R] C) (d' : C' →ₗ[R] C') (Z W : Submodule R C)
    (Z' W' : Submodule R C') (f : C →ₗ[R] C') (hf : ∀ x, f (d x) = d' (f x))
    (hZ : ∀ x ∈ Z, f x ∈ Z') (hW : ∀ x ∈ W, f x ∈ W') :
    (↥(LinearMap.ker d ⊓ Z) ⧸ (Submodule.map d W).comap (LinearMap.ker d ⊓ Z).subtype) →ₗ[R]
      (↥(LinearMap.ker d' ⊓ Z') ⧸ (Submodule.map d' W').comap (LinearMap.ker d' ⊓ Z').subtype) :=
  Submodule.mapQ _ _
    (f.restrict (p := LinearMap.ker d ⊓ Z) (q := LinearMap.ker d' ⊓ Z') fun _ hx =>
      map_mem_cycles hf hZ hx)
    (by
      rintro ⟨x, hx⟩ ⟨w, hw, hwx⟩
      exact ⟨f w, hW w hw, by rw [← hf, hwx]; rfl⟩)

theorem subquotientMap_mk (d : C →ₗ[R] C) (d' : C' →ₗ[R] C') (Z W : Submodule R C)
    (Z' W' : Submodule R C') (f : C →ₗ[R] C') (hf : ∀ x, f (d x) = d' (f x))
    (hZ : ∀ x ∈ Z, f x ∈ Z') (hW : ∀ x ∈ W, f x ∈ W') (x : ↥(LinearMap.ker d ⊓ Z)) :
    subquotientMap d d' Z W Z' W' f hf hZ hW (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x, map_mem_cycles hf hZ x.2⟩ :=
  rfl

/-- Two linear maps `f`, `g` commuting with the differentials, respecting the submodules
`Z`, `W`, and such that `g ∘ f` and `f ∘ g` move every cycle of `Z` (of `Z'`) by the differential
of an element of `W` (of `W'`), induce inverse linear equivalences of the subquotients
`(ker d ⊓ Z) / d W`. -/
def subquotientEquiv (d : C →ₗ[R] C) (d' : C' →ₗ[R] C') (Z W : Submodule R C)
    (Z' W' : Submodule R C') (f : C →ₗ[R] C') (g : C' →ₗ[R] C)
    (hf : ∀ x, f (d x) = d' (f x)) (hg : ∀ y, g (d' y) = d (g y))
    (hfZ : ∀ x ∈ Z, f x ∈ Z') (hfW : ∀ x ∈ W, f x ∈ W')
    (hgZ : ∀ y ∈ Z', g y ∈ Z) (hgW : ∀ y ∈ W', g y ∈ W)
    (hgf : ∀ x ∈ Z, d x = 0 → g (f x) - x ∈ W.map d)
    (hfg : ∀ y ∈ Z', d' y = 0 → f (g y) - y ∈ W'.map d') :
    (↥(LinearMap.ker d ⊓ Z) ⧸ (Submodule.map d W).comap (LinearMap.ker d ⊓ Z).subtype) ≃ₗ[R]
      (↥(LinearMap.ker d' ⊓ Z') ⧸ (Submodule.map d' W').comap (LinearMap.ker d' ⊓ Z').subtype) :=
  LinearEquiv.ofLinearMap (subquotientMap d d' Z W Z' W' f hf hfZ hfW)
    (subquotientMap d' d Z' W' Z W g hg hgZ hgW)
    (by
      refine LinearMap.ext fun q => ?_
      induction q using Submodule.Quotient.induction_on with
      | _ y =>
        rw [LinearMap.comp_apply, subquotientMap_mk, subquotientMap_mk, LinearMap.id_apply]
        refine (Submodule.Quotient.eq _).2 ?_
        exact hfg y y.2.2 (LinearMap.mem_ker.1 y.2.1))
    (by
      refine LinearMap.ext fun q => ?_
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [LinearMap.comp_apply, subquotientMap_mk, subquotientMap_mk, LinearMap.id_apply]
        refine (Submodule.Quotient.eq _).2 ?_
        exact hgf x x.2.2 (LinearMap.mem_ker.1 x.2.1))

/-- A homotopy equivalence `(f, g, h, h')` of differential modules, `g f = 1 - (d h + h d)` and
`f g = 1 - (d' h' + h' d')`, whose maps respect the submodules `Z`, `W` and whose homotopies carry
`Z` into `W`, induces a linear equivalence of the subquotients `(ker d ⊓ Z) / d W`. -/
def subquotientEquivOfHomotopy (d : C →ₗ[R] C) (d' : C' →ₗ[R] C') (Z W : Submodule R C)
    (Z' W' : Submodule R C') (f : C →ₗ[R] C') (g : C' →ₗ[R] C) (h : C →ₗ[R] C)
    (h' : C' →ₗ[R] C')
    (hf : ∀ x, f (d x) = d' (f x)) (hg : ∀ y, g (d' y) = d (g y))
    (hfZ : ∀ x ∈ Z, f x ∈ Z') (hfW : ∀ x ∈ W, f x ∈ W')
    (hgZ : ∀ y ∈ Z', g y ∈ Z) (hgW : ∀ y ∈ W', g y ∈ W)
    (hh : ∀ x ∈ Z, h x ∈ W) (hh' : ∀ y ∈ Z', h' y ∈ W')
    (hgf : ∀ x, g (f x) = x - (d (h x) + h (d x)))
    (hfg : ∀ y, f (g y) = y - (d' (h' y) + h' (d' y))) :
    (↥(LinearMap.ker d ⊓ Z) ⧸ (Submodule.map d W).comap (LinearMap.ker d ⊓ Z).subtype) ≃ₗ[R]
      (↥(LinearMap.ker d' ⊓ Z') ⧸ (Submodule.map d' W').comap (LinearMap.ker d' ⊓ Z').subtype) :=
  subquotientEquiv d d' Z W Z' W' f g hf hg hfZ hfW hgZ hgW
    (fun x hx hdx => ⟨-h x, Submodule.neg_mem _ (hh x hx), by
      rw [hgf, hdx, map_zero, map_neg]; abel⟩)
    (fun y hy hdy => ⟨-h' y, Submodule.neg_mem _ (hh' y hy), by
      rw [hfg, hdy, map_zero, map_neg]; abel⟩)

end PartialContraction
