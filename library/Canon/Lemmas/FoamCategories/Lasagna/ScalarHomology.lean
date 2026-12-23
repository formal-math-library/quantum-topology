/-
Multiples of the identity on link homology.
-/
import Canon.Lemmas.FoamCategories.Lasagna.HomologyClasses
import Canon.Lemmas.FoamCategories.Lasagna.ScalarMap

/-!
# Multiples of the identity on homology

* `FoamCat.homologyMap_scalarMap`: a multiple of the identity is that multiple on homology.
-/

open GlFoam TensorProduct
open scoped DirectSum

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D : DrawnDiagram}

/-- The class of a multiple of a cycle is that multiple of its class. -/
theorem KhR.of_mk_zsmul {k : Type} [CommRing k] (a : ℤ) {i j : ℤ}
    (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1)))) :
    KhR.of N k D i j (Submodule.Quotient.mk (a • y)) =
      a • KhR.of N k D i j (Submodule.Quotient.mk y) :=
  (KhR.of N k D i j).map_smul_of_tower a (Submodule.Quotient.mk y)

set_option maxHeartbeats 1000000 in
/-- A multiple of the identity is that multiple of the identity on homology. -/
theorem homologyMap_scalarMap (k : Type) [CommRing k] (D : DrawnDiagram) (a : ℤ) :
    (scalarMap N D a).homologyMap k = a • LinearMap.id := KhR.ext_mk fun i j y => by
  rw [GradedChainMap.homologyMap_class, LinearMap.smul_apply, LinearMap.id_apply]
  refine (KhR.of_mk_eq (add_zero j) _ (a • y) ?_).trans (KhR.of_mk_zsmul a y)
  show (scalarMap N D a).specialMap k i y.1 = a • y.1
  generalize y.1 = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul b x =>
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      rw [GradedChainMap.specialMap_tmul_mk, ← TensorProduct.tmul_smul]
      rfl

end FoamCat
