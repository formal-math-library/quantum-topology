import Canon.Lemmas.LanglandsStatement.DetLine.Trivial

/-!
# The determinant line of a group with no Lie algebra

For a group with no Lie algebra, as the trivial or a finite constant one in characteristic zero, the
adjoint bundles are zero, so over every scheme the trivial line is the determinant line.

## Main results

* `LanglandsStatement.isDetLine_trivial_of_subsingleton`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace AlgebraicGeometry.Scheme.Modules

/-- The tensor product of a module without sections is zero. -/
theorem isZero_tensorObj_of_subsingleton {X : Scheme.{u}} {M : X.Modules} (N : X.Modules)
    (hM : ∀ U, Subsingleton Γ(M, U)) : IsZero (tensorObj M N) :=
  (IsZero.iff_id_eq_zero _).2 (tensorObj_hom_ext fun U m n => by
    rw [(hM U).elim m 0]
    change tmulLinear _ _ U (TensorProduct.tmul _ 0 n) = 0
    rw [TensorProduct.zero_tmul, map_zero])

/-- The free module on no generators is zero. -/
theorem isZero_free_of_isEmpty (X : Scheme.{u}) (I : Type u) [IsEmpty I] :
    IsZero (SheafOfModules.free (R := X.ringCatSheaf) I) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ isEmptyElim)

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Bun

open Scheme.Modules AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

section Representation

variable (V : FDComod.{u, u} k H) [Subsingleton V] (L : C.left.Modules)

/-- The bundles of the zero representation are zero. -/
theorem isZero_twistedBundle_of_subsingleton
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsZero (twistedBundle V L a) :=
  isZero_tensorObj_of_subsingleton _ fun _ => ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- The trivial bundle with the zero representation as its fibre is zero. -/
theorem isZero_free_tensorObj_of_subsingleton {X : Scheme.{u}} (N : X.Modules) :
    IsZero (tensorObj (SheafOfModules.free (ULift.{u} (Fin (Module.finrank k V)))) N) :=
  have : IsEmpty (ULift.{u} (Fin (Module.finrank k V))) :=
    ⟨fun i => (Module.finrank_zero_of_subsingleton (R := k) (M := V) ▸ i.down).elim0⟩
  isZero_tensorObj_of_subsingleton _ (subsingleton_of_isZero (isZero_free_of_isEmpty _ _))

end Representation

variable [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)]

/-- There are no adjoint vectors. -/
instance subsingleton_adjointComodule : Subsingleton (HopfAlgebra.adjointComodule k H) :=
  inferInstanceAs (Subsingleton (HopfAlgebra.PointDerivation k H))

/-- The trivialisation of `det_G`. -/
def zeroLieTriv (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (detAdjoint H C).obj a ≅ structureModule (Bun.toBase.obj a).left :=
  tensorTriv (zeroTriv (subsingleton_of_isZero (isZero_twistedBundle_of_subsingleton _ _ a)))
    (pullbackTriv _ (dualTriv (zeroTriv (subsingleton_of_isZero
      (isZero_free_tensorObj_of_subsingleton _ _)))))

/-- The maps of `det_G` respect the trivialisations. -/
theorem trivCompat_zeroLieTriv
    {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) :
    TrivCompat (Bun.toBase.map φ).left (zeroLieTriv b) (zeroLieTriv a)
      ((detAdjoint H C).map φ) := by
  have h := isZero_twistedBundle_of_subsingleton (C := C) (HopfAlgebra.adjointComodule k H)
    (perfectTwist (structureModule C.left))
  refine TrivCompat.tensor _ ?_ (trivCompat_pullbackTriv _ _ _ _)
  obtain ⟨β, hβ, ht⟩ := exists_baseChange_zeroTriv φ.base (subsingleton_of_isZero (h b))
    (subsingleton_of_isZero (Functor.map_isZero _ (h b)))
  refine (Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) (detBaseChange_eq _ hβ)
    ((congrArg (· ≫ _) (detCohomologyHom_of_isIso _)).trans
      (detCohomologyMap_zeroTriv _ _ (asIso _)))).trans ht)

end ClassicalLanglands.Bun

namespace LanglandsStatement

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {C : Over (Spec (CommRingCat.of k))}

/-- **The trivial line is the determinant line of a group with no Lie algebra**, over every
scheme. -/
theorem isDetLine_trivial_of_subsingleton : IsDetLine (StackLine.trivial
    (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :=
  isDetLine_trivial_of_trivCompat Bun.zeroLieTriv Bun.trivCompat_zeroLieTriv

end LanglandsStatement

end
