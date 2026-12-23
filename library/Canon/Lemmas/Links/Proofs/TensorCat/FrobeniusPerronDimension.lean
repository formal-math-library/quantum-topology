import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.Links.Proofs.TensorCat.GrothendieckRing
import Canon.Other.Proofs.Lemmas.Category.Fusion.FPDim
import Canon.TensorCat.WeaklyIntegralFusion

/-!
# Frobenius–Perron dimensions and weakly integral fusion categories

The library defines the Frobenius–Perron dimension of an object of a fusion category twice:
`TensorCat.FPdim` is the largest eigenvalue of the multiplication by its class in the Grothendieck
ring, and `Canon.fpDim` extends the largest eigenvalues of the simple objects additively. The two
numbers are equal. Hence so are the two dimensions of the category, and the same fusion categories
are weakly integral.

## Main results

* `Published.Links.FrobeniusPerron.fpDim_eq`: the dimensions of objects are equal.
* `Published.Links.FrobeniusPerron.fpDimCategory_eq`: the dimensions of categories are equal.
* `Published.Links.FrobeniusPerron.isWeaklyIntegralFusion_iff`: the weakly integral fusion
  categories are the same.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published.Links.FrobeniusPerron

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- For given abelian, rigid and bilinear structures on a linear monoidal category, it is a fusion
category `Canon.IsFusionCategory` exactly when it is a fusion category `TensorCat.IsFusion`. The
second definition asks that such structures exist, so it covers no further categories. -/
theorem isFusionCategory_iff : Canon.IsFusionCategory k C ↔ TensorCat.IsFusion k C :=
  ⟨fun _ => .of_otherFusionCategory k C, fun _ => TensorCat.IsFusion.toOtherFusionCategory k C⟩

variable [IsAlgClosed k] [Canon.IsFusionCategory k C] [TensorCat.IsFusion k C]

variable {C} in
/-- The Frobenius–Perron dimension `Canon.fpDim` of an object of a fusion category is its
Frobenius–Perron dimension `TensorCat.FPdim`. -/
theorem fpDim_eq (X : C) : Canon.fpDim k X = TensorCat.FPdim X := by
  classical
  have := Canon.IsMultifusionCategory.finite_simpleClass (C := C) k
  have := Fintype.ofFinite (Canon.SimpleClass C)
  have h := Canon.GrothendieckRing.isFusionRing k C
  let χ : Canon.GrothendieckRing k C →+* ℝ :=
    { (Canon.BasedRing.fpDim (Canon.GrothendieckRing.basis k C)).toAddMonoidHom with
      map_one' := Canon.BasedRing.fpDim_one h
      map_mul' := Canon.BasedRing.fpDim_mul h }
  have hχ : ∀ Y : C, χ (GrothendieckRing.equiv k C (.mk Y)) = Canon.fpDim k Y := fun Y =>
    congrArg χ (GrothendieckRing.equiv_mk k Y)
  rw [← hχ]
  refine (TensorCat.GrothendieckRing.perronEigenvalue_mk_eq_of_ringHom_nonneg k
    (χ.comp (GrothendieckRing.equiv k C).toRingHom) (fun Y hY => ?_) X).symm
  exact zero_le_one.trans ((Canon.one_le_fpDim_of_simple k Y).trans_eq (hχ Y).symm)

/-- The Frobenius–Perron dimension `Canon.fpDimCategory` of a fusion category is its
Frobenius–Perron dimension `TensorCat.FPdimCat`. -/
theorem fpDimCategory_eq : Canon.fpDimCategory k C = TensorCat.FPdimCat k C := by
  rw [Canon.fpDimCategory_eq_finsum, TensorCat.FPdimCat,
    ← finsum_comp_equiv TensorCat.otherSimpleClassEquiv]
  exact finsum_congr fun s => by rw [fpDim_eq, TensorCat.out_otherSimpleClassEquiv]

/-- The weakly integral fusion categories `Canon.IsWeaklyIntegralFusion` are the weakly integral
fusion categories `TensorCat.IsWeaklyIntegralFusion`. -/
theorem isWeaklyIntegralFusion_iff :
    Canon.IsWeaklyIntegralFusion k C ↔ TensorCat.IsWeaklyIntegralFusion k C := by
  rw [Canon.IsWeaklyIntegralFusion, TensorCat.IsWeaklyIntegralFusion, fpDimCategory_eq]

end Published.Links.FrobeniusPerron
