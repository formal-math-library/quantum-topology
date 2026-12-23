/-
The representations of a finite-dimensional Hopf algebra form a finite tensor category.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.Hopf.FDRep.LeftDual
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.FiniteLength
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Representations of a finite-dimensional Hopf algebra as a finite tensor category

For a finite-dimensional algebra `A` over a field, a finite-dimensional representation is the same
as a finitely generated `A`-module; this makes `Hopf.FDRep k A` an abelian category with enough
projectives and finitely many simple objects.  For a Hopf algebra it is moreover rigid.

## Main results

* `Hopf.FDRep.abelian`: the abelian structure, on the given preadditive structure.
* `Hopf.FDRep.isFiniteTensorCategory`: the category is a finite tensor category.
-/

noncomputable section

namespace Hopf.FDRep

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- The space of a representation, as a module over the algebra. -/
def AsModule {k A : Type u} [Field k] [Ring A] [Algebra k A] (M : FDRep k A) : Type u := M.V

namespace AsModule

variable {k A}
variable (M : FDRep k A)

instance : AddCommGroup (AsModule M) := inferInstanceAs (AddCommGroup M.V)
instance : Module k (AsModule M) := inferInstanceAs (Module k M.V)
instance : Module.Finite k (AsModule M) := inferInstanceAs (Module.Finite k M.V)

instance : Module A (AsModule M) := Module.compHom M.V M.ρ.toRingHom

/-- An element of the algebra acts by the representation. -/
theorem smul_def (a : A) (v : AsModule M) : a • v = M.ρ a v := rfl

instance : IsScalarTower k A (AsModule M) := ⟨fun c a v => by
  rw [smul_def, map_smul, smul_def]
  rfl⟩

instance : Module.Finite A (AsModule M) := Module.Finite.of_restrictScalars_finite k A _

end AsModule

/-- A representation as a finitely generated module. -/
def toFGModuleCat [IsNoetherianRing A] : FDRep k A ⥤ FGModuleCat.{u} A where
  obj M := FGModuleCat.of A (AsModule M)
  map {M N} f := FGModuleCat.ofHom
    { toFun := fun v : AsModule M => (f.1 v : AsModule N)
      map_add' := f.1.map_add
      map_smul' := fun a v => LinearMap.congr_fun (f.2 a) v }

variable [Module.Finite k A]

/-- The finite-dimensional representations of a finite-dimensional algebra are equivalent to its
finitely generated modules by a linear functor. -/
theorem exists_equivalence_fgModuleCat :
    haveI := IsNoetherianRing.of_finite k A
    ∃ e : FDRep k A ≌ FGModuleCat.{u} A, e.functor.Additive ∧ e.functor.Linear k := by
  have := IsNoetherianRing.of_finite k A
  let F := toFGModuleCat k A
  have : F.Faithful := ⟨fun {M N f g} h =>
    hom_ext (LinearMap.ext fun v => congrArg (fun t => t.hom.hom v) h)⟩
  have : F.Full := ⟨fun {M N} φ => by
    let φ' : AsModule M →ₗ[A] AsModule N := φ.hom.hom
    refine ⟨⟨φ'.restrictScalars k, mem_intertwiners fun a => LinearMap.ext fun v =>
      φ'.map_smul a v⟩, ?_⟩
    ext v
    rfl⟩
  have : F.EssSurj := ⟨fun X => by
    let := ModuleCat.moduleOfAlgebraModule (k := k) (A := A) X.obj
    have := ModuleCat.isScalarTower_of_algebra_moduleCat (k := k) (A := A) X.obj
    have := Module.Finite.trans (R := k) A X.obj
    let M : FDRep k A := { V := X.obj, ρ := Algebra.lsmul k k X.obj }
    let e : AsModule M ≃ₗ[A] X.obj :=
      { toFun := fun v => v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => v
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨M, ⟨e.toFGModuleCatIso⟩⟩⟩
  have : F.IsEquivalence := { }
  refine ⟨F.asEquivalence, ⟨fun {M N f g} => ?_⟩, ⟨fun {M N} f c => ?_⟩⟩
  · ext v
    rfl
  · ext v
    let w : AsModule N := f.1 v
    exact (algebraMap_smul A c w).symm

/-- The abelian structure of the representations of a finite-dimensional algebra, transported
from its finitely generated modules; its preadditive structure is the given one. -/
@[instance_reducible]
def abelian : Abelian (FDRep k A) :=
  haveI := IsNoetherianRing.of_finite k A
  haveI := hasFiniteBiproducts (k := k) (A := A)
  haveI : HasFiniteProducts (FDRep k A) := inferInstance
  abelianOfEquivalence (exists_equivalence_fgModuleCat k A).choose.functor

/-- The abelian structure has the given addition of morphisms. -/
theorem abelian_toPreadditive : (abelian k A).toPreadditive = instPreadditive := rfl

/-- The representations of a finite-dimensional algebra form a finite linear abelian category. -/
theorem isFiniteAbelian : TensorCat.IsFiniteAbelian k (FDRep k A) := by
  have := IsNoetherianRing.of_finite k A
  obtain ⟨e, h₁, h₂⟩ := exists_equivalence_fgModuleCat k A
  exact (TensorCat.isFiniteAbelian_congr k e).2 (TensorCat.FiniteModules.isFiniteAbelian k A)

/-- **The representations of a finite-dimensional Hopf algebra** form a finite tensor category. -/
theorem isFiniteTensorCategory (k A : Type u) [Field k] [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] :
    letI := abelian k A
    CategoryTheory.IsFiniteTensorCategory k (FDRep k A) := by
  let := abelian k A
  have := rigidCategory (k := k) (A := A)
  have h := isFiniteAbelian k A
  classical
  obtain ⟨n, S, -, hS⟩ := h.finite_simples
  exact
    { finiteDimensional_hom := fun X Y => h.finite_hom X Y
      isFiniteLengthObject := fun X =>
        ⟨((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
            (h.hasFiniteLength X)).1,
          ((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
            (h.hasFiniteLength X)).2⟩
      enoughProjectives := h.enoughProjectives
      exists_finset_simple := ⟨Finset.univ.image S, fun X hX => by
        obtain ⟨i, hi⟩ := hS X hX
        exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩
      nonempty_hasLeftDual := fun X => ⟨inferInstance⟩
      nonempty_hasRightDual := fun X => ⟨inferInstance⟩ }

end Hopf.FDRep

end
