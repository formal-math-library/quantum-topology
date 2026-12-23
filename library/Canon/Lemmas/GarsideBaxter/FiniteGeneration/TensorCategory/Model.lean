/-
Representations of a finite group as modules over its group algebra.
-/
import Canon.Lemmas.TensorCat.FDRepFinite
import Canon.RingTheory.Bialgebra.ExtAlgebra
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Representations of a finite group as modules over the group algebra

The finite-dimensional representations of a finite group `G` over a field `k` are the
finite-dimensional modules of the Hopf algebra `k[G]`: the functor below is exact, linear, fully
faithful, preserves projective objects and carries the unit and the tensor product to the trivial
module and the tensor product of modules.

* `GarsideBaxter.FiniteGeneration.fdRepModule`: the functor.
* `GarsideBaxter.FiniteGeneration.fdRepModuleUnitIso`,
  `GarsideBaxter.FiniteGeneration.fdRepModuleTensorIso`: the two comparisons.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable (k G : Type u) [Field k] [Group G]

/-- A representation as a module over the group algebra. -/
abbrev fdRepModule : FDRep k G ⥤ ModuleCat.{u} (MonoidAlgebra k G) :=
  forget₂ (FDRep k G) (Rep k G) ⋙ Rep.toModuleMonoidAlgebra

instance : (fdRepModule k G).Additive where
  map_add := rfl

instance : (fdRepModule k G).Linear k where
  map_smul {V W} f r := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show r • f.hom.hom.hom x = (algebraMap k (MonoidAlgebra k G) r) • (fdRepModule k G).map f x
    exact (LinearMap.congr_fun
      ((Rep.of W.ρ).ρ.asAlgebraHom.commutes r) (f.hom.hom.hom x)).symm)

instance : PreservesFiniteLimits (fdRepModule k G) := Limits.comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (fdRepModule k G) := Limits.comp_preservesFiniteColimits _ _

variable {k G}

/-- The value of the action on a basis element. -/
theorem single_smul_fdRepModule (V : FDRep k G) (g : G) (r : k) (x : V) :
    (MonoidAlgebra.single g r • (show (fdRepModule k G).obj V from x) : (fdRepModule k G).obj V) =
      (show (fdRepModule k G).obj V from r • V.ρ g x) := by
  exact (LinearMap.congr_fun (Representation.asAlgebraHom_single (Rep.of V.ρ).ρ g r) x).trans rfl

/-- Every finite-dimensional module comes from a representation. -/
theorem exists_iso_fdRepModule_obj (M : ModuleCat.{u} (MonoidAlgebra k G))
    [FiniteDimensional k M] : ∃ V : FDRep k G, Nonempty ((fdRepModule k G).obj V ≅ M) := by
  let R := Rep.ofModuleMonoidAlgebra.obj M
  have : Module.Finite k R := Module.Finite.equiv
    ({ toFun := fun x => x, invFun := fun x => x, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : M ≃ₗ[k] R)
  exact ⟨FDRep.of R.ρ, ⟨Rep.toModuleMonoidAlgebra.mapIso (Rep.mkIso (.mk (LinearEquiv.refl k R)
    fun g => rfl)) ≪≫ Rep.counitIso M⟩⟩

/-- The representation space, seen in the module. -/
def fdRepModuleVal (V : FDRep k G) : V ≃ₗ[k] (fdRepModule k G).obj V where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := (LinearMap.congr_fun ((Rep.of V.ρ).ρ.asAlgebraHom.commutes r) x).symm

/-- The action of a group element. -/
theorem single_smul_fdRepModuleVal (V : FDRep k G) (g : G) (x : V) :
    MonoidAlgebra.single g (1 : k) • fdRepModuleVal V x = fdRepModuleVal V (V.ρ g x) :=
  (single_smul_fdRepModule V g 1 x).trans (one_smul k (V.ρ g x))

/-- The modules of representations are finite-dimensional. -/
instance finiteDimensional_fdRepModule_obj (V : FDRep k G) :
    FiniteDimensional k ((fdRepModule k G).obj V) :=
  Module.Finite.equiv (fdRepModuleVal V)

/-- Projective representations give projective modules. -/
theorem projective_fdRepModule_obj [Finite G] (P : FDRep k G) [Projective P] :
    Projective ((fdRepModule k G).obj P) := by
  have key : ∀ (Fr : ModuleCat.{u} (MonoidAlgebra k G)) [Projective Fr]
      [Module.Finite (MonoidAlgebra k G) Fr] (g : Fr ⟶ (fdRepModule k G).obj P) [Epi g],
      Projective ((fdRepModule k G).obj P) := by
    intro Fr _ _ g _
    have : FiniteDimensional k Fr := Module.Finite.trans (MonoidAlgebra k G) Fr
    obtain ⟨V, ⟨e⟩⟩ := exists_iso_fdRepModule_obj Fr
    have : Epi ((fdRepModule k G).map ((fdRepModule k G).preimage (e.hom ≫ g))) := by
      rw [Functor.map_preimage]
      exact epi_comp _ _
    have := (fdRepModule k G).epi_of_epi_map this
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) ((fdRepModule k G).preimage (e.hom ≫ g))
    exact Retract.projective
      { i := (fdRepModule k G).map s ≫ e.hom
        r := g
        retract := by
          rw [Category.assoc, ← Functor.map_preimage (fdRepModule k G) (e.hom ≫ g),
            ← Functor.map_comp, hs]
          exact CategoryTheory.Functor.map_id _ P }
  have : Module.Finite (MonoidAlgebra k G) ((fdRepModule k G).obj P) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' (MonoidAlgebra k G) ((fdRepModule k G).obj P)
  have : Module.Finite (MonoidAlgebra k G)
      (ModuleCat.of (MonoidAlgebra k G) (Fin n → MonoidAlgebra k G)) :=
    inferInstanceAs (Module.Finite (MonoidAlgebra k G) (Fin n → MonoidAlgebra k G))
  have hepi : Epi (ModuleCat.ofHom g :
      ModuleCat.of (MonoidAlgebra k G) (Fin n → MonoidAlgebra k G) ⟶ (fdRepModule k G).obj P) :=
    (ModuleCat.epi_iff_surjective _).2 hg
  exact @key (ModuleCat.of (MonoidAlgebra k G) (Fin n → MonoidAlgebra k G)) inferInstance
    inferInstance (ModuleCat.ofHom g) hepi

instance [Finite G] : (fdRepModule k G).PreservesProjectiveObjects where
  projective_obj {P} _ := projective_fdRepModule_obj P

/-- The unit goes to the trivial module. -/
def fdRepModuleUnitIso :
    (fdRepModule k G).obj (𝟙_ (FDRep k G)) ≅
      Bialgebra.trivialModule k (MonoidAlgebra k G) :=
  let e : (fdRepModule k G).obj (𝟙_ (FDRep k G)) ≃ₗ[MonoidAlgebra k G]
      Bialgebra.trivialModule k (MonoidAlgebra k G) :=
    { toFun := fun c => (show k from c)
      invFun := fun c => (show k from c)
      map_add' := fun _ _ => rfl
      map_smul' := fun a c => by
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          rw [zero_smul, RingHom.id_apply]
          exact (zero_smul (MonoidAlgebra k G)
            (show Bialgebra.trivialModule k (MonoidAlgebra k G) from (show k from c))).symm
        | add a b ha hb =>
          rw [add_smul, RingHom.id_apply]
          exact (congrArg₂ (· + ·) ha hb).trans (add_smul a b _).symm
        | single g r =>
          refine (single_smul_fdRepModule (𝟙_ (FDRep k G)) g r c).trans ?_
          show r * (show k from c) =
            Bialgebra.counitAlgHom k _ (MonoidAlgebra.single g r) * (show k from c)
          rw [Bialgebra.counitAlgHom_apply, MonoidAlgebra.counit_single,
            CommSemiring.counit_apply] }
  e.toModuleIso

/-- The action on a tensor product is the diagonal one. -/
theorem congr_fdRepModuleVal_smul (N X : FDRep k G) (t : MonoidAlgebra k G)
    (x : (fdRepModule k G).obj (N ⊗ X)) :
    TensorProduct.congr (fdRepModuleVal N) (fdRepModuleVal X)
        ((fdRepModuleVal (N ⊗ X)).symm (t • x)) =
      Hopf.tensorRep (Bialgebra.moduleRep (k := k) ((fdRepModule k G).obj N))
        (Bialgebra.moduleRep ((fdRepModule k G).obj X)) t
        (TensorProduct.congr (fdRepModuleVal N) (fdRepModuleVal X)
          ((fdRepModuleVal (N ⊗ X)).symm x)) := by
  obtain ⟨y, rfl⟩ := (fdRepModuleVal (N ⊗ X)).surjective x
  induction t using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, map_zero, map_zero, map_zero]; rfl
  | add s t hs ht => rw [add_smul, map_add, map_add, hs, ht, map_add]; rfl
  | single g r =>
    rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) by simp, smul_assoc,
      single_smul_fdRepModuleVal, map_smul, map_smul, map_smul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearMap.smul_apply]
    congr 1
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; exact (map_add _ _ _).symm
    | tmul n m =>
      show fdRepModuleVal N (N.ρ g n) ⊗ₜ[k] fdRepModuleVal X (X.ρ g m) = _
      rw [← single_smul_fdRepModuleVal, ← single_smul_fdRepModuleVal]
      simp [Hopf.tensorRep, Bialgebra.moduleRep, Module.endTensorEndAlgHom_apply]

/-- The tensor product goes to the tensor product. -/
def fdRepModuleTensorIso (X : FDRep k G) :
    tensorRight X ⋙ fdRepModule k G ≅
      fdRepModule k G ⋙ Bialgebra.tensorRightFunctor k ((fdRepModule k G).obj X) :=
  NatIso.ofComponents
    (fun N =>
      let e : (fdRepModule k G).obj (N ⊗ X) ≃ₗ[MonoidAlgebra k G]
          Bialgebra.tensorObj k ((fdRepModule k G).obj N) ((fdRepModule k G).obj X) :=
        { ((fdRepModuleVal (N ⊗ X)).symm ≪≫ₗ
            TensorProduct.congr (fdRepModuleVal N) (fdRepModuleVal X)).toAddEquiv with
          map_smul' := fun t x => congr_fdRepModuleVal_smul N X t x }
      e.toModuleIso)
    fun {N N'} f => ModuleCat.hom_ext (LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := (fdRepModuleVal (N ⊗ X)).surjective x
      induction y using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add a b ha hb =>
        rw [map_add]
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm)
      | tmul n m => rfl)

end GarsideBaxter.FiniteGeneration

end
