import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Canon.Lemmas.TensorCat.FiniteModules.TensorFunctor
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# Modules over the tensor product of a Hopf algebra with an algebra

Let `U` be a Hopf algebra and `V` an algebra over a field.  For a module `M` over `U ⊗ V` and a
module `X` over `U` the tensor product `X ⊗ M` is again a module over `U ⊗ V`, through the
comultiplication.  It is `M` for the trivial module `X`, and for `X = U` it is the module induced
from the restriction of `M` to `V`, by the antipode.  A projective resolution of the trivial module
thus bounds the projective dimension of `M`.

## Main results

* `Hopf.hasProjectiveDimensionLT_tensorProduct`: the projective dimension of a module over `U ⊗ V`
  is at most that of the trivial module of `U` plus that of the module over `V`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct TensorCat.FiniteModules
open scoped ModuleCat

namespace Hopf

attribute [local instance] tensorModule

section External

variable {k A B W : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring W]
  (φ : W →+* A ⊗[k] B) (N : Type u) [AddCommGroup N] [Module k N] [Module B N]
  [IsScalarTower k B N]

/-- The tensor product of two modules, over a ring that maps to the tensor product of the rings. -/
private abbrev externalModule (X : Type u) [AddCommGroup X] [Module k X] [Module A X]
    [IsScalarTower k A X] : ModuleCat.{u} W :=
  (ModuleCat.restrictScalars φ).obj (ModuleCat.of (A ⊗[k] B) (X ⊗[k] N))

/-- The tensor product with a module, over a ring that maps to the tensor product of the rings. -/
private def externalFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} W where
  obj X := externalModule φ N X
  map f := (ModuleCat.restrictScalars φ).map
    (ModuleCat.ofHom (tensorLinearMap k f.hom (LinearMap.id : N →ₗ[B] N)))
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun z =>
    LinearMap.congr_fun (LinearMap.rTensor_id (R := k) N X) z)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun z =>
    LinearMap.congr_fun (LinearMap.rTensor_comp N (g.hom.restrictScalars k)
      (f.hom.restrictScalars k)) z)

instance : (externalFunctor φ N).PreservesZeroMorphisms where
  map_zero X Y := ModuleCat.hom_ext (LinearMap.ext fun z =>
    LinearMap.congr_fun (LinearMap.rTensor_zero (R := k) (N := X) (P := Y) N) z)

/-- The tensor product with a module over a field keeps short exact sequences. -/
private theorem shortExact_map_externalFunctor {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) :
    (S.map (externalFunctor φ N)).ShortExact := by
  have hex : Function.Exact (S.f.hom.restrictScalars k) (S.g.hom.restrictScalars k) := fun y =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact y
  have hsurj : Function.Surjective (S.g.hom.restrictScalars k) :=
    (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hinj : Function.Injective (S.f.hom.restrictScalars k) :=
    (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y =>
      rTensor_exact N hex hsurj y
  · exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.rTensor_preserves_injective_linearMap (M := N) _ hinj)
  · exact (ModuleCat.epi_iff_surjective _).2 (LinearMap.rTensor_surjective N hsurj)

variable {φ N} {n : ℕ}

/-- The tensor product with a direct sum of copies of a module. -/
private theorem hasProjectiveDimensionLT_externalFunctor_finsupp {X Y : ModuleCat.{u} A}
    {ι : Type u} (g : X ≃ₗ[A] (ι →₀ Y))
    (h : HasProjectiveDimensionLT ((externalFunctor φ N).obj Y) n) :
    HasProjectiveDimensionLT ((externalFunctor φ N).obj X) n := by
  classical
  let e : X ⊗[k] N ≃ₗ[k] (ι →₀ Y ⊗[k] N) :=
    ((g.restrictScalars k).rTensor N).trans (finsuppLeft k k Y N ι)
  let p (i : ι) : (externalFunctor φ N).obj X ⟶ (externalFunctor φ N).obj Y :=
    (externalFunctor φ N).map (ModuleCat.ofHom (Finsupp.lapply i ∘ₗ g.toLinearMap))
  have he (z : (externalFunctor φ N).obj X) (i : ι) : e z i = (p i).hom z :=
    (finsuppLeft_apply _ _).trans (LinearMap.rTensor_comp_apply _ _ _ _).symm
  let e' : (externalFunctor φ N).obj X ≃ₗ[W] (ι →₀ (externalFunctor φ N).obj Y) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_add e
      map_smul' := fun w z => Finsupp.ext fun i =>
        (he (w • z) i).trans (((p i).hom.map_smul w z).trans
          (congrArg (fun y : (externalFunctor φ N).obj Y => w • y) (he z i).symm)) }
  have : HasProjectiveDimensionLT (ModuleCat.of W (ι →₀ (externalFunctor φ N).obj Y)) n :=
    FloerLinks.Webster.hasProjectiveDimensionLT_finsupp ι n _ h
  exact hasProjectiveDimensionLT_of_iso e'.toModuleIso.symm n

variable (h : HasProjectiveDimensionLT ((externalFunctor φ N).obj (ModuleCat.of A A)) (n + 1))
include h

/-- The tensor product with a projective module. -/
private theorem hasProjectiveDimensionLT_externalFunctor_of_projective (P : ModuleCat.{u} A)
    [Projective P] : HasProjectiveDimensionLT ((externalFunctor φ N).obj P) (n + 1) := by
  have := hasProjectiveDimensionLT_externalFunctor_finsupp
    (X := ModuleCat.of A (P →₀ A)) (LinearEquiv.refl A _) h
  obtain ⟨s, hs⟩ := ((IsProjective.iff_projective (R := A) P).2 ‹_›).out
  let r : Retract P (ModuleCat.of A (P →₀ A)) :=
    ⟨ModuleCat.ofHom s, ModuleCat.ofHom (Finsupp.linearCombination A id),
      ModuleCat.hom_ext (LinearMap.ext hs)⟩
  exact (r.map (externalFunctor φ N)).hasProjectiveDimensionLT _

/-- The tensor product with a module raises projective dimensions at most by that of its value at
the ring. -/
private theorem hasProjectiveDimensionLT_externalFunctor {m : ℕ} {X : ModuleCat.{u} A}
    (hX : HasProjectiveDimensionLT X (m + 1)) :
    HasProjectiveDimensionLT ((externalFunctor φ N).obj X) (m + n + 1) := by
  induction m generalizing X with
  | zero =>
    have := projective_iff_hasProjectiveDimensionLT_one.2 hX
    rw [zero_add]
    exact hasProjectiveDimensionLT_externalFunctor_of_projective h X
  | succ m ih =>
    let S : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk (Limits.kernel.ι (Projective.π X))
      (Projective.π X) (Limits.kernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (Limits.kernelIsKernel _) }
    have h1 := ih ((hS.hasProjectiveDimensionLT_X₃_iff m (Projective.projective_over X)).1 hX)
    have h2 : HasProjectiveDimensionLT (S.map (externalFunctor φ N)).X₂ (n + 1) :=
      hasProjectiveDimensionLT_externalFunctor_of_projective h (Projective.over X)
    rw [show m + 1 + n + 1 = m + n + 1 + 1 by omega]
    exact (shortExact_map_externalFunctor φ N hS).hasProjectiveDimensionLT_X₃ _ h1
      (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by omega))

variable (φ N) in
/-- The value of the functor at a module with a given action of the ground field. -/
private def externalIso {X : Type u} [AddCommGroup X] [Module k X] [Module A X]
    [IsScalarTower k A X] {X' : ModuleCat.{u} A} (f : X ≃ₗ[A] X') :
    externalModule φ N X ≅ (externalFunctor φ N).obj X' :=
  (ModuleCat.restrictScalars φ).mapIso (LinearEquiv.toModuleIso
    { tensorLinearMap k f.toLinearMap (LinearMap.id : N →ₗ[B] N) with
      invFun := tensorLinearMap k f.symm.toLinearMap (LinearMap.id : N →ₗ[B] N)
      left_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
        | tmul x y => exact congrArg (· ⊗ₜ[k] y) (f.symm_apply_apply x)
        | add z z' h h' =>
          exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans (congrArg₂ _ h h'))
      right_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
        | tmul x y => exact congrArg (· ⊗ₜ[k] y) (f.apply_symm_apply x)
        | add z z' h h' =>
          exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans (congrArg₂ _ h h')) })

end External

section Shear

open Coalgebra

variable {k U M : Type*} [CommRing k] [Ring U] [HopfAlgebra k U] [AddCommGroup M] [Module k M]

/-- The map `x ⊗ m ↦ ∑ x₁ ⊗ a (x₂) m`. -/
private def shear (a : U →ₗ[k] Module.End k M) : U ⊗[k] M →ₗ[k] U ⊗[k] M :=
  TensorProduct.lift ((LinearMap.lTensorHom U ∘ₗ LinearMap.flip a).flip ∘ₗ comul)

private theorem shear_tmul (a : U →ₗ[k] Module.End k M) (x : U) (m : M) :
    shear a (x ⊗ₜ m) = (LinearMap.flip a m).lTensor U (comul x) := rfl

private theorem shear_shear (a b : WithConv (U →ₗ[k] Module.End k M)) (z : U ⊗[k] M) :
    shear a.ofConv (shear b.ofConv z) = shear (a * b).ofConv z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' h h' => simp only [map_add, h, h']
  | tmul x m =>
    let L : U ⊗[k] U →ₗ[k] M :=
      LinearMap.applyₗ m ∘ₗ LinearMap.mul' k (Module.End k M) ∘ₗ TensorProduct.map a.ofConv b.ofConv
    have key (t : U ⊗[k] U) : shear a.ofConv ((LinearMap.flip b.ofConv m).lTensor U t) =
        L.lTensor U (TensorProduct.assoc k U U U (comul.rTensor U t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add t t' h h' => simp only [map_add, h, h']
      | tmul y z =>
        rw [LinearMap.lTensor_tmul, shear_tmul, LinearMap.rTensor_tmul]
        generalize (comul y : U ⊗[k] U) = s
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, zero_tmul]
        | add s s' h h' => simp only [map_add, add_tmul, h, h']
        | tmul p q => rfl
    rw [shear_tmul, key, Coalgebra.coassoc_apply, shear_tmul, ← LinearMap.lTensor_comp_apply]
    rfl

private theorem shear_one (z : U ⊗[k] M) :
    shear (1 : WithConv (U →ₗ[k] Module.End k M)).ofConv z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add z z' h h' => rw [map_add, h, h']
  | tmul x m =>
    have : LinearMap.flip (1 : WithConv (U →ₗ[k] Module.End k M)).ofConv m =
        LinearMap.toSpanSingleton k M m ∘ₗ counit := LinearMap.ext fun y => rfl
    rw [shear_tmul, this, LinearMap.lTensor_comp_apply, Coalgebra.lTensor_counit_comul,
      LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul]

private theorem shear_bijective (ρ : U →ₐ[k] Module.End k M) :
    Function.Bijective (shear ρ.toLinearMap) := by
  let a : WithConv (U →ₗ[k] Module.End k M) := .toConv (ρ.toLinearMap ∘ₗ LinearMap.id)
  let b : WithConv (U →ₗ[k] Module.End k M) := .toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k)
  have h1 : ρ.toLinearMap ∘ₗ (1 : WithConv (U →ₗ[k] U)).ofConv =
      (1 : WithConv (U →ₗ[k] Module.End k M)).ofConv := LinearMap.ext fun x => ρ.commutes _
  have hab : a * b = 1 := WithConv.ofConv_injective <| by
    rw [← h1, ← LinearMap.id_mul_antipode, LinearMap.algHom_comp_convMul_distrib]
  have hba : b * a = 1 := WithConv.ofConv_injective <| by
    rw [← h1, ← LinearMap.antipode_mul_id, LinearMap.algHom_comp_convMul_distrib]
  refine Function.bijective_iff_has_inverse.2 ⟨shear b.ofConv, fun z => ?_, fun z => ?_⟩
  · exact (shear_shear b a z).trans (by rw [hba, shear_one])
  · exact (shear_shear a b z).trans (by rw [hab, shear_one])

end Shear

section Twist

variable {k U V M : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Ring V] [Algebra k V]

/-- The coaction `u ⊗ v ↦ ∑ u₁ ⊗ (u₂ ⊗ v)` of the Hopf algebra on its product with an algebra. -/
private def coaction : U ⊗[k] V →ₐ[k] U ⊗[k] (U ⊗[k] V) :=
  (Algebra.TensorProduct.assoc k k k U U V).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k V))

variable [AddCommGroup M] [Module k M] [Module (U ⊗[k] V) M] [IsScalarTower k (U ⊗[k] V) M]

/-- The action of the Hopf algebra. -/
private def leftAction : U →ₐ[k] Module.End k M :=
  (Algebra.lsmul k k M).comp (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] V)

private theorem coaction_smul_tmul (x : U) (m : M) :
    (coaction (x ⊗ₜ[k] (1 : V)) • ((1 : U) ⊗ₜ[k] m) : U ⊗[k] M) =
      shear (leftAction (V := V)).toLinearMap (x ⊗ₜ m) := by
  have key (t : U ⊗[k] U) :
      (Algebra.TensorProduct.assoc k k k U U V (t ⊗ₜ[k] (1 : V)) • ((1 : U) ⊗ₜ[k] m) : U ⊗[k] M) =
        (LinearMap.flip (leftAction (V := V)).toLinearMap m).lTensor U t := by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [zero_tmul, map_zero, map_zero]
      exact zero_smul (U ⊗[k] (U ⊗[k] V)) ((1 : U) ⊗ₜ[k] m)
    | add t t' h h' =>
      rw [add_tmul, map_add, map_add, ← h, ← h']
      exact add_smul (R := U ⊗[k] (U ⊗[k] V)) _ _ _
    | tmul p q =>
      exact congrArg (· ⊗ₜ[k] ((q ⊗ₜ[k] (1 : V)) • m)) (mul_one p)
  exact key _

/-- The product `c ⊗ m ↦ c m` of the trivial module with a module. -/
private def trivialMap : Bialgebra.trivialModule k U ⊗[k] M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ (Bialgebra.trivialModuleEquiv k U).toLinearMap.rTensor M

private theorem trivialMap_smul (w : U ⊗[k] V) (z : Bialgebra.trivialModule k U ⊗[k] M) :
    trivialMap (coaction w • z) = w • trivialMap z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add z z' h h' => rw [smul_add, map_add, h, h', map_add, smul_add]
  | tmul c m =>
    have h0 : trivialMap ((0 : U ⊗[k] (U ⊗[k] V)) • (c ⊗ₜ[k] m)) = 0 :=
      (congrArg trivialMap (zero_smul (U ⊗[k] (U ⊗[k] V)) (c ⊗ₜ[k] m))).trans (map_zero _)
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_smul, h0]
    | add w w' h h' => rw [map_add, add_smul, add_smul, map_add, h, h']
    | tmul u v =>
      have key (t : U ⊗[k] U) :
          trivialMap (Algebra.TensorProduct.assoc k k k U U V (t ⊗ₜ[k] v) • (c ⊗ₜ[k] m)) =
            (TensorProduct.lid k U (Coalgebra.counit.rTensor U t) ⊗ₜ[k] v) •
              Bialgebra.trivialModuleEquiv k U c • m := by
        induction t using TensorProduct.induction_on with
        | zero => rw [zero_tmul, map_zero, map_zero, map_zero, zero_tmul, zero_smul, h0]
        | add t t' h h' =>
          rw [add_tmul, map_add, map_add, map_add, add_tmul, add_smul, add_smul, ← h, ← h',
            ← map_add]
        | tmul p q =>
          rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← smul_tmul', smul_assoc,
            smul_comm (q ⊗ₜ[k] v), ← mul_smul]
          rfl
      refine (key (Coalgebra.comul u)).trans ?_
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
      rfl

/-- The product of the trivial module with a module is the module. -/
private def trivialEquiv (M : ModuleCat.{u} (U ⊗[k] V)) :
    (externalFunctor (coaction (k := k) (U := U) (V := V)).toRingHom M).obj
      (Bialgebra.trivialModule k U) ≃ₗ[U ⊗[k] V] M :=
  let f : (externalFunctor (coaction (k := k) (U := U) (V := V)).toRingHom M).obj
      (Bialgebra.trivialModule k U) →ₗ[U ⊗[k] V] M :=
    { toFun := trivialMap (M := M)
      map_add' := map_add (trivialMap (M := M))
      map_smul' := fun w z => trivialMap_smul w z }
  LinearEquiv.ofBijective f
    (((Bialgebra.trivialModuleEquiv k U).rTensor M).trans (TensorProduct.lid k M)).bijective

variable [Module V M]

/-- The action of the algebra on the tensor product of the Hopf algebra with a module goes through
the module. -/
private theorem coaction_one_smul (hV : ∀ (v : V) (m : M), ((1 : U) ⊗ₜ[k] v) • m = v • m) (v : V)
    (m : M) : (coaction ((1 : U) ⊗ₜ[k] v) • ((1 : U) ⊗ₜ[k] m) : U ⊗[k] M) = 1 ⊗ₜ[k] (v • m) := by
  have h : coaction ((1 : U) ⊗ₜ[k] v) = (1 : U) ⊗ₜ[k] ((1 : U) ⊗ₜ[k] v) := by
    refine (congrArg (fun t => Algebra.TensorProduct.assoc k k k U U V (t ⊗ₜ[k] v))
      (map_one (Bialgebra.comulAlgHom k U))).trans ?_
    rfl
  rw [h, tmul_smul_tmul, hV, smul_eq_mul, mul_one]

variable [IsScalarTower k V M]

private theorem shear_smul (hV : ∀ (v : V) (m : M), ((1 : U) ⊗ₜ[k] v) • m = v • m)
    (w : U ⊗[k] V) (z : M ⊗[k] U) :
    shear (leftAction (V := V)).toLinearMap
        (TensorProduct.comm k M U (Algebra.TensorProduct.comm k U V w • z)) =
      coaction w • shear (leftAction (V := V)).toLinearMap (TensorProduct.comm k M U z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, map_zero, smul_zero]
  | add z z' h h' => rw [smul_add, map_add, map_add, h, h', map_add, map_add, smul_add]
  | tmul m x =>
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, zero_smul, map_zero, map_zero]
      exact (zero_smul (U ⊗[k] (U ⊗[k] V)) (_ : U ⊗[k] M)).symm
    | add w w' h h' => rw [map_add, map_add, add_smul, add_smul, map_add, map_add, h, h']
    | tmul u v =>
      rw [Algebra.TensorProduct.comm_tmul, tmul_smul_tmul, TensorProduct.comm_tmul,
        TensorProduct.comm_tmul, ← coaction_smul_tmul, ← coaction_smul_tmul,
        ← coaction_one_smul hV, smul_smul, smul_smul, ← map_mul, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        mul_one, smul_eq_mul]

/-- A module over `U ⊗ V`, induced from `V` to `U ⊗ V`, is its product with the regular module. -/
private def inducedEquiv (hV : ∀ (v : V) (m : M), ((1 : U) ⊗ₜ[k] v) • m = v • m) :
    externalModule (Algebra.TensorProduct.comm k U V).toAlgHom.toRingHom U M ≃ₗ[U ⊗[k] V]
      externalModule (coaction (k := k) (U := U) (V := V)).toRingHom M U :=
  let f : externalModule (Algebra.TensorProduct.comm k U V).toAlgHom.toRingHom U M →ₗ[U ⊗[k] V]
      externalModule (coaction (k := k) (U := U) (V := V)).toRingHom M U :=
    { toFun := fun z => shear (leftAction (V := V)).toLinearMap (TensorProduct.comm k M U z)
      map_add' := fun z z' => (congrArg _ (map_add _ z z')).trans (map_add _ _ _)
      map_smul' := fun w z => shear_smul hV w z }
  LinearEquiv.ofBijective f
    ((shear_bijective (leftAction (M := M) (V := V))).comp (TensorProduct.comm k M U).bijective)

end Twist

section Main

variable {k U V : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Ring V] [Algebra k V]

private theorem tensorAction_eq_mul (w w' : V ⊗[k] U) : tensorAction k V U w w' = w * w' := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, LinearMap.zero_apply]
  | add w₁ w₂ h₁ h₂ => rw [map_add, add_mul, LinearMap.add_apply, h₁, h₂]
  | tmul v u =>
    induction w' using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]
    | add w₁ w₂ h₁ h₂ => rw [map_add, mul_add, h₁, h₂]
    | tmul v' u' => exact (Algebra.TensorProduct.tmul_mul_tmul v v' u u').symm

/-- The tensor product of the two rings, as a module over itself with the factors exchanged, is
free. -/
private def commEquiv : ModuleCat.of (U ⊗[k] V) (U ⊗[k] V) ≃ₗ[U ⊗[k] V]
    externalModule (Algebra.TensorProduct.comm k U V).toAlgHom.toRingHom U V :=
  let f : ModuleCat.of (U ⊗[k] V) (U ⊗[k] V) →ₗ[U ⊗[k] V]
      externalModule (Algebra.TensorProduct.comm k U V).toAlgHom.toRingHom U V :=
    { toFun := fun w => Algebra.TensorProduct.comm k U V w
      map_add' := map_add (Algebra.TensorProduct.comm k U V)
      map_smul' := fun w w' => (map_mul (Algebra.TensorProduct.comm k U V) w w').trans
        (tensorAction_eq_mul _ _).symm }
  LinearEquiv.ofBijective f (Algebra.TensorProduct.comm k U V).bijective

/-- **Modules over the tensor product of a Hopf algebra with an algebra**: the projective dimension
is at most that of the trivial module of the Hopf algebra plus that over the algebra. -/
theorem hasProjectiveDimensionLT_tensorProduct {m n : ℕ}
    (hU : HasProjectiveDimensionLT (Bialgebra.counitAlgHom k U).augmentationModule (m + 1))
    (M : ModuleCat.{u} (U ⊗[k] V))
    (hM : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : V →ₐ[k] U ⊗[k] V).toRingHom).obj M) (n + 1)) :
    HasProjectiveDimensionLT M (m + n + 1) := by
  let : Module V M :=
    Module.compHom M (Algebra.TensorProduct.includeRight : V →ₐ[k] U ⊗[k] V).toRingHom
  have hV (v : V) (m : M) : ((1 : U) ⊗ₜ[k] v) • m = v • m := rfl
  have : IsScalarTower k V M := ⟨fun r v m => by
    rw [← hV, ← hV, tmul_smul, smul_assoc]⟩
  have h1 : HasProjectiveDimensionLT
      ((externalFunctor (Algebra.TensorProduct.comm k U V).toAlgHom.toRingHom U).obj
        (ModuleCat.of V V)) (0 + 1) := by
    have h : HasProjectiveDimensionLT (ModuleCat.of (U ⊗[k] V) (U ⊗[k] V)) (0 + 1) :=
      projective_iff_hasProjectiveDimensionLT_one.1 inferInstance
    exact hasProjectiveDimensionLT_of_iso (commEquiv.toModuleIso.trans
      (externalIso (Algebra.TensorProduct.comm k U V).toAlgHom.toRingHom U
        (X' := ModuleCat.of V V) (LinearEquiv.refl V V))) _
  have h2 := hasProjectiveDimensionLT_externalFunctor h1 hM
  have i2 := externalIso (Algebra.TensorProduct.comm k U V).toAlgHom.toRingHom U (X := M)
    (X' := (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : V →ₐ[k] U ⊗[k] V).toRingHom).obj M)
    (LinearEquiv.refl V M)
  have i3 := externalIso (coaction (k := k) (U := U) (V := V)).toRingHom M (X' := ModuleCat.of U U)
    (LinearEquiv.refl U U)
  have h3 : HasProjectiveDimensionLT
      ((externalFunctor (coaction (k := k) (U := U) (V := V)).toRingHom M).obj
        (ModuleCat.of U U)) (n + 1) :=
    hasProjectiveDimensionLT_of_iso (i2.symm.trans ((inducedEquiv hV).toModuleIso.trans i3)) _
  have h4 := hasProjectiveDimensionLT_externalFunctor h3 hU
  exact hasProjectiveDimensionLT_of_iso (trivialEquiv M).toModuleIso _

end Main

end Hopf
