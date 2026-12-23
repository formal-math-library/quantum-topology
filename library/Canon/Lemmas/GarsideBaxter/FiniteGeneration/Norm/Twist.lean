/-
Maps of augmented modules over a map of Hopf algebras, and their action on spliced classes.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Tower
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Comap
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Pullback of spliced classes

A map of augmented modules over a map `α` of Hopf algebras maps the towers to each other, so the
pullback of the class of a functional is the class of the composed functional.  When `P ⊗ G` is
projective for every `G`, every class is the class of a functional.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Augmented.MapOver`: a map of augmented modules over `α`.
* `GarsideBaxter.FiniteGeneration.Augmented.MapOver.pull`: the composed functional.

## Main results

* `GarsideBaxter.FiniteGeneration.Augmented.MapOver.comap_pushClass`: the pullback of a class.
* `GarsideBaxter.FiniteGeneration.Augmented.exists_pushClass`: every class comes from a functional.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Coalgebra (counit comul)
open Bialgebra (trivialModule trivialModuleEquiv moduleRep tensorObj tensorMap)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]

/-- A map into a restricted module as a linear map over the field. -/
def fieldMap {α : K →ₐc[k] H} {M : ModuleCat.{u} K} {M' : ModuleCat.{u} H}
    (f : M ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj M') : M →ₗ[k] M' where
  toFun x := f x
  map_add' x y := map_add f.hom x y
  map_smul' r x := (map_smul f.hom (algebraMap k K r) x).trans
    (congrArg (fun h : H => h • (show M' from f x)) ((α : K →ₐ[k] H).commutes r))

/-- The tensor product of two maps over a map of bialgebras intertwines the actions. -/
theorem map_fieldMap_tensorRep {α : K →ₐc[k] H} {M N : ModuleCat.{u} K} {M' N' : ModuleCat.{u} H}
    (f : M ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj M')
    (g : N ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj N') (a : K) (x : M ⊗[k] N) :
    TensorProduct.map (fieldMap f) (fieldMap g)
        (Hopf.tensorRep (moduleRep M) (moduleRep N) a x) =
      Hopf.tensorRep (moduleRep M') (moduleRep N') (α a)
        (TensorProduct.map (fieldMap f) (fieldMap g) x) := by
  simp only [Hopf.tensorRep, AlgHom.comp_apply]
  rw [show Bialgebra.comulAlgHom k H (α a) =
    TensorProduct.map (α : K →ₐ[k] H).toLinearMap (α : K →ₐ[k] H).toLinearMap
      (Bialgebra.comulAlgHom k K a) from (CoalgHomClass.map_comp_comul_apply α a).symm]
  induction Bialgebra.comulAlgHom k K a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp [Module.endTensorEndAlgHom_apply, moduleRep]
      exact congrArg₂ (· ⊗ₜ[k] ·) (map_smul f.hom b m) (map_smul g.hom c n)
    | add y z hy hz => simp only [map_add, hy, hz]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The tensor product of two maps over a map of bialgebras. -/
def semiTensor {α : K →ₐc[k] H} {M N : ModuleCat.{u} K} {M' N' : ModuleCat.{u} H}
    (f : M ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj M')
    (g : N ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj N') :
    tensorObj k M N ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj (tensorObj k M' N') :=
  ModuleCat.ofHom (X := Bialgebra.TensorCarrier k M N)
    (Y := (ModuleCat.restrictScalars (ringHomOf α)).obj (tensorObj k M' N'))
    { toFun := fun x => (TensorProduct.map (fieldMap f) (fieldMap g) x :
        Bialgebra.TensorCarrier k M' N')
      map_add' := fun x y => map_add (TensorProduct.map (fieldMap f) (fieldMap g)) x y
      map_smul' := fun a x => map_fieldMap_tensorRep f g a x }

/-- The value of `semiTensor` on a pure tensor. -/
theorem semiTensor_tmul {α : K →ₐc[k] H} {M N : ModuleCat.{u} K} {M' N' : ModuleCat.{u} H}
    (f : M ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj M')
    (g : N ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj N') (m : M) (n : N) :
    semiTensor f g (tensorTmul M N m n) = tensorTmul M' N' (f m) (g n) :=
  TensorProduct.map_tmul _ _ m n

/-- Induction on the elements of a tensor product of modules. -/
theorem tensorObj_induction {M N : ModuleCat.{u} K} {motive : tensorObj k M N → Prop}
    (x : tensorObj k M N) (h0 : motive 0) (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (htmul : ∀ m n, motive (tensorTmul M N m n)) : motive x :=
  TensorProduct.induction_on (R := k) (M := M) (N := N)
    (motive := fun t => motive (show Bialgebra.TensorCarrier k M N from t)) x h0 htmul hadd

/-- Maps out of a tensor product agree if they agree on the pure tensors. -/
theorem tensorObj_hom_ext {M N Z : ModuleCat.{u} K} {f g : tensorObj k M N ⟶ Z}
    (h : ∀ m n, f (tensorTmul M N m n) = g (tensorTmul M N m n)) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  induction x using tensorObj_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd y z hy hz => rw [map_add, map_add, hy, hz]
  | htmul m n => exact h m n

namespace Augmented

/-- A map of augmented modules over a map of bialgebras. -/
structure MapOver (R : Augmented k K) (α : K →ₐc[k] H) (S : Augmented k H) where
  /-- The map. -/
  toHom : R.obj ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj S.obj
  /-- The map respects the augmentations. -/
  functional_toHom : ∀ v, S.functional (toHom v) = R.functional v

namespace MapOver

variable {R : Augmented k K} {α : K →ₐc[k] H} {S : Augmented k H} (T : MapOver R α S)

/-- The map of the kernels. -/
def omegaHom : R.omega ⟶ (ModuleCat.restrictScalars (ringHomOf α)).obj S.omega :=
  ModuleCat.ofHom (X := R.omega)
    (Y := (ModuleCat.restrictScalars (ringHomOf α)).obj S.omega)
    { toFun := fun z => (⟨fieldMap T.toHom (R.omegaInclusion z),
        LinearMap.mem_ker.2 ((trivialModuleEquiv k H).injective
          ((T.functional_toHom _).trans ((congrArg (trivialModuleEquiv k K)
            (LinearMap.mem_ker.1 z.2)).trans ((map_zero _).trans (map_zero _).symm))))⟩ :
        LinearMap.ker S.aug.hom)
      map_add' := fun _ _ => Subtype.ext (map_add T.toHom.hom _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul T.toHom.hom _ _) }

/-- The map of the towers of the kernels. -/
def towerHom : ∀ j, tower k R.omega (trivialModule k K) j ⟶
    (ModuleCat.restrictScalars (ringHomOf α)).obj (tower k S.omega (trivialModule k H) j)
  | 0 => (comapTrivialIso α).inv
  | j + 1 => semiTensor T.omegaHom (towerHom j)

/-- The map of the towers on an iterated pure tensor. -/
theorem towerHom_pureOver : ∀ (j : ℕ) (p : Fin j → R.omega),
    T.towerHom j (pureOver k R.omega (trivialModule k K) j p ((trivialModuleEquiv k K).symm 1)) =
      pureOver k S.omega (trivialModule k H) j (fun i => T.omegaHom (p i))
        ((trivialModuleEquiv k H).symm 1)
  | 0, _ => rfl
  | j + 1, _ => (semiTensor_tmul T.omegaHom (T.towerHom j) _ _).trans
      (congrArg _ (towerHom_pureOver j _))

/-- The map of the steps of the towers. -/
def stepMap (j : ℕ) : R.stepSequence (tower k R.omega (trivialModule k K) j) ⟶
    (S.stepSequence (tower k S.omega (trivialModule k H) j)).map
      (ModuleCat.restrictScalars (ringHomOf α)) where
  τ₁ := T.towerHom (j + 1)
  τ₂ := semiTensor T.toHom (T.towerHom j)
  τ₃ := T.towerHom j
  comm₁₂ := tensorObj_hom_ext fun w t => by
    show tensorMap S.omegaInclusion _ (semiTensor T.omegaHom (T.towerHom j)
        (tensorTmul R.omega _ w t)) =
      semiTensor T.toHom (T.towerHom j) (tensorMap R.omegaInclusion _ (tensorTmul R.omega _ w t))
    rw [semiTensor_tmul, tensorMap_tmul, semiTensor_tmul]
    exact tensorMap_tmul S.omegaInclusion _ _ _
  comm₂₃ := tensorObj_hom_ext fun w t => by
    show (trivialTensor _).hom (tensorMap S.aug _ (semiTensor T.toHom (T.towerHom j)
        (tensorTmul R.obj _ w t))) =
      T.towerHom j ((trivialTensor _).hom (tensorMap R.aug _ (tensorTmul R.obj _ w t)))
    rw [semiTensor_tmul, tensorMap_tmul, trivialTensor_tmul]
    refine Eq.trans ?_ ((fieldMap (T.towerHom j)).map_smul _ t).symm
    refine ((congrArg (trivialTensor _).hom (tensorMap_tmul S.aug _ _ _)).trans
      (trivialTensor_tmul _ _ _)).trans ?_
    exact congrArg (fun c : k => c • fieldMap (T.towerHom j) t) (T.functional_toHom w)

/-- The tower classes correspond. -/
theorem towerClass_comp_towerHom : ∀ j,
    (R.towerClass (trivialModule k K) j).comp (Ext.mk₀ (T.towerHom j)) (add_zero j) =
      (Ext.mk₀ (comapTrivialIso α).inv).comp
        ((S.towerClass (trivialModule k H) j).mapExactFunctor
          (ModuleCat.restrictScalars (ringHomOf α))) (zero_add j)
  | 0 => by
    refine (Ext.mk₀_id_comp _).trans (((congrArg (fun e => (Ext.mk₀ (comapTrivialIso α).inv).comp e
      (zero_add 0)) ?_).trans (Ext.comp_mk₀_id _)).symm)
    exact (Ext.mapExactFunctor_mk₀ _ (𝟙 _)).trans
      (congrArg Ext.mk₀ (CategoryTheory.Functor.map_id _ _))
  | j + 1 => by
    have hn := ShortComplex.ShortExact.extClass_naturality
      (R.stepSequence_shortExact (tower k R.omega (trivialModule k K) j))
      ((S.stepSequence_shortExact _).map_of_exact (ModuleCat.restrictScalars (ringHomOf α)))
      (T.stepMap j)
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ((congrArg
      (fun e => (R.towerClass (trivialModule k K) j).comp e rfl) hn).trans ?_)
    refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ((congrArg
      (fun e => Ext.comp e (ShortComplex.ShortExact.extClass _) rfl)
      (towerClass_comp_towerHom j)).trans ?_)
    refine (Ext.comp_assoc _ _ _ (zero_add j) rfl (by omega)).trans ?_
    refine congrArg (fun e => (Ext.mk₀ (comapTrivialIso α).inv).comp e (zero_add (j + 1))) ?_
    refine Eq.trans ?_ (Ext.mapExactFunctor_comp _ _ _ _).symm
    rw [Ext.mapExactFunctor_extClass]
    rfl

/-- The functional composed with the map of the towers. -/
def pull {j : ℕ} (f : tower k S.omega (trivialModule k H) j ⟶ trivialModule k H) :
    tower k R.omega (trivialModule k K) j ⟶ trivialModule k K :=
  T.towerHom j ≫ (ModuleCat.restrictScalars (ringHomOf α)).map f ≫ (comapTrivialIso α).hom

/-- The composed functional on an iterated pure tensor. -/
theorem pull_pureOver {j : ℕ} (f : tower k S.omega (trivialModule k H) j ⟶ trivialModule k H)
    (p : Fin j → R.omega) :
    trivialModuleEquiv k K (T.pull f
        (pureOver k R.omega (trivialModule k K) j p ((trivialModuleEquiv k K).symm 1))) =
      trivialModuleEquiv k H (f (pureOver k S.omega (trivialModule k H) j
        (fun i => T.omegaHom (p i)) ((trivialModuleEquiv k H).symm 1))) :=
  congrArg (fun q => trivialModuleEquiv k H (f q)) (T.towerHom_pureOver j p)

/-- **The pullback of the class of a functional.** -/
theorem comap_pushClass {j : ℕ}
    (f : tower k S.omega (trivialModule k H) j ⟶ trivialModule k H) :
    ExtAlgebra.mapToComponent k (ModuleCat.restrictScalars (ringHomOf α)) (comapTrivialIso α) j
        (S.pushClass f) = R.pushClass (T.pull f) := by
  rw [ExtAlgebra.mapToComponent_apply, pushClass, pushClass, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, ← towerClass_comp_towerHom,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

end MapOver

variable (P : Augmented k H)

/-- Every class factors through the tower classes when the middle terms are projective. -/
theorem exists_towerClass_comp (hP : ∀ G, Projective (tensorObj k P.obj G))
    (M N : ModuleCat.{u} H) : ∀ (a b n : ℕ) (h : a + b = n) (x : Ext.{u} M N n),
      ∃ y : Ext.{u} (tower k P.omega M a) N b, (P.towerClass M a).comp y h = x
  | 0, b, n, h, x => by
    obtain rfl : b = n := by omega
    exact ⟨x, Ext.mk₀_id_comp x⟩
  | a + 1, b, n, h, x => by
    obtain ⟨y, hy⟩ := exists_towerClass_comp hP M N a (b + 1) n (by omega) x
    have := hP (tower k P.omega M a)
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃
      (P.stepSequence_shortExact (tower k P.omega M a)) N y (Ext.eq_zero_of_projective _)
      (add_comm 1 b)
    refine ⟨z, ?_⟩
    rw [← hy, ← hz]
    exact Ext.comp_assoc _ _ _ rfl (add_comm 1 b) (by omega)

/-- **Every class is the class of a functional** when the middle terms are projective. -/
theorem exists_pushClass (hP : ∀ G, Projective (tensorObj k P.obj G)) {d : ℕ}
    (x : Ext.{u} (trivialModule k H) (trivialModule k H) d) : ∃ f, P.pushClass (j := d) f = x := by
  obtain ⟨y, hy⟩ := P.exists_towerClass_comp hP _ _ d 0 d (add_zero d) x
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  exact ⟨f, hy⟩

end Augmented

end GarsideBaxter.FiniteGeneration
