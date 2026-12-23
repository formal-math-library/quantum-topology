import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Change
import Canon.Lemmas.RingTheory.ExtAlgebra.FiniteGeneration

/-!
# The action of the cohomology algebra by precomposition

For modules over a Hopf algebra `H` over a field `k` the proofs let the cohomology algebra
`Ext^•(k, k)` act on `Ext^•(k, V)` by precomposition,
`GarsideBaxter.FiniteGeneration.ExtModule.actionBy`.  The official action on `Ext^•(M, M)` is
multiplication with the images under `Bialgebra.extAction`.  For `V = End_k(M)` the two modules are
isomorphic, and an element acts by precomposition as its image multiplies from the right.  For
homogeneous elements this is multiplication from the left up to the usual sign.

## Main results

* `Published2.Links.CohomologyAction.exists_linearEquiv_actionBy`: the comparison for every module.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits Function
open scoped ModuleCat TensorProduct

namespace Published2.Links.CohomologyAction

open GarsideBaxter.FiniteGeneration Bialgebra

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The passage from classes of `X` in `Hom(M, N)` to classes of `X ⊗ M` in `N`, as a linear map. -/
def uncurryLinear (X M N : ModuleCat.{u} H) (n : ℕ) :
    Ext X (homObj k M N) n →ₗ[k] Ext ((tensorRightFunctor k M).obj X) N n :=
  (Ext.postcompOfLinear (Ext.mk₀ (evalHom k M N)) k ((tensorRightFunctor k M).obj X)
    (add_zero n)).comp ((tensorRightFunctor k M).mapExtLinearMap k _ _ n)

/-- The value of `uncurryLinear`. -/
theorem uncurryLinear_apply {X M N : ModuleCat.{u} H} {n : ℕ} (y : Ext X (homObj k M N) n) :
    uncurryLinear X M N n y = extUncurry y :=
  rfl

/-- A class of `X` in `Hom(M, N)` is determined by the class of `X ⊗ M` in `N`. -/
theorem uncurryLinear_injective {X M N : ModuleCat.{u} H} (n : ℕ) :
    Injective (uncurryLinear (k := k) X M N n) := by
  induction n generalizing X with
  | zero =>
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [uncurryLinear_apply, extUncurry, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀] at hy
    have h : (tensorRightFunctor k M).map f ≫ evalHom k M N = 0 :=
      (Ext.mk₀_bijective _ _).1 (hy.trans (Ext.mk₀_zero _ _).symm)
    suffices f = 0 by rw [this, Ext.mk₀_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => (homObjEquiv (k := k) M N).injective
      (LinearMap.ext fun m => ?_))
    exact congrArg (fun φ : (tensorRightFunctor k M).obj X ⟶ N =>
      φ.hom (show TensorCarrier k X M from x ⊗ₜ[k] m)) h
  | succ n ih =>
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    let g := Projective.π X
    have hT : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)
        mono_f := inferInstance
        epi_g := inferInstance }
    obtain ⟨y', rfl⟩ := Ext.contravariant_sequence_exact₃ hT (homObj k M N) y
      (((Ext.mk₀ g).comp y (zero_add (n + 1))).eq_zero_of_projective) (add_comm 1 n)
    have hT' := hT.map_of_exact (tensorRightFunctor k M)
    have hcomp : uncurryLinear X M N (n + 1) (hT.extClass.comp y' (add_comm 1 n)) =
        hT'.extClass.comp (extUncurry y') (add_comm 1 n) := by
      rw [uncurryLinear_apply, extUncurry, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      exact Ext.comp_assoc_of_third_deg_zero _ _ _ _
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ hT' N (extUncurry y') (add_comm 1 n)
      (hcomp.symm.trans hy)
    obtain ⟨v, rfl⟩ := extUncurry_surjective (k := k) w
    have hv : (Ext.mk₀ (kernel.ι g)).comp v (zero_add n) = y' := by
      refine ih ?_
      rw [uncurryLinear_apply, uncurryLinear_apply, ← hw, extUncurry, extUncurry,
        Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
      exact Ext.comp_assoc_of_third_deg_zero _ _ _ _
    rw [← hv]
    exact hT.extClass_comp_assoc _

/-- The classes of `k` in `Hom(M, N)` are the classes of `M` in `N`. -/
theorem extOfHomClass_bijective (M N : ModuleCat.{u} H) (n : ℕ) :
    Bijective (extOfHomClass (k := k) M N n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => uncurryLinear_injective (k := k) n ?_,
    extOfHomClass_surjective n⟩
  rw [extOfHomClass_apply] at hy
  have h := congrArg (fun z => (Ext.mk₀ (trivialTensorIso k M).hom).comp z (zero_add n)) hy
  simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] at h
  rw [uncurryLinear_apply, h, map_zero]

/-- **The action by precomposition is the official one.**  For every module `M` over the Hopf
algebra `H` the module `Ext^•(k, End_k(M))` of the proofs is isomorphic to the algebra
`Ext^•(M, M)`, in such a way that an element `a` of the cohomology algebra acts by precomposition as
its official image `extAction M a` acts by multiplication from the right.  On elements of degrees
`i` and `n` this is the official action, multiplication from the left, times `(-1)^(i * n)`. -/
theorem exists_linearEquiv_actionBy (M : ModuleCat.{u} H) :
    ∃ Θ : TotalExt (k := k) (homObj k M M) ≃ₗ[k] ExtAlgebra M,
      (∀ n x, Θ (DirectSum.of _ n x) = ExtAlgebra.of n (extOfHomClass M M n x)) ∧
      (∀ (a : CohomologyAlgebra k H) (x : TotalExt (k := k) (homObj k M M)),
        Θ (ExtModule.actionBy (homObj k M M) a x) = Θ x * extAction M a) ∧
      ∀ (i n : ℕ) (a : Ext (trivialModule k H) (trivialModule k H) i)
        (x : Ext (trivialModule k H) (homObj k M M) n),
        Θ (ExtModule.actionBy (homObj k M M) (ExtAlgebra.of i a) (DirectSum.of _ n x)) =
          (-1 : k) ^ (i * n) • (extAction M (ExtAlgebra.of i a) * Θ (DirectSum.of _ n x)) := by
  let Θ : TotalExt (k := k) (homObj k M M) ≃ₗ[k] ExtAlgebra M :=
    DFinsupp.mapRange.linearEquiv fun n =>
      LinearEquiv.ofBijective (extOfHomClass (k := k) M M n) (extOfHomClass_bijective M M n)
  have hΘ : ∀ n x, Θ (DirectSum.of _ n x) = ExtAlgebra.of n (extOfHomClass M M n x) := fun n x =>
    DFinsupp.mapRange_single (hf := fun n => map_zero (extOfHomClass M M n))
  suffices hact : ∀ (a : CohomologyAlgebra k H) (x : TotalExt (k := k) (homObj k M M)),
      Θ (ExtModule.actionBy (homObj k M M) a x) = Θ x * extAction M a from
    ⟨Θ, hΘ, hact, fun i n a x => by
      rw [hact, hΘ, extAction_mul_of, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul]⟩
  intro a x
  induction a using ExtAlgebra.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, mul_add]
  | of' i a =>
    rw [ExtModule.actionBy_of]
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_mul]
    | of n x =>
      rw [precomp_of, hΘ, hΘ, extOfHomClass_comp a x rfl,
        show extAction M (ExtAlgebra.of i a) = _ from ExtAlgebra.mapTo_of _ _ _ _ _,
        ← ExtAlgebra.mapToComponent_apply k, ExtAlgebra.of_mul_of]
      exact Bialgebra.of_comp_congr _ _ rfl (add_comm i n)

end Published2.Links.CohomologyAction
