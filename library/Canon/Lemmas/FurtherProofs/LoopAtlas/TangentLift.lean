/-
Maps of smooth algebras that are onto on tangent vectors.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Locus

/-!
# Smoothness by tangent vectors

A map of smooth algebras over a field is smooth at a rational point at which tangent vectors lift.

## Main results

* `Algebra.isSmoothAt_of_tangent`: **this criterion.**
-/

open scoped TensorProduct
open KaehlerDifferential IsLocalRing

namespace Algebra

variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A linear form on the differentials at a rational point gives a tangent vector. -/
theorem exists_tangent [Algebra A k] [IsScalarTower k A k] (f : Ω[A⁄k] →ₗ[A] k) :
    ∃ u : A →ₐ[k] TrivSqZeroExt k k,
      ∀ a, (u a).fst = algebraMap A k a ∧ (u a).snd = f (D k A a) := by
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun a => .inl (algebraMap A k a) + .inr (f (D k A a))
      map_add' := fun a b => TrivSqZeroExt.ext (by simp) (by simp)
      map_smul' := fun c a => TrivSqZeroExt.ext ?_ ?_ } ?_ ?_, fun _ => ?_⟩
  · simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl]
  · simp
  · simp
  · intro a b
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Algebra.smul_def, mul_comm]
  · simp

/-- A tangent vector gives a linear form on the differentials. -/
theorem exists_linearForm [Algebra A k] [IsScalarTower k A k] (u : A →ₐ[k] TrivSqZeroExt k k)
    (hu : ∀ a, (u a).fst = algebraMap A k a) :
    ∃ f : Ω[A⁄k] →ₗ[A] k, ∀ a, f (D k A a) = (u a).snd := by
  refine ⟨Derivation.liftKaehlerDifferential (Derivation.mk'
    ((TrivSqZeroExt.sndHom k k).restrictScalars k ∘ₗ u.toLinearMap) fun a b => ?_), fun a => ?_⟩
  · simp [hu, Algebra.smul_def, mul_comm]
  · simp

variable {S : Type*} [CommRing S] [Algebra k S]

/-- A map of differentials is injective at a rational point if tangent vectors lift. -/
theorem injective_lTensor_mapBaseChange [Algebra A S] [IsScalarTower k A S] [Algebra S k]
    [IsScalarTower k S k] [Algebra A k] [IsScalarTower k A k] [IsScalarTower A S k]
    (h : ∀ u : A →ₐ[k] TrivSqZeroExt k k, (∀ a, (u a).fst = algebraMap A k a) →
      ∃ v : S →ₐ[k] TrivSqZeroExt k k, (∀ s, (v s).fst = algebraMap S k s) ∧
        ∀ a, v (algebraMap A S a) = u a) :
    Function.Injective ((mapBaseChange k A S).lTensor k) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff k x).1 fun φ => ?_
  let f : Ω[A⁄k] →ₗ[A] k :=
    { toFun := fun ω => φ (1 ⊗ₜ (1 ⊗ₜ ω))
      map_add' := fun ω ω' => by simp [TensorProduct.tmul_add]
      map_smul' := fun a ω => by
        have h₁ : (1 : S) ⊗ₜ[A] (a • ω) = algebraMap A S a • ((1 : S) ⊗ₜ[A] ω) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        rw [h₁, TensorProduct.tmul_smul, ← algebraMap_smul k (algebraMap A S a), map_smul,
          ← IsScalarTower.algebraMap_apply, algebraMap_smul, RingHom.id_apply] }
  obtain ⟨u, hu⟩ := exists_tangent f
  obtain ⟨v, hv, hvu⟩ := h u fun a => (hu a).1
  obtain ⟨g, hg⟩ := exists_linearForm v hv
  have hfg : f = (g.restrictScalars A) ∘ₗ map k k A S :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => by simp [← hu, hg, hvu])
  have key : φ = g.liftBaseChange k ∘ₗ (mapBaseChange k A S).baseChange k := by
    refine TensorProduct.AlgebraTensorModule.ext fun c y => ?_
    induction y with
    | zero => simp
    | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy']
    | tmul s ω =>
      have h₁ : c ⊗ₜ[S] (s ⊗ₜ[A] ω) =
          (c * algebraMap S k s) • ((1 : k) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] ω)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm, ← Algebra.smul_def,
          TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h₁, map_smul, map_smul]
      exact congrArg _ ((DFunLike.congr_fun hfg ω).trans (by simp))
  rw [key, LinearMap.comp_apply, LinearMap.baseChange_eq_ltensor, hx, map_zero]

/-- A map to a local algebra with a rational point is formally smooth if tangent vectors lift. -/
theorem formallySmooth_of_tangent [IsLocalRing S] [FormallySmooth k S] [EssFiniteType k S]
    [FormallySmooth k A] [EssFiniteType k A] [Algebra A S] [IsScalarTower k A S] [Algebra S k]
    [IsScalarTower k S k] [Algebra A k] [IsScalarTower k A k] [IsScalarTower A S k]
    (h : ∀ u : A →ₐ[k] TrivSqZeroExt k k, (∀ a, (u a).fst = algebraMap A k a) →
      ∃ v : S →ₐ[k] TrivSqZeroExt k k, (∀ s, (v s).fst = algebraMap S k s) ∧
        ∀ a, v (algebraMap A S a) = u a) : FormallySmooth A S := by
  have hinj : Function.Injective ((mapBaseChange k A S).lTensor (ResidueField S)) := by
    have hs : Function.Surjective (algebraMap S k) := fun c =>
      ⟨algebraMap k S c, (IsScalarTower.algebraMap_apply k S k c).symm⟩
    have hk : maximalIdeal S = RingHom.ker (algebraMap S k) :=
      (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hs)).symm
    let e : ResidueField S ≃ₗ[S] k := (Submodule.quotEquivOfEq _ _ hk).trans
      ((Algebra.linearMap S k).quotKerEquivOfSurjective hs)
    have he : Function.Injective ((e.rTensor _).toLinearMap ∘ₗ
        (mapBaseChange k A S).lTensor (ResidueField S)) := by
      have := (injective_lTensor_mapBaseChange h).comp (e.rTensor (S ⊗[A] Ω[A⁄k])).injective
      refine (congrArg Function.Injective (funext fun x => ?_)).mp this
      exact DFunLike.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
        (LinearMap.rTensor_comp_lTensor _ _ _).symm) x
    exact Function.Injective.of_comp he
  have : Module.Free S Ω[S⁄k] := Module.free_of_flat_of_isLocalRing
  obtain ⟨l, hl⟩ := (split_injective_iff_lTensor_residueField_injective _).2 hinj
  have hm : Function.Injective (mapBaseChange k A S) :=
    Function.LeftInverse.injective (g := l) fun x => DFunLike.congr_fun hl x
  refine ⟨?_, ⟨fun x y => ?_⟩⟩
  · obtain ⟨-, i, hi⟩ := ((exact_mapBaseChange_map k A S).split_tfae'.out 1 0 rfl rfl).1
      ⟨map_surjective k A S, l, hl⟩
    exact .of_split i _ hi
  · have h₀ : H1Cotangent.δ k A S = 0 := LinearMap.ext fun x =>
      hm (((H1Cotangent.exact_δ_mapBaseChange k A S).apply_apply_eq_zero x).trans (map_zero _).symm)
    obtain ⟨x, rfl⟩ := (H1Cotangent.exact_map_δ k A S x).1 (DFunLike.congr_fun h₀ x)
    obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ k A S y).1 (DFunLike.congr_fun h₀ y)
    exact congrArg _ (Subsingleton.elim x y)

/-- **A map of smooth algebras is smooth at a rational point at which tangent vectors lift.** -/
theorem isSmoothAt_of_tangent [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth k A]
    [Algebra.Smooth k B] (z : B →ₐ[k] k)
    (h : ∀ u : A →ₐ[k] TrivSqZeroExt k k,
      (TrivSqZeroExt.fstHom k k k).comp u = z.comp (IsScalarTower.toAlgHom k A B) →
        ∃ v : B →ₐ[k] TrivSqZeroExt k k, (TrivSqZeroExt.fstHom k k k).comp v = z ∧
          v.comp (IsScalarTower.toAlgHom k A B) = u) :
    ∃ f : B, z f ≠ 0 ∧ Algebra.Smooth A (Localization.Away f) := by
  let m : Ideal B := RingHom.ker z
  have : m.IsPrime := RingHom.ker_isPrime _
  have hm (y : m.primeCompl) : z y ≠ 0 := y.2
  let zS : Localization.AtPrime m →ₐ[k] k :=
    IsLocalization.liftAlgHom (M := m.primeCompl) (f := z) fun y => (hm y).isUnit
  have hzS (b : B) : zS (algebraMap B _ b) = z b := IsLocalization.lift_eq _ b
  let _ : Algebra (Localization.AtPrime m) k := zS.toRingHom.toAlgebra
  let _ : Algebra A k := (z.toRingHom.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower k (Localization.AtPrime m) k := .of_algebraMap_eq fun c =>
    (zS.commutes c).symm
  have : IsScalarTower k A k := .of_algebraMap_eq fun c =>
    ((congrArg z (IsScalarTower.algebraMap_apply k A B c).symm).trans (z.commutes c)).symm
  have : IsScalarTower A (Localization.AtPrime m) k := .of_algebraMap_eq fun a =>
    ((congrArg zS (IsScalarTower.algebraMap_apply A B _ a)).trans (hzS _)).symm
  have : IsSmoothAt A m := formallySmooth_of_tangent (k := k) fun u hu => by
    obtain ⟨v, hv, hvu⟩ := h u (AlgHom.ext hu)
    have hv' (b : B) : (v b).fst = z b := DFunLike.congr_fun hv b
    let vS : Localization.AtPrime m →ₐ[k] TrivSqZeroExt k k :=
      IsLocalization.liftAlgHom (M := m.primeCompl) (f := v) fun y =>
        TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ((hv' y).symm ▸ (hm y).isUnit)
    have hvS (b : B) : vS (algebraMap B _ b) = v b := IsLocalization.lift_eq _ b
    refine ⟨vS, fun s => ?_, fun a => ?_⟩
    · have e : ((TrivSqZeroExt.fstHom k k k).comp vS).toRingHom = zS.toRingHom := by
        refine IsLocalization.ringHom_ext m.primeCompl (RingHom.ext fun b => ?_)
        exact (congrArg TrivSqZeroExt.fst (hvS b)).trans ((hv' b).trans (hzS b).symm)
      exact DFunLike.congr_fun e s
    · exact (congrArg vS (IsScalarTower.algebraMap_apply A B _ a)).trans
        ((hvS _).trans (DFunLike.congr_fun hvu a))
  have : FinitePresentation A B := .of_restrict_scalars_finitePresentation k A B
  obtain ⟨f, hf, hf'⟩ := IsSmoothAt.exists_notMem_smooth A m
  exact ⟨f, hf, hf'⟩

end Algebra
