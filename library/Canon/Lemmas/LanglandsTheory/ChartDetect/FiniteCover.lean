import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.RingHom.Flat

/-!
# Points over finite algebras after a dominant change of parameters

A smooth algebra with a point over every residue field has a point over a finite algebra over an
algebraically closed field.  So a smooth faithfully flat algebra over a finite projective algebra
over a domain of finite type gets a point after an algebraic injective change of parameters of
finite type.

## Main results

* `LanglandsTheory.exists_algHom_of_finite`: the point over a finite algebra.
* `LanglandsTheory.exists_algHom_tensorProduct`: the point after a change of parameters.
-/

universe u

open scoped TensorProduct

namespace LanglandsTheory

/-- A faithfully flat smooth algebra over a finite algebra over an algebraically closed field has
a point. -/
theorem exists_algHom_of_finite (K : Type u) [Field K] [IsAlgClosed K] {R T : Type u} [CommRing R]
    [Algebra K R] [Module.Finite K R] [CommRing T] [Algebra R T] [Algebra.Smooth R T]
    [Module.FaithfullyFlat R T] : Nonempty (T →ₐ[R] R) := by
  have : IsArtinianRing R := IsArtinianRing.of_finite K R
  have : IsNoetherianRing R := IsNoetherianRing.of_finite K R
  have hpt : ∀ m : MaximalSpectrum R, Nonempty (T →ₐ[R] R ⧸ m.asIdeal) := fun m => by
    have := m.isMaximal
    let := Ideal.Quotient.field m.asIdeal
    have hb : Function.Bijective (algebraMap K (R ⧸ m.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let Q := (R ⧸ m.asIdeal) ⊗[R] T
    have : Nontrivial Q := Module.FaithfullyFlat.rTensor_nontrivial R T (R ⧸ m.asIdeal)
    obtain ⟨n, hn⟩ := Ideal.exists_maximal Q
    let := Ideal.Quotient.field n
    have : Algebra.FiniteType (R ⧸ m.asIdeal) (Q ⧸ n) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (R ⧸ m.asIdeal) n)
        Ideal.Quotient.mk_surjective
    have : Module.Finite (R ⧸ m.asIdeal) (Q ⧸ n) :=
      finite_of_finite_type_of_isJacobsonRing _ _
    have : IsAlgClosed (R ⧸ m.asIdeal) :=
      IsAlgClosed.of_ringEquiv K (R ⧸ m.asIdeal) (RingEquiv.ofBijective _ hb)
    have hbij : Function.Bijective (algebraMap (R ⧸ m.asIdeal) (Q ⧸ n)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let z : Q →ₐ[R ⧸ m.asIdeal] R ⧸ m.asIdeal :=
      (AlgEquiv.ofBijective (Algebra.ofId _ (Q ⧸ n)) hbij).symm.toAlgHom.comp
        (Ideal.Quotient.mkₐ (R ⧸ m.asIdeal) n)
    exact ⟨(z.restrictScalars R).comp Algebra.TensorProduct.includeRight⟩
  let z := fun m => (hpt m).some
  let J := ⨅ m : MaximalSpectrum R, m.asIdeal
  have hJ : IsNilpotent J := by
    have : J = nilradical R := by
      refine le_antisymm (fun x hx => mem_nilradical.2 (nilpotent_iff_mem_prime.2 fun P hP => ?_))
        (le_iInf fun m => nilradical_le_prime _)
      have := hP
      exact iInf_le (fun m : MaximalSpectrum R => m.asIdeal) ⟨P, inferInstance⟩ hx
    rw [this]
    exact IsNoetherianRing.isNilpotent_nilradical R
  let e := Ideal.quotientInfRingEquivPiQuotient (fun m : MaximalSpectrum R => m.asIdeal)
    fun m m' h => Ideal.isCoprime_of_isMaximal fun h' => h (MaximalSpectrum.ext h')
  let f : T →ₐ[R] R ⧸ J :=
    { e.symm.toRingHom.comp (RingHom.pi fun m => (z m).toRingHom) with
      commutes' := fun r => e.injective ((e.apply_symm_apply _).trans
        (funext fun m => (z m).commutes r)) }
  obtain ⟨g, -⟩ := Algebra.FormallySmooth.exists_lift J hJ f
  exact ⟨g⟩

/-- **A point after a change of parameters.**  A smooth faithfully flat algebra over an algebra
`Γ` finite projective over a domain `A` of finite type has a point in `A₁ ⊗ Γ` for a domain `A₁`
of finite type containing `A` and algebraic over it. -/
theorem exists_algHom_tensorProduct (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (Γ : Type u) [CommRing Γ] [Algebra A Γ]
    [Module.Finite A Γ] [Module.Projective A Γ] (T : Type u) [CommRing T] [Algebra Γ T]
    [Algebra.Smooth Γ T] [Module.FaithfullyFlat Γ T] :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (_ : Algebra A A₁)
      (_ : IsScalarTower k A A₁) (_ : IsDomain A₁) (_ : Algebra.FiniteType k A₁),
      Function.Injective (algebraMap A A₁) ∧ Algebra.IsAlgebraic A A₁ ∧
        ∃ f : T →+* A₁ ⊗[A] Γ, ∀ c, f (algebraMap Γ T c) = 1 ⊗ₜ c := by
  classical
  let K := AlgebraicClosure (FractionRing A)
  let ΓK := K ⊗[A] Γ
  let _ : Algebra Γ ΓK := Algebra.TensorProduct.rightAlgebra
  obtain ⟨z⟩ := exists_algHom_of_finite K (R := ΓK) (T := ΓK ⊗[Γ] T)
  let f₀ : T →ₐ[Γ] ΓK := (z.restrictScalars Γ).comp Algebra.TensorProduct.includeRight
  obtain ⟨G, hG⟩ := (inferInstance : Algebra.FiniteType Γ T).out
  obtain ⟨GA, hGA⟩ := (inferInstance : Algebra.FiniteType k A).out
  choose S hS using fun t : T => TensorProduct.exists_finset (R := A) (f₀ t)
  let W : Finset K := GA.image (algebraMap A K) ∪ G.biUnion fun t => (S t).image Prod.fst
  let A₁ := Algebra.adjoin k (W : Set K)
  have hA : ∀ a, algebraMap A K a ∈ A₁ := fun a => by
    have : (IsScalarTower.toAlgHom k A K).range ≤ A₁ := by
      rw [← Algebra.map_top, ← hGA, AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
    exact this ⟨a, rfl⟩
  let ι : A →ₐ[k] A₁ := (IsScalarTower.toAlgHom k A K).codRestrict A₁ hA
  let _ : Algebra A A₁ := ι.toRingHom.toAlgebra
  have : IsScalarTower k A A₁ := .of_algebraMap_eq fun c => (ι.commutes c).symm
  have : IsScalarTower A A₁ K := .of_algebraMap_eq fun _ => rfl
  have hKinj : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
    exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A _)
  have : Algebra.IsAlgebraic A K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing A)).2 inferInstance
  let v : A₁ ⊗[A] Γ →ₐ[A] ΓK :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ K) (AlgHom.id A Γ)
  have hv : Function.Injective v := Module.Flat.rTensor_preserves_injective_linearMap (M := Γ)
    (IsScalarTower.toAlgHom A A₁ K).toLinearMap Subtype.val_injective
  have hΓ : ∀ c : Γ, v (1 ⊗ₜ c) = algebraMap Γ ΓK c := fun c => by
    show algebraMap A₁ K 1 ⊗ₜ[A] c = _
    rw [map_one]
    rfl
  have hmem : ∀ t, f₀ t ∈ v.range := fun t => by
    have ht : t ∈ Algebra.adjoin Γ (G : Set T) := hG ▸ Algebra.mem_top
    induction ht using Algebra.adjoin_induction with
    | mem y hy =>
      rw [hS y]
      refine sum_mem fun p hp => ?_
      have hp' : p.1 ∈ A₁ := Algebra.subset_adjoin
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_image_of_mem _ hp⟩))
      exact ⟨(⟨p.1, hp'⟩ : A₁) ⊗ₜ p.2, rfl⟩
    | algebraMap c => exact ⟨1 ⊗ₜ c, (hΓ c).trans (f₀.commutes c).symm⟩
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  let e := RingEquiv.ofBijective v.toRingHom.rangeRestrict
    ⟨fun x y h => hv (congrArg Subtype.val h), v.toRingHom.rangeRestrict_surjective⟩
  refine ⟨A₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (Subalgebra.fg_iff_finiteType A₁).1 ⟨W, rfl⟩, fun a b h => hKinj (congrArg Subtype.val h),
    Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom A A₁ K) Subtype.val_injective,
    e.symm.toRingHom.comp (f₀.toRingHom.codRestrict v.toRingHom.range hmem), fun c => hv ?_⟩
  refine (congrArg Subtype.val (e.apply_symm_apply _)).trans ?_
  exact (f₀.commutes c).trans (hΓ c).symm

end LanglandsTheory
