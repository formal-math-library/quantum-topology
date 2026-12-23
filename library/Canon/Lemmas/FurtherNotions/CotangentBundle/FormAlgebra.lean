import Canon.Lemmas.RingTheory.SymmetricAlgebraBaseChange
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Etale.Kaehler

/-!
# The symmetric algebra of the one-forms

The symmetric algebra is functorial in the module and the ring. For a commutative algebra `A` the
symmetric algebra of the Kähler differentials over `A`, whose spectrum is the tangent bundle of
`Spec A`, localises with `A`. A derivation of `A` gives a map from it to `A`, a section of the
tangent bundle.

## Main definitions

* `FurtherNotions.CotangentBundle.mapSymmetric`: the map of symmetric algebras of a map of modules.
* `FurtherNotions.CotangentBundle.mapForms`: the case of one-forms.
* `FurtherNotions.CotangentBundle.fieldValue`: the values of functions and one-forms along a derivation.
-/

universe u

noncomputable section

namespace FurtherNotions.CotangentBundle

open AlgebraicGeometry CategoryTheory KaehlerDifferential

section Map

variable {A B C M N P : Type*} [CommRing A] [CommRing B] [CommRing C] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N] [AddCommGroup P] [Module C P]

/-- The map of symmetric algebras of a map of modules along a map of rings. -/
def mapSymmetric {φ : A →+* B} (f : M →ₛₗ[φ] N) : SymmetricAlgebra A M →+* SymmetricAlgebra B N :=
  letI := ((algebraMap B (SymmetricAlgebra B N)).comp φ).toAlgebra
  (SymmetricAlgebra.lift (R := A)
    { toFun := fun m => SymmetricAlgebra.ι B N (f m)
      map_add' := fun m n => by rw [map_add, map_add]
      map_smul' := fun a m => by
        rw [f.map_smulₛₗ, map_smul, Algebra.smul_def, Algebra.smul_def]
        rfl }).toRingHom

theorem mapSymmetric_algebraMap {φ : A →+* B} (f : M →ₛₗ[φ] N) (a : A) :
    mapSymmetric f (algebraMap A _ a) = algebraMap B _ (φ a) :=
  letI := ((algebraMap B (SymmetricAlgebra B N)).comp φ).toAlgebra
  AlgHom.commutes (SymmetricAlgebra.lift _ : SymmetricAlgebra A M →ₐ[A] SymmetricAlgebra B N) a

theorem mapSymmetric_ι {φ : A →+* B} (f : M →ₛₗ[φ] N) (m : M) :
    mapSymmetric f (SymmetricAlgebra.ι A M m) = SymmetricAlgebra.ι B N (f m) :=
  letI := ((algebraMap B (SymmetricAlgebra B N)).comp φ).toAlgebra
  SymmetricAlgebra.lift_ι_apply (A := SymmetricAlgebra B N) _ m

theorem ringHom_ext_symmetric {R : Type*} [CommRing R] {f g : SymmetricAlgebra A M →+* R}
    (h : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (h' : ∀ m, f (SymmetricAlgebra.ι A M m) = g (SymmetricAlgebra.ι A M m)) : f = g := by
  let := (f.comp (algebraMap A _)).toAlgebra
  let f' : SymmetricAlgebra A M →ₐ[A] R := { f with commutes' := fun _ => rfl }
  let g' : SymmetricAlgebra A M →ₐ[A] R := { g with commutes' := fun a => (h a).symm }
  have : f' = g' := SymmetricAlgebra.algHom_ext (LinearMap.ext h')
  exact congrArg (fun l : SymmetricAlgebra A M →ₐ[A] R => l.toRingHom) this

theorem mapSymmetric_eq_id {φ : A →+* A} {f : M →ₛₗ[φ] M} (h : ∀ a, φ a = a) (h' : ∀ m, f m = m) :
    mapSymmetric f = RingHom.id _ :=
  ringHom_ext_symmetric (fun a => (mapSymmetric_algebraMap f a).trans (congrArg _ (h a)))
    (fun m => (mapSymmetric_ι f m).trans (congrArg _ (h' m)))

theorem mapSymmetric_comp_eq {φ : A →+* B} {ψ : B →+* C} {χ : A →+* C} {f : M →ₛₗ[φ] N}
    {g : N →ₛₗ[ψ] P} {l : M →ₛₗ[χ] P} (h : ∀ a, ψ (φ a) = χ a) (h' : ∀ m, g (f m) = l m) :
    (mapSymmetric g).comp (mapSymmetric f) = mapSymmetric l :=
  ringHom_ext_symmetric
    (fun a => by
      rw [RingHom.comp_apply, mapSymmetric_algebraMap, mapSymmetric_algebraMap,
        mapSymmetric_algebraMap, h])
    (fun m => by rw [RingHom.comp_apply, mapSymmetric_ι, mapSymmetric_ι, mapSymmetric_ι, h'])

end Map

section Forms

variable {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A]
  [Algebra k B] [Algebra k C]

/-- The map of symmetric algebras of the one-forms along a map of algebras. -/
def mapForms (φ : A →ₐ[k] B) : SymmetricAlgebra A Ω[A⁄k] →+* SymmetricAlgebra B Ω[B⁄k] :=
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  mapSymmetric (φ := φ.toRingHom)
    { KaehlerDifferential.map k k A B with
      map_smul' := fun a ω => (KaehlerDifferential.map k k A B).map_smul a ω }

theorem mapForms_algebraMap (φ : A →ₐ[k] B) (a : A) :
    mapForms φ (algebraMap A _ a) = algebraMap B _ (φ a) :=
  mapSymmetric_algebraMap _ a

theorem mapForms_D (φ : A →ₐ[k] B) (a : A) :
    mapForms φ (SymmetricAlgebra.ι A _ (D k A a)) = SymmetricAlgebra.ι B _ (D k B (φ a)) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  exact (mapSymmetric_ι _ _).trans (congrArg (SymmetricAlgebra.ι B _)
    (KaehlerDifferential.map_D k k A B a))

theorem ringHom_ext_forms {R : Type*} [CommRing R] {f g : SymmetricAlgebra A Ω[A⁄k] →+* R}
    (h : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (h' : ∀ a, f (SymmetricAlgebra.ι A _ (D k A a)) = g (SymmetricAlgebra.ι A _ (D k A a))) :
    f = g := by
  refine ringHom_ext_symmetric h fun ω => ?_
  induction KaehlerDifferential.span_range_derivation k A ▸ Submodule.mem_top (x := ω)
    using Submodule.span_induction with
  | mem ω hω => obtain ⟨a, rfl⟩ := hω; exact h' a
  | zero => rw [map_zero, map_zero, map_zero]
  | add ω η _ _ hω hη => rw [map_add, map_add, map_add, hω, hη]
  | smul a ω _ hω => rw [map_smul, Algebra.smul_def, map_mul, map_mul, h, hω]

theorem mapForms_id : mapForms (AlgHom.id k A) = RingHom.id _ :=
  ringHom_ext_forms (mapForms_algebraMap _) (mapForms_D _)

theorem mapForms_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) :
    (mapForms ψ).comp (mapForms φ) = mapForms (ψ.comp φ) :=
  ringHom_ext_forms
    (fun a => by
      rw [RingHom.comp_apply, mapForms_algebraMap, mapForms_algebraMap, mapForms_algebraMap]
      rfl)
    (fun a => by
      rw [RingHom.comp_apply, mapForms_D, mapForms_D, mapForms_D]
      rfl)

/-- The symmetric algebra of the one-forms localises with the algebra. -/
theorem isLocalization_mapForms (φ : A →ₐ[k] B) (f : A)
    (h : letI := φ.toRingHom.toAlgebra; IsLocalization.Away f B) :
    letI := (mapForms φ).toAlgebra
    IsLocalization.Away (algebraMap A (SymmetricAlgebra A Ω[A⁄k]) f)
      (SymmetricAlgebra B Ω[B⁄k]) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have : IsLocalization (.powers f) B := h
  let := (mapForms φ).toAlgebra
  have : IsScalarTower A (SymmetricAlgebra A Ω[A⁄k]) (SymmetricAlgebra B Ω[B⁄k]) :=
    .of_algebraMap_eq fun a => (mapForms_algebraMap φ a).symm
  have hM : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    (isLocalizedModule_iff_isBaseChange (.powers f) B _).1 inferInstance
  have hS := IsSymmetricAlgebra.isBaseChange hM (f := SymmetricAlgebra.ι B Ω[B⁄k])
    (SymmetricAlgebra.isSymmetricAlgebra_ι ..)
  have hL := (isLocalizedModule_iff_isBaseChange (.powers f) B _).2 hS
  have := isLocalizedModule_iff_isLocalization.1 hL
  rwa [Algebra.algebraMapSubmonoid_powers] at this

/-- The values of functions and one-forms along a derivation. -/
def fieldValue (θ : Derivation k A A) : SymmetricAlgebra A Ω[A⁄k] →+* A :=
  (SymmetricAlgebra.lift θ.liftKaehlerDifferential).toRingHom

theorem fieldValue_algebraMap (θ : Derivation k A A) (a : A) :
    fieldValue θ (algebraMap A _ a) = a :=
  AlgHom.commutes _ a

/-- A derivation gives a section of the tangent bundle. -/
theorem specMap_fieldValue (θ : Derivation k A A) :
    Spec.map (CommRingCat.ofHom (fieldValue θ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (SymmetricAlgebra A Ω[A⁄k]))) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fieldValue_algebraMap θ)))

theorem fieldValue_D (θ : Derivation k A A) (a : A) :
    fieldValue θ (SymmetricAlgebra.ι A _ (D k A a)) = θ a :=
  (SymmetricAlgebra.lift_ι_apply _ _).trans (θ.liftKaehlerDifferential_comp_D a)

theorem fieldValue_comp_mapForms {φ : A →ₐ[k] B} {θ : Derivation k A A} {δ : Derivation k B B}
    (h : ∀ a, δ (φ a) = φ (θ a)) :
    (fieldValue δ).comp (mapForms φ) = (φ : A →+* B).comp (fieldValue θ) :=
  ringHom_ext_forms
    (fun a => by
      rw [RingHom.comp_apply, mapForms_algebraMap, fieldValue_algebraMap, RingHom.comp_apply,
        fieldValue_algebraMap]
      rfl)
    (fun a => by
      rw [RingHom.comp_apply, mapForms_D, fieldValue_D, RingHom.comp_apply, fieldValue_D, h]
      rfl)

/-- A derivation extends to a localisation. -/
theorem exists_derivation_extends (φ : A →ₐ[k] B) (f : A)
    (h : letI := φ.toRingHom.toAlgebra; IsLocalization.Away f B) (θ : Derivation k A A) :
    ∃ δ : Derivation k B B, ∀ a, δ (φ a) = φ (θ a) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have : IsLocalization (.powers f) B := h
  have hM : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    (isLocalizedModule_iff_isBaseChange (.powers f) B _).1 inferInstance
  refine ⟨(hM.lift (Algebra.linearMap A B ∘ₗ θ.liftKaehlerDifferential)).compDer (D k B),
    fun a => ?_⟩
  refine (congrArg _ (KaehlerDifferential.map_D k k A B a).symm).trans ((hM.lift_eq _ _).trans ?_)
  exact congrArg φ (θ.liftKaehlerDifferential_comp_D a)

end Forms

end FurtherNotions.CotangentBundle

end
