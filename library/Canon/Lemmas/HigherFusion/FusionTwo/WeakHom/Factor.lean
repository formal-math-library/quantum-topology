import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Transport
import Canon.Lemmas.FurtherNotions.DeloopingExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Uniqueness

/-!
# Monoidal 2-functors out of the standard resolution

A linear monoidal 2-functor out of the standard resolution of a multifusion 2-category factors
through its equivalence with the 2-category, up to a monoidal transformation whose components are
equivalences.

## Main definitions

* `HigherFusion.LinearGrayCat.counitHom`: the equivalence, as a monoidal 2-functor.

## Main results

* `HigherFusion.exists_monoidal_factor`: monoidal 2-functors factor through equivalences that are
  surjective on objects.
* `HigherFusion.LinearGrayCat.isLinear_monoidalBicategory`: linear Gray monoids are linear monoidal
  2-categories.
* `HigherFusion.LinearGrayCat.IsMultifusion.exists_factor`: the factorisation.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Bicategory Limits FurtherProofs.EmergentFermions
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

section Plain

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {k : Type w} [Field k]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- A linear 2-functor factors through an equivalence by an additive one. -/
theorem IsLinearBiequivalence.exists_factor [LocallyLinear k M] {P : A ⥤ᵖ M}
    (hP : IsLinearBiequivalence k P) (K : A ⥤ᵖ D) [hK : K.IsLinear k] :
    ∃ (G : M ⥤ᵖ D) (τ : K ⟶ P.comp G), (∀ a b : M, (G.mapFunctor a b).Additive) ∧
      ∀ a, Bicategory.IsEquivalence (τ.app a) := by
  obtain ⟨Q, ⟨e, e', ⟨i⟩, ⟨j⟩⟩, ⟨u, u', ⟨i'⟩, ⟨j'⟩⟩⟩ := hP.isEquivalence
  have hQ : (Q.comp P).IsLinear k := ((isLinearBiequivalence_refl k).of_strongTrans e' fun a =>
    ⟨e.app a, ⟨⟨j.inv.as.app a, j.hom.as.app a, congrArg (fun m => m.as.app a) j.inv_hom_id,
      congrArg (fun m => m.as.app a) j.hom_inv_id⟩⟩,
      ⟨⟨i.inv.as.app a, i.hom.as.app a, congrArg (fun m => m.as.app a) i.inv_hom_id,
      congrArg (fun m => m.as.app a) i.hom_inv_id⟩⟩⟩).isLinear
  refine ⟨Q.comp K, eqToHom (Pseudofunctor.id_comp K).symm ≫
    Pseudofunctor.StrongTrans.postWhisker u K ≫ eqToHom (Pseudofunctor.comp_assoc P Q K),
    fun a b => ⟨fun {f g x y} => ?_⟩, fun a => ?_⟩
  · have := hP.isEquivalence.isBiequivalence.2 (Q.obj a) (Q.obj b)
    have h₁ : P.map₂ (Q.map₂ (x + y)) = P.map₂ (Q.map₂ x) + P.map₂ (Q.map₂ y) :=
      (hQ.additive a b).map_add
    have h₂ : P.map₂ (Q.map₂ x + Q.map₂ y) = P.map₂ (Q.map₂ x) + P.map₂ (Q.map₂ y) :=
      (hP.isLinear.additive _ _).map_add
    have h₃ : Q.map₂ (x + y) = Q.map₂ x + Q.map₂ y :=
      (P.mapFunctor _ _).map_injective (h₁.trans h₂.symm)
    exact (congrArg K.map₂ h₃).trans (hK.additive _ _).map_add
  · refine (FurtherNotions.isEquivalence_eqToHom_app _ a).comp (IsEquivalence.comp ?_
      (FurtherNotions.isEquivalence_eqToHom_app _ a))
    exact SymBicatGeneral.isEquivalence_pseudofunctor_map K ⟨u'.app a,
      ⟨⟨i'.hom.as.app a, i'.inv.as.app a, congrArg (fun m => m.as.app a) i'.hom_inv_id,
        congrArg (fun m => m.as.app a) i'.inv_hom_id⟩⟩,
      ⟨⟨j'.hom.as.app a, j'.inv.as.app a, congrArg (fun m => m.as.app a) j'.hom_inv_id,
        congrArg (fun m => m.as.app a) j'.inv_hom_id⟩⟩⟩

/-- **Monoidal 2-functors factor through surjective equivalences**, up to a monoidal transformation
with equivalences as components. -/
theorem exists_monoidal_factor {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
    {MD : MonoidalBicategory D} (hMM : MM.IsLinear k) (hMD : MD.IsLinear k)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    {P : MonoidalHomomorphism MA MM} (hP : IsLinearBiequivalence k P.toPseudofunctor)
    (hP' : Function.Surjective P.obj) (K : MonoidalHomomorphism MA MD)
    [K.toPseudofunctor.IsLinear k] :
    ∃ (L : MonoidalHomomorphism MM MD) (θ : MonoidalTransformation K
      (FurtherNotions.compHomomorphism P L)), ∀ a, Bicategory.IsEquivalence (θ.app a) := by
  have := hMM.toLocallyLinear
  obtain ⟨G, τ, hG, hτ⟩ := hP.exists_factor K.toPseudofunctor
  have := hP.isEquivalence.isBiequivalence.2
  obtain ⟨L, rfl, θ, rfl⟩ := exists_monoidalTransformation_of_dense (k := k) P K G τ hτ
    (fun X => by
      obtain ⟨a, rfl⟩ := hP' X
      exact ⟨⟨Unit, fun _ => a, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => (λ_ _).inv,
        fun _ => (λ_ _).hom⟩, (Fintype.sum_unique _).trans (Iso.inv_hom_id _)⟩)
    (fun {a b} x => ⟨(P.toPseudofunctor.mapFunctor a b).objPreimage x,
      ⟨Retract.ofIso ((P.toPseudofunctor.mapFunctor a b).objObjPreimageIso x).symm⟩⟩)
    (isMultiplicative_of_localEquivalence P K G τ) hMM hMD hD
  exact ⟨L, θ, hτ⟩

end Plain

namespace LinearGrayCat

variable {k : Type w} [Field k]

/-- The 2-category of endomorphisms of an object is a linear monoidal 2-category. -/
theorem isLinear_monoidalBicategory {ι : Type} (C : LinearGrayCat.{w, u} k ι) (i : ι) :
    (C.monoidalBicategory i).IsLinear k where
  map₂_add_smul_right {a b a' b' f g f' g'} η θ θ' c := by
    have := ((C.left b).linear a' b').1
    have := ((C.left b).linear a' b').2
    have h : ((C.left b).map a' b').map (θ + c • θ') =
        ((C.left b).map a' b').map θ + c • ((C.left b).map a' b').map θ' := by
      rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_smul]
    change ((C.right a').map a b).map η ▷ ((C.left b).map a' b').obj f' ≫
      ((C.right a').map a b).obj g ◁ ((C.left b).map a' b').map (θ + c • θ') = _
    rw [h, LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
      Preadditive.comp_add, Linear.comp_smul]
    rfl
  map₂_add_smul_left {a b a' b' f g f' g'} η η' θ c := by
    have := ((C.right a').linear a b).1
    have := ((C.right a').linear a b).2
    have h : ((C.right a').map a b).map (η + c • η') =
        ((C.right a').map a b).map η + c • ((C.right a').map a b).map η' := by
      rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_smul]
    change ((C.right a').map a b).map (η + c • η') ▷ ((C.left b).map a' b').obj f' ≫
      ((C.right a').map a b).obj g ◁ ((C.left b).map a' b').map θ = _
    rw [h, LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
      Preadditive.add_comp, Linear.smul_comp]
    rfl

variable (C : LinearGrayCat.{w, u} k (Fin 1))

/-- The equivalence from the standard resolution, as a monoidal 2-functor. -/
abbrev counitHom : MonoidalHomomorphism (C.resolution.left.monoidalBicategory 0)
    (C.monoidalBicategory 0) :=
  (Functor.strictTensorHom 0 C.counit).monoidalHomomorphism

/-- It is an equivalence of linear 2-categories. -/
theorem isLinearBiequivalence_counitHom :
    IsLinearBiequivalence k C.counitHom.toPseudofunctor :=
  LinearTwoFun.IsEquivalence.isLinearBiequivalence _ (C.resolution.prop 0 0)

/-- It is surjective on objects. -/
theorem surjective_counitHom : Function.Surjective C.counitHom.obj :=
  fun a => ⟨of a, rfl⟩

variable {C} {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- **Monoidal 2-functors out of the standard resolution** to a multifusion 2-category factor
through its equivalence, up to a monoidal transformation with equivalences as components. -/
theorem IsMultifusion.exists_factor (hD : D.IsMultifusion)
    (K : MonoidalHomomorphism (C.resolution.left.monoidalBicategory 0) (D.monoidalBicategory 0))
    [K.toPseudofunctor.IsLinear k] :
    ∃ (L : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0))
      (θ : MonoidalTransformation K (FurtherNotions.compHomomorphism C.counitHom L)),
      ∀ a, Bicategory.IsEquivalence (θ.app a) :=
  have h (a b) := (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1
  have := fun a b => (h a b).toHasFiniteBiproducts
  exists_monoidal_factor (C.isLinear_monoidalBicategory 0) (D.isLinear_monoidalBicategory 0)
    (fun a b => (h a b).toIsIdempotentComplete) C.isLinearBiequivalence_counitHom
    C.surjective_counitHom K

end LinearGrayCat

end HigherFusion
