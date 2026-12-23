import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.TorsionFreeCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.VanishingObjects
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LaterMembers

/-!
# Weil systems of modules over the quotients by the powers of a number

Let `c` be a number. The Weil systems whose `m`-th member `c ^ m` kills are the objects on which a
transformation vanishes: it goes from the system with the same members, where the transition maps
are multiplied by `c`, to the given system. So they form an abelian category with enough injective
objects. If `c` is not a zero divisor in the ring of coefficients, then every Weil system is a
quotient of one on which the transformation is injective.

## Main definitions

* `FurtherNotions.WebsterWilliamson.scaledSystem S F R c`: the system with the multiples of the
  transition maps.
* `FurtherNotions.WebsterWilliamson.scaledSystemMap S F R c`: the transformation.

## Main results

* `FurtherNotions.WebsterWilliamson.enoughInjectives_of_smul`: the injective objects.
* `FurtherNotions.WebsterWilliamson.exists_epi_mono_app`: the covers.
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {A : Type*} [Category* A] [Preadditive A] (c : ℕ)

/-- The projective system with the same objects, where the transition maps are multiplied by `c`. -/
def scale (H : ℕᵒᵖ ⥤ A) : ℕᵒᵖ ⥤ A where
  obj := H.obj
  map {i j} f := c ^ (i.unop - j.unop) • H.map f
  map_comp f g := by
    have h₁ := leOfHom f.unop
    have h₂ := leOfHom g.unop
    rw [Functor.map_comp, Preadditive.nsmul_comp, Preadditive.comp_nsmul, smul_smul, ← pow_add]
    congr 2
    lia

variable (Φ : A ⥤ A) [Φ.Additive]

/-- The map of the scaled systems that a map of systems gives. -/
def scaleMap {H H' : ℕᵒᵖ ⥤ A} (φ : H ⋙ Φ ⟶ H') : scale c H ⋙ Φ ⟶ scale c H' where
  app := φ.app
  naturality i j f := by
    have h : Φ.map (H.map f) ≫ φ.app j = φ.app i ≫ H'.map f := φ.naturality f
    change Φ.map (c ^ _ • H.map f) ≫ φ.app j = φ.app i ≫ (c ^ _ • H'.map f)
    rw [Φ.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, h]

theorem map_nsmul_id_comp {X : A} (s : Φ.obj X ⟶ X) (n : ℕ) :
    Φ.map (n • 𝟙 X) ≫ s = s ≫ (n • 𝟙 X) := by
  rw [Φ.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Φ.map_id, Category.id_comp,
    Category.comp_id]

variable {c} in
theorem mono_pow_smul {X : A} (h : Mono (c • 𝟙 X)) (m : ℕ) : Mono (c ^ m • 𝟙 X) := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul]
    infer_instance
  | succ m ih =>
    rw [pow_succ, ← smul_smul, ← Category.id_comp (c • 𝟙 X), ← Preadditive.nsmul_comp]
    infer_instance

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (c : ℕ)

instance (σ : F ≃ₐ[k] F) : ((LisseEtale.conj σ).sheafPushforwardContinuous (ModuleCat.{0} R)
    (lisseEtaleTopology S F) (lisseEtaleTopology S F)).Additive where

/-- The Weil system with the same members, where the transition maps are multiplied by `c`. -/
def scaledSystem : WeilSystem S F R ⥤ WeilSystem S F R where
  obj V := ⟨⟨scale c V.obj.a, scaleMap c _ V.obj.str⟩,
    have : IsIso V.obj.str := V.property
    have (m : ℕᵒᵖ) : IsIso ((scaleMap c _ V.obj.str).app m) :=
      inferInstanceAs (IsIso (V.obj.str.app m))
    NatIso.isIso_of_isIso_app (scaleMap c _ V.obj.str)⟩
  map f := ObjectProperty.homMk
    ⟨scaleMap c (𝟭 _) f.hom.f, NatTrans.ext (funext fun m ↦ congr(($(f.hom.h)).app m))⟩

instance : (scaledSystem S F R c).Additive where

/-- The powers of `c`, as a map from the scaled system to the given one. -/
def scaledSystemMap : scaledSystem S F R c ⟶ 𝟭 _ where
  app V := ObjectProperty.homMk
    { f :=
        { app m := c ^ m.unop • 𝟙 (V.obj.a.obj m)
          naturality i j f := by
            change (c ^ (i.unop - j.unop) • V.obj.a.map f) ≫ (c ^ j.unop • 𝟙 (V.obj.a.obj j)) =
              (c ^ i.unop • 𝟙 (V.obj.a.obj i)) ≫ V.obj.a.map f
            rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
              Category.comp_id, Category.id_comp, smul_smul, ← pow_add,
              Nat.sub_add_cancel (leOfHom f.unop)] }
      h := NatTrans.ext (funext fun m ↦ map_nsmul_id_comp
        ((LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k
          F).symm).sheafPushforwardContinuous (ModuleCat.{0} R) (lisseEtaleTopology S F)
            (lisseEtaleTopology S F)) (V.obj.str.app m) _) }
  naturality V W f := ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (NatTrans.ext
    (funext fun m ↦ by
      change f.hom.f.app m ≫ (c ^ m.unop • 𝟙 (W.obj.a.obj m)) =
        (c ^ m.unop • 𝟙 (V.obj.a.obj m)) ≫ f.hom.f.app m
      rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.comp_id, Category.id_comp])))

variable {S F R c}

theorem scaledSystemMap_app_eq_zero_iff {V : WeilSystem S F R} :
    (scaledSystemMap S F R c).app V = 0 ↔ ∀ m : ℕ, c ^ m • 𝟙 (V.obj.a.obj (op m)) = 0 :=
  ⟨fun h m ↦ congr(($h).hom.f.app (op m)), fun h ↦ ObjectProperty.hom_ext _
    (Endofunctor.Algebra.ext (NatTrans.ext (funext fun m ↦ h m.unop)))⟩

instance : IsGrothendieckAbelian.{0} (WeilSystem S F R) :=
  .of_equivalence (toSystem S F R).asEquivalence

section

variable (J : Type*) [Category* J]

instance (m : ℕᵒᵖ) : PreservesColimitsOfShape J (forgetSystem S F R ⋙ (evaluation _ _).obj m) :=
  have : PreservesColimitsOfShape J
      (toSystem S F R ⋙ forgetSystem S F R ⋙ (evaluation _ _).obj m) :=
    preservesColimitsOfShape_of_natIso (toSystemEvaluation S F R m).symm
  preservesColimitsOfShape_of_natIso (F := (toSystem S F R).inv ⋙ toSystem S F R ⋙
    forgetSystem S F R ⋙ (evaluation _ _).obj m) ((toSystem S F R).asEquivalence.invFunIdAssoc _)

instance : PreservesColimitsOfShape J (forgetSystem S F R) :=
  preservesColimitsOfShape_of_evaluation _ _ fun _ ↦ inferInstance

instance [HasColimitsOfShape J (WeilSystem S F R)] :
    PreservesColimitsOfShape J (scaledSystem S F R c) :=
  have : PreservesColimitsOfShape J (scaledSystem S F R c ⋙ forgetSystem S F R) :=
    preservesColimitsOfShape_of_evaluation _ _ fun m ↦ inferInstanceAs
      (PreservesColimitsOfShape J (forgetSystem S F R ⋙ (evaluation _ _).obj m))
  have : ReflectsColimitsOfShape J (forgetSystem S F R) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  preservesColimitsOfShape_of_reflects_of_preserves _ (forgetSystem S F R)

end

instance : PreservesFiniteColimits (scaledSystem S F R c) where
  preservesFiniteColimits _ _ _ := inferInstance

instance : PreservesFiniteLimits (scaledSystem S F R c) where
  preservesFiniteLimits J _ _ :=
    have : PreservesLimitsOfShape J (scaledSystem S F R c ⋙ forgetSystem S F R) :=
      preservesLimitsOfShape_of_evaluation _ _ fun m ↦ inferInstanceAs
        (PreservesLimitsOfShape J (forgetSystem S F R ⋙ (evaluation _ _).obj m))
    have : ReflectsLimitsOfShape J (forgetSystem S F R) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ (forgetSystem S F R)

section

variable {P : ObjectProperty (WeilSystem S F R)}
  (hP : ∀ V, P V ↔ ∀ m : ℕ, c ^ m • 𝟙 (V.obj.a.obj (op m)) = 0)
include hP

theorem isClosedUnderSubobjects_of_smul : P.IsClosedUnderSubobjects :=
  isClosedUnderSubobjects_of_app fun V ↦ (hP V).trans scaledSystemMap_app_eq_zero_iff.symm

theorem isClosedUnderQuotients_of_smul : P.IsClosedUnderQuotients :=
  isClosedUnderQuotients_of_app fun V ↦ (hP V).trans scaledSystemMap_app_eq_zero_iff.symm

theorem isClosedUnderLimitsOfShape_of_smul (J : Type*) [Category* J] :
    P.IsClosedUnderLimitsOfShape J :=
  isClosedUnderLimitsOfShape_of_app
    (fun V ↦ (hP V).trans scaledSystemMap_app_eq_zero_iff.symm) J

/-- The Weil systems whose `m`-th member `c ^ m` kills have enough injective objects. -/
theorem enoughInjectives_of_smul [P.IsClosedUnderSubobjects] [P.ContainsZero] :
    EnoughInjectives P.FullSubcategory :=
  have := isClosedUnderQuotients_of_smul hP
  have (J : Type) : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderColimitsOfShape_of_app
      (fun V ↦ (hP V).trans scaledSystemMap_app_eq_zero_iff.symm) _
  enoughInjectives_fullSubcategory

end

/-- If `c` is injective on a Weil system, then so are its powers. -/
theorem mono_scaledSystemMap_app {V : WeilSystem S F R} (h : Mono (c • 𝟙 V)) :
    Mono ((scaledSystemMap S F R c).app V) := by
  have (m : ℕᵒᵖ) :
      Mono (((forgetSystem S F R).map ((scaledSystemMap S F R c).app V)).app m) := by
    have := mono_pow_smul h m.unop
    exact inferInstanceAs (Mono ((forgetSystem S F R ⋙ (evaluation _ _).obj m).map
      (c ^ m.unop • 𝟙 V)))
  exact (forgetSystem S F R).mono_of_mono_map (NatTrans.mono_of_mono_app _)

/-- If `c` is not a zero divisor in `R`, then every Weil system is a quotient of one on which `c` is
injective. -/
theorem exists_epi_mono_smul_id (hc : ∀ x : R, c • x = 0 → x = 0) (V : WeilSystem S F R) :
    ∃ (P : WeilSystem S F R) (p : P ⟶ V), Epi p ∧ Mono (c • 𝟙 P) := by
  obtain ⟨P, p, hp, hP⟩ := exists_epi_mono_smul hc ((toSystem S F R).objPreimage V)
  refine ⟨(toSystem S F R).obj P,
    (toSystem S F R).map p ≫ ((toSystem S F R).objObjPreimageIso V).hom, inferInstance, ?_⟩
  rw [← (toSystem S F R).map_id, ← Functor.map_nsmul]
  infer_instance

/-- If `c` is not a zero divisor in `R`, then every Weil system is a quotient of one on which the
powers of `c` are injective. -/
theorem exists_epi_mono_app (hc : ∀ x : R, c • x = 0 → x = 0) (V : WeilSystem S F R) :
    ∃ (P : WeilSystem S F R) (p : P ⟶ V), Epi p ∧ Mono ((scaledSystemMap S F R c).app P) :=
  (exists_epi_mono_smul_id hc V).imp fun _ ↦ .imp fun _ ↦ .imp_right mono_scaledSystemMap_app

end FurtherNotions.WebsterWilliamson
