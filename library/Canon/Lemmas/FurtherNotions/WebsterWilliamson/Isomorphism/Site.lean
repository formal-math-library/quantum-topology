import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.System
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Equivalence
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# The sites of equivalent quotient stacks

An equivalence of quotient stacks induces an equivalence of the lisse-étale sites, and equivalences
of the open substacks that correspond to each other.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsIsomorphism φ`: the map `φ` is bijective on groups and spaces.
* `FurtherNotions.WebsterWilliamson.openPreimage`, `FurtherNotions.WebsterWilliamson.openMap`: the open
  substacks.
-/

open CategoryTheory WebsterWilliamson QuotientStack LisseEtale

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Map

variable {k : Type} [CommRing k] {S T : QuotientStack k}

/-- A map of quotient stacks is an isomorphism, if it is bijective on the points of the groups and
of the spaces. -/
def IsIsomorphism (φ : Map S T) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Bijective (φ.onGroup A) ∧ Function.Bijective (φ.onPoints (A := A))

variable {φ : Map S T}

/-- An isomorphism of quotient stacks is an equivalence of the groupoids of points. -/
theorem IsIsomorphism.isEquivalence (hφ : IsIsomorphism φ) : φ.IsEquivalence := fun A _ _ ↦ by
  refine ⟨fun x y h hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := (hφ A).1.2 h
    exact ⟨g, ⟨(hφ A).2.1 ((φ.onPoints_smul g x).trans hxy), rfl⟩, fun g' h ↦ (hφ A).1.1 h.2⟩
  · obtain ⟨x, rfl⟩ := (hφ A).2.2 y
    exact ⟨x, 1, one_smul _ _⟩

/-- The inverse of an isomorphism of quotient stacks. -/
def inverseMap (hφ : IsIsomorphism φ) : Map T S where
  onGroup A := (MulEquiv.ofBijective _ (hφ A).1).symm.toMonoidHom
  onPoints {A} := (Equiv.ofBijective _ (hφ A).2).symm
  onGroup_mapGroup {A B} _ _ _ _ f g := (hφ B).1.1 <| by
    refine ((MulEquiv.ofBijective _ (hφ B).1).apply_symm_apply _).trans ?_
    rw [φ.onGroup_mapGroup]
    exact congrArg _ ((MulEquiv.ofBijective _ (hφ A).1).apply_symm_apply g).symm
  onPoints_mapPoint {A B} _ _ _ _ f x := (hφ B).2.1 <| by
    refine ((Equiv.ofBijective _ (hφ B).2).apply_symm_apply _).trans ?_
    rw [φ.onPoints_mapPoint]
    exact congrArg _ ((Equiv.ofBijective _ (hφ A).2).apply_symm_apply x).symm
  onPoints_smul {A} _ _ g x := (hφ A).2.1 <| by
    refine ((Equiv.ofBijective _ (hφ A).2).apply_symm_apply _).trans ?_
    rw [φ.onPoints_smul]
    exact congrArg₂ _ ((MulEquiv.ofBijective _ (hφ A).1).apply_symm_apply g).symm
      ((Equiv.ofBijective _ (hφ A).2).apply_symm_apply x).symm

/-- The inverse of an isomorphism is an isomorphism. -/
theorem isIsomorphism_inverseMap (hφ : IsIsomorphism φ) : IsIsomorphism (inverseMap hφ) :=
  fun A _ _ ↦ ⟨(MulEquiv.ofBijective _ (hφ A).1).symm.bijective,
    (Equiv.ofBijective _ (hφ A).2).symm.bijective⟩

instance (hφ : IsIsomorphism φ) : Fact (inverseMap hφ).IsEquivalence :=
  ⟨(isIsomorphism_inverseMap hφ).isEquivalence⟩

/-- The open substacks of the source that correspond to those of the target. -/
def openPreimage (φ : Map S T) (U : OpenPart T) : OpenPart S :=
  ⟨fun A _ _ ↦ ⟨{x | φ.onPoints x ∈ U.1 A}, fun g x h ↦ by
    change φ.onPoints (g • x) ∈ U.1 A
    rw [φ.onPoints_smul]
    exact (U.1 A).smul_mem _ h⟩, fun A _ _ x ↦ by
      obtain ⟨I, hI⟩ := U.2 A (φ.onPoints x)
      refine ⟨I, fun B _ _ f ↦ ?_⟩
      rw [← hI, ← φ.onPoints_mapPoint]
      rfl⟩

/-- The map of the open substacks that correspond to each other. -/
def openMap (φ : Map S T) (U : OpenPart T) :
    Map (Weil.openSubstack (openPreimage φ U)) (Weil.openSubstack U) where
  onGroup A := φ.onGroup A
  onPoints x := ⟨φ.onPoints x.1, x.2⟩
  onGroup_mapGroup f g := φ.onGroup_mapGroup f g
  onPoints_mapPoint f x := Subtype.ext (φ.onPoints_mapPoint f x.1)
  onPoints_smul g x := Subtype.ext (φ.onPoints_smul g x.1)

/-- The map of the corresponding open substacks is an equivalence if the map of the stacks is. -/
instance [hφ : Fact φ.IsEquivalence] (U : OpenPart T) : Fact (openMap φ U).IsEquivalence :=
  ⟨fun A _ _ ↦ ⟨fun x y h hxy ↦ (existsUnique_congr fun _ ↦ and_congr_left' Subtype.ext_iff).2
    ((hφ.out A).1 x.1 y.1 h congr(($hxy).1)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, h, rfl⟩ := (hφ.out A).2 y
      exact ⟨⟨x, ((U.1 A).smul_mem_iff' h).1 hy⟩, h, rfl⟩⟩⟩

end Map

variable {k : Type} [Field k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)

include hφ in
/-- The map of the corresponding open substacks is smooth if the map of the stacks is. -/
theorem _root_.WebsterWilliamson.QuotientStack.Map.IsSmooth.openMap (U : OpenPart T) :
    (openMap φ U).IsSmooth :=
  fun hx ↦ Weil.isSmooth_mk (hφ (Weil.isSmooth_val hx)) _

variable {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]

/-- A morphism of schemes is an isomorphism if the map of functions is bijective. -/
theorem isIso_of_bijective {p q : LisseEtale S F} (f : p ⟶ q) (h : Function.Bijective f.algHom) :
    IsIso f := by
  let e : q.ring ≃ₐ[k] p.ring := .ofBijective f.algHom h
  let a : p.ring →ₐ[k] q.ring := e.symm
  have h₁ : a.comp f.algHom = .id k _ := AlgHom.ext e.symm_apply_apply
  have h₂ : f.algHom.comp a = .id k _ := AlgHom.ext e.apply_symm_apply
  let g : q ⟶ p := .mk a
    (by rw [← f.comp_structureMap, ← AlgHom.comp_assoc, h₁, AlgHom.id_comp])
    (mapGroup a f.translation)⁻¹
    (by rw [inv_smul_eq_iff, ← mapPoint_smul, f.translation_smul, ← mapPoint_comp, h₁, mapPoint_id])
  refine ⟨g, Hom.ext h₂ ?_, Hom.ext h₁ (mul_inv_cancel (mapGroup a f.translation))⟩
  change mapGroup f.algHom (mapGroup a f.translation)⁻¹ * f.translation = 1
  rw [map_inv, ← mapGroup_comp, h₂, mapGroup_id, inv_mul_cancel]

/-- An étale morphism to the image of a scheme comes from an étale morphism to the scheme. -/
theorem exists_isEtale_lisseMap {p : LisseEtale S F} {q : LisseEtale T F}
    (b : q ⟶ (lisseMap F hφ).obj p) (hb : IsEtale b) :
    ∃ (p' : LisseEtale S F) (a : p' ⟶ p) (e : (lisseMap F hφ).obj p' ⟶ q), IsIso e ∧ IsEtale a ∧
      (lisseMap F hφ).map a = e ≫ b ∧ Set.range (PrimeSpectrum.comap b.algHom.toRingHom) ⊆
        Set.range (PrimeSpectrum.comap a.algHom.toRingHom) := by
  let b' : p.ring →ₐ[k] q.ring := b.algHom
  let t : T.Group q.ring := b.translation
  let : Algebra p.ring q.ring := b'.toRingHom.toAlgebra
  have : IsScalarTower k p.ring q.ring := .of_algebraMap_eq fun c ↦ (b'.commutes c).symm
  have : Algebra.Etale p.ring q.ring := hb
  let p' := p.ofEtale q.ring
  have h : t • q.point = φ.onPoints (mapPoint b' p.point) :=
    b.translation_smul.trans (φ.onPoints_mapPoint b' p.point).symm
  let e : (lisseMap F hφ).obj p' ⟶ q := .mk (p := (lisseMap F hφ).obj p') (AlgHom.id k q.ring)
    b.comp_structureMap.symm t⁻¹ ((inv_smul_eq_iff.2 h.symm).trans (mapPoint_id _).symm)
  refine ⟨p', p.ofEtaleMap q.ring, e, isIso_of_bijective e Function.bijective_id,
    isEtale_ofEtaleMap _ _, Hom.ext rfl ?_, subset_rfl⟩
  exact (map_one (φ.onGroup _)).trans ((congrArg (· * t⁻¹) (mapGroup_id t)).trans
    (mul_inv_cancel t)).symm

instance : (lisseMap F hφ).IsCocontinuous (lisseEtaleTopology S F) (lisseEtaleTopology T F) where
  cover_lift {p R} hR P := by
    obtain ⟨q, b, hb, hb', hP⟩ := hR P
    obtain ⟨p', a, e, -, ha, he, hab⟩ := exists_isEtale_lisseMap hφ b hb'
    exact ⟨p', a, show R ((lisseMap F hφ).map a) from he ▸ R.downward_closed hb e, ha, hab hP⟩

variable (F) [hφ' : Fact φ.IsEquivalence]

instance : (lisseMap F hφ).Faithful where
  map_injective {p q f g} h := Hom.ext congr(($h).algHom) <|
    ((hφ'.out p.ring).1 p.point (mapPoint f.algHom q.point) (φ.onGroup _ f.translation) (by
      rw [← φ.onPoints_smul, f.translation_smul])).unique ⟨f.translation_smul, rfl⟩
        ⟨g.translation_smul.trans (congrArg (mapPoint · q.point) congr(($h).algHom).symm),
          congr(($h).translation).symm⟩

instance : (lisseMap F hφ).Full where
  map_surjective {p q} f := by
    let a : q.ring →ₐ[k] p.ring := f.algHom
    obtain ⟨g, ⟨hg, hg'⟩, -⟩ := (hφ'.out p.ring).1 p.point (mapPoint a q.point) f.translation
      (f.translation_smul.trans (φ.onPoints_mapPoint ..).symm)
    exact ⟨.mk a f.comp_structureMap g hg, Hom.ext rfl hg'⟩

instance : (lisseMap F hφ).IsEquivalence where
  essSurj := ⟨fun q ↦ by
    obtain ⟨x, h, hx⟩ := (hφ'.out q.ring).2 q.point
    let p : LisseEtale S F := ⟨⟨q.ring, q.structureMap, x⟩, q.finiteType,
      (hφ'.out.isUniversal hx).isSmooth q.isSmooth⟩
    let f : (lisseMap F hφ).obj p ⟶ q :=
      .mk (AlgHom.id k q.ring) rfl h (hx.trans (mapPoint_id _).symm)
    have := isIso_of_bijective f Function.bijective_id
    exact ⟨p, ⟨asIso f⟩⟩⟩

instance : (lisseMap F hφ).IsDenseSubsite (lisseEtaleTopology S F) (lisseEtaleTopology T F) where
  functorPushforward_mem_iff {p R} := by
    refine ⟨fun h ↦ ?_, (coverPreserving_lisseMap hφ).cover_preserve⟩
    rw [← (Sieve.fullyFaithfulFunctorGaloisCoinsertion (lisseMap F hφ) p).u_l_eq R]
    exact (lisseMap F hφ).cover_lift (lisseEtaleTopology S F) (lisseEtaleTopology T F) h

instance (R : Type) [CommRing R] : (Weil.sheafInverseImage F hφ R).IsEquivalence := by
  let e := (lisseMap F hφ).asEquivalence.symm
  have : e.inverse.IsDenseSubsite (lisseEtaleTopology S F) (lisseEtaleTopology T F) :=
    inferInstanceAs ((lisseMap F hφ).IsDenseSubsite _ _)
  exact inferInstanceAs (e.sheafCongr (lisseEtaleTopology T F) (lisseEtaleTopology S F)
    (ModuleCat.{0} R)).functor.IsEquivalence

end FurtherNotions.WebsterWilliamson
