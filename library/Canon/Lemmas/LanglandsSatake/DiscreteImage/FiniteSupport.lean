import Canon.Lemmas.LanglandsSatake.DiscreteImage.Pushforward
import Mathlib.CategoryTheory.GradedObject

/-!
# Direct images of finitely supported families

For a map of index sets the fibre of the pushforward of a family with finitely many non-zero
members is the sum of the members over the point: on such families products over the fibres agree
with sums.

## Main results

* `LanglandsSatake.DiscreteImage.pointMap_of_comm`
* `LanglandsSatake.DiscreteImage.sumFibreProductIso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands

namespace LanglandsSatake.DiscreteImage

variable {k : Type u} [Field k] {A B : Type u}

/-- A map given on indices has them as its map of index sets. -/
theorem pointMap_of_comm (f : discretePoints k A ⟶ discretePoints k B) {g : A → B}
    (h : ∀ a, pointInclusion k a ≫ f.left = pointInclusion k (g a)) : pointMap f = g :=
  funext fun a => pointMap_eq f (congrArg
    (fun φ : Spec (CommRingCat.of k) ⟶ (discretePoints k B).left => φ.base default) (h a))

open scoped Classical in
/-- A member as an element of the product over its fibre. -/
def singleInFibre (g : A → B) (F : GradedObject A (ModuleCat.{u} k)) (a : A) (b : B)
    (h : g a = b) : F a ⟶ (fibreProduct g).obj F b :=
  ModuleCat.ofHom (LinearMap.single k (fun a : {a : A // g a = b} => F a.1) ⟨a, h⟩)

/-- The comparison of the sum over a fibre with the product. -/
def sumToProduct (g : A → B) (F : GradedObject A (ModuleCat.{u} k)) (b : B) :
    F.mapObj g b ⟶ (fibreProduct g).obj F b :=
  F.descMapObj g fun a h => singleInFibre g F a b h

open scoped Classical in
/-- The comparison on a member. -/
theorem ι_sumToProduct_apply (g : A → B) (F : GradedObject A (ModuleCat.{u} k)) {b : B} {a : A}
    (h : g a = b) (v : F a) :
    (sumToProduct g F b).hom ((F.ιMapObj g a b h).hom v) =
      Pi.single (M := fun a : {a : A // g a = b} => F a.1) ⟨a, h⟩ v :=
  congrArg (fun φ : F a ⟶ (fibreProduct g).obj F b => φ.hom v)
    (F.ι_descMapObj g _ a h)

/-- The comparison is natural. -/
theorem sumToProduct_naturality (g : A → B) {F G : GradedObject A (ModuleCat.{u} k)} (φ : F ⟶ G)
    (b : B) :
    GradedObject.mapMap φ g b ≫ sumToProduct g G b =
      sumToProduct g F b ≫ (fibreProduct g).map φ b := by
  classical
  refine GradedObject.mapObj_ext _ _ _ _ fun a h => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [GradedObject.ι_mapMap_assoc]
  change (sumToProduct g G b).hom ((G.ιMapObj g a b h).hom ((φ a).hom v)) =
    (LinearMap.piMap fun a : {a : A // g a = b} => (φ a.1).hom)
      ((sumToProduct g F b).hom ((F.ιMapObj g a b h).hom v))
  rw [ι_sumToProduct_apply, ι_sumToProduct_apply]
  funext a'
  exact (Pi.apply_single (fun a : {a : A // g a = b} => (φ a.1).hom)
    (fun a => map_zero _) ⟨a, h⟩ v a').symm

/-- **On finitely supported families sums and products over the fibres agree.** -/
theorem isIso_sumToProduct (g : A → B) (F : GradedObject A (ModuleCat.{u} k))
    (hF : {a | Nontrivial (F a)}.Finite) (b : B) : IsIso (sumToProduct g F b) := by
  classical
  let s : Finset {a : A // g a = b} :=
    (hF.preimage (f := fun a : {a : A // g a = b} => a.1) Subtype.val_injective.injOn).toFinset
  have hs : ∀ a : {a : A // g a = b}, a ∉ s → Subsingleton (F a.1) := fun a ha =>
    not_nontrivial_iff_subsingleton.1 fun hn => ha ((Set.Finite.mem_toFinset _).2 hn)
  let inv : (fibreProduct g).obj F b ⟶ F.mapObj g b := ModuleCat.ofHom <|
    ∑ a ∈ s, (F.ιMapObj g a.1 b a.2).hom ∘ₗ
      (LinearMap.proj (φ := fun a : {a : A // g a = b} => F a.1) a)
  refine ⟨inv, GradedObject.mapObj_ext _ _ _ _ fun a h => ModuleCat.hom_ext
    (LinearMap.ext fun v => ?_), ModuleCat.hom_ext (LinearMap.ext fun y => funext fun a => ?_)⟩
  · change (∑ a' ∈ s, (F.ιMapObj g a'.1 b a'.2).hom ∘ₗ LinearMap.proj a')
        ((sumToProduct g F b).hom ((F.ιMapObj g a b h).hom v)) = (F.ιMapObj g a b h).hom v
    rw [ι_sumToProduct_apply, LinearMap.sum_apply]
    by_cases ha : (⟨a, h⟩ : {a : A // g a = b}) ∈ s
    · refine (Finset.sum_eq_single_of_mem _ ha fun a' _ hne => ?_).trans ?_
      · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hne, map_zero]
      · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
    · have : v = 0 := @Subsingleton.elim _ (hs _ ha) _ _
      subst this
      rw [map_zero]
      exact Finset.sum_eq_zero fun a' _ => by rw [Pi.single_zero, map_zero]
  · suffices key : ∀ y : ∀ a : {a : A // g a = b}, F a.1,
        ((sumToProduct g F b).hom ((∑ a' ∈ s, (F.ιMapObj g a'.1 b a'.2).hom ∘ₗ
          LinearMap.proj a') y)) a = y a from key y
    intro y
    rw [LinearMap.sum_apply, map_sum]
    refine (Finset.sum_apply a s _).trans ?_
    refine (Finset.sum_eq_single a (fun a' _ hne => ?_) fun ha => ?_).trans ?_
    · rw [LinearMap.comp_apply, ι_sumToProduct_apply]
      exact Pi.single_eq_of_ne hne.symm _
    · exact @Subsingleton.elim _ (hs _ ha) _ _
    · rw [LinearMap.comp_apply, ι_sumToProduct_apply]
      exact Pi.single_eq_same _ _

/-- Sums and products over the fibres of a finitely supported family, as an isomorphism. -/
def sumFibreProductIso (g : A → B) (F : GradedObject A (ModuleCat.{u} k))
    (hF : {a | Nontrivial (F a)}.Finite) : F.mapObj g ≅ (fibreProduct g).obj F :=
  GradedObject.isoMk _ _ fun b => @asIso _ _ _ _ (sumToProduct g F b) (isIso_sumToProduct g F hF b)

end LanglandsSatake.DiscreteImage
