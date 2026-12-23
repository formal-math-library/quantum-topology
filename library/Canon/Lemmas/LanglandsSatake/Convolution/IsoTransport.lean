/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.DirectImage
import Canon.Lemmas.LanglandsSatake.Convolution.LowestTwoStep
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.LanglandsSatake.PullbackComparison

/-!
# Direct images and inverse images along isomorphisms

An isomorphism of smooth varieties does not change the direct image of the inverse image of a
holonomic module, and the cohomology of a direct image followed by the inverse image along an
isomorphism is the cohomology of the direct image into the source of the isomorphism.

## Main results

* `LanglandsSatake.nonempty_holPull_holPush_iso`
* `LanglandsSatake.nonempty_pullback_push_iso`
* `LanglandsSatake.nonempty_lowest_push_pullback_iso`
-/

universe w u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {S' S Y' Y : SmoothVariety k}

omit [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- An isomorphism of smooth varieties is one of schemes. -/
theorem isIso_toSchemeHom (g : S' ⟶ S) [IsIso g] : IsIso g.hom.left :=
  ⟨⟨(inv g).hom.left, congrArg toSchemeHom (IsIso.hom_inv_id g),
    congrArg toSchemeHom (IsIso.inv_hom_id g)⟩⟩

include I in
/-- Along an isomorphism `g`, `g_* g^!` is the identity. -/
theorem nonempty_holPull_holPush_iso (g : S' ⟶ S) [IsIso g] :
    Nonempty (P.holPull g ⋙ P.holPush g ≅ 𝟭 (Hol.{w} S)) := by
  have : IsIso (toSchemeHom g) := isIso_toSchemeHom g
  obtain ⟨adj, _⟩ := I.closedAdj g inferInstance
  obtain ⟨c⟩ := I.nonempty_pushComp (inv g) g
  obtain ⟨d⟩ := P.nonempty_holPush_id (fun f hf => ⟨(I.closedAdj f hf).choose⟩) S
  let r : P.holPush (inv g) ⋙ P.holPush g ≅ 𝟭 (Hol.{w} S) :=
    c ≪≫ eqToIso (congrArg P.holPush (IsIso.inv_hom_id g)) ≪≫ d
  let s : P.holPull g ≅ P.holPush (inv g) :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight r.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (asIso adj.unit).symm ≪≫
      Functor.rightUnitor _
  exact ⟨Functor.isoWhiskerRight s _ ≪≫ r⟩

variable {C : Type u'} [Category.{v'} C]

omit [CharZero k] in
/-- The inverse image of holonomic modules along an open immersion, as a complex in degree
zero. -/
theorem nonempty_single_shriekPullback_iso (g : S' ⟶ S) [IsOpenImmersion g.hom.left]
    (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj)) :
    Nonempty (Φ ⋙ modulePullback g.hom ⋙ singleFunctor _ 0 ≅
      Φ ⋙ singleFunctor _ 0 ⋙ shriekPullback g.hom) := by
  have := S.property.1
  have := S'.property.1
  have := S'.property.2.2
  exact ⟨Functor.isoWhiskerLeft Φ (Functor.isoWhiskerRight (sheafTensorTransferIso g.hom) _ ≪≫
    ((restrictDModules g.hom).mapDerivedCategorySingleFunctor 0).symm ≪≫
    Functor.isoWhiskerLeft _ (shriekPullbackOpenIso g.hom).symm)⟩

omit [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- An isomorphism of functors between full subcategories, at functors into them. -/
theorem nonempty_comp_iso_of_lift {D D₁ E : Type*} [Category* D] [Category* D₁] [Category* E]
    (p : ObjectProperty D) (p₁ : ObjectProperty D₁) (p₂ : ObjectProperty E) (Ψ : C ⥤ D)
    (hp : ∀ c, p (Ψ.obj c)) {R : D ⥤ D₁} {G' : D₁ ⥤ E} {G : D ⥤ E} {hR} {hG'} {hG}
    (t : p₁.lift (p.ι ⋙ R) hR ⋙ p₂.lift (p₁.ι ⋙ G') hG' ≅ p₂.lift (p.ι ⋙ G) hG) :
    Nonempty (Ψ ⋙ R ⋙ G' ≅ Ψ ⋙ G) :=
  ⟨NatIso.ofComponents (fun c => p₂.ι.mapIso (t.app ⟨Ψ.obj c, hp c⟩))
    fun {X Y} h => congrArg p₂.ι.map (t.hom.naturality (X := ⟨Ψ.obj X, hp X⟩)
      (Y := ⟨Ψ.obj Y, hp Y⟩) (ObjectProperty.homMk (Ψ.map h)))⟩

/-- A functor followed by an iso and then by an iso of composites. -/
theorem nonempty_iso_comp_of_iso {C' C₁ C₂ D D₁ E : Type*} [Category* C'] [Category* C₁]
    [Category* C₂] [Category* D] [Category* D₁] [Category* E] {Φ : C' ⥤ C₁} {M : C₁ ⥤ C₂}
    {σ' : C₂ ⥤ D₁} {σ : C₁ ⥤ D} {R : D ⥤ D₁} {G' : D₁ ⥤ E} {G : D ⥤ E}
    (s : Φ ⋙ M ⋙ σ' ≅ Φ ⋙ σ ⋙ R) (t : (Φ ⋙ σ) ⋙ R ⋙ G' ≅ (Φ ⋙ σ) ⋙ G) :
    Nonempty ((Φ ⋙ M) ⋙ σ' ⋙ G' ≅ Φ ⋙ σ ⋙ G) :=
  ⟨(Functor.associator (Φ ⋙ M) σ' G').symm ≪≫
    Functor.isoWhiskerRight (Functor.associator Φ M σ' ≪≫ s ≪≫ (Functor.associator Φ σ R).symm)
      G' ≪≫
    Functor.associator (Φ ⋙ σ) R G' ≪≫ t ≪≫ Functor.associator Φ σ G⟩

include I in
/-- **The direct image of the inverse image along an isomorphism.** -/
theorem nonempty_pullback_push_iso (g : S' ⟶ S) [IsIso g] (f : S ⟶ Y)
    (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj))
    (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c)) :
    Nonempty ((Φ ⋙ modulePullback g.hom) ⋙ singleFunctor _ 0 ⋙ directImage (g ≫ f).hom ≅
      Φ ⋙ singleFunctor _ 0 ⋙ directImage f.hom) := by
  have := isIso_toSchemeHom g
  obtain ⟨s⟩ := nonempty_single_shriekPullback_iso g Φ
  obtain ⟨c⟩ := I.nonempty_pushComp g f
  obtain ⟨r⟩ := nonempty_holPull_holPush_iso I g
  obtain ⟨t⟩ := nonempty_comp_iso_of_lift (holonomicComplexes S.obj) (holonomicComplexes S'.obj)
    (holonomicComplexes Y.obj) (Φ ⋙ singleFunctor _ 0)
    (fun j => haveI := S.property.1; holonomicComplexes_single S.obj (hΦ j))
    (R := shriekPullback g.hom) (G' := directImage (g ≫ f).hom) (G := directImage f.hom)
    (Functor.isoWhiskerLeft _ c.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight r _ ≪≫ Functor.leftUnitor _)
  exact nonempty_iso_comp_of_iso s t

/-- A functor followed by an equivalence and back. -/
private theorem nonempty_iso_comp_of_unit {C' M D D₁ D₂ E E' : Type*} [Category* C'] [Category* M]
    [Category* D] [Category* D₁] [Category* D₂] [Category* E] [Category* E'] {Φ : C' ⥤ M}
    {σ : M ⥤ D} {d : D ⥤ D₁} {H : D₁ ⥤ E} {e : D₁ ⥤ D₂} {G : D₂ ⥤ D₁} {d' : D ⥤ D₂}
    {H' : D₂ ⥤ E'} {m : E' ⥤ E} (u : 𝟭 D₁ ≅ e ⋙ G) (c : (Φ ⋙ σ ⋙ d) ⋙ e ≅ Φ ⋙ σ ⋙ d')
    (h : G ⋙ H ≅ H' ⋙ m) : Nonempty (Φ ⋙ σ ⋙ d ⋙ H ≅ (Φ ⋙ σ ⋙ d' ⋙ H') ⋙ m) :=
  ⟨Functor.isoWhiskerRight ((Φ ⋙ σ ⋙ d).rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft (Φ ⋙ σ ⋙ d) u ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight c G) H ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ h ≪≫ (Functor.associator _ _ _).symm⟩

include I in
/-- **Cohomology of a direct image followed by the inverse image along an isomorphism.** -/
theorem nonempty_lowest_push_pullback_iso (f : S ⟶ Y') (q : Y' ⟶ Y) [IsIso q] (a : ℤ)
    (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj))
    (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c)) :
    Nonempty (Φ ⋙ singleFunctor _ 0 ⋙ directImage f.hom ⋙ homologyFunctor _ a ≅
      (Φ ⋙ singleFunctor _ 0 ⋙ directImage (f ≫ q).hom ⋙ homologyFunctor _ a) ⋙
        modulePullback q.hom) := by
  have := Y.property.1
  have := Y'.property.1
  have := Y'.property.2.2
  have := isIso_toSchemeHom q
  obtain ⟨c⟩ := nonempty_single_push_comp_iso I f q Φ hΦ
  exact nonempty_iso_comp_of_unit (asIso (shriekPullbackDirectImageAdjunction q.hom).counit).symm c
    (Functor.isoWhiskerRight (shriekPullbackOpenIso q.hom) _ ≪≫
      (restrictDModules q.hom).mapDerivedHomologyIso a ≪≫
      Functor.isoWhiskerLeft _ (sheafTensorTransferIso q.hom).symm)

end LanglandsSatake

end
