/-
Restriction of a pseudofunctor out of a delooping to endomorphisms, and its transport to the unit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingComparison
import Canon.Lemmas.BraidedDualizability.ThreeCells.EndFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Transport from a delooping to the endomorphisms of the unit

A pseudofunctor `J` out of the one-object bicategory of `B` restricts to a monoidal functor `Ĵ`
from `B` to the endomorphisms of the image of the point. When `Ĵ` is an equivalence, a monoidal
equivalence of `B` with the endomorphisms of the unit factors through it, and an intertwining
1-morphism carries the factorisation to `J` followed by a further pseudofunctor.

## Main definitions and results

* `HigherFusion.Reduction.deloopRestrict`: the restriction `Ĵ`, monoidal.
* `HigherFusion.Reduction.exists_transport`: the factorisation, with the braiding law.
* `HigherFusion.Reduction.pointTransport`: the intertwining as a transformation.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ v' u'

open CategoryTheory Bicategory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion.Reduction

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B]

section Restrict

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (J : MonoidalSingleObj B ⥤ᵖ M)

/-- A pseudofunctor out of a delooping, restricted to the endomorphisms of the point. -/
def deloopRestrict : B ⥤ EndMonoidal (J.obj (MonoidalSingleObj.star B)) :=
  BraidedDualizability.ThreeCells.endFunctor J (MonoidalSingleObj.star B)

/-- The restriction is monoidal, by the constraints of the pseudofunctor. -/
instance : (deloopRestrict J).Monoidal :=
  let h := BraidedDualizability.ThreeCells.endFunctorMonoidal J (MonoidalSingleObj.star B)
  Functor.CoreMonoidal.toMonoidal
    { εIso := (J.mapId (MonoidalSingleObj.star B)).symm
      μIso := fun X Y =>
        (J.mapComp (X : MonoidalSingleObj.star B ⟶ MonoidalSingleObj.star B)
          (Y : MonoidalSingleObj.star B ⟶ MonoidalSingleObj.star B)).symm
      μIso_hom_natural_left := fun η g => h.toLaxMonoidal.μ_natural_left η g
      μIso_hom_natural_right := fun f η => h.toLaxMonoidal.μ_natural_right f η
      associativity := h.toLaxMonoidal.associativity
      left_unitality := h.toLaxMonoidal.left_unitality
      right_unitality := h.toLaxMonoidal.right_unitality }

/-- The restriction is an equivalence when the pseudofunctor is one on the endomorphisms. -/
theorem isEquivalence_deloopRestrict
    (h : (J.mapFunctor (MonoidalSingleObj.star B) (MonoidalSingleObj.star B)).IsEquivalence) :
    (deloopRestrict J).IsEquivalence :=
  h

end Restrict

section Factor

variable [BraidedCategory B] {M : Type u₁} [Bicategory.{w₁, v₁} M]
  {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} (U : TensorUnit S)
  (θ : U.lApp U.unit ≅ U.rApp U.unit)

/-- The braiding law passes along a monoidal isomorphism. -/
theorem endSwap_law_of_iso {Φ Φ₀ : B ⥤ EndMonoidal U.unit} [Φ.Monoidal] [Φ₀.Monoidal]
    (e : Φ ≅ Φ₀) [NatTrans.IsMonoidal e.hom]
    (hβ : ∀ X Y : B, μ Φ₀ X Y ≫ Φ₀.map (β_ X Y).hom =
      (U.endSwap θ (Φ₀.obj X) (Φ₀.obj Y)).hom ≫ μ Φ₀ Y X) (X Y : B) :
    μ Φ X Y ≫ Φ.map (β_ X Y).hom = (U.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ μ Φ Y X := by
  let := UnitBraiding.endSwapBraided U θ
  refine (cancel_mono (e.hom.app (Y ⊗ X))).1 ?_
  have h : (e.hom.app X ⊗ₘ e.hom.app Y) ≫ (U.endSwap θ (Φ₀.obj X) (Φ₀.obj Y)).hom =
      (U.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ (e.hom.app Y ⊗ₘ e.hom.app X) :=
    BraidedCategory.braiding_naturality (e.hom.app X) (e.hom.app Y)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.hom.naturality _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (NatTrans.IsMonoidal.tensor X Y)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hβ X Y)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (NatTrans.IsMonoidal.tensor Y X).symm).trans (Category.assoc _ _ _).symm)))))))))

omit [BraidedCategory B] in
set_option backward.isDefEq.respectTransparency false in
/-- A monoidal functor factors monoidally through a monoidal equivalence. -/
theorem exists_monoidal_factor {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] (E : B ≌ C) [E.functor.Monoidal]
    (Φ₀ : B ⥤ A) [Φ₀.Monoidal] [Φ₀.IsEquivalence] :
    ∃ (ψ : C ⥤ A) (_ : ψ.Monoidal) (e : E.functor ⋙ ψ ≅ Φ₀),
      ψ.IsEquivalence ∧ NatTrans.IsMonoidal e.hom := by
  let := E.inverseMonoidal
  let e : E.functor ⋙ E.inverse ⋙ Φ₀ ≅ Φ₀ :=
    (Functor.associator E.functor E.inverse Φ₀).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm Φ₀ ≪≫ Φ₀.leftUnitor
  refine ⟨E.inverse ⋙ Φ₀, inferInstance, e, inferInstance, ?_⟩
  have : NatTrans.IsMonoidal E.unitIso.hom :=
    (inferInstance : NatTrans.IsMonoidal E.unit)
  change NatTrans.IsMonoidal ((Functor.associator E.functor E.inverse Φ₀).inv ≫
    Functor.whiskerRight E.unitIso.inv Φ₀ ≫ Φ₀.leftUnitor.hom)
  infer_instance

variable (J : MonoidalSingleObj B ⥤ᵖ M) (Φ₀ : B ⥤ EndMonoidal U.unit) [Φ₀.Monoidal]

/-- **A monoidal equivalence with the endomorphisms of the unit factors through the restriction**,
compatibly with the braiding. -/
theorem exists_transport [(deloopRestrict J).IsEquivalence] [Φ₀.IsEquivalence]
    (hβ : ∀ X Y : B, μ Φ₀ X Y ≫ Φ₀.map (β_ X Y).hom =
      (U.endSwap θ (Φ₀.obj X) (Φ₀.obj Y)).hom ≫ μ Φ₀ Y X) :
    ∃ (ψ : EndMonoidal (J.obj (MonoidalSingleObj.star B)) ⥤ EndMonoidal U.unit)
      (_ : ψ.Monoidal) (e : deloopRestrict J ⋙ ψ ≅ Φ₀),
      ψ.IsEquivalence ∧ NatTrans.IsMonoidal e.hom ∧
        ∀ X Y : B, μ (deloopRestrict J ⋙ ψ) X Y ≫ (deloopRestrict J ⋙ ψ).map (β_ X Y).hom =
          (U.endSwap θ ((deloopRestrict J ⋙ ψ).obj X) ((deloopRestrict J ⋙ ψ).obj Y)).hom ≫
            μ (deloopRestrict J ⋙ ψ) Y X := by
  obtain ⟨ψ, hψ, e, h, he⟩ := @exists_monoidal_factor B _ _ _ _ _ _ _ _
    (deloopRestrict J).asEquivalence (inferInstanceAs (deloopRestrict J).Monoidal) Φ₀ _ _
  exact ⟨ψ, hψ, e, h, he, @endSwap_law_of_iso B _ _ _ D _ S U θ _ Φ₀ _ _ e he hβ⟩

end Factor

section Intertwine

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u} [Bicategory.{w, v} D]
  (J : MonoidalSingleObj B ⥤ᵖ M) (G : M ⥤ᵖ D) {o : D}
  (ψ : EndMonoidal (J.obj (MonoidalSingleObj.star B)) ⥤ EndMonoidal o) [ψ.Monoidal]
  (ι : o ⟶ G.obj (J.obj (MonoidalSingleObj.star B)))
  (σ : ∀ c : EndMonoidal (J.obj (MonoidalSingleObj.star B)), ψ.obj c ≫ ι ≅ ι ≫ G.map c)
  (hn : ∀ {c d : EndMonoidal (J.obj (MonoidalSingleObj.star B))} (m : c ⟶ d),
    Bicategory.whiskerRight (ψ.map m) ι ≫ (σ d).hom =
      (σ c).hom ≫ Bicategory.whiskerLeft ι (G.map₂ m))
  (hi : (σ (𝟙 (J.obj (MonoidalSingleObj.star B)))).hom ≫
      Bicategory.whiskerLeft ι (G.mapId (J.obj (MonoidalSingleObj.star B))).hom =
    Bicategory.whiskerRight (η ψ) ι ≫ (Bicategory.leftUnitor ι).hom ≫
      (Bicategory.rightUnitor ι).inv)
  (hc : ∀ c d : EndMonoidal (J.obj (MonoidalSingleObj.star B)),
    (σ (c ≫ d)).hom ≫ Bicategory.whiskerLeft ι (G.mapComp c d).hom =
      Bicategory.whiskerRight (δ ψ c d) ι ≫ (Bicategory.associator _ _ _).hom ≫
        Bicategory.whiskerLeft (ψ.obj c) (σ d).hom ≫ (Bicategory.associator _ _ _).inv ≫
        Bicategory.whiskerRight (σ c).hom (G.map d) ≫ (Bicategory.associator _ _ _).hom)

/-- **An intertwining of `ψ` with `G` is a transformation out of the delooping.** -/
def pointTransport : pointFunctor (deloopRestrict J ⋙ ψ) ⟶ J.comp G where
  app _ := ι
  naturality X := σ (J.map X)
  naturality_naturality m := hn (J.map₂ m)
  naturality_id a := by
    change (σ (J.map (𝟙 a))).hom ≫ Bicategory.whiskerLeft ι
        (G.map₂ (J.mapId a).hom ≫ (G.mapId (J.obj a)).hom) =
      Bicategory.whiskerRight (ψ.map (J.mapId a).hom ≫ η ψ) ι ≫
        (Bicategory.leftUnitor ι).hom ≫ (Bicategory.rightUnitor ι).inv
    refine (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_comp ι _ _)).trans (Eq.trans ?_
      (congrArg (fun z => CategoryStruct.comp z _) (Bicategory.comp_whiskerRight _ _ ι)).symm)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hn (J.mapId a).hom).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hi)))).trans (Category.assoc _ _ _).symm
  naturality_comp {a b c} f g := by
    change (σ (J.map (f ≫ g))).hom ≫ Bicategory.whiskerLeft ι
        (G.map₂ (J.mapComp f g).hom ≫ (G.mapComp (J.map f) (J.map g)).hom) =
      Bicategory.whiskerRight (ψ.map (J.mapComp f g).hom ≫ δ ψ (J.map f) (J.map g)) ι ≫
        (Bicategory.associator _ _ _).hom ≫
        Bicategory.whiskerLeft (ψ.obj (J.map f)) (σ (J.map g)).hom ≫
        (Bicategory.associator _ _ _).inv ≫
        Bicategory.whiskerRight (σ (J.map f)).hom (G.map (J.map g)) ≫
        (Bicategory.associator _ _ _).hom
    refine (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_comp ι _ _)).trans (Eq.trans ?_
      (congrArg (fun z => CategoryStruct.comp z _) (Bicategory.comp_whiskerRight _ _ ι)).symm)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (hn (J.mapComp f g).hom).symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (hc (J.map f) (J.map g)))))).trans (Category.assoc _ _ _).symm

end Intertwine

end HigherFusion.Reduction

end
