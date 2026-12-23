import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.CentralFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ProductMaps

/-!
# Central functors and functors of relative tensor products

The functor of relative tensor products of two morphisms respects the central functors that come
from the second factors.

## Main definitions

* `productHom Φ Γ Ψ h`: the morphism given by `Φ`, `Γ` and a morphism `Ψ` of the second factors with
  the functor of `Γ`;
* `LiesOver Θ Ψ`: morphisms of products whose isomorphisms come from `Ψ`. They are determined by
  their functor and `Ψ`.
-/

universe w u v v' v'' v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)
open MultifusionClassification (restricted)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k]
  {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι E'} (Φ : X ⟶ restricted t Y)
  (Γ : D ⟶ restricted t D') {i j : ι}

namespace IsPairWord

variable {P Q : (relativeProduct X D).hom i j} {p q : P ⟶ Q}
  {w : Cells ((relativeProduct X D).hom i j)} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)}

theorem map (h : IsPairWord p q w x y) :
    IsPairWord (((mapProduct Φ Γ).fn i j).map _ _ |>.obj p)
    (((mapProduct Φ Γ).fn i j).map _ _ |>.obj q)
      (mapFun ((mapProduct Φ Γ).fn i j) w) (mapFun ((under Φ).fn i j) x)
      (mapFun ((under Γ).fn i j) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨_, mapFun_cell _ _, hu.map _ _⟩

theorem endMap {i : ι} {z z' : (relativeProduct X D).EndUnit i}
    {w : Cells ((relativeProduct X D).hom i i)} {x : Cells (X.toGrayCat.hom i i)}
    {y : Cells (D.toGrayCat.hom i i)} (h : IsPairWord z z' w x y) :
    IsPairWord (((mapProduct Φ Γ).endMap i).obj z) (((mapProduct Φ Γ).endMap i).obj z')
      (mapFun ((mapProduct Φ Γ).fn i i) w) (mapFun ((under Φ).fn i i) x)
      (mapFun ((under Γ).fn i i) y) :=
  (h.map Φ Γ).castEnd ((mapProduct Φ Γ).obj_unit i)

end IsPairWord

theorem fst_endMap (z : D.toGrayCat.EndUnit i) :
    PairHom.fst (((mapProduct Φ Γ).endMap i).obj (secondHom X z)) = 𝟙 (Y.toGrayCat.unit i) :=
  (fst_castEnd _ _).trans ((under Φ).endMap_id i)

theorem snd_endMap (z : D.toGrayCat.EndUnit i) :
    PairHom.snd (((mapProduct Φ Γ).endMap i).obj (secondHom X z)) = ((under Γ).endMap i).obj z :=
  snd_castEnd _ _

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] {J : D.toGrayCat.CentralFunctor B} {J' : D'.toGrayCat.CentralFunctor B}
  (Ψ : (⟨D.toGrayCat, J⟩ : CentralCat.{w, u} k ι B) ⟶ ⟨D'.toGrayCat, J'⟩)
  (h : under Γ = Ψ.functor)

/-- The isomorphisms of the central functors. -/
noncomputable def productIso (i : ι) (s : B) :
    ((mapProduct Φ Γ).endMap i).obj ((productFn X J i).obj s) ≅ (productFn Y J' i).obj s :=
  pairIso (eqToIso (fst_endMap Φ Γ _)) (eqToIso ((snd_endMap Φ Γ _).trans
    (congrArg (fun F => (LinearGrayCat.Functor.endMap F i).obj ((J.fn i).obj s)) h)) ≪≫
      compatIso Ψ i s)

theorem word_productIso (i : ι) (s : B) :
    IsPairWord (((mapProduct Φ Γ).endMap i).obj ((productFn X J i).obj s))
    ((productFn Y J' i).obj s)
      (cell (productIso Φ Γ Ψ h i s).hom) 1 (cell (compatIso Ψ i s).hom) :=
  IsPair.word ((isPair_pairIso _ _).congr (cell_eqToHom (fst_endMap Φ Γ _))
    ((cell_comp _ _).trans ((congrArg (· * _) (cell_eqToHom ((snd_endMap Φ Γ _).trans
      (congrArg (fun F => (LinearGrayCat.Functor.endMap F i).obj ((J.fn i).obj s)) h)))).trans
        (one_mul _))))

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E'] in
include h in
theorem mapFun_under {i j : ι} (y : Cells (D.toGrayCat.hom i j)) :
    mapFun ((under Γ).fn i j) y = mapFun (Ψ.functor.fn i j) y :=
  congrArg (fun F => mapFun (LinearGrayCat.Functor.fn F i j) y) h

theorem productIso_natural (i : ι) {s s' : B} (a : s ⟶ s') :
    mapFun ((mapProduct Φ Γ).fn i i) (cell ((productFn X J i).map a)) *
        cell (productIso Φ Γ Ψ h i s').hom =
      cell (productIso Φ Γ Ψ h i s).hom * cell ((productFn Y J' i).map a) :=
  (((word_productMap X J i a).endMap Φ Γ).comp (word_productIso Φ Γ Ψ h i s')).eq
    ((word_productIso Φ Γ Ψ h i s).comp (word_productMap Y J' i a)) (by rw [map_one])
    ((congrArg (· * _) (mapFun_under Γ Ψ h _)).trans (compatIso_natural Ψ i a))

theorem productIso_unit (i : ι) :
    mapFun ((mapProduct Φ Γ).fn i i) (cell (productUnit X J i).hom) *
        cell (productIso Φ Γ Ψ h i (tensorUnit B)).hom = cell (productUnit Y J' i).hom :=
  ((((word_productUnit X J i).endMap Φ Γ).cast ((mapProduct Φ Γ).endMap_id i) rfl).comp
    (word_productIso Φ Γ Ψ h i _)).eq (word_productUnit Y J' i) (by rw [map_one, one_mul])
    ((congrArg (· * _) (mapFun_under Γ Ψ h _)).trans (compatIso_unit Ψ i))

theorem productIso_mul (i : ι) (s s' : B) :
    mapFun ((mapProduct Φ Γ).fn i i) (cell (productMul X J i s s').hom) *
        cell (productIso Φ Γ Ψ h i (tensorObj s s')).hom =
      right (((mapProduct Φ Γ).endMap i).obj ((productFn X J i).obj s'))
          (cell (productIso Φ Γ Ψ h i s).hom) *
        left ((productFn Y J' i).obj s) (cell (productIso Φ Γ Ψ h i s').hom) *
          cell (productMul Y J' i s s').hom :=
  ((((word_productMul X J i s s').endMap Φ Γ).cast ((mapProduct Φ Γ).endMap_comp i _ _) rfl).comp
    (word_productIso Φ Γ Ψ h i _)).eq ((((word_productIso Φ Γ Ψ h i s).whiskerRight _).comp
      ((word_productIso Φ Γ Ψ h i s').whiskerLeft _)).comp (word_productMul Y J' i s s'))
    (by simp only [map_one, one_mul])
    ((congrArg (· * _) (mapFun_under Γ Ψ h _)).trans ((compatIso_mul Ψ i s s').trans
      (congrArg (fun f => right f _ * _ * _) ((snd_endMap Φ Γ _).trans
        (congrArg (fun F => (LinearGrayCat.Functor.endMap F i).obj ((J.fn i).obj s')) h)).symm)))

theorem productIso_half (s : B) {i j : ι} (P : (relativeProduct X D).hom i j) :
    mapFun ((mapProduct Φ Γ).fn i j) (cell (productHalf X J s P).hom) *
        Cells.tensorLeft (relativeProduct Y D') ((mapProduct Φ Γ).obj i j P)
          (cell (productIso Φ Γ Ψ h j s).hom) =
      Cells.tensorRight (relativeProduct Y D') ((mapProduct Φ Γ).obj i j P)
          (cell (productIso Φ Γ Ψ h i s).hom) *
        cell (productHalf Y J' s ((mapProduct Φ Γ).obj i j P)).hom := by
  let Q := (mapProduct Φ Γ).obj i j P
  let x := Pair.snd P
  refine ((((word_productHalf X J s P).map Φ Γ).cast
    (Functor.congr_obj ((mapProduct Φ Γ).actRight_comp_fn P) _)
    (Functor.congr_obj ((mapProduct Φ Γ).actLeft_comp_fn P) _)).comp
      ((word_productIso Φ Γ Ψ h j s).actLeft Q)).eq
        (((word_productIso Φ Γ Ψ h i s).actRight Q).comp (word_productHalf Y J' s Q))
          (by simp only [map_one]) ?_
  have e₁ := congrArg (fun F : LinearGrayCat.Functor D.toGrayCat D'.toGrayCat =>
    mapFun (F.fn i j) (cell (J.halfBraiding s x).hom) *
      Cells.tensorLeft D'.toGrayCat (F.obj i j x) (cell (compatIso Ψ j s).hom)) h
  have e₂ := congrArg (fun F : LinearGrayCat.Functor D.toGrayCat D'.toGrayCat =>
    Cells.tensorRight D'.toGrayCat (F.obj i j x) (cell (compatIso Ψ i s).hom) *
      cell (J'.halfBraiding s (F.obj i j x)).hom) h
  exact e₁.trans ((compatIso_half Ψ s x).trans e₂.symm)

/-- The morphism of relative tensor products with central functors. -/
noncomputable def productHom :
    (⟨relativeProduct X D, productCentral X J⟩ : CentralCat.{w, u} k ι B) ⟶
      ⟨relativeProduct Y D', productCentral Y J'⟩ :=
  centralHom (mapProduct Φ Γ) (productIso Φ Γ Ψ h) (fun i _ _ a => productIso_natural Φ Γ Ψ h i a)
    (productIso_unit Φ Γ Ψ h) (productIso_mul Φ Γ Ψ h)
    fun s _ _ P => productIso_half Φ Γ Ψ h s P

/-- A morphism of relative tensor products lies over a morphism of the second factors if its
isomorphisms are the pairs of identities and of those of the latter. -/
def LiesOver {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι E'}
    {J : D.toGrayCat.CentralFunctor B} {J' : D'.toGrayCat.CentralFunctor B}
    (Θ : (⟨relativeProduct X D, productCentral X J⟩ : CentralCat.{w, u} k ι B) ⟶
      ⟨relativeProduct Y D', productCentral Y J'⟩)
    (Ψ : (⟨D.toGrayCat, J⟩ : CentralCat.{w, u} k ι B) ⟶ ⟨D'.toGrayCat, J'⟩) : Prop :=
  ∀ i s, IsPairWord ((Θ.functor.endMap i).obj ((productFn X J i).obj s)) ((productFn Y J' i).obj s)
    (cell (compatIso Θ i s).hom) 1 (cell (compatIso Ψ i s).hom)

theorem liesOver_productHom : LiesOver (productHom Φ Γ Ψ h) Ψ := word_productIso Φ Γ Ψ h

omit [IsMultifusion k E'] in
theorem liesOver_id : LiesOver (𝟙 (⟨relativeProduct X D, productCentral X J⟩ :
    CentralCat.{w, u} k ι B)) (𝟙 (⟨D.toGrayCat, J⟩ : CentralCat.{w, u} k ι B)) := fun i s =>
  (IsPairWord.one rfl).congr
    (cell_compatIso_id (⟨relativeProduct X D, productCentral X J⟩ : CentralCat.{w, u} k ι B) i
    s).symm
    rfl (cell_compatIso_id (⟨D.toGrayCat, J⟩ : CentralCat.{w, u} k ι B) i s).symm

omit [IsMultifusion k E'] in
theorem liesOver_twist (θ : MonoidalInvolution B) :
    LiesOver ((CentralCat.twist θ).app
        (⟨relativeProduct X D, productCentral X J⟩ : CentralCat.{w, u} k ι B))
      ((CentralCat.twist θ).app (⟨D.toGrayCat, J⟩ : CentralCat.{w, u} k ι B)) := fun i s =>
  (word_productMap X J i (θ.natIso.hom.app s)).congr
    (congrArg cell (CentralCat.Hom.twist_app θ
      (⟨relativeProduct X D, productCentral X J⟩ : CentralCat.{w, u} k ι B) i s)).symm rfl
    (congrArg cell (CentralCat.Hom.twist_app θ
      (⟨D.toGrayCat, J⟩ : CentralCat.{w, u} k ι B) i s)).symm

theorem LiesOver.eq {Θ Θ' : (⟨relativeProduct X D, productCentral X J⟩ : CentralCat.{w, u} k ι B) ⟶
      ⟨relativeProduct Y D', productCentral Y J'⟩} {Ψ} (hΘ : LiesOver Θ Ψ) (hΘ' : LiesOver Θ' Ψ)
    (hf : Θ.functor = Θ'.functor) : Θ = Θ' := by
  refine centralHom_ext hf fun i s => ?_
  refine (hΘ i s).eq ((hΘ' i s).cast ?_ rfl) rfl rfl
  rw [hf]

section

variable {E'' : Type v''} [Category.{u} E''] [Preadditive E''] [Linear k E'']
  [MonoidalCategory E''] [BraidedCategory E''] [IsMultifusion k E''] {t' : E' ⥤ E''} [t'.Braided]
  [t'.Additive] [t'.Linear k] {Z D'' : CentralCat.{w, u} k ι E''} (Φ' : Y ⟶ restricted t' Z)
  (Γ' : D' ⟶ restricted t' D'') {J'' : D''.toGrayCat.CentralFunctor B}
  (Ψ' : (⟨D'.toGrayCat, J'⟩ : CentralCat.{w, u} k ι B) ⟶ ⟨D''.toGrayCat, J''⟩)
  (h' : under Γ' = Ψ'.functor)

theorem LiesOver.comp {Θ : (⟨relativeProduct X D, productCentral X J⟩ : CentralCat.{w, u} k ι B) ⟶
      ⟨relativeProduct Y D', productCentral Y J'⟩} {Ψ} (hΘ : LiesOver Θ Ψ) :
    LiesOver (Θ ≫ productHom Φ' Γ' Ψ' h') (Ψ ≫ Ψ') := fun i s => by
  refine ((((hΘ i s).endMap Φ' Γ').cast (Functor.congr_obj
    (Θ.functor.endMap_comp_eq (mapProduct Φ' Γ') i) _).symm rfl).comp
      (liesOver_productHom Φ' Γ' Ψ' h' i s)).congr
        (cell_compatIso_comp Θ (productHom Φ' Γ' Ψ' h') i s).symm
        (by rw [map_one, one_mul]) ?_
  rw [mapFun_under Γ' Ψ' h']
  exact (cell_compatIso_comp Ψ Ψ' i s).symm

end

end FurtherProofs.RelativeProduct
