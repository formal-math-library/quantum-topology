import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Over
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Reindex

/-!
# Restrictions of relative tensor products over a braided category

The relative tensor product of the restrictions of two linear Gray categories with central functors
is the restriction of their relative tensor product: the isomorphism of the underlying linear Gray
categories carries the central functor of one to that of the other.

## Main definitions

* `Carries`: strict functors that carry one central functor to another.
* `productOverReindex`: the isomorphism.

## Main results

* `productOverReindex_id`, `productOverReindex_comp`: its values at identities and composites.
* `productOverReindex_naturality`: it is natural in both factors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (restricted)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι κ : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  (c : κ → ι) {X D : CentralCat.{w, u} k ι E}

section Strict

open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] {B : Type v'} [Category.{u} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] {X Y : CentralCat.{w, u} k ι B}

/-- A strict functor *carries* the central functor of `X` to that of `Y`. -/
structure Carries (Φ : X.toGrayCat ⟶ Y.toGrayCat) : Prop where
  obj (i : ι) (e : B) : (Φ.endMap i).obj ((X.central.fn i).obj e) = (Y.central.fn i).obj e
  map (i : ι) {e e' : B} (a : e ⟶ e') :
    mapFun (Φ.fn i i) (cell ((X.central.fn i).map a)) = cell ((Y.central.fn i).map a)
  unit (i : ι) :
    mapFun (Φ.fn i i) (cell (unitIso X.central i).hom) = cell (unitIso Y.central i).hom
  mul (i : ι) (e e' : B) : mapFun (Φ.fn i i) (cell (mulIso X.central i e e').hom) =
    cell (mulIso Y.central i e e').hom
  half (e : B) {i j : ι} (x : X.toGrayCat.hom i j) :
    mapFun (Φ.fn i j) (cell (X.central.halfBraiding e x).hom) =
      cell (Y.central.halfBraiding e (Φ.obj i j x)).hom

namespace Carries

variable {Φ : X.toGrayCat ⟶ Y.toGrayCat} (h : Carries Φ)

/-- The morphism of linear Gray categories with central functors. -/
def toHom : X ⟶ Y :=
  centralHom Φ (fun i e => eqToIso (h.obj i e))
    (fun i _ _ a => by
      rw [eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, mul_one, one_mul, h.map])
    (fun i => by rw [eqToIso.hom, cell_eqToHom, mul_one, h.unit])
    (fun i e e' => by
      rw [eqToIso.hom, eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, cell_eqToHom, map_one,
        map_one, mul_one, one_mul, one_mul, h.mul])
    fun e _ _ x => by
      rw [eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, map_one, map_one, mul_one, one_mul,
        h.half]

theorem cell_compatIso (i : ι) (e : B) : cell (compatIso h.toHom i e).hom = 1 :=
  cell_eqToHom (h.obj i e)

theorem inv {R : X.toGrayCat ≅ Y.toGrayCat} (h : Carries R.hom) :
    Carries (X := Y) (Y := X) R.inv := by
  have hR (i j : ι) {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} (η : f ⟶ g) :
      mapFun (R.inv.fn i j) (mapFun (R.hom.fn i j) (cell η)) = cell η :=
    congrArg (fun F : X.toGrayCat ⟶ X.toGrayCat => mapFun (F.fn i j) (cell η)) R.hom_inv_id
  refine ⟨fun i e => ?_, fun i _ _ a => ?_, fun i => ?_, fun i e e' => ?_, fun e i j x => ?_⟩
  · rw [← h.obj]
    exact Functor.congr_obj ((R.hom.endMap_comp_eq R.inv i).symm.trans
      (congrArg (fun F : X.toGrayCat ⟶ X.toGrayCat => F.endMap i) R.hom_inv_id)) _
  · rw [← h.map, hR]
  · rw [← h.unit, hR]
  · rw [← h.mul, hR]
  · have hx : R.hom.obj i j (R.inv.obj i j x) = x :=
      congrArg (fun F : Y.toGrayCat ⟶ Y.toGrayCat => F.obj i j x) R.inv_hom_id
    have hh := h.half e (R.inv.obj i j x)
    rw [← hR, hh, hx]

/-- The isomorphism of linear Gray categories with central functors. -/
def toIso {R : X.toGrayCat ≅ Y.toGrayCat} (h : Carries R.hom) : X ≅ Y where
  hom := h.toHom
  inv := h.inv.toHom
  hom_inv_id := centralHom_ext R.hom_inv_id fun i e => by
    rw [cell_compatIso_comp, cell_compatIso, cell_compatIso, map_one, one_mul, cell_compatIso_id]
  inv_hom_id := centralHom_ext R.inv_hom_id fun i e => by
    rw [cell_compatIso_comp, cell_compatIso, cell_compatIso, map_one, one_mul, cell_compatIso_id]

end Carries

theorem cell_compatIso_comp_eq_one {Z : CentralCat.{w, u} k ι B} {f : X ⟶ Y} {g : Y ⟶ Z} {i : ι}
    {e : B} (hf : cell (compatIso f i e).hom = 1) (hg : cell (compatIso g i e).hom = 1) :
    cell (compatIso (f ≫ g) i e).hom = 1 := by
  rw [cell_compatIso_comp, hf, hg, map_one, one_mul]

/-- Squares of morphisms, two of which have identities as isomorphisms. -/
theorem comp_eq_comp_of_functor {X' Y' : CentralCat.{w, u} k ι B} {f : X ⟶ Y} {g : Y ⟶ Y'}
    {g' : X ⟶ X'} {f' : X' ⟶ Y'} (h : f.functor ≫ g.functor = g'.functor ≫ f'.functor)
    (hg : ∀ i e, cell (compatIso g i e).hom = 1) (hg' : ∀ i e, cell (compatIso g' i e).hom = 1)
    (hf : ∀ i e, mapFun (g.functor.fn i i) (cell (compatIso f i e).hom) =
      cell (compatIso f' i e).hom) : f ≫ g = g' ≫ f' :=
  centralHom_ext h fun i e => by
    rw [cell_compatIso_comp, cell_compatIso_comp, hg, hg', map_one, mul_one, one_mul, hf]

/-- Morphisms whose isomorphisms are identities are determined by their functors. -/
theorem heq_of_functor {X' Y' : CentralCat.{w, u} k ι B} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : f.functor ≍ g.functor) (hf : ∀ i e, cell (compatIso f i e).hom = 1)
    (hg : ∀ i e, cell (compatIso g i e).hom = 1) : f ≍ g := by
  subst hX hY
  exact heq_of_eq (centralHom_ext (eq_of_heq h) fun i e => (hf i e).trans (hg i e).symm)

end Strict

theorem isPairWord_ofReindex {i j : κ} {P Q : (relativeProduct (X.reindex c) (D.reindex c)).hom i j}
    {p q : P ⟶ Q} {t : Cells ((relativeProduct (X.reindex c) (D.reindex c)).hom i j)}
    {x : Cells ((X.reindex c).toGrayCat.hom i j)} {y : Cells ((D.reindex c).toGrayCat.hom i j)}
    (h : IsPairWord p q t x y) :
    IsPairWord (X := X) (D := D) (i := c i) (j := c j)
      ((((ofReindex c X D).fn i j).map P Q).obj p) ((((ofReindex c X D).fn i j).map P Q).obj q)
      (mapFun ((ofReindex c X D).fn i j) t) x y := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨_, mapFun_cell _ _, (hu.map _ _).congr (mapFun_id _) (mapFun_id _)⟩

theorem isPairWord_endMap_ofReindex {i : κ}
    {z z' : (relativeProduct (X.reindex c) (D.reindex c)).EndUnit i}
    {t : Cells ((relativeProduct (X.reindex c) (D.reindex c)).hom i i)}
    {x : Cells ((X.reindex c).toGrayCat.hom i i)} {y : Cells ((D.reindex c).toGrayCat.hom i i)}
    (h : IsPairWord z z' t x y) :
    IsPairWord (X := X) (D := D) (i := c i) (j := c i)
      (((ofReindex c X D).endMap i).obj z) (((ofReindex c X D).endMap i).obj z')
      (mapFun ((ofReindex c X D).fn i i) t) x y :=
  (isPairWord_ofReindex c h).castEnd ((ofReindex c X D).obj_unit i)

variable {B : Type v'} [Category.{u} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] (J : D.toGrayCat.CentralFunctor B)

/-- The restriction of a central functor. -/
abbrev centralReindex : (D.reindex c).toGrayCat.CentralFunctor B :=
  ((⟨D.toGrayCat, J⟩ : CentralCat k ι B).reindex c).central

theorem endMap_ofReindex_productFn (i : κ) (s : B) :
    ((ofReindex c X D).endMap i).obj
      ((productFn (X.reindex c) (D := D.reindex c) (centralReindex c J) i).obj s) =
        (productFn X J (c i)).obj s := rfl

theorem natural_ofReindex (i : κ) {s s' : B} (a : s ⟶ s') :
    mapFun ((ofReindex c X D).fn i i)
      (cell ((productFn (X.reindex c) (D := D.reindex c) (centralReindex c J) i).map a)) =
        cell ((productFn X J (c i)).map a) :=
  (isPairWord_endMap_ofReindex c (word_productMap (X.reindex c) (centralReindex c J) i a)).eq
    (word_productMap X J (c i) a) rfl rfl

theorem unit_ofReindex (i : κ) : mapFun ((ofReindex c X D).fn i i)
    (cell (productUnit (X.reindex c) (D := D.reindex c) (centralReindex c J) i).hom) =
      cell (productUnit X J (c i)).hom :=
  ((isPairWord_endMap_ofReindex c (word_productUnit (X.reindex c) (centralReindex c J) i)).cast
    ((ofReindex c X D).endMap_id i) rfl).eq (word_productUnit X J (c i)) rfl rfl

theorem mul_ofReindex (i : κ) (s s' : B) : mapFun ((ofReindex c X D).fn i i)
    (cell (productMul (X.reindex c) (D := D.reindex c) (centralReindex c J) i s s').hom) =
      cell (productMul X J (c i) s s').hom :=
  ((isPairWord_endMap_ofReindex c (word_productMul (X.reindex c) (centralReindex c J) i s s')).cast
    ((ofReindex c X D).endMap_comp i _ _) rfl).eq (word_productMul X J (c i) s s') rfl rfl

theorem half_ofReindex (s : B) {i j : κ} (P : (relativeProduct (X.reindex c) (D.reindex c)).hom i j)
    {Q : (relativeProduct X D).hom (c i) (c j)} (hQ : (ofReindex c X D).obj i j P = Q) :
    mapFun ((ofReindex c X D).fn i j)
      (cell (productHalf (X.reindex c) (D := D.reindex c) (centralReindex c J) s P).hom) =
      cell (productHalf X J s Q).hom := by
  subst hQ
  exact ((isPairWord_ofReindex c (word_productHalf (X.reindex c) (centralReindex c J) s P)).cast
    (Functor.congr_obj ((ofReindex c X D).actRight_comp_fn P) _)
    (Functor.congr_obj ((ofReindex c X D).actLeft_comp_fn P) _)).eq
      (word_productHalf X J s _) rfl rfl

theorem carries_ofReindex : Carries
    (X := (⟨relativeProduct (X.reindex c) (D.reindex c),
      productCentral (X.reindex c) (D := D.reindex c) (centralReindex c J)⟩ : CentralCat k κ B))
    (Y := (⟨relativeProduct X D, productCentral X J⟩ : CentralCat k ι B).reindex c)
    (reindexProduct c X D).hom where
  obj := endMap_ofReindex_productFn c J
  map i _ _ a := natural_ofReindex c J i a
  unit := unit_ofReindex c J
  mul := mul_ofReindex c J
  half s _ _ P := half_ofReindex c J s P rfl

variable (X) {t : E ⥤ B} [t.Braided] [t.Additive] [t.Linear k] (V : CentralCat.{w, u} k ι B)

variable (t) in
/-- The relative tensor product of restrictions is isomorphic to the restriction of the relative
tensor product. -/
noncomputable def productOverReindex :
    productOver (X.reindex c) t (V.reindex c) ≅ (productOver X t V).reindex c :=
  (carries_ofReindex c (X := X) (D := restricted t V) V.central).toIso

theorem cell_compatIso_productOverReindex (i : κ) (s : B) :
    cell (compatIso (productOverReindex c X t V).hom i s).hom = 1 :=
  (carries_ofReindex c (X := X) (D := restricted t V) V.central).cell_compatIso i s

theorem productOver_reindex_id :
    productOver (X.reindex id) t (V.reindex id) = productOver X t V := rfl

theorem productOver_reindex_reindex {μ : Type} (d : μ → κ) :
    productOver (X.reindex (c ∘ d)) t (V.reindex (c ∘ d)) =
      productOver ((X.reindex c).reindex d) t ((V.reindex c).reindex d) := rfl

theorem productOverReindex_id : (productOverReindex id X t V).hom ≍ 𝟙 (productOver X t V) :=
  heq_of_functor (productOver_reindex_id X V) rfl (reindexProduct_id X _)
    (cell_compatIso_productOverReindex id X V) (cell_compatIso_id _)

theorem productOverReindex_comp {μ : Type} (d : μ → κ) : (productOverReindex (c ∘ d) X t V).hom ≍
    (productOverReindex d (X.reindex c) t (V.reindex c)).hom ≫
      CentralCat.reindexHom d (productOverReindex c X t V).hom := by
  refine heq_of_functor (productOver_reindex_reindex c X V d) rfl (reindexProduct_comp c X _ d)
    (cell_compatIso_productOverReindex (c ∘ d) X V) fun i e => cell_compatIso_comp_eq_one
      (cell_compatIso_productOverReindex d _ _ i e)
      (cell_compatIso_productOverReindex c X V (d i) e)

section

variable {E₁ : Type v'} [Category.{u} E₁] [Preadditive E₁] [Linear k E₁] [MonoidalCategory E₁]
  [BraidedCategory E₁] [IsMultifusion k E₁] {s : E ⥤ E₁} [s.Braided] [s.Additive] [s.Linear k]
  {t₁ : E₁ ⥤ B} [t₁.Braided] [t₁.Additive] [t₁.Linear k] {X : CentralCat.{w, u} k ι E}
  {Y : CentralCat.{w, u} k ι E₁} {V W : CentralCat.{w, u} k ι B}

theorem productOverReindex_naturality (f : t ≅ s ⋙ t₁) [NatTrans.IsMonoidal f.hom]
    (Φ : X ⟶ restricted s Y) (Ψ : V ⟶ W) :
    mapOver f (X := X.reindex c) (Y := Y.reindex c) (CentralCat.reindexHom c Φ)
        (CentralCat.reindexHom c Ψ) ≫ (productOverReindex c Y t₁ W).hom =
      (productOverReindex c X t V).hom ≫ CentralCat.reindexHom c (mapOver f Φ Ψ) := by
  have hf := mapProduct_comp_reindexProduct c Φ (spread f Ψ) (Φ' := CentralCat.reindexHom c Φ)
    (Γ' := CentralCat.reindexHom c (spread f Ψ)) rfl rfl
  refine comp_eq_comp_of_functor hf (cell_compatIso_productOverReindex c Y W)
    (cell_compatIso_productOverReindex c X V) fun i e => ?_
  have h₁ := isPairWord_endMap_ofReindex c (X := Y) (D := restricted t₁ W) (i := i)
    (liesOver_mapOver f (X := X.reindex c) (Y := Y.reindex c) (CentralCat.reindexHom c Φ)
      (CentralCat.reindexHom c Ψ) i e)
  have h₃ := congrArg (fun F => LinearGrayCat.Functor.endMap F i) hf
  have h₄ := Functor.congr_obj ((LinearGrayCat.Functor.endMap_comp_eq _ _ i).symm.trans
    (h₃.trans (LinearGrayCat.Functor.endMap_comp_eq _ _ i)))
      ((productFn (X.reindex c) (V.reindex c).central i).obj e)
  exact (h₁.cast h₄ rfl).eq (liesOver_mapOver f Φ Ψ (c i) e) rfl rfl

end

end FurtherProofs.RelativeProduct
