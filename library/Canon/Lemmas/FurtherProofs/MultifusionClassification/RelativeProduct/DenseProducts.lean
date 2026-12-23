import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Along

/-!
# Dense embeddings of relative tensor products

The relative tensor product of two dense embeddings of linear Gray categories is a dense embedding.

## Main results

* `RelativeProduct.isDenseEmbedding_mapProduct`: products of dense embeddings.
* `MultifusionClassification.isDenseEmbedding_overMap`: products over super vector spaces.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs

namespace RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct exists_homObject restricted IsDenseEmbedding)

section

variable {k : Type w} [Field k] [IsAlgClosed k] {ι ι' : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}
  (F : EquivariantFun t X Y i j i' j') (G : EquivariantFun t D D' i j i' j')
  {d d' : D.toGrayCat.hom i j}

/-- The value of an object of morphisms maps to the object of morphisms of the values. -/
noncomputable def mapHomObject (g g' : d ⟶ d') : t.obj (homObject D g g') ⟶
    homObject D' ((G.fn.map d d').obj g) ((G.fn.map d d').obj g') :=
  classify D' (G.mapSnd (eval D g g'))

theorem classify_mapSnd {g g' : d ⟶ d'} {e : E} (b : act D d e ≫ g ⟶ g') :
    classify D' (G.mapSnd b) = t.map (classify D b) ≫ mapHomObject G g g' := by
  refine (eq_classify D' ?_).symm
  have e₁ : mapFun G.fn (right g (actMap D d (classify D b))) = _ := mapFun_right _ _ _
  rw [actMap, CategoryTheory.Functor.map_comp, cell_comp, map_mul, mul_assoc]
  refine (congrArg _ (classify_eval D' _)).trans ?_
  rw [G.cell_mapSnd, G.cell_mapSnd, ← classify_eval D b, map_mul, e₁, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * _) ((map_mul _ _ _).symm.trans
    ((congrArg _ (G.inv_natural d (classify D b)).symm).trans (map_mul _ _ _)))

theorem bijective_classify {g g' : d ⟶ d'} {e : E} :
    Function.Bijective (classify D : (act D d e ≫ g ⟶ g') → _) :=
  (Equiv.ofBijective _ ((exists_homObject D g g').choose_spec.choose_spec e)).symm.bijective

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E'] in
theorem bijective_mapSnd [(G.fn.map d d').Full] [(G.fn.map d d').Faithful] (g g' : d ⟶ d') (e : E) :
    Function.Bijective fun b : act D d e ≫ g ⟶ g' => G.mapSnd b := by
  let a : act D' (G.obj d) (t.obj e) ≫ (G.fn.map d d').obj g ≅
      (G.fn.map d d').obj (act D d e ≫ g) :=
    whiskerRightIso (G.iso d e).symm _ ≪≫ eqToIso (G.fn.map_comp _ _).symm
  have h : (fun b : act D d e ≫ g ⟶ g' => G.mapSnd b) = fun b => a.hom ≫ (G.fn.map d d').map b :=
    funext fun b => (Category.assoc _ _ _).symm
  rw [h]
  exact a.symm.homFromEquiv.bijective.comp
    ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (G.fn.map d d')).map_bijective _ _)

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E'] in
theorem bijective_mapFst [(G.fn.map d d').Full] [(G.fn.map d d').Faithful] (g g' : d ⟶ d') (e : E) :
    Function.Bijective fun a : g ⟶ g' ≫ act D d' e => G.mapFst a := by
  let a : (G.fn.map d d').obj (g' ≫ act D d' e) ≅
      (G.fn.map d d').obj g' ≫ act D' (G.obj d') (t.obj e) :=
    eqToIso (G.fn.map_comp _ _) ≪≫ whiskerLeftIso _ (G.iso d' e)
  exact a.homToEquiv.bijective.comp
    ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (G.fn.map d d')).map_bijective _ _)

/-- If the 2-functor is bijective on 2-morphisms, it carries objects of morphisms to these. -/
theorem isIso_mapHomObject [t.IsEquivalence] [(G.fn.map d d').Full] [(G.fn.map d d').Faithful]
    (g g' : d ⟶ d') : IsIso (mapHomObject G g g') := by
  have h (e : E) :
      Function.Bijective fun u : e ⟶ homObject D g g' => t.map u ≫ mapHomObject G g g' := by
    refine (Function.Bijective.of_comp_iff _ (bijective_classify (D := D) (e := e))).1 ?_
    have h₀ : classify D' ∘ (fun b : act D d e ≫ g ⟶ g' => G.mapSnd b) =
        (fun u => t.map u ≫ mapHomObject G g g') ∘ classify D := funext (classify_mapSnd G)
    exact h₀ ▸ bijective_classify.comp (bijective_mapSnd G g g' e)
  let φ := t.objObjPreimageIso (homObject D' ((G.fn.map d d').obj g) ((G.fn.map d d').obj g'))
  obtain ⟨u, hu : t.map u ≫ _ = φ.hom⟩ := (h _).surjective φ.hom
  have h₁ : (φ.inv ≫ t.map u) ≫ mapHomObject G g g' = 𝟙 _ := by
    rw [Category.assoc, hu, φ.inv_hom_id]
  refine ⟨φ.inv ≫ t.map u, ?_, h₁⟩
  obtain ⟨v, hv⟩ := t.map_surjective (mapHomObject G g g' ≫ φ.inv ≫ t.map u)
  have h₂ : v = 𝟙 _ := (h _).injective (by
    rw [hv, Category.assoc, h₁, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  rw [← hv, h₂, CategoryTheory.Functor.map_id]

theorem TwoHom.bijective_map {P Q : Pair X D i j} [t.IsEquivalence]
    [(F.fn.map P.fst Q.fst).Full] [(F.fn.map P.fst Q.fst).Faithful]
    [(G.fn.map P.snd Q.snd).Full] [(G.fn.map P.snd Q.snd).Faithful] (p q : PairHom P Q) :
    Function.Bijective (TwoHom.map F G : TwoHom p q → _) := by
  have := isIso_mapHomObject G p.snd q.snd
  let a := whiskerLeftIso ((F.fn.map P.fst Q.fst).obj q.fst)
    ((centralAct Y _).mapIso (asIso (mapHomObject G p.snd q.snd)))
  exact a.homToEquiv.bijective.comp (bijective_mapFst F p.fst q.fst _)

end

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k]
  [t.IsEquivalence] {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι E'}

/-- **The relative tensor product of two dense embeddings is a dense embedding.** -/
theorem isDenseEmbedding_mapProduct {Φ : X ⟶ restricted t Y} (hΦ : IsDenseEmbedding (under Φ))
    {Ψ : D ⟶ restricted t D'} (hΨ : IsDenseEmbedding (under Ψ)) :
    IsDenseEmbedding (mapProduct Φ Ψ) := by
  have h {i j : ι} (P Q : (relativeProduct X D).hom i j) (p q : P ⟶ Q) :
      Function.Bijective fun α : p ⟶ q => (((mapProduct Φ Ψ).fn i j).map P Q).map α := by
    let F := (EquivariantFun.ofHom Φ i j).fn
    let G := (EquivariantFun.ofHom Ψ i j).fn
    have : (F.map (Pair.fst P) (Pair.fst Q)).Faithful := hΦ.faithful _ _
    have : (F.map (Pair.fst P) (Pair.fst Q)).Full := hΦ.full _ _
    have : (G.map (Pair.snd P) (Pair.snd Q)).Faithful := hΨ.faithful _ _
    have : (G.map (Pair.snd P) (Pair.snd Q)).Full := hΨ.full _ _
    exact TwoHom.bijective_map (EquivariantFun.ofHom Φ i j) (EquivariantFun.ofHom Ψ i j) p q
  refine ⟨fun P Q => ⟨fun {p q} => (h P Q p q).injective⟩,
    fun P Q => ⟨fun {p q} => (h P Q p q).surjective⟩, fun {i j P Q} p => ?_, fun {i j} P => ?_⟩
  · obtain ⟨f, ⟨r⟩⟩ := hΦ.exists_retract (PairHom.fst p)
    obtain ⟨g, ⟨s⟩⟩ := hΨ.exists_retract (PairHom.snd p)
    exact ⟨PairHom.mk f g, ⟨pairRetract r s⟩⟩
  · obtain ⟨x, l, r, ⟨e⟩⟩ := hΦ.exists_retract_id (Pair.fst P)
    obtain ⟨y, l', r', ⟨e'⟩⟩ := hΨ.exists_retract_id (Pair.snd P)
    exact ⟨Pair.mk x y, PairHom.mk l l', PairHom.mk r r', ⟨pairRetract e e'⟩⟩

end RelativeProduct

namespace MultifusionClassification

/-- Products over super vector spaces of dense embeddings are dense embeddings. -/
theorem isDenseEmbedding_overMap {k : Type u} [Field k] [IsAlgClosed k] {ι : Type}
    {X X' V V' : CentralCat.{u, u} k ι (SuperVec k).1} {Φ : X ⟶ X'}
    (hΦ : IsDenseEmbedding Φ.functor) {Ψ : V ⟶ V'} (hΨ : IsDenseEmbedding Ψ.functor) :
    IsDenseEmbedding (overMap Φ Ψ).functor :=
  RelativeProduct.isDenseEmbedding_mapProduct hΦ hΨ

theorem isDenseEmbedding_id {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) :
    IsDenseEmbedding (𝟙 D) where
  faithful x y := inferInstanceAs (𝟭 (x ⟶ y)).Faithful
  full x y := inferInstanceAs (𝟭 (x ⟶ y)).Full
  exists_retract h := ⟨h, ⟨.refl h⟩⟩
  exists_retract_id y := ⟨y, 𝟙 y, 𝟙 y, ⟨.ofIso (λ_ _).symm⟩⟩

end MultifusionClassification

end FurtherProofs
