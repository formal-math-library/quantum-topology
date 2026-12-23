import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.LocalizationAdjunctionOfAdjoint
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Canon.Lemmas.InfinityCat.SegalOfLocalization
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Functors to diagrams of sets in a model of (∞,n)-categories

Sets are (∞,n)-categories with only identity morphisms, and the set of connected components is left
adjoint to this inclusion. The adjunction passes to every localisation `C` of the category of
complete n-fold Segal spaces at the levelwise weak equivalences, and from there to diagrams in `C`.
So the maps up to homotopy from the image in `C` of a diagram to that of a diagram of sets are the
natural transformations.

## Main definitions and results

* `HigherCat.InftyNCat.ofSet`, `HigherCat.InftyNCat.componentSet`: sets as (∞,n)-categories, and
  the set of connected components.
* `HigherCat.InftyNCat.exists_equiv_diagramFunctor`: the maps to a diagram of sets.
* `HigherCat.InftyNCat.nonempty_iso_of_diagramFunctor`: diagrams of sets with equivalent images are
  isomorphic.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory MonoidalClosed SSet
open CobordismGeneral.Localisation

/-- Let the square of the right adjoints `r` and `r'` commute up to isomorphism, and that of the
left adjoints, and let the functor between their sources be fully faithful. Then the functor `P`
between the targets is bijective on morphisms to the values of `r`. -/
theorem CategoryTheory.Adjunction.exists_equiv_of_iso {A B V W : Type*} [Category* A] [Category* B]
    [Category* V] [Category* W] {P : A ⥤ V} {Q : B ⥤ W} {l : A ⥤ B} {r : B ⥤ A} {l' : V ⥤ W}
    {r' : W ⥤ V} (a : l ⊣ r) (a' : l' ⊣ r') (e : r ⋙ P ≅ Q ⋙ r') (e' : P ⋙ l' ≅ l ⋙ Q)
    (hQ : Q.FullyFaithful) (x : A) :
    ∃ ψ : ∀ s : B, (P.obj x ⟶ P.obj (r.obj s)) ≃ (x ⟶ r.obj s),
      ∀ {s' s : B} (i : s' ⟶ s) (f : P.obj x ⟶ P.obj (r.obj s')),
        ψ s (f ≫ P.map (r.map i)) = ψ s' f ≫ r.map i := by
  refine ⟨fun s => (e.app s).homToEquiv.trans ((a'.homEquiv _ _).symm.trans
    ((e'.app x).homFromEquiv.trans (hQ.homEquiv.symm.trans (a.homEquiv x s)))),
    fun {s' s} i f => ?_⟩
  have h : (f ≫ P.map (r.map i)) ≫ e.hom.app s = (f ≫ e.hom.app s') ≫ r'.map (Q.map i) := by
    have := e.hom.naturality i
    simp only [Functor.comp_map] at this
    simp [this]
  simp only [Equiv.trans_apply, Iso.homToEquiv_apply, Iso.app_hom, h]
  rw [a'.homEquiv_naturality_right_symm, ← a.homEquiv_naturality_right]
  congr 1
  apply hQ.homEquiv.injective
  simp [Functor.FullyFaithful.homEquiv]

namespace InfinityCat

/-- Restricting along a functor before a map out of a nerve, for large categories. -/
theorem comp_nerveHoFunctor_large {J K : Type u} [Category.{v} J] [Category.{v} K]
    {X : SSet.{max u v}} (F : K ⥤ J) (φ : nerve J ⟶ X) :
    F ⋙ nerveHoFunctor φ = nerveHoFunctor (nerveMap F ≫ φ) := by
  have h₀ : ∀ i, (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm i) = nerveEquiv.symm (F.obj i) :=
    fun i => ComposableArrows.ext₀ rfl
  refine CategoryTheory.Functor.ext
    (fun i => congrArg (fun v : (nerve J) _⦋0⦌ =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) (φ.app (op ⦋0⦌) v)) (h₀ i).symm)
    fun i j f => ?_
  exact homMk_congr ((nerve.edgeMk (F.map f)).map φ) ((nerve.edgeMk f).map (nerveMap F ≫ φ))
    (congrArg (fun v : (nerve J) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ i).symm)
    (congrArg (fun v : (nerve J) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ j))
    (congrArg (fun v : (nerve J) _⦋1⦌ => φ.app (op ⦋1⦌) v) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- Composition with naturally equivalent functors gives naturally equivalent functors. -/
theorem areNaturallyEquivalent_ihom_map (K : SSet.{u}) {C D : SSet.QCat.{u}} {f g : C ⟶ D}
    (h : AreNaturallyEquivalent f.hom g.hom) :
    AreNaturallyEquivalent ((ihom K).map f.hom) ((ihom K).map g.hom) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨postcompTransformation K H, ι₀_postcompTransformation K h₀,
    ι₁_postcompTransformation K h₁, isInvertibleTransformation_postcompTransformation K h₀ h₁ hH⟩

/-! ### Strict diagrams -/

section

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] {J : Type} [SmallCategory J]
  {C D : SSet.{u + 1}}

/-- The images of diagrams under a composite. -/
theorem diagramMap_comp (L : nerve A ⟶ C) (f : C ⟶ D) :
    diagramMap J (L ≫ f) = diagramMap J L ≫ (ihom (bigNerve.{u} J)).map f := by
  rw [diagramMap, diagramMap, Category.assoc, ← Functor.map_comp]

/-- The images of the composites of diagrams with a functor. -/
theorem nerveMap_whiskeringRight_comp_diagramMap (r : A ⥤ B) (L : nerve B ⟶ C) :
    nerveMap ((Functor.whiskeringRight J A B).obj r) ≫ diagramMap J L =
      diagramMap J (nerveMap r ≫ L) := by
  rw [diagramMap, diagramMap, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext q c
  change SSet.yonedaEquiv (curry (chainFamily (q := q.unop)
    ((c : ComposableArrows (J ⥤ A) q.unop.len) ⋙ (Functor.whiskeringRight J A B).obj r))) =
      ((ihom (bigNerve.{u} J)).map (nerveMap r)).app _
        (SSet.yonedaEquiv (curry (chainFamily (q := q.unop) c)))
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_right]
  refine congrArg (fun z => SSet.yonedaEquiv (curry z)) ?_
  ext d x
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (r.map_comp _ _).symm

/-- The functors on strict diagrams of naturally equivalent maps are isomorphic. -/
theorem nonempty_iso_diagramFunctor {C : SSet.QCat.{u + 1}} {L L' : nerveQCat A ⟶ C}
    (h : AreNaturallyEquivalent L.hom L'.hom) (J : Type) [SmallCategory J] :
    Nonempty (diagramFunctor J L.hom ≅ diagramFunctor J L'.hom) := by
  have : Quasicategory ((ihom (bigNerve.{u} J)).obj (nerveQCat A).obj) :=
    (funQCat (bigNerve.{u} J) (nerveQCat A)).property
  have : Quasicategory ((ihom (bigNerve.{u} J)).obj C.obj) := (funQCat (bigNerve.{u} J) C).property
  obtain ⟨m⟩ := (areNaturallyEquivalent_ihom_map (bigNerve.{u} J) h).nonempty_iso_hoFunctor
  have e : ∀ M : nerveQCat A ⟶ C, nerveHoFunctor (diagramFamily A J) ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map ((ihom (bigNerve.{u} J)).map M.hom)) =
        diagramFunctor J M.hom := fun M => nerveHoFunctor_comp _ _
  exact ⟨eqToIso (e L).symm ≪≫ Functor.isoWhiskerLeft _ m ≪≫ eqToIso (e L')⟩

end

section

variable {D : Type 1} [Category.{0} D] {J : Type} [SmallCategory J]

/-- The comparison from chains of diagrams to diagrams in a nerve is that of functors of nerves. -/
theorem diagramFamily_eq_ofFunctorNerve :
    diagramFamily D J = FunctorNerve.ofFunctorNerve J D := by
  ext q c
  have h : chainFamily (q := q.unop) c =
      (bigNerve.{0} J ◁ SSet.yonedaEquiv.symm c) ≫ FunctorNerve.evalNerve J D := by
    ext d x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  change SSet.yonedaEquiv (curry (chainFamily (q := q.unop) c)) = _
  rw [h, curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Up to homotopy the diagrams in the nerve of a category are the diagrams in the category. -/
instance isEquivalence_diagramFunctor_id : (diagramFunctor J (𝟙 (nerve D))).IsEquivalence := by
  let E : nerve (J ⥤ D) ≅ (ihom (bigNerve.{0} J)).obj (nerve D) :=
    ⟨diagramFamily D J, FunctorNerve.toFunctorNerve J D,
      by rw [diagramFamily_eq_ofFunctorNerve]; exact FunctorNerve.ofFunctorNerve_toFunctorNerve,
      by rw [diagramFamily_eq_ofFunctorNerve]; exact FunctorNerve.toFunctorNerve_ofFunctorNerve⟩
  have h : diagramFunctor J (𝟙 (nerve D)) =
      nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map E.hom) := by
    have hE : diagramMap J (𝟙 (nerve D)) = E.hom := by
      rw [diagramMap, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (congrArg nerveHoFunctor hE).trans (nerveHoFunctor_comp (𝟙 _) E.hom).symm
  rw [h]
  have : (Truncated.mapHomotopyCategory ((truncation 2).map E.hom)).IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso E)).isEquivalence_functor
  infer_instance

end

end InfinityCat

/-! ### Sets as (∞,n)-categories -/

namespace HigherCat.InftyNCat

open InfinityCat

variable (n : ℕ)

/-- Sets as (∞,n)-categories with only identity morphisms. -/
def ofSet : Type u ⥤ InftyNCat.{u} n :=
  ObjectProperty.lift _ (discrete ⋙ Functor.const _)
    fun S => isCompleteNFoldSegal_const_of_kanComplex n (discrete.obj S)

/-- The set of connected components of a complete n-fold Segal space. -/
noncomputable def componentSet : InftyNCat.{u} n ⥤ Type u :=
  ObjectProperty.ι _ ⋙ colim ⋙ colim

/-- The set of connected components is left adjoint to the inclusion of sets. -/
noncomputable def componentSetAdjunction : componentSet.{u} n ⊣ ofSet.{u} n :=
  ((colimConstAdj (J := (Fin n → SimplexCategory)ᵒᵖ) (C := SSet.{u})).comp
    (colimConstAdj (J := SimplexCategoryᵒᵖ) (C := Type u))).restrictFullyFaithful
      (ObjectProperty.fullyFaithfulι _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- Levelwise weak equivalences are bijective on connected components. -/
theorem isInvertedBy_componentSet :
    (levelwiseWeakEquivalences.{u} n).IsInvertedBy (componentSet n) := by
  have hset : ∀ S : Type u,
      IsIso ((NUpleSimplicialSpace.toComponents n).app ((ofSet n).obj S).obj) := fun S =>
    NUpleSimplicialSpace.isIso_toComponents_app _ fun _ => isIso_toComponentsSSet_app_discrete _
  intro X Y w hw
  refine (isIso_iff_coyoneda_map_bijective _).2 fun S => ?_
  have := hset S
  let a := componentSetAdjunction.{u} n
  let W := levelwiseWeakEquivalences.{u} n
  have := Localization.inverts W.Q W w hw
  have h : Function.Bijective fun f : Y ⟶ (ofSet n).obj S => w ≫ f := by
    rw [← (bijective_Q_map X ((ofSet n).obj S)).of_comp_iff']
    have e : (fun f : X ⟶ (ofSet n).obj S => W.Q.map f) ∘ (fun f : Y ⟶ (ofSet n).obj S => w ≫ f) =
        (fun φ => W.Q.map w ≫ φ) ∘ fun f : Y ⟶ (ofSet n).obj S => W.Q.map f :=
      funext fun f => W.Q.map_comp w f
    rw [e]
    exact ((isIso_iff_coyoneda_map_bijective _).1 inferInstance _).comp (bijective_Q_map Y _)
  have e : (fun f : (componentSet n).obj Y ⟶ S => (componentSet n).map w ≫ f) =
      (a.homEquiv X S).symm ∘ (fun f => w ≫ f) ∘ a.homEquiv Y S := by
    funext f
    simp [Adjunction.homEquiv_naturality_left_symm]
  rw [e]
  exact (a.homEquiv X S).symm.bijective.comp (h.comp (a.homEquiv Y S).bijective)

variable {n}

/-- In every localisation at the levelwise weak equivalences the set of connected components is
left adjoint to the inclusion of sets. -/
theorem exists_adjunction_of_isLocalizationAt {C : SSet.QCat.{u + 1}}
    {L : nerveQCat (InftyNCat.{u} n) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (levelwiseWeakEquivalences.{u} n)) L.hom) :
    ∃ (l : C ⟶ nerveQCat (Type u)) (r : nerveQCat (Type u) ⟶ C),
      AreNaturallyEquivalent (L.hom ≫ l.hom) (nerveMap (componentSet n)) ∧
        AreNaturallyEquivalent r.hom (nerveMap (ofSet n) ≫ L.hom) ∧
          Nonempty (InfinityCat.Adjunction l r) := by
  have hj : IsLocalizationAt (nerveEdges (⊥ : MorphismProperty (Type u)))
      (𝟙 (nerveQCat (Type u)) : nerveQCat (Type u) ⟶ _).hom :=
    isLocalizationAt_id_of_invertible fun e he => False.elim he
  refine exists_adjunction_of_adjoint hL hj (componentSetAdjunction.{u} n) (fun X Y f hf => ?_)
    fun _ _ _ h => False.elim h
  have := isInvertedBy_componentSet n f hf
  exact isInvertibleEdge_nerve_mk₁ ((componentSet n).map f)

variable {C : SSet.QCat.{1}} {L : nerveQCat (InftyNCat.{0} n) ⟶ C} {J : Type} [SmallCategory J]

/-- The maps up to homotopy from the image in a model of a diagram `A` to the image of a diagram of
sets are the natural transformations, naturally in the diagram of sets. -/
theorem exists_equiv_diagramFunctor
    (hL : IsLocalizationAt (nerveEdges (levelwiseWeakEquivalences.{0} n)) L.hom)
    (A : J ⥤ InftyNCat.{0} n) :
    ∃ ψ : ∀ S : J ⥤ Type, ((diagramFunctor J L.hom).obj A ⟶
        (diagramFunctor J L.hom).obj (S ⋙ ofSet n)) ≃ (A ⟶ S ⋙ ofSet n),
      ∀ {S' S : J ⥤ Type} (i : S' ⟶ S) (f), ψ S (f ≫ (diagramFunctor J L.hom).map
        (Functor.whiskerRight i (ofSet n))) = ψ S' f ≫ Functor.whiskerRight i (ofSet n) := by
  obtain ⟨l, r, hl, hr, ⟨a⟩⟩ := exists_adjunction_of_isLocalizationAt hL
  obtain ⟨e⟩ := nonempty_iso_diagramFunctor (L := r) (L' := nerveQCatMap (ofSet n) ≫ L) hr J
  obtain ⟨e'⟩ := nonempty_iso_diagramFunctor (L := L ≫ l) (L' := nerveQCatMap (componentSet n)) hl J
  have h₁ : (Functor.whiskeringRight J Type (InftyNCat.{0} n)).obj (ofSet n) ⋙
      diagramFunctor J L.hom = diagramFunctor J (nerveMap (ofSet n) ≫ L.hom) :=
    (comp_nerveHoFunctor_large _ (diagramMap J L.hom)).trans
      (congrArg nerveHoFunctor (nerveMap_whiskeringRight_comp_diagramMap (ofSet n) L.hom))
  have h₂ : diagramFunctor J (𝟙 (nerve Type)) ⋙ HoCat.functor (funQCatMap (bigNerve.{0} J) r) =
      diagramFunctor J r.hom :=
    (nerveHoFunctor_comp (diagramMap J (𝟙 (nerve Type))) _).trans
      (congrArg nerveHoFunctor ((diagramMap_comp (𝟙 (nerve Type)) r.hom).symm.trans
        (congrArg (diagramMap J) (Category.id_comp r.hom))))
  have h₃ : diagramFunctor J L.hom ⋙ HoCat.functor (funQCatMap (bigNerve.{0} J) l) =
      diagramFunctor J (L.hom ≫ l.hom) :=
    (nerveHoFunctor_comp (diagramMap J L.hom) _).trans
      (congrArg nerveHoFunctor (diagramMap_comp L.hom l.hom).symm)
  have h₄ : (Functor.whiskeringRight J (InftyNCat.{0} n) Type).obj (componentSet n) ⋙
      diagramFunctor J (𝟙 (nerve Type)) = diagramFunctor J (nerveMap (componentSet n)) :=
    (comp_nerveHoFunctor_large _ (diagramMap J (𝟙 (nerve Type)))).trans
      (congrArg nerveHoFunctor ((nerveMap_whiskeringRight_comp_diagramMap (componentSet n)
        (𝟙 (nerve Type))).trans (congrArg (diagramMap J) (Category.comp_id _))))
  have hf : (diagramFunctor J (𝟙 (nerve Type))).FullyFaithful := .ofFullyFaithful _
  exact ((componentSetAdjunction n).whiskerRight J).exists_equiv_of_iso
    (a.funQCat (bigNerve.{0} J)).homotopyCategoryAdjunction
    (eqToIso h₁ ≪≫ e.symm ≪≫ eqToIso h₂.symm) (eqToIso h₃ ≪≫ e' ≪≫ eqToIso h₄.symm) hf A

/-- Every functor between sets, as (∞,n)-categories, comes from exactly one map of sets. -/
def fullyFaithfulOfSet : (ofSet.{u} n).FullyFaithful where
  preimage {S T} f := ↾fun x : S => (f.hom.app (op (zeroIndex n))).app (op ⦋0⦌) x
  map_preimage {S T} f := by
    apply ObjectProperty.hom_ext
    ext K Δ x
    let i : K ⟶ op (zeroIndex n) := (show zeroIndex n ⟶ K.unop from fun j =>
      SimplexCategory.const ⦋0⦌ (K.unop j) 0).op
    let j : Δ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
    exact (NatTrans.naturality_apply (f.hom.app (op (zeroIndex n))) j x).trans
      (congrArg (fun t => t.app Δ x) (f.hom.naturality i))
  preimage_map _ := rfl

/-- Diagrams of sets whose images in a model are equivalent are isomorphic. -/
theorem nonempty_iso_of_diagramFunctor
    (hL : IsLocalizationAt (nerveEdges (levelwiseWeakEquivalences.{0} n)) L.hom) {S T : J ⥤ Type}
    (e : (diagramFunctor J L.hom).obj (S ⋙ ofSet n) ≅
      (diagramFunctor J L.hom).obj (T ⋙ ofSet n)) : Nonempty (S ≅ T) := by
  obtain ⟨ψ, hψ⟩ := exists_equiv_diagramFunctor hL (S ⋙ ofSet n)
  obtain ⟨ψ', hψ'⟩ := exists_equiv_diagramFunctor hL (T ⋙ ofSet n)
  let W := (fullyFaithfulOfSet (n := n)).whiskeringRight J
  let E : ∀ X, (T ⟶ X) ≃ (S ⟶ X) := fun X => W.homEquiv.trans ((ψ' X).symm.trans
    (e.symm.homFromEquiv.trans ((ψ X).trans W.homEquiv.symm)))
  refine ⟨(Coyoneda.fullyFaithful.preimageIso (NatIso.ofComponents (fun X => (E X).toIso)
    fun {X X'} i => ?_)).unop⟩
  ext f
  let G := diagramFunctor J L.hom
  have h₁ : ∀ Z (g : T ⟶ Z), Functor.whiskerRight (E Z g) (ofSet n) =
      ψ Z (e.hom ≫ (ψ' Z).symm (Functor.whiskerRight g (ofSet n))) := fun Z g =>
    W.homEquiv.apply_symm_apply _
  have h₂ : (ψ' X').symm (Functor.whiskerRight (f ≫ i) (ofSet n)) =
      (ψ' X).symm (Functor.whiskerRight f (ofSet n)) ≫
        G.map (Functor.whiskerRight i (ofSet n)) := by
    rw [Equiv.symm_apply_eq, hψ', Equiv.apply_symm_apply, Functor.whiskerRight_comp]
  refine W.homEquiv.injective ?_
  refine (h₁ X' (f ≫ i)).trans ?_
  rw [h₂, ← Category.assoc, hψ, ← h₁]
  exact (Functor.whiskerRight_comp _ _ _).symm

end HigherCat.InftyNCat
