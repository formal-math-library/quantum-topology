import Canon.DerivedGeometry.RelativeMappingStack
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.IntegralTransform.Surface.Proofs.MapsOut
import Canon.Lemmas.IntegralTransform.Surface.Proofs.Power
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Mapping stacks over a base as a functor of the source

The mapping stack over `S` out of a space is contravariant in the space, strictly functorially.
Over a vertex of the base its fibre is the homotopy fibre product of the maps into the fibre of
the source with the constant maps into the fibre of `S`.  So weak homotopy equivalences of spaces
go to maps that are weak homotopy equivalences on all fibres, and homotopy pushouts to squares
that are homotopy pullbacks on all fibres.

## Main definitions

* `IntegralTransform.Surface.mappingMap g f`: precomposition.
* `IntegralTransform.Surface.mappingFunctor f`: the mapping stacks over `S`, as a functor.

## Main results

* `IntegralTransform.Surface.isWeakEquivalence_mappingMap_fibre`: invariance.
* `IntegralTransform.Surface.isHomotopyPullback_mappingMap_fibre`: gluing.
* `IntegralTransform.Surface.isHomotopyPullback_proj_fibre_of_isEmpty`: gluing along the empty
  space gives products over the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite HigherCat InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S) {K K' K'' : SSet.{u + 1}}

/-- Precomposition of mapping stacks over the base. -/
def mappingMap (g : K ⟶ K') : mappingStackOver K' f ⟶ mappingStackOver K f :=
  ObjectProperty.homMk
    (pathFibreProduct.mapTerms (fibrewisePower.precomp g X.obj) (𝟙 S.obj)
      (fibrewisePower.precomp g S.obj) (fibrewisePower.map_precomp g f.hom)
      ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm))

/-- Precomposition is over the base. -/
@[reassoc]
theorem mappingMap_proj (g : K ⟶ K') :
    mappingMap f g ≫ mappingStackOver.proj K f = mappingStackOver.proj K' f :=
  ObjectProperty.hom_ext _ ((pathFibreProduct.mapTerms_snd _ _ _
    (fibrewisePower.map_precomp g f.hom)
    ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm)).trans
      (Category.comp_id _))

/-- Precomposition with the identity is the identity. -/
theorem mappingMap_id (K : SSet.{u + 1}) : mappingMap f (𝟙 K) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans ?_ pathFibreProduct.mapTerms_id
  simp only [mappingMap, fibrewisePower.precomp_id]
  rfl

/-- Precomposition is functorial. -/
theorem mappingMap_comp (g : K ⟶ K') (g' : K' ⟶ K'') :
    mappingMap f (g ≫ g') = mappingMap f g' ≫ mappingMap f g := by
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans ?_ (pathFibreProduct.mapTerms_comp (fibrewisePower.precomp g' X.obj) (𝟙 S.obj)
    (fibrewisePower.precomp g' S.obj) (fibrewisePower.map_precomp g' f.hom)
    ((fibrewisePower.const_precomp g' S.obj).trans (Category.id_comp _).symm)
    (fibrewisePower.precomp g X.obj) (𝟙 S.obj) (fibrewisePower.precomp g S.obj)
    (fibrewisePower.map_precomp g f.hom)
    ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm))
  simp only [mappingMap, fibrewisePower.precomp_comp, Category.comp_id]
  rfl

/-- **The mapping stacks over the base**, as a functor of the space to prestacks over `S`. -/
def mappingFunctor : SSet.{u + 1}ᵒᵖ ⥤ Over S where
  obj K := Over.mk (mappingStackOver.proj K.unop f)
  map g := Over.homMk (mappingMap f g.unop) (mappingMap_proj f g.unop)
  map_id K := by
    ext1
    exact mappingMap_id f K.unop
  map_comp g g' := by
    ext1
    exact mappingMap_comp f g'.unop g.unop

variable (s : (animatedAlgebras k) _⦋0⦌)

/-- The cospan over a vertex that computes the fibre of a mapping stack over the base. -/
abbrev fibreModel (K : SSet.{u + 1}) : SSet.{u + 1} :=
  hoPullback ((ihom K).map (fibreOverMap f.hom s)) (curry (snd K (fibreOver S.obj s)))

/-- Constant maps restrict to constant maps. -/
theorem curry_snd_pre (g : K ⟶ K') (V : SSet.{u + 1}) :
    curry (snd K' V) ≫ (MonoidalClosed.pre g).app V = 𝟙 V ≫ curry (snd K V) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry,
    whiskerRight_snd, Category.id_comp, uncurry_curry]

/-- The map of cospans over a vertex given by precomposition. -/
abbrev modelMap (g : K ⟶ K') : fibreModel f s K' ⟶ fibreModel f s K :=
  hoPullback.map ((MonoidalClosed.pre g).app _) (𝟙 _) ((MonoidalClosed.pre g).app _)
    ((MonoidalClosed.pre g).naturality _) (curry_snd_pre g _)

/-- The comparison of the model with the fibre. -/
def modelToFibre (K : SSet.{u + 1}) : fibreModel f s K ⟶ fibreOver (mappingStackOver K f).obj s :=
  hoPullback.map (fibrePower K X.obj s) (𝟙 _) (fibrePower K S.obj s)
      (fibrePower_map K f.hom s).symm
      ((fibrePower_const K S.obj s).symm.trans (Category.id_comp _).symm) ≫
    @inv _ _ _ _ (pathFibreProduct.toFibreHoPullback (mappingStack.map K f).hom
      (mappingStack.const K S).hom s) (pathFibreProduct.isIso_toFibreHoPullback _ _ _)

/-- **The fibres of a mapping stack over the base.** -/
theorem isWeakEquivalence_modelToFibre (K : SSet.{u + 1}) :
    IsWeakEquivalence (modelToFibre f s K) := by
  have := kanComplex_fibre_of_leftFibration X.property s
  have := kanComplex_fibre_of_leftFibration S.property s
  have : SSet.KanComplex (fibreOver (fibrewisePower K X.obj) s) :=
    kanComplex_fibre_of_leftFibration (mappingStack K X).property s
  have : SSet.KanComplex (fibreOver (fibrewisePower K S.obj) s) :=
    kanComplex_fibre_of_leftFibration (mappingStack K S).property s
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso _) _ _).comp
      (@isWeakEquivalence_of_isIso _ _ _ (@IsIso.inv_isIso _ _ _ _ _
        (pathFibreProduct.isIso_toFibreHoPullback _ _ _)))

/-- The comparison is natural in the space. -/
theorem modelToFibre_mappingMap (g : K ⟶ K') :
    modelToFibre f s K' ≫ fibreOverMap (mappingMap f g).hom s =
      modelMap f s g ≫ modelToFibre f s K := by
  have h : fibreOverMap (mappingMap f g).hom s ≫ pathFibreProduct.toFibreHoPullback
        (mappingStack.map K f).hom (mappingStack.const K S).hom s =
      pathFibreProduct.toFibreHoPullback (mappingStack.map K' f).hom
          (mappingStack.const K' S).hom s ≫
        hoPullback.map (fibreOverMap (fibrewisePower.precomp g X.obj) s) (fibreOverMap (𝟙 S.obj) s)
          (fibreOverMap (fibrewisePower.precomp g S.obj) s)
          (pathFibreProduct.fibreMap_comm (fibrewisePower.map_precomp g f.hom) s)
          (pathFibreProduct.fibreMap_comm
            ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm) s) :=
    pathFibreProduct.toFibreHoPullback_map (mappingMap f g).hom
      (pathFibreProduct.mapTerms_fst _ _ _ (fibrewisePower.map_precomp g f.hom)
        ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm))
      (pathFibreProduct.mapTerms_snd _ _ _ (fibrewisePower.map_precomp g f.hom)
        ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm))
      (pathFibreProduct.mapTerms_homotopy _ _ _ (fibrewisePower.map_precomp g f.hom)
        ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm))
      (fibrewisePower.map_precomp g f.hom)
      ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm) s
  have hT := pathFibreProduct.isIso_toFibreHoPullback (mappingStack.map K f).hom
    (mappingStack.const K S).hom s
  have hT' := pathFibreProduct.isIso_toFibreHoPullback (mappingStack.map K' f).hom
    (mappingStack.const K' S).hom s
  apply (@cancel_mono _ _ _ _ _ (pathFibreProduct.toFibreHoPullback (mappingStack.map K f).hom
    (mappingStack.const K S).hom s) inferInstance _ _).1
  refine ((Category.assoc _ _ _).trans (congrArg (modelToFibre f s K' ≫ ·) h)).trans ?_
  unfold modelToFibre
  erw [Category.assoc, IsIso.inv_hom_id_assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  refine (hoPullback.map_comp ..).trans (Eq.trans ?_ (hoPullback.map_comp ..).symm)
  congr 1
  · exact fibrePower_precomp g X.obj s
  · simp [fibreOverMap, SSet.pullbackFibreMap]
  · exact fibrePower_precomp g S.obj s

/-- **Invariance.** A weak homotopy equivalence of spaces goes to a map of mapping stacks over
the base that is a weak homotopy equivalence on the fibres. -/
theorem isWeakEquivalence_mappingMap_fibre {g : K ⟶ K'} (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (fibreOverMap (mappingMap f g).hom s) := by
  have := kanComplex_fibre_of_leftFibration X.property s
  have := kanComplex_fibre_of_leftFibration S.property s
  have hm : IsWeakEquivalence (modelMap f s g) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hg.pre_app _) (isWeakEquivalence_id _)
      (hg.pre_app _) _ _
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_modelToFibre f s K') ?_
  rw [modelToFibre_mappingMap]
  exact hm.comp (isWeakEquivalence_modelToFibre f s K)

variable {A₀ A₁ A₂ P D : SSet.{u + 1}} {i : A₀ ⟶ A₁} {j : A₀ ⟶ A₂} {p : A₁ ⟶ P} {q : A₂ ⟶ P}

/-- **Gluing.** A homotopy pushout of spaces goes to a square of mapping stacks over the base
that is a homotopy pullback square on the fibres. -/
theorem isHomotopyPullback_mappingMap_fibre [Mono i] (sq : IsPushout i j p q) (r : P ⟶ D)
    (hr : IsWeakEquivalence r) {a : A₁ ⟶ D} {b : A₂ ⟶ D} (ha : p ≫ r = a) (hb : q ≫ r = b) :
    IsHomotopyPullback (fibreOverMap (mappingMap f a).hom s) (fibreOverMap (mappingMap f b).hom s)
      (fibreOverMap (mappingMap f i).hom s) (fibreOverMap (mappingMap f j).hom s) := by
  have := kanComplex_fibre_of_leftFibration X.property s
  have := kanComplex_fibre_of_leftFibration S.property s
  have hab : i ≫ a = j ≫ b := by rw [← ha, ← hb, sq.w_assoc]
  have hw : mappingMap f a ≫ mappingMap f i = mappingMap f b ≫ mappingMap f j := by
    rw [← mappingMap_comp, ← mappingMap_comp, hab]
  have hid : IsHomotopyPullback (𝟙 (fibreOver S.obj s)) (𝟙 _) (𝟙 _) (𝟙 _) :=
    .of_isWeakEquivalence_lift rfl (isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (IsPullback.of_horiz_isIso ⟨rfl⟩))
  have hM := IsHomotopyPullback.hoPullback_map
    (isHomotopyPullback_pre_desc sq r hr ha hb (fibreOver X.obj s)) hid
    (isHomotopyPullback_pre_desc sq r hr ha hb (fibreOver S.obj s))
    ((MonoidalClosed.pre a).naturality (fibreOverMap f.hom s))
    ((MonoidalClosed.pre b).naturality (fibreOverMap f.hom s))
    ((MonoidalClosed.pre i).naturality (fibreOverMap f.hom s))
    ((MonoidalClosed.pre j).naturality (fibreOverMap f.hom s))
    (curry_snd_pre a _) (curry_snd_pre b _) (curry_snd_pre i _) (curry_snd_pre j _)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_modelToFibre f s D)
    (isWeakEquivalence_modelToFibre f s A₁) (isWeakEquivalence_modelToFibre f s A₂)
    (isWeakEquivalence_modelToFibre f s A₀) (modelToFibre_mappingMap f s a).symm
    (modelToFibre_mappingMap f s b).symm (modelToFibre_mappingMap f s i).symm
    (modelToFibre_mappingMap f s j).symm hM.w
    (pathFibreProduct.fibreMap_comm (congrArg InducedCategory.Hom.hom hw) s)).1 hM

/-- Maps out of a product with an empty simplicial set agree. -/
theorem hom_ext_tensor_of_isEmpty (hK : ∀ c, IsEmpty (K.obj c)) {T V : SSet.{u + 1}}
    (a b : K ⊗ T ⟶ V) : a = b := by
  ext c x
  exact ((hK c).false x.1).elim

/-- **The empty space.** The mapping stack over the base out of the empty space is the base. -/
theorem isWeakEquivalence_proj_fibre_of_isEmpty (hK : ∀ c, IsEmpty (K.obj c)) :
    IsWeakEquivalence (fibreOverMap (mappingStackOver.proj K f).hom s) := by
  let g := (ihom K).map (fibreOverMap f.hom s)
  let φ : K ⊗ (ihom K).obj (fibreOver S.obj s) ⟶ fibreOver X.obj s :=
    fst _ _ ≫
      { app := fun c => ↾fun (x : K.obj c) => ((hK c).false x).elim
        naturality := fun c _ _ =>
          ConcreteCategory.hom_ext _ _ fun x => ((hK c).false x).elim }
  have : IsIso g := ⟨curry φ, uncurry_injective (hom_ext_tensor_of_isEmpty hK _ _),
    uncurry_injective (hom_ext_tensor_of_isEmpty hK _ _)⟩
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_modelToFibre f s K) ?_
  have e : modelToFibre f s K ≫ fibreOverMap (mappingStackOver.proj K f).hom s =
      hoPullback.snd g (curry (snd K (fibreOver S.obj s))) := by
    have hT := pathFibreProduct.isIso_toFibreHoPullback (mappingStack.map K f).hom
      (mappingStack.const K S).hom s
    have h : pathFibreProduct.toFibreHoPullback (mappingStack.map K f).hom
        (mappingStack.const K S).hom s ≫ hoPullback.snd _ _ =
          fibreOverMap (mappingStackOver.proj K f).hom s := hoPullback.mk_snd ..
    rw [← h, modelToFibre]
    erw [Category.assoc, IsIso.inv_hom_id_assoc, hoPullback.map_snd]
    exact Category.comp_id _
  rw [e]
  exact isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-- **Disjoint unions.** A homotopy coproduct of spaces goes to a product over the base. -/
theorem isHomotopyPullback_proj_fibre_of_isEmpty [Mono i] (hA₀ : ∀ c, IsEmpty (A₀.obj c))
    (sq : IsPushout i j p q) (r : P ⟶ D) (hr : IsWeakEquivalence r) {a : A₁ ⟶ D} {b : A₂ ⟶ D}
    (ha : p ≫ r = a) (hb : q ≫ r = b) :
    IsHomotopyPullback (fibreOverMap (mappingMap f a).hom s) (fibreOverMap (mappingMap f b).hom s)
      (fibreOverMap (mappingStackOver.proj A₁ f).hom s)
      (fibreOverMap (mappingStackOver.proj A₂ f).hom s) := by
  have h := isHomotopyPullback_mappingMap_fibre f s sq r hr ha hb
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (isWeakEquivalence_proj_fibre_of_isEmpty f s hA₀)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_ h.w ?_).1 h
  · refine (pathFibreProduct.fibreMap_comp _ _ s).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
    congr 1
    exact congrArg CommaMorphism.left (congrArg InducedCategory.Hom.hom (mappingMap_proj f i))
  · refine (pathFibreProduct.fibreMap_comp _ _ s).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
    congr 1
    exact congrArg CommaMorphism.left (congrArg InducedCategory.Hom.hom (mappingMap_proj f j))
  · exact pathFibreProduct.fibreMap_comm (congrArg InducedCategory.Hom.hom
      ((mappingMap_proj f a).trans (mappingMap_proj f b).symm)) s

end IntegralTransform.Surface
