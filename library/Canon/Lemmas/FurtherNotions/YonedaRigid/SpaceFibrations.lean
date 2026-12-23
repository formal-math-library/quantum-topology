import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.CornersCategory
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.InfinityCat.CoherentCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The simplicial category of Kan fibrations onto Kan complexes

The Kan fibrations onto Kan complexes form a simplicial category, with commutative squares as maps.
Sending a fibration to its base is a Kan fibration on mapping objects, and every map out of the base
of a fibration `E ⟶ X` lifts to a map of fibrations that is coCartesian up to homotopy: factor the
composite `E ⟶ X ⟶ Z` as an anodyne extension followed by a Kan fibration.

## Main definitions and results

* `FurtherNotions.YonedaRigid.SpaceFibration`, `FurtherNotions.YonedaRigid.baseFunctor`,
  `FurtherNotions.YonedaRigid.totalFunctor`.
* `FurtherNotions.YonedaRigid.fibration_baseFunctor_map`,
  `FurtherNotions.YonedaRigid.exists_lifting_baseFunctor`.
-/

universe w u u'

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits MonoidalClosed

noncomputable section

namespace FurtherNotions.YonedaRigid

/-- Composition with a map `p : E ⟶ Z` on the function complexes out of `A`. -/
abbrev postMap (A : SSet.{w}) {E Z : SSet.{w}} (p : E ⟶ Z) : sHom A E ⟶ sHom A Z :=
  (ihom A).map p

/-- For an anodyne extension `i : A ⟶ B` and a Kan fibration `p : E ⟶ Z`, a family of maps
`B ⟶ E` given on a simplicial subset extends over given families of maps `A ⟶ E` and `B ⟶ Z`. -/
theorem exists_lift_functionComplex {A B E Z S K : SSet.{w}} {i : A ⟶ B}
    (hi : SSet.anodyneExtensions i) (p : E ⟶ Z) [Fibration p] (j : S ⟶ K) [Mono j]
    (l₀ : S ⟶ sHom B E) (a : K ⟶ sHom A E) (b : K ⟶ sHom B Z)
    (h₁ : l₀ ≫ sPrecomp i E = j ≫ a) (h₂ : l₀ ≫ postMap B p = j ≫ b)
    (h₃ : a ≫ postMap A p = b ≫ sPrecomp i Z) :
    ∃ l : K ⟶ sHom B E, j ≫ l = l₀ ∧ l ≫ sPrecomp i E = a ∧ l ≫ postMap B p = b := by
  rw [FoundationalLemmas.SigmaInfinity.sPrecomp_eq_pre] at h₁ h₃ ⊢
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{w}) i j
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have h : HasLiftingProperty sq₁₂.ι p :=
    SSet.anodyneExtensions_pushoutObjObjι' sq₁₂ hi _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have := (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃).1 h
  let m : S ⟶ (MonoidalClosed.internalHom.obj (op B)).obj E := l₀
  let c : K ⟶ sq₁₃.pt := sq₁₃.isPullback.lift a b h₃
  have sq : CommSq m j sq₁₃.π c := ⟨by
    refine sq₁₃.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, sq₁₃.π_fst]
      exact h₁.trans (congrArg (j ≫ ·) (sq₁₃.isPullback.lift_fst a b h₃).symm)
    · rw [Category.assoc, Category.assoc, sq₁₃.π_snd]
      exact h₂.trans (congrArg (j ≫ ·) (sq₁₃.isPullback.lift_snd a b h₃).symm)⟩
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · exact (congrArg (sq.lift ≫ ·) sq₁₃.π_fst.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) sq.fac_right).trans (sq₁₃.isPullback.lift_fst _ _ _)))
  · exact (congrArg (sq.lift ≫ ·) sq₁₃.π_snd.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.snd) sq.fac_right).trans (sq₁₃.isPullback.lift_snd _ _ _)))

section Whisker

variable {D : Type u} [Category.{w} D] {D' : Type u'} [Category.{w} D'] (G : D ⥤ D')

/-- A functor applied to a simplex of maps of simplicial objects. -/
def whiskerSimplex {A B : SimplicialObject D} {d : SimplexCategoryᵒᵖ} (x : (sHom A B).obj d) :
    (sHom (C := SimplicialObject D') (A ⋙ G) (B ⋙ G)).obj d where
  app c θ := G.map (x.app c θ)
  naturality {c c'} φ θ := by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (x.naturality φ θ)

/-- A functor applied to the maps of simplicial objects. -/
def whiskerMap (A B : SimplicialObject D) :
    sHom A B ⟶ sHom (C := SimplicialObject D') (A ⋙ G) (B ⋙ G) where
  app _ := ↾whiskerSimplex G
  naturality _ _ _ := rfl

/-- A functor applied to the maps of simplicial objects commutes with composition with a map. -/
theorem sPrecomp_whiskerMap {A B : SimplicialObject D} (e : A ⟶ B) (Z : SimplicialObject D) :
    sPrecomp e Z ≫ whiskerMap G A Z =
      whiskerMap G B Z ≫
        sPrecomp (C := SimplicialObject D') (Functor.whiskerRight e G) (Z ⋙ G) := by
  ext d x
  refine Functor.functorHom_ext fun c θ => ?_
  exact G.map_comp _ _

/-- A functor, applied in every degree, is a simplicial functor of simplicial objects. -/
def whiskerFunctor {P : ObjectProperty (SimplicialObject D)}
    {P' : ObjectProperty (SimplicialObject D')}
    (h : ∀ A : SimplicialObject D, P A → P' (A ⋙ G)) :
    EnrichedFunctor SSet.{w} P.FullSubcategory P'.FullSubcategory where
  obj A := ⟨A.obj ⋙ G, h _ A.property⟩
  map A B := whiskerMap G A.obj B.obj
  map_id A := by
    ext d x
    refine Functor.functorHom_ext fun c θ => ?_
    exact G.map_id _
  map_comp A B C := by
    ext d x
    refine Functor.functorHom_ext fun c θ => ?_
    exact G.map_comp _ _

end Whisker

/-- The simplicial set of sources of a simplicial object of maps of sets. -/
abbrev source (A : SimplicialObject (Arrow (Type w))) : SSet.{w} :=
  A ⋙ Arrow.leftFunc

/-- The simplicial set of targets of a simplicial object of maps of sets. -/
abbrev target (A : SimplicialObject (Arrow (Type w))) : SSet.{w} :=
  A ⋙ Arrow.rightFunc

/-- The map of simplicial sets of a simplicial object of maps of sets. -/
abbrev mapOf (A : SimplicialObject (Arrow (Type w))) : source A ⟶ target A :=
  Functor.whiskerLeft A Arrow.leftToRight

/-- A map of simplicial objects of maps of sets is a commutative square. -/
theorem mapOf_naturality {A B : SimplicialObject (Arrow (Type w))} (e : A ⟶ B) :
    (Functor.whiskerRight e Arrow.leftFunc : source A ⟶ source B) ≫ mapOf B =
      mapOf A ≫ Functor.whiskerRight e Arrow.rightFunc := by
  ext d x
  exact ConcreteCategory.congr_hom (Arrow.w (e.app d)) x

/-- The maps of sources. -/
abbrev sourceMap (A B : SimplicialObject (Arrow (Type w))) :
    sHom A B ⟶ sHom (source A) (source B) :=
  whiskerMap Arrow.leftFunc A B

/-- The maps of targets. -/
abbrev targetMap (A B : SimplicialObject (Arrow (Type w))) :
    sHom A B ⟶ sHom (target A) (target B) :=
  whiskerMap Arrow.rightFunc A B

/-- The maps between two simplicial objects of maps of sets are the commutative squares of
maps of simplicial sets. -/
theorem isPullback_whiskerMap (A B : SimplicialObject (Arrow (Type w))) :
    IsPullback (sourceMap A B) (targetMap A B)
      (postMap (source A) (mapOf B)) (sPrecomp (mapOf A) (target B)) := by
  refine HigherCat.isPullback_of_forall_app ?_ ?_ ?_
  · ext d x
    refine Functor.functorHom_ext fun c θ => ?_
    exact Arrow.w (x.app c θ)
  · intro d s t hl hr
    refine Functor.functorHom_ext fun c θ => ?_
    exact CommaMorphism.ext
      (congrArg (fun z : (sHom (source A) (source B)).obj d => z.app c θ) hl)
      (congrArg (fun z : (sHom (target A) (target B)).obj d => z.app c θ) hr)
  · intro d l r h
    refine ⟨{ app := fun c θ => Arrow.homMk (l.app c θ) (r.app c θ)
                (congrArg (fun z : (sHom (source A) (target B)).obj d => z.app c θ) h)
              naturality := fun {c c'} φ θ => ?_ }, ?_, ?_⟩
    · exact CommaMorphism.ext (l.naturality φ θ) (r.naturality φ θ)
    · rfl
    · rfl

/-- A family of maps out of `B`, given on a simplicial subset, extends over a family of maps of
targets and a family of maps out of `A`, if the sources of `A` and `B` differ by an anodyne
extension. -/
theorem exists_lift_targetMap {A B Z : SimplicialObject (Arrow (Type w))} (e : A ⟶ B)
    (he : anodyneExtensions (Functor.whiskerRight e Arrow.leftFunc)) [Fibration (mapOf Z)]
    {S K : SSet.{w}} (j : S ⟶ K) [Mono j] (y₀ : S ⟶ sHom B Z) (x : K ⟶ sHom A Z)
    (g : K ⟶ sHom (target B) (target Z)) (h₁ : y₀ ≫ targetMap B Z = j ≫ g)
    (h₂ : y₀ ≫ sPrecomp e Z = j ≫ x)
    (h₃ : x ≫ targetMap A Z =
      g ≫ sPrecomp (C := SSet.{w}) (Functor.whiskerRight e Arrow.rightFunc) (target Z)) :
    ∃ y : K ⟶ sHom B Z, j ≫ y = y₀ ∧ y ≫ targetMap B Z = g ∧ y ≫ sPrecomp e Z = x := by
  obtain ⟨l, hl₀, hla, hlb⟩ := exists_lift_functionComplex he (mapOf Z) j
    (y₀ ≫ sourceMap B Z) (x ≫ sourceMap A Z) (g ≫ sPrecomp (mapOf B) (target Z))
    (by
      rw [Category.assoc, ← sPrecomp_whiskerMap, reassoc_of% h₂])
    (by
      rw [Category.assoc, (isPullback_whiskerMap B Z).w, reassoc_of% h₁])
    (by
      rw [Category.assoc, (isPullback_whiskerMap A Z).w, reassoc_of% h₃, ← sPrecomp_comp,
        Category.assoc, ← sPrecomp_comp, mapOf_naturality])
  have hy := (isPullback_whiskerMap B Z).lift_fst l g hlb
  have hy' := (isPullback_whiskerMap B Z).lift_snd l g hlb
  refine ⟨(isPullback_whiskerMap B Z).lift l g hlb, ?_, hy', ?_⟩
  · refine (isPullback_whiskerMap B Z).hom_ext ?_ ?_
    · rw [Category.assoc, hy, hl₀]
    · rw [Category.assoc, hy', h₁]
  · refine (isPullback_whiskerMap A Z).hom_ext ?_ ?_
    · rw [Category.assoc, sPrecomp_whiskerMap, reassoc_of% hy, hla]
    · rw [Category.assoc, sPrecomp_whiskerMap, reassoc_of% hy', h₃]

/-- The Kan fibrations onto Kan complexes. -/
def spaceFibrations : ObjectProperty (SimplicialObject (Arrow (Type w))) :=
  fun A => KanComplex (target A) ∧ Fibration (mapOf A)

/-- The simplicial category of Kan fibrations onto Kan complexes. -/
abbrev SpaceFibration : Type (w + 1) :=
  spaceFibrations.{w}.FullSubcategory

/-- The simplicial functor that sends a Kan fibration to its base. -/
abbrev baseFunctor : EnrichedFunctor SSet.{w} SpaceFibration.{w}
    (ObjectProperty.FullSubcategory fun Y : SSet.{w} => KanComplex Y) :=
  whiskerFunctor Arrow.rightFunc fun _ h => h.1

/-- The source of a Kan fibration onto a Kan complex is a Kan complex. -/
theorem kanComplex_source {A : SimplicialObject (Arrow (Type w))} (h : spaceFibrations A) :
    KanComplex (source A) := by
  have := h.1
  have := h.2
  exact CobordismProgram.kanComplex_of_fibration (mapOf A)

/-- The simplicial functor that sends a Kan fibration to its source. -/
abbrev totalFunctor : EnrichedFunctor SSet.{w} SpaceFibration.{w}
    (ObjectProperty.FullSubcategory fun Y : SSet.{w} => KanComplex Y) :=
  whiskerFunctor Arrow.leftFunc fun _ => kanComplex_source

/-- The base functor is a Kan fibration on mapping objects. -/
theorem fibration_baseFunctor_map (A B : SpaceFibration.{w}) :
    Fibration (baseFunctor.map A B) := by
  have := B.property.2
  have : Fibration (postMap (source A.obj) (mapOf B.obj)) :=
    inferInstanceAs (Fibration ((ihom (source A.obj)).map (mapOf B.obj)))
  exact HigherCat.fibration_of_isPullback (isPullback_whiskerMap A.obj B.obj)

/-- A map of fibrations by an anodyne extension of the sources is coCartesian, up to homotopy,
over its map of bases. -/
theorem isLiftingCoCartesianRel_baseFunctor {A B : SpaceFibration.{w}} (e : A ⟶ B)
    (he : anodyneExtensions (Functor.whiskerRight e.hom Arrow.leftFunc)) :
    IsLiftingCoCartesianRel baseFunctor e := by
  intro Z K S y₀ x g hyg hyx hxg
  have := Z.property.2
  obtain ⟨y, h₁, h₂, h₃⟩ := exists_lift_targetMap (Z := Z.obj) e.hom he S.ι y₀ x g hyg
    (by ext d s; exact hyx d s) (by ext d s; exact hxg d s)
  exact ⟨y, h₁, h₂, fun d k => ConcreteCategory.congr_hom (NatTrans.congr_app h₃ d) k⟩

/-- A map of simplicial sets, as a simplicial object of maps of sets. -/
def ofMap {E X : SSet.{w}} (p : E ⟶ X) : SimplicialObject (Arrow (Type w)) where
  obj d := Arrow.mk (p.app d)
  map θ := Arrow.homMk (E.map θ) (X.map θ) (p.naturality θ)

/-- Every map out of the base of a Kan fibration lifts to one that is coCartesian up to homotopy:
factor the composite as an anodyne extension followed by a Kan fibration. -/
theorem exists_lifting_baseFunctor (A : SpaceFibration.{w})
    (Z : ObjectProperty.FullSubcategory fun Y : SSet.{w} => KanComplex Y)
    (φ : baseFunctor.obj A ⟶ Z) :
    ∃ (B : SpaceFibration.{w}) (e : A ⟶ B) (h : baseFunctor.obj B = Z),
      (underlying baseFunctor).map e ≫ eqToHom h = φ ∧ IsLiftingCoCartesianRel baseFunctor e := by
  obtain ⟨E, i, p, hip, hi, hp⟩ :=
    CobordismProgram.exists_anodyne_fibration (mapOf A.obj ≫ φ.hom)
  let B : SpaceFibration.{w} := ⟨ofMap p, Z.property, hp⟩
  let e : A ⟶ B := ObjectProperty.homMk
    { app := fun d => Arrow.homMk (i.app d) (φ.hom.app d) (NatTrans.congr_app hip d)
      naturality := fun d d' θ => CommaMorphism.ext (i.naturality θ) (φ.hom.naturality θ) }
  refine ⟨B, e, rfl, (Category.comp_id _).trans ?_, isLiftingCoCartesianRel_baseFunctor e hi⟩
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 (Functor.functorHom_ext fun c θ => ?_)
  rfl

end FurtherNotions.YonedaRigid
