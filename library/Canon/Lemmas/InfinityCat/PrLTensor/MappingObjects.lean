import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Mapping objects of families of presentable quasicategories

Over a map of pointed finite sets, the mapping object between two families of presentable
quasicategories is the product of the cores of the quasicategories of multilinear maps.  It is a
Kan complex, so the operad of presentable quasicategories is a quasicategory, inner fibred over
the nerve of pointed finite sets.

See more: Lurie, *Higher algebra*, Notation 4.8.1.2.

## Main results

* `InfinityCat.PresentableFamily.exists_lift_overSpace`: maps over a map of pointed finite sets.
* `InfinityCat.PresentableFamily.kanComplex_sHom`: the mapping objects are Kan complexes.
* `InfinityCat.PrLTensor.innerFibration_proj`: the inner fibration.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- A product of Kan complexes is a Kan complex. -/
theorem kanComplex_piSSet {ι : Type} (X : ι → SSet.{u}) [∀ i, KanComplex (X i)] :
    KanComplex (piSSet X) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  choose σ hσ using fun q => KanComplex.hornFilling (hf.desc ≫ piSSetProj q)
  refine ⟨piSSetLift σ, fun j hj => piSSet_hom_ext fun q => ?_⟩
  rw [Category.assoc, piSSetLift_proj, ← horn.ι_ι i j hj, Category.assoc, ← hσ,
    ← Category.assoc, hf.ι_desc]

namespace PresentableFamily

variable {X Y : subcategory.{w, u}.Obj}

/-- The functor to pointed finite sets. -/
def indexFunctor : subcategory.{w, u}.Obj ⥤ FinPtd.{u + 1} where
  obj X := CatFamily.indexFunctor.obj (toCatFamily X)
  map f := CatFamily.indexFunctor.map f.1

/-- The map of pointed finite sets is constant on edges of mapping objects. -/
theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges indexFunctor.{w, u} :=
  fun X Y e =>
    CatFamily.isConstantOnEdges_indexFunctor (X := toCatFamily X) (Y := toCatFamily Y) e.1

/-- The quasicategory of multilinear maps to a member of `Y` from the members of `X` over it. -/
abbrev operations (X Y : subcategory.{w, u}.Obj)
    (α : Fin (toCatFamily X).card → Option (Fin (toCatFamily Y).card))
    (k : Fin (toCatFamily Y).card) :
    ((ihom ((toCatFamily X).inputs α k)).obj ((toCatFamily Y).member k)).Subcomplex :=
  fullSubcomplex _ (multilinearMaps.{w}
    (fun i : {i // α i = some k} => (toCatFamily X).member i.1) ((toCatFamily Y).member k))

/-- The product of the spaces of operations over a map of pointed finite sets. -/
abbrev overSpace (X Y : subcategory.{w, u}.Obj)
    (α : Fin (toCatFamily X).card → Option (Fin (toCatFamily Y).card)) : SSet.{u} :=
  piSSet fun k => (core (operations X Y α k : SSet.{u}) : SSet.{u})

/-- The simplices of the mapping object over a map of pointed finite sets. -/
def overSpaceIncl (α : Fin (toCatFamily X).card → Option (Fin (toCatFamily Y).card)) :
    overSpace X Y α ⟶ sHom X Y where
  app d := ↾fun s => ⟨⟨α, fun k => (coreMap (operations X Y α k).ι).app d (s k)⟩,
    fun v j => (s j).1.2 v⟩
  naturality d d' g := by
    ext s
    rfl

/-- The inclusion of the product of the spaces of operations is injective. -/
theorem overSpaceIncl_app_injective
    (α : Fin (toCatFamily X).card → Option (Fin (toCatFamily Y).card)) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((overSpaceIncl (X := X) (Y := Y) α).app d) := by
  intro s t h
  have h' := eq_of_heq (Sigma.ext_iff.1 (congrArg Subtype.val h)).2
  refine funext fun k => ?_
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z => z.1) (congrFun h' k)

/-- A simplex of the mapping object over `α` is a family of simplices of the spaces of
operations. -/
theorem exists_overSpaceIncl_app_eq
    {α : Fin (toCatFamily X).card → Option (Fin (toCatFamily Y).card)} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) (hx : x.1.1 = α) : ∃ s, (overSpaceIncl α).app d s = x := by
  obtain ⟨⟨β, s⟩, hs⟩ := x
  change β = α at hx
  subst hx
  exact ⟨fun k => ⟨⟨(s k).1, fun v => hs v k⟩,
    fun e => isInvertibleEdge_fullSubcomplex _ ((s k).2 e)⟩, rfl⟩

/-- A map to the mapping object over a map of pointed finite sets factors through the product of
the spaces of operations. -/
theorem exists_lift_overSpace {K : SSet.{u}}
    (α : Fin (toCatFamily X).card → Option (Fin (toCatFamily Y).card)) (a : K ⟶ sHom X Y)
    (ha : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
      CoherentNerve.Over indexFunctor.{w, u} α (a.app d k)) :
    ∃ a', a' ≫ overSpaceIncl α = a := by
  choose s hs using fun d (k : K.obj d) => exists_overSpaceIncl_app_eq (a.app d k) (ha d k 0)
  refine ⟨{ app := fun d => ↾fun k => s d k, naturality := fun d d' g => ?_ }, ?_⟩
  · ext k
    refine overSpaceIncl_app_injective α d' ?_
    exact (hs d' (K.map g k)).trans ((NatTrans.naturality_apply a g k).trans
      ((congrArg ((sHom X Y).map g) (hs d k)).symm.trans
        (NatTrans.naturality_apply (overSpaceIncl α) g (s d k)).symm))
  · ext d k
    exact hs d k

/-- A simplex over `α` from one vertex over it. -/
theorem index_map {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (x : (sHom X Y).obj d) :
    ((sHom X Y).map g x).1.1 = x.1.1 :=
  rfl

/-- The mapping objects are Kan complexes. -/
instance kanComplex_sHom (X Y : subcategory.{w, u}.Obj) : KanComplex (sHom X Y) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  let α := (SSet.yonedaEquiv (f j₀ hj₀)).1.1
  have happ : ∀ j hj (d : SimplexCategoryᵒᵖ) (t : (Δ[n] : SSet.{u}).obj d),
      ((f j hj).app d t).1.1 = (SSet.yonedaEquiv (f j hj)).1.1 := fun j hj d t => by
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply (f j hj)]
    rfl
  have hα : ∀ j hj, (SSet.yonedaEquiv (f j hj)).1.1 = α := by
    intro j hj
    rcases n with - | n
    · have key : ∀ i j j₀ : Fin 2, j ≠ i → j₀ ≠ i → j = j₀ := by decide
      obtain rfl := key i j j₀ hj hj₀
      rfl
    · rcases lt_trichotomy j j₀ with h | rfl | h
      · have e := congrArg (fun φ : Δ[n] ⟶ sHom X Y => (SSet.yonedaEquiv φ).1.1)
          (hf j j₀ hj hj₀ h)
        exact ((happ j hj _ _).symm.trans e).trans (happ j₀ hj₀ _ _)
      · rfl
      · have e := congrArg (fun φ : Δ[n] ⟶ sHom X Y => (SSet.yonedaEquiv φ).1.1)
          (hf j₀ j hj₀ hj h)
        exact ((happ j hj _ _).symm.trans e.symm).trans (happ j₀ hj₀ _ _)
  choose f' hf' using fun j hj => exists_lift_overSpace α (f j hj)
    fun d t v => (happ j hj d t).trans (hα j hj)
  have : ∀ k, KanComplex (core (operations X Y α k : SSet.{u}) : SSet.{u}) :=
    fun k => kanComplex_core_of_innerHorns _
  have : KanComplex (overSpace X Y α) := kanComplex_piSSet _
  have : ∀ d, Mono ((overSpaceIncl (X := X) (Y := Y) α).app d) := fun d =>
    (mono_iff_injective _).2 (overSpaceIncl_app_injective α d)
  have : Mono (overSpaceIncl (X := X) (Y := Y) α) := NatTrans.mono_of_mono_app _
  have hf'' : horn.IsCompatible f' := by
    rcases n with - | n
    · trivial
    · intro j k hj hk hjk
      rw [← cancel_mono (overSpaceIncl α), Category.assoc, Category.assoc, hf', hf']
      exact hf j k hj hk hjk
  obtain ⟨φ, hφ⟩ := KanComplex.iff.1 inferInstance f' hf''
  exact ⟨φ ≫ overSpaceIncl α, fun j hj => by rw [← Category.assoc, hφ, hf']⟩

end PresentableFamily

namespace PrLTensor

/-- The operad of presentable quasicategories is a quasicategory. -/
instance quasicategory : Quasicategory PrLTensor.{w, u} :=
  inferInstanceAs (Quasicategory (SimplicialNerve PresentableFamily.subcategory.{w, u}.Obj))

/-- The operad is inner fibred over pointed finite sets. -/
theorem innerFibration_proj : InnerFibration PrLTensor.proj.{w, u} :=
  innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _

end PrLTensor

end InfinityCat
