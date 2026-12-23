import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.FurtherNotions.InitialLifts
import Canon.Lemmas.FurtherNotions.SmallSingular

/-!
# The bar construction of a cover by two open sets

Let `U 0` and `U 1` be open sets that cover a space `X`. The points of `X` with an increasing list
of members of the cover that contain them form a simplicial space: in degree `n` it is the disjoint
union of `U 0`, `U 1` and `n` copies of `U 0 ∩ U 1`. Its colimit in the infinity-category of spaces
is `X`.

The lists of members that contain a given singular simplex have an initial one, so the colimit is
the simplicial set of the singular simplices in a member of the cover, and the theorem on small
simplices applies.

## Main definitions

* `FurtherNotions.singularKan`: the singular simplicial set, as a Kan complex.
* `FurtherNotions.CoverBar.choicesFunctor`, `FurtherNotions.CoverBar.choicesCocone`: the simplicial space
  and its map to `X`.

## Main results

* `FurtherNotions.CoverBar.isColimitCocone_bar`
-/

open CategoryTheory Simplicial Opposite InfinityCat Limits CoherentNerve HigherCat
  SatakeTheory.AnimatedEquivalence

noncomputable section

namespace FurtherNotions

/-- The singular simplicial set, as a Kan complex. -/
def singularKan : TopCat.{0} ⥤ Kan.{0} :=
  ObjectProperty.lift _ TopCat.toSSet fun _ => inferInstance

namespace CoverBar

/-- The simplex of a family of one simplex. -/
def ofDelta : (DeltaN.{1} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ where
  obj I := op (I.unop.shape 0)
  map f := (f.unop 0).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A family of one simplex is that simplex. -/
instance : IsIso (StrictColimit.lowerNerve ofDelta) := by
  refine StrictColimit.isIso_lowerNerve ofDelta
    { obj := fun p => op ⟨fun _ => p.unop⟩
      map := fun f => Quiver.Hom.op (V := DeltaN.{1} 1) fun _ => f.unop } ?_ rfl
  have h (I : Fin 1 → SimplexCategory) : ∃ p, I = fun _ => p :=
    ⟨I 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
  refine CategoryTheory.Functor.hext (fun ⟨⟨I⟩⟩ => ?_) fun ⟨⟨I⟩⟩ ⟨⟨J⟩⟩ f => ?_
  · obtain ⟨p, rfl⟩ := h I
    rfl
  · obtain ⟨p, rfl⟩ := h I
    obtain ⟨q, rfl⟩ := h J
    refine heq_of_eq (Quiver.Hom.unop_inj (funext fun j => ?_))
    rw [Subsingleton.elim j 0]
    rfl

variable {X : Type} [TopologicalSpace X] (U : Fin 2 → Set X)

/-- The points of a space with an increasing list of `n + 1` members of a pair of subsets that
contain the point. -/
def choices (n : ℕ) : Set ((Fin (n + 1) → Fin 2) × X) :=
  {z | Monotone z.1 ∧ ∀ i, z.2 ∈ U (z.1 i)}

/-- The simplicial space of the points with a list of members that contain them. -/
def choicesFunctor : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj p := TopCat.of (choices U p.unop.len)
  map θ := TopCat.ofHom ⟨fun z => ⟨(z.1.1 ∘ θ.unop.toOrderHom, z.1.2),
    z.2.1.comp θ.unop.toOrderHom.monotone, fun i => z.2.2 (θ.unop.toOrderHom i)⟩, by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of the simplicial space to the space, which forgets the lists. -/
def choicesCocone : Cocone (choicesFunctor U) where
  pt := TopCat.of X
  ι :=
    { app := fun _ => TopCat.ofHom ⟨fun z => z.1.2, by fun_prop⟩
      naturality := fun _ _ _ => rfl }

variable {U} {p q l : SimplexCategoryᵒᵖ} (y : C(stdSimplex ℝ (Fin (l.unop.len + 1)), X))

/-- A simplex in the members of a list, as a simplex of the space of lists. -/
def listSimplex {c : Fin (p.unop.len + 1) → Fin 2} (hc : Monotone c) (h : ∀ i x, y x ∈ U (c i)) :
    ((choicesFunctor U ⋙ singularKan).obj p).obj.obj l :=
  (TopCat.toSSetObjEquiv ((choicesFunctor U).obj p) l).symm
    ⟨fun x => ⟨(c, y x), hc, fun i => h i x⟩, by fun_prop⟩

/-- The simplicial operators act on the lists. -/
theorem map_listSimplex_iff (θ : p ⟶ q) {c : Fin (p.unop.len + 1) → Fin 2} (hc : Monotone c)
    (h : ∀ i x, y x ∈ U (c i)) {c' : Fin (q.unop.len + 1) → Fin 2} (hc' : Monotone c')
    (h' : ∀ i x, y x ∈ U (c' i)) :
    ((choicesFunctor U ⋙ singularKan).map θ).hom.app l (listSimplex y hc h) = listSimplex y hc' h' ↔
      c ∘ θ.unop.toOrderHom = c' := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · exact congrArg (fun g => (TopCat.toSSetObjEquiv ((choicesFunctor U).obj q) l g
      (stdSimplex.vertex 0)).1.1) e
  · subst e
    rfl

/-- A simplex of the space of lists has a constant list. -/
theorem exists_eq_listSimplex (g : ((choicesFunctor U ⋙ singularKan).obj p).obj.obj l)
    (hg : ∀ x, (TopCat.toSSetObjEquiv ((choicesFunctor U).obj p) l g x).1.2 = y x) :
    ∃ (c : Fin (p.unop.len + 1) → Fin 2) (hc : Monotone c) (h : ∀ i x, y x ∈ U (c i)),
      g = listSimplex y hc h := by
  let γ := TopCat.toSSetObjEquiv ((choicesFunctor U).obj p) l g
  have hγ : ∀ x, (γ x).1.1 = (γ (stdSimplex.vertex 0)).1.1 := fun x =>
    PreconnectedSpace.constant inferInstance (f := fun x => (γ x).1.1) (by fun_prop)
  refine ⟨_, (γ (stdSimplex.vertex 0)).2.1, fun i x => ?_, ?_⟩
  · exact hg x ▸ hγ x ▸ (γ x).2.2 i
  · exact (TopCat.toSSetObjEquiv _ l).injective (ContinuousMap.ext fun x =>
      Subtype.ext (Prod.ext (hγ x) (hg x)))

/-- The lists of members that contain a simplex have an initial one. -/
theorem exists_initial_list (hy : ∃ i, ∀ x, y x ∈ U i) :
    ∃ (p : SimplexCategory) (c : Fin (p.len + 1) → Fin 2), Monotone c ∧ (∀ i x, y x ∈ U (c i)) ∧
      ∀ (q : SimplexCategory) (c' : Fin (q.len + 1) → Fin 2), Monotone c' →
        (∀ i x, y x ∈ U (c' i)) → ∃! θ : q ⟶ p, c ∘ θ.toOrderHom = c' := by
  by_cases h : ∀ i x, y x ∈ U i
  · exact ⟨⦋1⦌, id, monotone_id, h, fun q c' hc' _ => ⟨SimplexCategory.Hom.mk ⟨c', hc'⟩, rfl,
      fun θ hθ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ hθ)⟩⟩
  · obtain ⟨i₀, hi⟩ := hy
    refine ⟨⦋0⦌, fun _ => i₀, monotone_const, fun _ => hi, fun q c' _ hx =>
      ⟨SimplexCategory.const _ _ 0, funext fun i => ?_, fun _ _ => Subsingleton.elim _ _⟩⟩
    by_contra hne
    refine h fun j x => ?_
    obtain rfl | rfl : j = i₀ ∨ j = c' i := by
      change i₀ ≠ c' i at hne
      omega
    exacts [hi x, hx i x]

variable (U)

/-- The map to the space out of the formula of Bousfield and Kan for its lists of members. -/
theorem isWeakEquivalence_bar (hU : ∀ i, IsOpen (U i)) (hX : ⋃ i, U i = Set.univ) :
    IsWeakEquivalence (labelledValues
      (StrictColimit.coconeLabelling (singularKan.mapCocone (choicesCocone U)))) := by
  refine StrictColimit.isWeakEquivalence_of_initialLifts (singularKan.mapCocone (choicesCocone U))
    (SingularHomology.smallSubcomplex _ (Set.range U)) ?_
    (SmallSingular.isWeakEquivalence_smallSubcomplex_ι _ _ ?_) fun l y hy => ?_
  · rintro p l _ ⟨g, rfl⟩
    obtain ⟨c, -, h, -⟩ := exists_eq_listSimplex (⟨_, by fun_prop⟩) g fun x => rfl
    refine ⟨U (c 0), ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact h 0 x
  · exact Set.biUnion_range.trans ((Set.iUnion_congr fun i => (hU i).interior_eq).trans hX)
  let z := TopCat.toSSetObjEquiv (TopCat.of X) l y
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hy
  obtain ⟨p, c, hc, h, hu⟩ := exists_initial_list (U := U) z ⟨i, fun x => hi ⟨x, rfl⟩⟩
  refine ⟨⟨op p, listSimplex z hc h⟩, rfl, ?_⟩
  rintro ⟨⟨q⟩, g⟩ hg
  obtain ⟨c', hc', h', rfl⟩ := exists_eq_listSimplex z g fun x =>
    congrArg (fun s => TopCat.toSSetObjEquiv (TopCat.of X) l s x) hg
  obtain ⟨θ, hθ, hθ'⟩ := hu q c' hc' h'
  exact ⟨CategoryOfElements.homMk _ _ θ.op ((map_listSimplex_iff z θ.op hc h hc' h').2 hθ),
    fun f => CategoryOfElements.ext _ _ _ (Quiver.Hom.unop_inj
      (hθ' _ ((map_listSimplex_iff z f.1 hc h hc' h').1 f.2)))⟩

/-- **The colimit of the bar construction of a cover by two open sets is the space.** -/
theorem isColimitCocone_bar (hU : ∀ i, IsOpen (U i)) (hX : ⋃ i, U i = Set.univ) :
    IsColimitCocone (nerveCocone ((singularKan.mapCocone (choicesCocone U)).whisker ofDelta) ≫
      ofNerve Kan.{0}) (vertexOf (singularKan.obj (TopCat.of X))) :=
  StrictColimit.isColimitCocone_nerveCocone ofDelta _ (isWeakEquivalence_bar U hU hX)

end CoverBar

end FurtherNotions
