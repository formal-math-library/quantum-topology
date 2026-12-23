import Canon.Lemmas.InfinityCat.Multilinear.Basic

/-!
# Maps that preserve colimits in each of two groups of variables

A map out of `piSSet X ⊗ piSSet W` that is multilinear in each group when the other is fixed is
the same as a multilinear map from `piSSet X` to the multilinear maps out of `piSSet W`.  So
universal multilinear maps can be applied to one group of variables, and hence to both.

See more: Lurie, *Higher algebra*, Remark 4.8.1.6.

## Main definitions

* `InfinityCat.biMultilinearMaps X W E`: the maps multilinear in each of the two groups.

## Main results

* `InfinityCat.nonempty_biMultilinearIso`: currying.
* `InfinityCat.IsUniversalMultilinear.restrictsToEquivalence_tensor`: the product of two
  universal maps restricts to an equivalence.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {ι ι' κ κ' : Type} [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
  {X : ι → SSet.{u}} {X' : ι' → SSet.{u}} {W : κ → SSet.{u}} {W' : κ' → SSet.{u}}
  {E : SSet.{u}}

variable (X W E) in
/-- The maps out of a product of two products that are multilinear in each when the other is
fixed, as a set of vertices. -/
def biMultilinearMaps : Set (((ihom (piSSet X ⊗ piSSet W)).obj E) _⦋0⦌) :=
  {G | (∀ v : (piSSet W) _⦋0⦌,
      PreservesColimitsSeparately.{w} (lift (𝟙 (piSSet X)) (SSet.const v) ≫ homOfVertex G)) ∧
    ∀ x : (piSSet X) _⦋0⦌,
      PreservesColimitsSeparately.{w} (lift (SSet.const x) (𝟙 (piSSet W)) ≫ homOfVertex G)}

/-- Exchanging the two groups of variables. -/
theorem restrictsToEquivalence_braiding [Quasicategory E] :
    RestrictsToEquivalence (β_ (piSSet W) (piSSet X)).hom (biMultilinearMaps.{w} X W E)
      (biMultilinearMaps.{w} W X E) := by
  refine restrictsToEquivalence_of_isIso _ fun G => ?_
  simp only [biMultilinearMaps, Set.mem_ofPred_eq, homOfVertex_pre]
  rw [and_comm]
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun x => ?_) <;>
  · rw [← Category.assoc]
    rfl

variable [∀ i, Quasicategory (X i)] [∀ i, Quasicategory (W i)] [Quasicategory E]

/-- A map is multilinear in each group exactly when its curried form is multilinear into the
multilinear maps. -/
theorem mem_biMultilinearMaps_iff
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (G : ((ihom (piSSet X ⊗ piSSet W)).obj E) _⦋0⦌) :
    G ∈ biMultilinearMaps.{w} X W E ↔
      ∃ g : piSSet X ⟶ (fullSubcomplex _ (multilinearMaps.{w} W E) : SSet.{u}),
        g ≫ (fullSubcomplex _ _).ι = homOfVertex ((curryFunctors _ _ E).app _ G) ∧
          SSet.diagramVertex g ∈ multilinearMaps.{w} X
            (fullSubcomplex _ (multilinearMaps.{w} W E) : SSet.{u}) := by
  have hF : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K ((ihom (piSSet W)).obj E) :=
    fun K hK => hasColimitsOfShape_functors (hE K hK)
  have key : ∀ g : piSSet X ⟶ (fullSubcomplex _ (multilinearMaps.{w} W E) : SSet.{u}),
      g ≫ (fullSubcomplex _ _).ι = homOfVertex ((curryFunctors _ _ E).app _ G) →
        (PreservesColimitsSeparately.{w} g ↔ ∀ v : (piSSet W) _⦋0⦌,
          PreservesColimitsSeparately.{w}
            (lift (𝟙 (piSSet X)) (SSet.const v) ≫ homOfVertex G)) := fun g hg => by
    refine ⟨fun h v i x => ?_, fun h i x => ?_⟩
    · have := (preservesSmallColimits_into_functors_iff hE _).1
        ((preservesSmallColimits_fullSubcomplex_lift_iff hF _ (multilinearMaps_closed hE) _).1
          (h i x)) v
      simp only [Category.assoc] at this
      rwa [reassoc_of% hg, curry_comp_evalAt_eq] at this
    · rw [preservesSmallColimits_fullSubcomplex_lift_iff hF _ (multilinearMaps_closed hE),
        preservesSmallColimits_into_functors_iff hE]
      intro v
      simp only [Category.assoc]
      rw [reassoc_of% hg, curry_comp_evalAt_eq]
      exact h v i x
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₂' : ∀ x, (homOfVertex ((curryFunctors _ _ E).app _ G)).app _ x ∈
        multilinearMaps.{w} W E := fun x => by
      change PreservesColimitsSeparately.{w} _
      rw [evalAt_curry_eq]
      exact h₂ x
    refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ h₂'), Subcomplex.lift_ι _ _, ?_⟩
    change PreservesColimitsSeparately.{w} (homOfVertex (SSet.diagramVertex _))
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact (key _ (Subcomplex.lift_ι _ _)).2 h₁
  · rintro ⟨g, hg, hg'⟩
    change PreservesColimitsSeparately.{w} (homOfVertex (SSet.diagramVertex g)) at hg'
    rw [SSet.homOfVertex_diagramVertex_eq] at hg'
    refine ⟨(key g hg).1 hg', fun x => ?_⟩
    rw [← evalAt_curry_eq, ← hg]
    exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ x).2

variable (X W E) in
/-- **Currying of maps multilinear in two groups of variables.** -/
theorem nonempty_biMultilinearIso
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    Nonempty {e : (fullSubcomplex _ (biMultilinearMaps.{w} X W E) : SSet.{u}) ≅
        (fullSubcomplex _ (multilinearMaps.{w} X
          (fullSubcomplex _ (multilinearMaps.{w} W E) : SSet.{u})) : SSet.{u}) //
      e.hom ≫ (fullSubcomplex _ _).ι ≫ (ihom (piSSet X)).map (fullSubcomplex _ _).ι =
        (fullSubcomplex _ _).ι ≫ curryFunctors (piSSet X) (piSSet W) E} :=
  nonempty_curryIso (mem_biMultilinearMaps_iff hE)

/-- A universal map applied to the first group of variables. -/
theorem IsUniversalMultilinear.restrictsToEquivalence_whiskerRight [∀ i, Quasicategory (X' i)]
    {r : piSSet X ⟶ piSSet X'} (hr : IsUniversalMultilinear.{w} r)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    RestrictsToEquivalence (r ▷ piSSet W) (biMultilinearMaps.{w} X' W E)
      (biMultilinearMaps.{w} X W E) := by
  obtain ⟨R, hR, hR'⟩ := hr (fullSubcomplex _ (multilinearMaps.{w} W E) : SSet.{u})
    (hasColimitsOfShape_multilinearMaps hE)
  obtain ⟨⟨e', he'⟩⟩ := nonempty_biMultilinearIso X' W E hE
  obtain ⟨⟨e, he⟩⟩ := nonempty_biMultilinearIso X W E hE
  refine ⟨e'.hom ≫ R ≫ e.inv, ?_,
    (isEquivalence_of_isIso e'.hom).comp (hR'.comp (isEquivalence_of_isIso e.inv))⟩
  have hc : Mono (curryFunctors (piSSet X) (piSSet W) E) :=
    inferInstanceAs (Mono (curryFunctorsIso (piSSet X) (piSSet W) E).hom)
  rw [← cancel_mono (curryFunctors (piSSet X) (piSSet W) E)]
  simp only [Category.assoc]
  rw [← he, e.inv_hom_id_assoc, reassoc_of% hR, ← NatTrans.naturality, reassoc_of% he']
  refine congrArg (_ ≫ ·) ?_
  have hp := curryFunctors_pre_map_pre_uncurryFunctors (E := E) r (𝟙 (piSSet W))
  rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    MonoidalCategory.tensorHom_id] at hp
  rw [← hp, Category.assoc, Category.assoc]
  exact congrArg (fun k => curryFunctors _ _ E ≫ (pre r).app _ ≫ k)
    ((curryFunctorsIso (piSSet X) (piSSet W) E).inv_hom_id).symm |>.trans (by rfl)

/-- **Universal maps in two groups of variables.** -/
theorem IsUniversalMultilinear.restrictsToEquivalence_tensor [∀ i, Quasicategory (X' i)]
    [∀ i, Quasicategory (W' i)] {r : piSSet X ⟶ piSSet X'} {s : piSSet W ⟶ piSSet W'}
    (hr : IsUniversalMultilinear.{w} r) (hs : IsUniversalMultilinear.{w} s)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    RestrictsToEquivalence (r ⊗ₘ s) (biMultilinearMaps.{w} X' W' E)
      (biMultilinearMaps.{w} X W E) := by
  have h : r ⊗ₘ s = r ▷ piSSet W ≫ (β_ (piSSet X') (piSSet W)).hom ≫ s ▷ piSSet X' ≫
      (β_ (piSSet W') (piSSet X')).hom := by
    ext m ⟨x, v⟩ <;> rfl
  rw [h]
  exact ((restrictsToEquivalence_braiding.comp
    (hs.restrictsToEquivalence_whiskerRight hE)).comp restrictsToEquivalence_braiding).comp
      (hr.restrictsToEquivalence_whiskerRight hE)

end InfinityCat
