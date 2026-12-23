import Canon.InfinityCat.FamilyColimit
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.EvaluationLeftAdjoint
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.PresentableCriterion
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.StableSections.Values
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects

/-!
# All sections of a family of presentable infinity-categories are presentable

Let `p` be a coCartesian fibration over the nerve of an essentially small category with
presentable fibres and colimit preserving associated functors.  Its sections have small colimits,
computed pointwise, and the values at a small set of objects are jointly conservative right
adjoints, so the infinity-category of sections is presentable (Lurie, *Higher topos theory*,
Proposition 5.5.3.17).

## Main results

* `InfinityCat.preservesSmallColimits_fullSectionsValue`
* `InfinityCat.exists_isPresentable_fullSections`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {B B' : Type u} [Category.{0} B] [Category.{0} B'] {X : SSet.{u}} {p : X ⟶ nerve B}
  (hp : IsCoCartesianFibration p)
  (hfib : ∀ s, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre p s : SSet.{u}))
  (hF : ∀ (s t : (nerve B) _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
    IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)
  {P : Set (((ihom (nerve B)).obj X) _⦋0⦌)} (hP : ∀ x, x ∈ P)

include hp hF in
/-- The associated functors preserve colimit cylinders of small shapes. -/
theorem preservesColimitsOfShape_associatedFunctor {s t : (nerve B) _⦋0⦌} (f : Edge s t)
    (T : (fibre p s : SSet.{u}) ⟶ fibre p t) (hT : IsAssociatedFunctor p f T) (L : SSet.{u})
    (hL : ∀ n, Small.{w} (L.obj n)) : PreservesColimitsOfShape L T := by
  have := hp.1
  have := quasicategory_fibre p s
  have := quasicategory_fibre p t
  exact (preservesSmallColimits_iff T).1 (hF s t f T hT) L hL

include hp hfib hF in
/-- Colimit cones of small shapes in the fibres exist and are transported to such cones. -/
theorem relativeCones_of_presentable_fibres (L : SSet.{u}) (hL : ∀ n, Small.{w} (L.obj n)) :
    (∀ c : Δ[1] ⟶ relativeCones p L, relativeCones.IsCoCartesianPath c →
      relativeCones.IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      relativeCones.IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1))) ∧
    ∀ w : (relativeDiagrams p L) _⦋0⦌, ∃ z, (relativeCones.toDiagrams p L).app _ z = w ∧
      relativeCones.IsColimitInFibre z :=
  ⟨relativeCones.isColimitInFibre_of_isCoCartesianPath hp fun f => by
      obtain ⟨T, hT⟩ := hp.exists_isAssociatedFunctor f
      exact ⟨T, hT, preservesColimitsOfShape_associatedFunctor hp hF f T hT L hL⟩,
    relativeCones.exists_isColimitInFibre fun s => by
      obtain ⟨_, hs⟩ := hfib s
      exact hs.hasColimitsOfShape hL⟩

include hp hfib hF hP in
/-- The values of sections preserve small colimits. -/
theorem preservesSmallColimits_fullSectionsValue (k : (nerve B) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (fullSectionsValue p (𝟙 (nerve B)) P k) := by
  have := hp.1
  have := quasicategory_fullSections_of_quasicategory (q := p) (u := 𝟙 (nerve B)) (P := P)
  have := quasicategory_fibre p k
  refine (preservesSmallColimits_iff _).2 fun L hL => ?_
  obtain ⟨hT, hw⟩ := relativeCones_of_presentable_fibres hp hfib hF L hL
  exact preservesColimitsOfShape_fullSectionsValue (E := ∅) hp hT hw
    (fun v _ => iff_of_true (hP v) fun _ h => absurd h (Set.notMem_empty _)) k

include hp hfib hF hP in
/-- The sections have small colimits. -/
theorem isCocomplete_fullSections :
    SSet.IsCocomplete.{w} (fullSections p (𝟙 (nerve B)) P : SSet.{u}) := fun L hL d => by
  have := hp.1
  have := quasicategory_fullSections_of_quasicategory (q := p) (u := 𝟙 (nerve B)) (P := P)
  obtain ⟨hT, hw⟩ := relativeCones_of_presentable_fibres hp hfib hF L hL
  obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_fullSections (E := ∅) hp hT hw
    (fun v _ => iff_of_true (hP v) fun _ h => absurd h (Set.notMem_empty _)) d
  obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq h x hd hh.1
  exact ⟨c, hh.sset⟩

include hp in
/-- Values at representatives of all objects are jointly conservative. -/
theorem isInvertibleEdge_fullSections_of_equivalence (e : B' ≌ B)
    {x y : (fullSections p (𝟙 (nerve B)) P : SSet.{u}) _⦋0⦌} (a : Edge x y)
    (ha : ∀ b : B', IsInvertibleEdge (a.map
      (fullSectionsValue p (𝟙 (nerve B)) P (nerveEquiv.symm (e.functor.obj b))))) :
    IsInvertibleEdge a := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  let i := (fullSections p (𝟙 (nerve B)) P).ι
  let r := (MonoidalClosed.pre (nerveMap e.functor)).app X
  have hE : ∀ k, fullSectionsValue p (𝟙 (nerve B)) P k ≫ (fibre p _).ι =
      i ≫ SSet.evalAt X k := fun k => by
    ext d z
    rfl
  have h₁ : ((ihom (nerve B')).obj X).IsInvertibleEdge ((a.map i).map r).edge := by
    refine isInvertibleEdge_of_components _ fun b => ?_
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
    refine cast (congrArg X.IsInvertibleEdge ?_)
      ((isInvertibleEdge_iff_edge _).1 ((ha b).map (fibre p _).ι))
    refine (congrArg (fun φ : (fullSections p (𝟙 (nerve B)) P : SSet.{u}) ⟶ X => φ.app _ a.edge)
      (hE (nerveEquiv.symm (e.functor.obj b)))).trans ?_
    have eb : ((nerveMap e.functor).app _ (nerveEquiv.symm b) : (nerve B) _⦋0⦌) =
        nerveEquiv.symm (e.functor.obj b) := ComposableArrows.ext₀ rfl
    rw [← eb]
    rfl
  have h₂ := (CatTransfer.isEquivalence_pre
    (CoherentNerve.isEquivalence_nerveMap e) X).isInvertibleEdge_of_app h₁
  refine isInvertibleEdge_fullSections a fun k => ?_
  refine isInvertibleEdge_subcomplex p (fibre p _) (a.map (fullSectionsValue p (𝟙 (nerve B)) P k))
    (s := k) ?_ (fun {n} z hz _ => ?_) ((isInvertibleEdge_iff_edge _).2 ?_)
  · exact (congrArg (fun φ : (fibre p k : SSet.{u}) ⟶ nerve B => φ.app (op ⦋1⦌)
      (a.map (fullSectionsValue p (𝟙 (nerve B)) P k)).edge) (fibre_ι_comp p k)).trans
        (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (nerve B).map ψ.op k)
          (Subsingleton.elim _ _))
  · exact (Subcomplex.mem_ofSimplex_obj_iff k _).2 ⟨SimplexCategory.const _ _ 0, hz.symm⟩
  · refine cast (congrArg X.IsInvertibleEdge ?_)
      (LocalizationExistence.isInvertibleEdge_app (SSet.evalAt X k) h₂)
    exact (congrArg (fun φ : (fullSections p (𝟙 (nerve B)) P : SSet.{u}) ⟶ X => φ.app _ a.edge)
      (hE k)).symm

variable [Small.{w} B']

include hp hfib hF hP in
/-- **The sections of a family of presentable infinity-categories over an essentially small base
are presentable.** -/
theorem exists_isPresentable_fullSections (e : B' ≌ B) :
    ∃ _ : Quasicategory (fullSections p (𝟙 (nerve B)) P : SSet.{u}),
      IsPresentable.{w} (fullSections p (𝟙 (nerve B)) P : SSet.{u}) := by
  have := hp.1
  have hΓ := quasicategory_fullSections_of_quasicategory (q := p) (u := 𝟙 (nerve B)) (P := P)
  have hsmall : ∀ s, HasSmallFillers.{w} (fibre p s : SSet.{u}) := fun s => by
    obtain ⟨_, hs⟩ := hfib s
    exact hasSmallFillers_of_locallySmall hs.2.1
  have hadj := fun b : B' => exists_adjunction_fullSectionsValue.{w} (e.functor.obj b) hp
    (fun s L hL => (hfib s).elim fun _ hs => hs.hasColimitsOfShape hL)
    (fun f T hT L hL => preservesColimitsOfShape_associatedFunctor hp hF f T hT L hL) hP
  choose hA hB F adj using hadj
  exact ⟨hΓ, isPresentable_of_adjunctions (P := ⟨_, hΓ⟩)
    (X := fun b : B' => ⟨_, hA b⟩) (isCocomplete_fullSections hp hfib hF hP)
    (hasSmallFillers_fullSections_of_equivalence hp e hsmall P)
    (fun b => (hfib _).elim fun _ hs => hs) (F := F) (fun b => (adj b).some)
    (fun b => preservesSmallColimits_fullSectionsValue hp hfib hF hP _)
    fun x y a ha => isInvertibleEdge_fullSections_of_equivalence hp e a ha⟩

end InfinityCat
