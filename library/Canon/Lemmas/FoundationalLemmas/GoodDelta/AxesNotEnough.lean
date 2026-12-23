import Canon.InfinityCat.GoodDeltaMonoidal
import Canon.Lemmas.InfinityCat.AxisCut
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.DiscreteColimit
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.ElementsTensor
import Canon.Lemmas.InfinityCat.GoodMonoidalIso
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SiftedConnected

/-!
# Good axes do not make a good `E_n`-monoidal infinity-category

The presheaf on `Δ²` that has, beside a base element, one element for each morphism to
`([2], [2])` with both components surjective gives a coCartesian fibration over the nerve of
`(Δ²)ᵒᵖ`.  On each axis it is a point, so the restrictions to the axes are good monoidal
infinity-categories; over `([2], [2])` its fibre has two objects, so Segal's condition fails.
So goodness has to ask the `E_n`-monoidal structure beside the axes.

## Main definitions and results

* `FoundationalLemmas.GoodDelta.corner`: the presheaf.
* `FoundationalLemmas.GoodDelta.axes_good_and_not_isDeltaMonoidal_corner`: the example.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FoundationalLemmas.GoodDelta

/-- The nerve of the elements of a presheaf on `Δ` with one element over each object is a good
monoidal infinity-category: the trivial one. -/
theorem isGoodMonoidal_nerveMap_π_of_unique (G : (DeltaN.{u + 1} 1)ᵒᵖ ⥤ Type (u + 1))
    (hG : ∀ X, Nonempty (Unique (G.obj X))) :
    IsGoodMonoidal (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) := by
  have hp : IsDeltaMonoidal 1 (C := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) := by
    refine ⟨isCoCartesianFibration_nerveMap_π G, fun I => ?_⟩
    obtain ⟨_⟩ := hG (op (DeltaN.of I))
    obtain ⟨_⟩ := hG (op (DeltaN.corolla 1))
    have hiso := isIso_pi_lift_fibreElementsMap G (fun c => (DeltaN.cellHom.{u + 1} I c).op)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨default, Subsingleton.elim _ _⟩⟩
    exact ⟨fun c => fibreElementsMap G (DeltaN.cellHom I c).op,
      fun c => isAssociatedFunctor_fibreElementsMap G (DeltaN.cellHom I c).op,
      @isEquivalence_of_isIso _ _ _ hiso
        (@quasicategory_fibre _ _ _ (isCoCartesianFibration_nerveMap_π G).1 _)⟩
  have hext : ∀ (b : (DeltaN.{u + 1} 1)ᵒᵖ) (X : SSet.{u + 1})
      (f g : X ⟶ (fibre (nerveMap (CategoryOfElements.π G)) (nerveEquiv.symm b) :
        SSet.{u + 1})), f = g := by
    intro b X f g
    obtain ⟨_⟩ := hG b
    exact SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun _ =>
      (fibreElementsEquiv G b Δ).injective (Subsingleton.elim _ _)
  refine ⟨hp, fun K _ hs => ?_⟩
  have := isConnected_of_isSifted hs
  obtain ⟨k₀⟩ := hs.1
  refine ⟨?_, fun T _ => ?_⟩
  · intro d
    refine ⟨CartesianMonoidalCategory.fst _ _ ≫ d, d.app _ k₀, hext _ _ _ _, ?_⟩
    apply isColimitCocone_fibre_nerveMap_π
    all_goals first | exact k₀ | exact hs.1 | exact hext _ _ _ _
  · intro h x _
    apply isColimitCocone_fibre_nerveMap_π
    all_goals first | exact k₀ | exact hs.1 | exact hext _ _ _ _

/-- The object `([2], [2])` of `Δ²`. -/
def square : DeltaN.{u} 2 := DeltaN.of fun _ => ⦋2⦌

/-- A morphism to `([2], [2])` with both components surjective. -/
def IsFull {X : DeltaN.{u} 2} (f : X ⟶ square) : Prop :=
  ∀ k, Function.Surjective (f k).toOrderHom

open scoped Classical in
/-- The presheaf with a base element and one for each morphism to `([2], [2])` with both
components surjective: a restriction that loses surjectivity goes to the base element. -/
noncomputable def corner : (DeltaN.{u} 2)ᵒᵖ ⥤ Type u where
  obj X := Option (ULift.{u} {f : X.unop ⟶ square // IsFull f})
  map g := TypeCat.ofHom fun a => a.bind fun f =>
    if h : IsFull (g.unop ≫ f.down.1) then some ⟨⟨_, h⟩⟩ else none
  map_id X := by
    ext a
    rcases a with - | ⟨f, hf⟩
    · rfl
    · simp [hf]
  map_comp g g' := by
    ext a
    rcases a with - | ⟨f, hf⟩
    · rfl
    · by_cases h : IsFull (g.unop ≫ f)
      · simp [h, Category.assoc]
      · have h' : ¬ IsFull (g'.unop ≫ g.unop ≫ f) := fun hc => h fun k =>
          Function.Surjective.of_comp (f := (g.unop ≫ f) k |>.toOrderHom)
            (g := (g'.unop k).toOrderHom) (hc k)
        simp [h, h']

/-- On an axis the presheaf has one element: a coordinate `[1]` surjects onto no `[2]`. -/
theorem nonempty_unique_corner_axes (σ : Fin 1 ↪ Fin 2) (X : (DeltaN.{u} 1)ᵒᵖ) :
    Nonempty (Unique (((DeltaN.axes.{u} σ).op ⋙ corner).obj X)) := by
  refine ⟨⟨⟨none⟩, fun a => ?_⟩⟩
  rcases a with - | ⟨f, hf⟩
  · rfl
  · obtain ⟨j, hj⟩ : ∃ j, ∀ i, σ i ≠ j :=
      ⟨σ 0 + 1, fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; omega⟩
    have hc := Fintype.card_le_of_surjective _ (hf j)
    simp only [Fintype.card_fin] at hc
    change 2 + 1 ≤ (((DeltaN.axes.{u} σ).obj X.unop).shape j).len + 1 at hc
    rw [DeltaN.len_axes_obj_of_forall_ne σ X.unop hj] at hc
    omega

/-- A coCartesian fibration over the nerve of `(Δ²)ᵒᵖ` whose restrictions to the axes are good
monoidal infinity-categories and which is not `Δ²`-monoidal. -/
theorem axes_good_and_not_isDeltaMonoidal_corner :
    IsCoCartesianFibration (nerveMap (CategoryOfElements.π (corner.{u + 1}))) ∧
      (∀ (σ : Fin 1 ↪ Fin 2) (W : SSet.{u + 1}) (q : W ⟶ NDelta.{u + 1} 1),
        IsDeltaRestriction σ (C' := nerve (corner.{u + 1}).Elements)
          (nerveMap (CategoryOfElements.π corner)) q → IsGoodMonoidal q) ∧
      ¬ IsDeltaMonoidal 2 (C := nerve (corner.{u + 1}).Elements)
          (nerveMap (CategoryOfElements.π corner)) := by
  refine ⟨isCoCartesianFibration_nerveMap_π _, fun σ W q hq => ?_, fun h => ?_⟩
  · obtain ⟨t, sq⟩ := hq
    have sq' := isPullback_nerveMap_elements_precomp (DeltaN.axes.{u + 1} σ).op corner
    exact IsGoodMonoidal.of_iso_over (sq'.isoIsPullback _ _ sq)
      (sq'.isoIsPullback_hom_snd _ _ sq)
      (isGoodMonoidal_nerveMap_π_of_unique _ (nonempty_unique_corner_axes σ))
  · obtain ⟨G, hG, hE⟩ := h.segal fun _ => ⦋2⦌
    have hb := bijective_of_isEquivalence_pi_lift corner
      (fun c => (DeltaN.cellHom.{u + 1} (fun _ => ⦋2⦌) c).op) G hG hE
    have hu : ∀ a : corner.obj (op (DeltaN.corolla.{u + 1} 2)), a = none := by
      rintro (- | ⟨f, hf⟩)
      · rfl
      · have hc := Fintype.card_le_of_surjective _ (hf 0)
        simp only [Fintype.card_fin] at hc
        exact absurd hc (by simp [square, DeltaN.corolla, DeltaN.of])
    exact Option.some_ne_none _ (hb.1 (a₁ := some ⟨⟨𝟙 square, fun _ => Function.surjective_id⟩⟩)
      (a₂ := none) (funext fun c => (hu _).trans (hu _).symm))

end FoundationalLemmas.GoodDelta
