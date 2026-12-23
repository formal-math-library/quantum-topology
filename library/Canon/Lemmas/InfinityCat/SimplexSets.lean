import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalTensor
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# Sets of simplices

For `0 < d` the discrete fibration over `N(Δᵒᵖ)` whose fibre over `[n]` is the set of all sets of
injective maps `[d] → [n]` has points for fibres over `[n]` if `n < d`, and two objects over `[d]`.
It has the properties of a left action on a point, except that the Segal condition holds below `[d]`
only.

## Main results

* `InfinityCat.SimplexSets.properties`, `InfinityCat.SimplexSets.not_isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SimplexSets

/-- The functor that sends `[n]` to the set of all sets of injective maps `[d] → [n]`, with
preimages for maps. -/
def sets (d : ℕ) : (DeltaN.{u} 1)ᵒᵖ ⥤ Type u where
  obj J := ULift.{u} {S : Set (⦋d⦌ ⟶ J.unop.shape 0) // ∀ a ∈ S, Function.Injective a.toOrderHom}
  map f := ↾fun S => ⟨⟨{a | a ≫ f.unop 0 ∈ S.down.1}, fun _ ha =>
    Function.Injective.of_comp (f := (f.unop 0).toOrderHom) (S.down.2 _ ha)⟩⟩
  map_id J := by
    ext S a
    exact iff_of_eq (congrArg (· ∈ S.down.1) (Category.comp_id a))
  map_comp _ _ := rfl

variable (d : ℕ)

/-- The projection of the category of elements, over `N(Δᵒᵖ)`. -/
abbrev proj : nerve (sets.{u} d).Elements ⟶ NDelta.{u} 1 :=
  nerveMap (CategoryOfElements.π _)

/-- The projection is an isofibration. -/
theorem isIsofibration_proj : IsIsofibration (proj.{u} d) := by
  have hp := isCoCartesianFibration_nerveMap_π (sets.{u} d)
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  refine ⟨inferInstance, this, hp.1, fun x y g ⟨I⟩ => ?_⟩
  obtain ⟨e, he₁, he₂, he₃⟩ := hp.2 x g.edge g.src_eq
  let d : Edge x ((nerve _).δ 0 e) := Edge.mk e he₁ rfl
  obtain ⟨J⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 d he₃ (he₂.symm ▸ ⟨I.ofEq rfl⟩)
  exact ⟨_, d, ⟨J.ofEq rfl⟩, he₂⟩

variable {d}

/-- Below `[d]` there is one set of injective maps, the empty one. -/
theorem subsingleton_sets {n : ℕ} (hn : n < d) :
    Subsingleton ((sets.{u} d).obj (.op (.of fun _ => ⦋n⦌))) := by
  have h : ∀ a : ⦋d⦌ ⟶ ⦋n⦌, ¬ Function.Injective a.toOrderHom := fun a ha => by
    have := Fintype.card_le_of_injective _ ha
    simp at this
    omega
  refine ⟨fun S T => ULift.ext _ _ (Subtype.ext (Set.ext fun a => ?_))⟩
  exact iff_of_false (fun ha => h a (S.down.2 a ha)) fun ha => h a (T.down.2 a ha)

/-- The fibre over `[n]` has one simplex in each degree if `n < d`. -/
theorem fibre_ext {n : ℕ} (hn : n < d) {Δ : SimplexCategoryᵒᵖ}
    (x y : (fibre (proj.{u} d) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}).obj Δ) : x = y :=
  have := subsingleton_sets.{u} hn
  (fibreElementsEquiv (sets.{u} d) (.op (.of fun _ => ⦋n⦌)) Δ).injective (Subsingleton.elim _ _)

/-- The fibres of the identity of the base have one simplex in each degree. -/
theorem fibre_id_ext (s : (NDelta.{u} 1) _⦋0⦌) {Δ : SimplexCategoryᵒᵖ}
    (x y : (fibre (𝟙 (NDelta.{u} 1)) s : SSet.{u}).obj Δ) : x = y :=
  Subtype.ext (eq_of_mem_ofSimplex_vertex s x.2 y.2)

/-- The projection has the properties of a left action on a point, with the Segal condition below
`[d]`. -/
theorem properties (hd : 0 < d) :
    IsDeltaMonoidal 1 (𝟙 (NDelta.{u} 1)) ∧ IsIsofibration (proj.{u} d) ∧
      IsCoCartesianFibration (proj.{u} d ≫ 𝟙 _) ∧
      (∀ e, IsCoCartesianEdge (proj.{u} d ≫ 𝟙 _) e →
        IsCoCartesianEdge (𝟙 _) ((proj.{u} d).app _ e)) ∧
      ∀ n < d, ∃ F : (fibre (proj.{u} d ≫ 𝟙 _) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
          tensoredUnderlying (𝟙 _) (proj.{u} d),
        IsAssociatedFunctor (proj.{u} d ≫ 𝟙 _)
            (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) F ∧
          IsEquivalence (lift (fibreMap (proj.{u} d) rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) := by
  refine ⟨isDeltaMonoidal_of_isIso _, isIsofibration_proj d,
    isCoCartesianFibration_nerveMap_π (sets.{u} d), fun _ _ => isCoCartesianEdge_of_isIso _ _,
    fun n hn => ?_⟩
  let f : (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌)) ⟶ op (DeltaN.of fun _ => ⦋0⦌) :=
    (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from
      fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
  refine ⟨fibreElementsMap (sets.{u} d) f, isAssociatedFunctor_fibreElementsMap (sets.{u} d) f, ?_⟩
  have : InnerFibration (proj.{u} d) := (isCoCartesianFibration_nerveMap_π (sets.{u} d)).1
  have : Quasicategory (fibre (proj.{u} d ≫ 𝟙 _) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    quasicategory_fibre (proj.{u} d) _
  refine @isEquivalence_of_isIso _ _ _ ((NatTrans.isIso_iff_isIso_app _).2 fun Δ =>
    (isIso_iff_bijective _).2 ⟨fun x y _ => fibre_ext hn x y, fun z =>
      ⟨(fibreElementsEquiv (sets.{u} d) (.op (.of fun _ => ⦋n⦌)) Δ).symm ⟨∅, fun _ => False.elim⟩,
        Prod.ext (fibre_id_ext _ _ _) (fibre_ext hd _ _)⟩⟩) _

/-- Over `[d]` there are two sets, so the Segal condition fails. -/
theorem not_isEquivalence (hd : 0 < d)
    (F : (fibre (proj.{u} d ≫ 𝟙 _) (NDelta.pt fun _ => ⦋d⦌) : SSet.{u}) ⟶
      tensoredUnderlying (𝟙 _) (proj.{u} d)) :
    ¬ IsEquivalence (lift (fibreMap (proj.{u} d) rfl (NDelta.pt fun _ : Fin 1 => ⦋d⦌)) F) := by
  rintro ⟨-, -, G, hG, -⟩
  let v := (fibreElementsEquiv (sets.{u} d) (.op (.of fun _ => ⦋d⦌)) (op ⦋0⦌)).symm
  have h S : v S = G.app _ ((lift (fibreMap (proj.{u} d) rfl
      (NDelta.pt fun _ : Fin 1 => ⦋d⦌)) F).app _ (v S)) :=
    hG.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π (sets.{u} d) _) (v S)
  have h' := v.injective ((h ⟨∅, fun _ => False.elim⟩).trans ((congrArg (G.app _)
    (Prod.ext (fibre_id_ext _ _ _) (fibre_ext hd _ _))).trans
      (h ⟨{𝟙 _}, fun a ha => (Set.mem_singleton_iff.1 ha) ▸ fun _ _ h => h⟩).symm))
  exact (congrArg (fun S => 𝟙 ⦋d⦌ ∈ S.down.1) h').mpr rfl

end InfinityCat.SimplexSets
