import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre

/-!
# The ends of the bar construction of two tensored infinity-categories

Over `[0]` the two-sided bar construction `M ×_A N` is equivalent to the product of the two
underlying infinity-categories: the Segal condition of the left action at `[0]` says that the fibre
of the monoidal infinity-category is contractible.

## Main results

* `FurtherTheory.isEquivalence_barEnds_of_isLeftTensored`
* `FurtherTheory.exists_isActionFunctor_of_isLeftTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- The fibres of a bar construction over the base form a fibre product. -/
theorem isPullback_fibre_bar (s : (NDelta.{u} 1) _⦋0⦌) :
    IsPullback (fibreMap (p := barToBase p r l) (q := l ≫ p) (pullback.snd r l)
        (StableRelativeTensor.snd_comp_eq_barToBase p r l) s)
      (fibreMap (p := barToBase p r l) (q := r ≫ p) (pullback.fst r l) rfl s)
      (fibreMap (p := l ≫ p) (q := p) l rfl s) (fibreMap (p := r ≫ p) (q := p) r rfl s) := by
  have h : pullback.snd r l ≫ l ≫ p = (pullback.fst r l ≫ r ≫ p) ≫ 𝟙 (NDelta.{u} 1) :=
    (StableRelativeTensor.snd_comp_eq_barToBase p r l).trans (Category.comp_id _).symm
  exact isPullback_fibreMapOver (IsPullback.of_hasPullback r l).flip _ h (Category.comp_id _).symm s

/-- **The ends.**  Over `[0]` the bar construction of two tensored infinity-categories is the
product of the two underlying infinity-categories. -/
theorem isEquivalence_barEnds_of_isLeftTensored (hr : IsCoCartesianFibration (r ≫ p))
    (hl : IsLeftTensored p l) : InfinityCat.IsEquivalence (barEnds p r l) := by
  have := hr.1
  have := hl.isDeltaMonoidal.isCoCartesianFibration.1
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  obtain ⟨F, hF, hE⟩ := hl.segal 0
  have hF' : AreNaturallyEquivalent F (𝟙 _) :=
    StableRelativeTensor.areNaturallyEquivalent_id_of_vertexEdge_zero hl.isCoCartesianFibration hF
  have h := IsEquivalence.of_isPullback_lift
    (isIsofibration_fibreMap p l hl.isIsofibration (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) hE
    (isPullback_fibre_bar (p := p) (r := r) (l := l) (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
  have e := hF'.comp_left (fibreMap (p := barToBase p r l) (q := l ≫ p) (pullback.snd r l)
    (StableRelativeTensor.snd_comp_eq_barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
  rw [Category.comp_id] at e
  exact h.of_areNaturallyEquivalent (e.lift _)

/-- A left tensored infinity-category has an action functor. -/
theorem exists_isActionFunctor_of_isLeftTensored (hl : IsLeftTensored p l) :
    ∃ T, IsActionFunctor p l T := by
  obtain ⟨F, hF, -, -, G, hG, -⟩ := hl.segal 1
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl.isCoCartesianFibration
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
  refine ⟨G ≫ D, F, D, ?_, hD, ?_⟩
  · convert hF using 2
    exact congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => NDelta.edgeOf.{u} f)
      (SimplexCategory.Hom.ext (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
  · have e := hG.comp_right D
    rwa [Category.id_comp, Category.assoc] at e

end FurtherTheory
