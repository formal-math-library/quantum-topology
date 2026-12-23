import Canon.InfinityCat.IndSymmetricMonoidal
import Canon.Lemmas.InfinityCat.DiagramCoreflection.Fibres
import Canon.Lemmas.InfinityCat.Stable.Additive.Biproduct
import Canon.Lemmas.InfinityCat.Stable.ExactLift

/-!
# Exact functors and exact tensor products

A functor of stable ∞-categories is *exact* when it carries zero objects to zero objects and fibre
sequences to fibre sequences.  It is then right exact, and conversely: beside a pushout square
paste the fibre square of its left edge; the left and the outer square are fibre sequences, so
their images are pushout squares, and the image of the right square is one by cancellation
(Lurie, *Higher algebra*, Proposition 1.1.4.1).  So the tensor product of a symmetric monoidal
stable ∞-category is exact in the sense of `HasExactTensorProduct` exactly when tensoring with an
object, on either side, is an exact functor.

## Main results

* `InfinityCat.isRightExact_iff_map_fibreSequences`: right exact functors are exact functors.
* `InfinityCat.SymmetricMonoidalInfinityCategory.hasExactTensorProduct_iff_map_fibreSequences`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A functor of stable ∞-categories that carries fibre sequences to pullback squares keeps all
pullback squares. -/
theorem isPullbackSquare_comp_of_map_fibreSequences {X Y : SSet.{u}} (hX : IsStableCategory X)
    (hY : IsStableCategory Y) {F : X ⟶ Y}
    (hF : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (w.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (w ≫ F))
          ((unitSquareTriangle 1 0).map (w ≫ F)))
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)) := by
  have := hX.quasicategory
  have := hY.quasicategory
  obtain ⟨r, hr, hr₀, hrpb⟩ := exists_nullPullback hX ((unitSquareEdge 0 0 0 1).map z)
  obtain ⟨D, rfl, rfl⟩ := exists_rectangle r z (column_eq r z hr)
  have ho : IsZeroVertex X ((stdSimplex.δ 1 ▷ Δ[1] ≫ D).app _ (unitSquareVertex 0 1)) := by
    refine cast (congrArg (IsZeroVertex X) (congrArg (D.app _) ?_)) hr₀
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
  rw [isPullbackSquare_iff_isPushoutSquare_of_stable hX] at hz
  rw [isPullbackSquare_iff_isPushoutSquare_of_stable hY, Category.assoc]
  refine isPushoutSquare_right ?_ ?_
  · rw [← Category.assoc, ← isPullbackSquare_iff_isPushoutSquare_of_stable hY]
    exact hF _ hr₀ hrpb
  · rw [← Category.assoc, ← isPullbackSquare_iff_isPushoutSquare_of_stable hY]
    refine hF _ ho ((isPullbackSquare_iff_isPushoutSquare_of_stable hX _).2 ?_)
    exact isPushoutSquare_outer ((isPullbackSquare_iff_isPushoutSquare_of_stable hX _).1 hrpb) hz

/-- **Right exact functors are exact functors** (Lurie, *Higher algebra*, Proposition 1.1.4.1): a
functor of stable ∞-categories preserves finite colimits exactly when it carries zero objects to
zero objects and fibre sequences to fibre sequences. -/
theorem isRightExact_iff_map_fibreSequences {X Y : SSet.{u}} (hX : IsStableCategory X)
    (hY : IsStableCategory Y) (F : X ⟶ Y) :
    SSet.IsRightExact F ↔ (∀ z, IsZeroVertex X z → IsZeroVertex Y (F.app _ z)) ∧
      ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (w.app _ (unitSquareVertex 0 1)) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
          IsPullbackSquare ((unitSquareTriangle 0 1).map (w ≫ F))
            ((unitSquareTriangle 1 0).map (w ≫ F)) := by
  have := hX.quasicategory
  have := hY.quasicategory
  refine ⟨fun h => ⟨fun z hz => isZeroVertex_app_of_isRightExact hX hY h hz,
    fun w _ hw => isPullbackSquare_comp_of_isRightExact hX hY h w hw⟩, fun h => ?_⟩
  exact isRightExact_of_map_pullbackSquares hX hY F
    (fun z hz => isStronglyInitial_of_isHomInitial (h.1 z hz).1)
    (isPullbackSquare_comp_of_map_fibreSequences hX hY h.2)

/-- **Exact tensor products are exact in each variable**: on a symmetric monoidal ∞-category `C`
with stable underlying ∞-category the tensor product is exact if and only if, for every tensor
product `T` and every object `x`, the functors `T(-, x)` and `T(x, -)` are exact: they carry zero
objects to zero objects and fibre sequences, the pullback squares with a zero object in the corner
`(0, 1)`, to fibre sequences. -/
theorem SymmetricMonoidalInfinityCategory.hasExactTensorProduct_iff_map_fibreSequences
    {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : IsStableCategory (underlying C.proj : SSet.{u})) :
    C.HasExactTensorProduct ↔ ∀ T, C.IsTensorProduct T →
      ∀ (x : (underlying C.proj : SSet.{u}) _⦋0⦌) (F : (underlying C.proj : SSet.{u}) ⟶ _),
        (F = lift (𝟙 _) (SSet.const x) ≫ T ∨ F = lift (SSet.const x) (𝟙 _) ≫ T) →
          (∀ z, IsZeroVertex _ z → IsZeroVertex _ (F.app _ z)) ∧
            ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ underlying C.proj,
              IsZeroVertex _ (w.app _ (unitSquareVertex 0 1)) →
              IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
                IsPullbackSquare ((unitSquareTriangle 0 1).map (w ≫ F))
                  ((unitSquareTriangle 1 0).map (w ≫ F)) := by
  refine forall₂_congr fun T _ => forall_congr' fun x => ?_
  simp only [← isRightExact_iff_map_fibreSequences hC hC, forall_eq_or_imp, forall_eq]

end InfinityCat
