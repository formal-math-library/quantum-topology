/-
Left fibrations over a point and spaces.
-/
import Canon.InfinityFoundations.LeftFibrationCategory

/-!
# Left fibrations over a point are spaces

Forgetting the map to a point identifies the infinity-category of left fibrations over `Δ[0]`
with the infinity-category of spaces: it is an isomorphism of simplicial sets.

## Main results

* `InfinityFoundations.leftFibrations_toPoint`: a Kan complex is a left fibration over a point.
* `InfinityFoundations.isIso_pointLeftFibrationsToSpaces`: the identification is an isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

namespace InfinityFoundations

/-- A Kan complex is a left fibration over a point. -/
theorem leftFibrations_toPoint (K : SSet.{u}) [KanComplex K] :
    SSet.leftFibrations (stdSimplex.isTerminalObj₀.from K) := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling a
  exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- A Kan complex as an object of the category of left fibrations over a point. -/
noncomputable def pointObject
    (K : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) :
    SSet.LFib (Δ[0] : SSet.{u}) :=
  ⟨Over.mk (stdSimplex.isTerminalObj₀.from K.obj), have := K.property
    leftFibrations_toPoint K.obj⟩

/-- The simplicial functor from Kan complexes to left fibrations over a point. -/
noncomputable def spacesEnrichedFunctor :
    EnrichedFunctor SSet.{u} (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))
      (SSet.LFib (Δ[0] : SSet.{u})) where
  obj := pointObject
  map K L := Subfunctor.lift (𝟙 _) (fun n s _ m f => by
    ext x
    have : Subsingleton ((Δ[0] : SSet.{u}).obj m) :=
      stdSimplex.objEquiv.injective.subsingleton
    exact Subsingleton.elim _ _)
  map_id K := by
    ext n x
    rfl
  map_comp K L M := by
    ext n x
    rfl

/-- An object of the category of left fibrations over a point is determined by its total
space. -/
theorem pointEnrichedFunctor_obj_injective :
    Function.Injective (pointEnrichedFunctor.{u}).obj := by
  rintro ⟨⟨X, ⟨⟨⟩⟩, p⟩, hp⟩ ⟨⟨Y, ⟨⟨⟩⟩, q⟩, hq⟩ h
  obtain rfl : X = Y := congrArg ObjectProperty.FullSubcategory.obj h
  obtain rfl : p = q := stdSimplex.isTerminalObj₀.hom_ext _ _
  rfl

/-- The identification of left fibrations over a point with spaces is an isomorphism of
simplicial sets. -/
theorem isIso_pointLeftFibrationsToSpaces : IsIso pointLeftFibrationsToSpaces.{u} := by
  have : ∀ n, IsIso ((pointLeftFibrationsToSpaces.{u}).app n) := fun n => by
    rw [isIso_iff_bijective]
    constructor
    · rintro ⟨obj, map, _, _⟩ ⟨obj', map', _, _⟩ h
      change EnrichedFunctor.mk _ _ _ _ = EnrichedFunctor.mk _ _ _ _ at h
      simp only [EnrichedFunctor.mk.injEq] at h
      obtain rfl : obj = obj' := funext fun i =>
        pointEnrichedFunctor_obj_injective (congrFun h.1 i)
      obtain rfl : map = map' := by
        funext i j
        exact (cancel_mono (SSet.overSHomFibre (obj i).obj (obj j).obj).ι).1
          (congrFun (congrFun (eq_of_heq h.2) i) j)
      rfl
    · exact fun σ => ⟨EnrichedFunctor.comp SSet σ spacesEnrichedFunctor, rfl⟩
  exact NatIso.isIso_of_isIso_app _

end InfinityFoundations
