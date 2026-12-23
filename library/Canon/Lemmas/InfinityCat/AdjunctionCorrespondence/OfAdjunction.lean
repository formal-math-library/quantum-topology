import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionCorrespondence.CounitTransformation
import Canon.Lemmas.InfinityCat.AdjunctionCorrespondence.OfFibration
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion

/-!
# Adjoint functors are associated to a fibration over the 1-simplex

For a functor `F` with a right adjoint `G` the relative nerve of `F`, read as a diagram on `[1]`,
is a coCartesian fibration over the 1-simplex to which `F` is associated.  The counit arrows make
it a Cartesian fibration to which `G` is associated.  So a unit transformation exists exactly if
both functors are associated to one such fibration (Lurie, *Higher topos theory*, Definition
5.2.2.1 and Proposition 5.2.2.8).

## Main results

* `InfinityCat.IsLeftAdjoint.areAdjointFunctors`: the fibration of an adjunction.
* `InfinityCat.isLeftAdjoint_iff_areAdjointFunctors`: the comparison of the two definitions.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

open Export (relativeNerve)

namespace Monadicity

variable {I : Type u} [SmallCategory I] {T : I ⥤ SSet.{u}} {i j : I} {S : SSet.{u}}

/-- The functor at a morphism of a diagram and its right adjoint are associated to the relative
nerve. -/
theorem exists_associatedFunctors (hT : ∀ i, Quasicategory (T.obj i)) (a : i ⟶ j)
    (e : nerve I ⟶ S) [IsIso e] {g : (⟨T.obj j, hT j⟩ : SSet.QCat.{u}) ⟶ ⟨T.obj i, hT i⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (T.map a) :
      (⟨T.obj i, hT i⟩ : SSet.QCat.{u}) ⟶ ⟨T.obj j, hT j⟩) g) {s t : S _⦋0⦌} (E : SSet.Edge s t)
    (hs : e.app _ (objVertex i) = s) (ht : e.app _ (objVertex j) = t)
    (hE : E.edge = e.app _ (homEdge a)) :
    ∃ (h₀ : T.obj i ⟶ (fibre (relativeNerve.proj T ≫ e) s : SSet.{u}))
      (h₁ : T.obj j ⟶ (fibre (relativeNerve.proj T ≫ e) t : SSet.{u})),
      IsCoCartesianAssociatedFunctor (relativeNerve.proj T ≫ e) E (T.map a) h₀ h₁ ∧
        StatementNotions.IsCartesianAssociatedFunctor (relativeNerve.proj T ≫ e) E g.hom h₀ h₁ := by
  subst hs ht
  have h := isCartesianAssociatedFunctor_of_adjunction a hT e adj E hE
  refine ⟨_, _, ⟨h.1, h.2.1, pushHom T a, ?_, ι₀_pushHom a, ι₁_pushHom a, fun c =>
    isCoCartesianEdge_comp_iso e (isCoCartesianEdge_pushHom a hT c)⟩, h⟩
  rw [← Category.assoc, pushHom_proj, Category.assoc, hE, yonedaEquiv_symm_comp]

end Monadicity

open Monadicity

variable {C D : SSet.{u}} [hC : Quasicategory C] [hD : Quasicategory D] {F : C ⟶ D} {G : D ⟶ C}

/-- **Adjoint functors are associated to one fibration** over the 1-simplex, Cartesian and
coCartesian: the relative nerve of the left adjoint. -/
theorem IsLeftAdjoint.areAdjointFunctors (h : IsLeftAdjoint F G) : AreAdjointFunctors F G := by
  obtain ⟨adj⟩ : Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk F : (⟨C, hC⟩ : SSet.QCat.{u}) ⟶ ⟨D, hD⟩) (ObjectProperty.homMk G)) :=
    IsLeftAdjoint.nonempty_adjunction h
  let T : ULift.{u} (Fin 2) ⥤ SSet.{u} :=
    Monotone.functor (f := ULift.down) (fun _ _ h => h) ⋙ ComposableArrows.mk₁ F
  have hT : ∀ i, Quasicategory (T.obj i) := by
    rintro ⟨i⟩
    fin_cases i
    · exact hC
    · exact hD
  let e := (stdSimplex.isoNerve.{u} 1).inv
  have hp : IsCoCartesianFibration (relativeNerve.proj T ≫ e) :=
    isCoCartesianFibration_proj_comp hT e
  have := hp.1
  have hop : IsCoCartesianFibration (opFunctor.map (relativeNerve.proj T)) := by
    refine isCoCartesianFibration_op_proj_of_adjunction hT fun {i j} f => ?_
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl := Subsingleton.elim f (𝟙 i)
      rw [T.map_id]
      exact ⟨𝟙 _, ⟨Adjunction.identity _⟩⟩
    · obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      have h : i ≤ j := (leOfHom f : (⟨i⟩ : ULift.{u} (Fin 2)) ≤ ⟨j⟩)
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
        fin_cases i <;> fin_cases j <;> simp_all
      exact ⟨ObjectProperty.homMk G, ⟨adj⟩⟩
  let a : (⟨0⟩ : ULift.{u} (Fin 2)) ⟶ ⟨1⟩ := homOfLE (Fin.zero_le _)
  obtain ⟨h₀, h₁, hF, hG⟩ := exists_associatedFunctors hT a e (g := ObjectProperty.homMk G) adj
    intervalEdge rfl rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  refine ⟨_, _, h₀, h₁, isCartesianFibration_of_isCoCartesianFibration_op ?_, hp, hF, hG⟩
  rw [Functor.map_comp]
  exact hop.of_isPullback (t := 𝟙 _) (g := inv (opFunctor.map e)) (.of_horiz_isIso ⟨by simp⟩)

/-- **The two definitions of adjoint functors agree**: there is a unit transformation for `F` and
`G` exactly if both are associated to one Cartesian and coCartesian fibration over the
1-simplex. -/
theorem isLeftAdjoint_iff_areAdjointFunctors : IsLeftAdjoint F G ↔ AreAdjointFunctors F G :=
  ⟨IsLeftAdjoint.areAdjointFunctors, AreAdjointFunctors.isLeftAdjoint⟩

end InfinityCat
