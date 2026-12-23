import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LinearTransform.Postcomposition

/-!
# Natural equivalences of families of linear functors

A family of linear functors between infinity-categories tensored over `A` is a functor of two
variables over `A`.  Two families are naturally equivalent exactly when their functors of two
variables are so over `A`, and one family is another one followed by `G` exactly when this holds
for the functors of two variables.

## Main results

* `FurtherTheory.areNaturallyEquivalent_iff_uncurry`
* `FurtherTheory.areNaturallyEquivalentOver_of_commutesWithPostcomposition` and
  `FurtherTheory.commutesWithPostcomposition_of_areNaturallyEquivalentOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheory

variable {A M E E' X : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A} {s' : E' ⟶ A}
  {P : (M ⟶ E) → Prop}

/-- **Families of linear functors as functors of two variables.** Two families of linear functors
are naturally equivalent exactly when their functors of two variables are so over `A`. -/
theorem areNaturallyEquivalent_iff_uncurry [InnerFibration s] (hE : IsLeftTensored p s)
    (hM : IsCoCartesianFibration (r ≫ p))
    {Φ Φ' : X ⟶ (linearFunctorsOn p r s P : SSet.{u})} :
    AreNaturallyEquivalent Φ Φ' ↔ AreNaturallyEquivalentOver s
      (MonoidalClosed.uncurry (Φ ≫ (linearFunctorsOn p r s P).ι))
      (MonoidalClosed.uncurry (Φ' ≫ (linearFunctorsOn p r s P).ι)) := by
  have hover : ∀ {T : SSet.{u}} (Ψ : T ⟶ (linearFunctorsOn p r s P : SSet.{u})),
      MonoidalClosed.uncurry (Ψ ≫ (linearFunctorsOn p r s P).ι) ≫ s =
        fst M T ≫ r := fun Ψ =>
    uncurry_sections_comp (Ψ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  constructor
  · rintro ⟨h, h₀, h₁, hh⟩
    let H : (M ⊗ X) ⊗ Δ[1] ⟶ E := (α_ M X Δ[1]).hom ≫
      MonoidalClosed.uncurry (h ≫ (linearFunctorsOn p r s P).ι)
    have hend : ∀ i : Fin 2, lift (𝟙 (M ⊗ X)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H =
        MonoidalClosed.uncurry ((lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h) ≫
          (linearFunctorsOn p r s P).ι) := fun i => by
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]))
    refine areNaturallyEquivalentOver_of_transformation H
      ((hend 0).trans (congrArg (fun z => MonoidalClosed.uncurry (z ≫ _)) h₀))
      ((hend 1).trans (congrArg (fun z => MonoidalClosed.uncurry (z ≫ _)) h₁)) ?_ fun k => ?_
    · rw [Category.assoc, hover, hover]
      simp
    · obtain ⟨m, x⟩ := k
      let ev : (linearFunctorsOn p r s P : SSet.{u}) ⟶ E :=
        lift (SSet.const m) (𝟙 _) ≫ MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι
      refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map ev) ?_ ((hh x).map ev)
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
      refine congrArg SSet.yonedaEquiv ?_
      simp only [H, ev, MonoidalClosed.uncurry_natural_left]
      simp only [← Category.assoc]
      refine congrArg (· ≫ MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · ext d t
        rfl
      · ext d t
        rfl
  · intro h
    obtain ⟨H, h₀, h₁, hH, hi⟩ := h.exists_invertibleTransformation
    exact areNaturallyEquivalent_linearFunctorsOn hE hM H h₀ h₁ (by rw [hH, hover])
      fun m x => hi (m.1, x)

/-- A family that is another one followed by `G` is so as a functor of two variables. -/
theorem areNaturallyEquivalentOver_of_commutesWithPostcomposition [InnerFibration s']
    (hE' : IsLeftTensored p s') (hM : IsCoCartesianFibration (r ≫ p)) {G : E ⟶ E'}
    {Φ : X ⟶ (cocontinuousLinearFunctors.{w} p r s : SSet.{u})}
    {Φ' : X ⟶ (cocontinuousLinearFunctors.{w} p r s' : SSet.{u})}
    (h : CommutesWithPostcomposition G (𝟙 X) Φ Φ') :
    AreNaturallyEquivalentOver s'
      (MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p r s).ι) ≫ G)
      (MonoidalClosed.uncurry (Φ' ≫ (cocontinuousLinearFunctors.{w} p r s').ι)) := by
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := h
  rw [Category.id_comp] at hΨΦ
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, ← hΨ]
  exact (areNaturallyEquivalent_iff_uncurry (P := fun K => ∃ h : IsLinearFunctor p r s' K,
    SSet.PreservesSmallColimits.{w} h.underlying) hE' hM).1 hΨΦ

/-- A family that is another one followed by the linear functor `G` as a functor of two variables
is so as a family of linear functors. -/
theorem commutesWithPostcomposition_of_areNaturallyEquivalentOver [InnerFibration s']
    (hE' : IsLeftTensored p s') (hM : IsCoCartesianFibration (r ≫ p)) {G : E ⟶ E'}
    (hG : IsLinearFunctor p s s' G) (hGc : SSet.PreservesSmallColimits.{w} hG.underlying)
    {Φ : X ⟶ (cocontinuousLinearFunctors.{w} p r s : SSet.{u})}
    {Φ' : X ⟶ (cocontinuousLinearFunctors.{w} p r s' : SSet.{u})}
    (h : AreNaturallyEquivalentOver s'
      (MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p r s).ι) ≫ G)
      (MonoidalClosed.uncurry (Φ' ≫ (cocontinuousLinearFunctors.{w} p r s').ι))) :
    CommutesWithPostcomposition G (𝟙 X) Φ Φ' := by
  have hL : cocontinuousPostcomposition.{w} (r := r) hG hGc ≫ Subcomplex.ι _ =
      (cocontinuousLinearFunctors.{w} p r s).ι ≫ (ihom M).map G := rfl
  refine ⟨Φ ≫ cocontinuousPostcomposition.{w} (r := r) hG hGc, by rw [Category.assoc, hL], ?_⟩
  rw [Category.id_comp]
  refine (areNaturallyEquivalent_iff_uncurry (P := fun K => ∃ h : IsLinearFunctor p r s' K,
    SSet.PreservesSmallColimits.{w} h.underlying) hE' hM).2 ?_
  rwa [← MonoidalClosed.uncurry_natural_right, Category.assoc, ← hL, ← Category.assoc] at h

end FurtherTheory
