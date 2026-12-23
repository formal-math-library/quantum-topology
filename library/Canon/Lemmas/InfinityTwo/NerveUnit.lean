import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.DiscreteNerve
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# The map from a quasicategory to the nerve of its homotopy category

The map from a quasicategory to the nerve of its homotopy category is an equivalence when the
quasicategory is equivalent to the nerve of any category. It is enough that the boundaries of
simplices of dimension at least three fill.

## Main results

* `AdditionalLemmas.isCategoricalEquivalence_unit_of_isEquivalence_nerve`
* `AdditionalLemmas.isCategoricalEquivalence_unit_of_boundary`
* `AdditionalLemmas.isCategoricalEquivalence_unit_of_isIso`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory SSet InfinityCat

namespace AdditionalLemmas

variable {X Y : SSet.{u}}

/-- An equivalence of quasicategories is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isEquivalence {F : X ⟶ Y} (h : IsEquivalence F) :
    IsCategoricalEquivalence F :=
  fun A => isEquivalence_hoFunctor_map (h.ihom_map A)

/-- Two maps that agree after a categorical equivalence are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isCategoricalEquivalence {A : SSet.{u}} [X.Quasicategory]
    {F : X ⟶ Y} (hF : IsCategoricalEquivalence F) {g₁ g₂ : A ⟶ X} (h : g₁ ≫ F = g₂ ≫ F) :
    AreNaturallyEquivalent g₁ g₂ := by
  have := hF A
  refine areNaturallyEquivalent_iff_nonempty_iso.2 ⟨(hoEHomMap A F).preimageIso (eqToIso ?_)⟩
  exact congrArg (fun g => Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom A Y))
    (MapEdge.mapVertex g)) h

/-- A quasicategory equivalent to the nerve of a category is equivalent to the nerve of its
homotopy category. -/
theorem isCategoricalEquivalence_unit_of_isEquivalence_nerve {D : Cat.{u, u}}
    {f : X ⟶ nerveFunctor.obj D} (h : IsEquivalence f) :
    IsCategoricalEquivalence (nerveAdjunction.unit.app X) := by
  let F := (nerveAdjunction.homEquiv X D).symm f
  have e : nerveAdjunction.unit.app X ≫ nerveFunctor.map F = f :=
    (nerveAdjunction.homEquiv_unit X D _).symm.trans (Equiv.apply_symm_apply _ _)
  have : F.toFunctor.IsEquivalence := by
    have h₁ := isEquivalence_hoFunctor_map h
    have h₂ : (nerveAdjunction.counit.app D).toFunctor.IsEquivalence :=
      (Cat.equivOfIso (asIso (nerveAdjunction.counit.app D))).isEquivalence_functor
    have hF : F = hoFunctor.map f ≫ nerveAdjunction.counit.app D :=
      nerveAdjunction.homEquiv_counit X D f
    rw [hF]
    exact Functor.isEquivalence_trans _ _
  exact isCategoricalEquivalence_of_isEquivalence (IsEquivalence.of_comp_right
    (CoherentNerve.isEquivalence_nerveMap F.toFunctor.asEquivalence)
    ((congrArg IsEquivalence e).mpr h))

/-- A quasicategory in which the boundaries of simplices of dimension at least three fill is
equivalent to the nerve of its homotopy category. -/
theorem isCategoricalEquivalence_unit_of_boundary [X.Quasicategory]
    (hX : ∀ (n : ℕ) (β : (∂Δ[n + 3] : SSet.{u}) ⟶ X), ∃ τ : Δ[n + 3] ⟶ X, ∂Δ[n + 3].ι ≫ τ = β) :
    IsCategoricalEquivalence (nerveAdjunction.unit.app X) := by
  obtain ⟨η, hη, -⟩ := exists_isEquivalence_toNerve_homotopyCategory hX
  exact isCategoricalEquivalence_unit_of_isEquivalence_nerve (D := Cat.of _) hη

/-- Equivalence to the nerve of the homotopy category is invariant under isomorphism. -/
theorem isCategoricalEquivalence_unit_of_isIso (f : X ⟶ Y) [IsIso f]
    (h : IsCategoricalEquivalence (nerveAdjunction.unit.app X)) :
    IsCategoricalEquivalence (nerveAdjunction.unit.app Y) := by
  intro A
  have e : nerveAdjunction.unit.app Y =
      inv f ≫ nerveAdjunction.unit.app X ≫ nerveFunctor.map (hoFunctor.map f) := by
    rw [IsIso.eq_inv_comp]
    exact nerveAdjunction.unit.naturality f
  rw [e]
  exact isEquivalence_hoEHomMap_comp _ _ A (isEquivalence_hoEHomMap_of_isIso _ A)
    (isEquivalence_hoEHomMap_comp _ _ A (h A) (isEquivalence_hoEHomMap_of_isIso _ A))

end AdditionalLemmas
