import Canon.Lemmas.InfinityCat.ColimitSkeleta.Union

/-!
# Colimits from coproducts and pushouts

A quasicategory that has colimits of small discrete diagrams and pushouts has colimits of all
small diagrams (Lurie, *Higher topos theory*, Proposition 4.4.3.2): every small simplicial set is
the union of its skeleta.

## Main results

* `InfinityCat.exists_isStronglyInitial_of_small`: colimits as strongly initial cocones.
* `InfinityCat.exists_isColimitCocone_of_small`: colimit cocones in the sense of mapping spaces.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- A quasicategory with colimits of small discrete diagrams and pushouts has a strongly initial
cocone under every small diagram. -/
theorem exists_isStronglyInitial_of_small
    (hcoprod : ∀ (J : Type u) [Small.{w} J] (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
    (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (p : K ⟶ C) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c :=
  let X := relativeCellComplex K
  exists_isStronglyInitial_of_sequence
    (fun P _ _ => exists_isStronglyInitial_of_hasDimensionLT hcoprod hpush 2 P)
    (c := ⟨K, X.incl⟩) X.isColimit p
    (fun n => inferInstanceAs (Mono (Subcomplex.homOfLE
      ((skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex))).monotone n.le_succ))))
    fun n =>
      have := hasDimensionLT_skeletonOfMono_bot K n
      exists_isStronglyInitial_of_hasDimensionLT hcoprod hpush n
        (skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)) n : SSet.{u}) _

/-- A quasicategory with colimits of small discrete diagrams and pushouts has a colimit cocone
under every small diagram. -/
theorem exists_isColimitCocone_of_small
    (hcoprod : ∀ (J : Type u) [Small.{w} J] (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
    (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  obtain ⟨s, hs⟩ := exists_isStronglyInitial_of_small hcoprod hpush K p
  have hs' : IsStronglyInitial ((coconeSpaceToAltSlice p).app _
      ((inv (coconeSpaceToAltSlice p)).app _ s)) := by
    rwa [← ConcreteCategory.comp_apply, ← comp_app, IsIso.inv_hom_id]
  exact ⟨_, ((isStronglyInitial_app_iff_of_isIso _ _).1 hs').isHomInitial⟩

end InfinityCat
