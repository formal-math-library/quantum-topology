import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowGood
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique

/-!
# A comparison functor is an equivalence

Let `K : D ⟶ M` be a map of quasicategories and `U : M ⟶ C` one, such that `K ≫ U` is
conservative and preserves the colimits, which exist, of the simplicial objects it splits, every
vertex of `C` has one universal arrow both to `K ≫ U` and to `U`, matching under `K`, `U` reflects
the colimits of the simplicial objects it splits and every vertex of `M` is such a colimit of
values of universal arrows.  Then `K` is an equivalence: replace it by an inner fibration and apply
`InfinityCat.isEquivalence_of_splitResolutions`.

## Main results

* `InfinityCat.isEquivalence_of_universalArrows_of_splitResolutions`.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D M : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory M]

/-- **The comparison theorem.**  A map compatible with universal arrows, out of a quasicategory
with preserved colimits of split simplicial objects and conservative over `C`, into one resolved
by values of universal arrows is an equivalence. -/
theorem isEquivalence_of_universalArrows_of_splitResolutions (K : D ⟶ M) (U : M ⟶ C)
    (hcons : IsConservative (K ≫ U))
    (hsplit : ∀ V : SimplicialObjectIn D, IsGSplit (K ≫ U) V → HasPreservedRealization (K ≫ U) V)
    (hfree : ∀ x : C _⦋0⦌, ∃ (d : D _⦋0⦌) (e : Edge x ((K ≫ U).app _ d)),
      IsUniversalArrow (K ≫ U) e ∧ IsUniversalArrow U (d := K.app _ d) e)
    (hreflect : ∀ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ M) (m : M _⦋0⦌), IsGSplit U (ι₀ ≫ h) →
      ι₁ ≫ h = SSet.const m → IsColimitCocone (h ≫ U) (U.app _ m) → IsColimitCocone h m)
    (hres : ∀ m : M _⦋0⦌, ∃ h : NDelta.{u} 1 ⊗ Δ[1] ⟶ M, IsColimitCocone h m ∧
      IsGSplit U (ι₀ ≫ h) ∧ ∀ k, ∃ (x : C _⦋0⦌) (e : Edge x (U.app _ ((ι₀ ≫ h).app _ k))),
        IsUniversalArrow U e) :
    IsEquivalence K := by
  obtain ⟨E, j, q, hE, hq, hj, hsurj, rfl⟩ := exists_innerFibration_factorisation K
  obtain ⟨-, -, r, hjr, hrj⟩ := id hj
  have hr : IsEquivalence r := by
    exact ⟨inferInstance, inferInstance, j, hrj.symm, hjr.symm⟩
  have hrqU : AreNaturallyEquivalent (r ≫ (j ≫ q) ≫ U) (q ≫ U) := by
    simpa only [Category.assoc, Category.id_comp] using hrj.comp_right (q ≫ U)
  obtain ⟨hconsq, hsplitq⟩ := monadicity_conditions_of_isEquivalence hr hrqU hcons hsplit
  refine hj.comp (isEquivalence_of_splitResolutions q U hconsq
    (fun V hV => ⟨V, fun _ => rfl, areNaturallyEquivalent_refl V, hsplitq V hV⟩) hreflect
    fun m => ?_)
  obtain ⟨h, hh, hhU, hval⟩ := hres m
  refine ⟨h, hh, hhU, fun k => ?_⟩
  obtain ⟨x, e, he⟩ := hval k
  obtain ⟨d, e', heD, heM⟩ := hfree x
  refine ⟨j.app _ d, isInitialOver_of_isUniversalArrow q U (d := j.app _ d) e' ?_ heM, ?_⟩
  · exact IsUniversalArrow.of_equivalence_comp hj hsurj (H := q ≫ U) heD
  · exact heM.exists_isInvertibleEdge he

end InfinityCat
