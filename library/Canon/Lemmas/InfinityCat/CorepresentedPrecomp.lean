import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Restriction of maps into corepresented left fibrations

Two left fibrations with strongly initial vertices over one vertex are homotopy equivalent over
the base, so restriction of maps over the base into the one is a weak equivalence if that into the
other is.

## Main results

* `SSet.leftFibrations.isWeakEquivalence_precomp_of_isStronglyInitial`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SSet.leftFibrations

/-- **Restriction into corepresented left fibrations.** -/
theorem isWeakEquivalence_precomp_of_isStronglyInitial {X P Q : SSet.{u}} {p : P ⟶ X} {q : Q ⟶ X}
    (hp : leftFibrations p) (hq : leftFibrations q) {y : P _⦋0⦌} {v : Q _⦋0⦌}
    (hy : IsStronglyInitial y) (hv : IsStronglyInitial v) (h : p.app _ y = q.app _ v)
    {K K' : SSet.{u}} (j : K ⟶ K') (d : K' ⟶ X)
    (hj : HigherCat.IsWeakEquivalence
      (mapOver.precomp j rfl q : mapOver d q ⟶ mapOver (j ≫ d) q)) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp j rfl p : mapOver d p ⟶ mapOver (j ≫ d) p) := by
  obtain ⟨φ, hφ, hφv⟩ := exists_map_of_isStronglyInitial hp q hv y h
  obtain ⟨ψ, hψ, hψy⟩ := exists_map_of_isStronglyInitial hq p hy v h.symm
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := exists_homotopy_of_isStronglyInitial hq hv (φ ≫ ψ) (𝟙 _)
    (by rw [Category.assoc, hψ, hφ, Category.id_comp]) ((congrArg (ψ.app _) hφv).trans hψy)
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := exists_homotopy_of_isStronglyInitial hp hy (𝟙 _) (ψ ≫ φ)
    (by rw [Category.assoc, hφ, hψ, Category.id_comp]) ((congrArg (φ.app _) hψy).trans hφv).symm
  have hφe : ∀ {B : SSet.{u}} (r : B ⟶ X),
      HigherCat.IsWeakEquivalence (mapOver.postcomp r φ hφ) := fun {B} r =>
    mapOver.isWeakEquivalence_postcomp r φ hφ ψ hψ Φ hΦ₀ hΦ₁
      (hΦ.trans (by rw [Category.assoc, hψ, hφ])) Ψ hΨ₀ hΨ₁ (hΨ.trans (by rw [Category.id_comp]))
  refine HigherCat.IsWeakEquivalence.of_comp_left (hφe d) ?_
  rw [mapOver.postcomp_precomp]
  exact hj.comp (hφe _)

end SSet.leftFibrations
