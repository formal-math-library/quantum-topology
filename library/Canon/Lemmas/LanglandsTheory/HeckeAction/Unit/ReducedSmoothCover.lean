import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReducedSmoothLift
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Smooth coverings of the reduced components lift to flat coverings

A smooth algebra with surjective spectrum over the reduced quotient of `H₀` of a semifree dg
algebra is standard smooth on a finite covering by principal opens, so it lifts piecewise to flat
maps of semifree dg algebras whose spectra cover that of `H₀`.

## Main results

* `LanglandsTheory.exists_flat_cover_of_smooth`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Choices for a family of existence statements in three variables. -/
private theorem exists_choices {ι : Sort*} {α : ι → Sort*} {β : ∀ i, α i → Sort*} {γ : ∀ i, α i → Sort*}
    {P : ∀ i a, β i a → γ i a → Prop} (h : ∀ i, ∃ a b c, P i a b c) :
    ∃ (a : ∀ i, α i) (b : ∀ i, β i (a i)) (c : ∀ i, γ i (a i)), ∀ i, P i (a i) (b i) (c i) := by
  choose a b c h using h
  exact ⟨a, b, c, h⟩

/-- **A smooth covering of the reduced components lifts to a flat covering.** -/
theorem exists_flat_cover_of_smooth (R : (semifreeAlgebras k).Obj) {W : CommAlgCat.{u} k}
    (φ₀ : (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) ⟶ W)
    (hs : φ₀.hom.toRingHom.Smooth)
    (hW : Function.Surjective (PrimeSpectrum.comap φ₀.hom.toRingHom)) :
    ∃ (ι : Type u) (T : ι → (semifreeAlgebras k).Obj) (φ : ∀ i, R.1 ⟶ (T i).1)
      (v : ∀ i, W ⟶ (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra (T i))),
      Finite ι ∧ (∀ i, IsFlatMap (φ i)) ∧
      (∀ p : PrimeSpectrum R.1.homologyZero, ∃ i q,
        PrimeSpectrum.comap (homologyZeroMap (φ i)) q = p) ∧
      ∀ i, φ₀ ≫ v i =
        nerve.homEquiv ((algebraEdge (φ i)).map (ClosedSupport.dgReducedPiZero k)) := by
  obtain ⟨S₀, hS₀, hst⟩ := hs.locally_isStandardSmooth
  obtain ⟨S, hSS, hS⟩ := (Ideal.span_eq_top_iff_finite S₀).1 hS₀
  let φt : ∀ t : S, (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) ⟶
      CommAlgCat.of k (Localization.Away (t : W)) := fun t =>
    φ₀ ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k W (Localization.Away (t : W)))
  obtain ⟨T, φ, v, h⟩ := exists_choices fun t : S =>
    exists_smooth_reduced_lift R (φt t) (hst t (hSS t.2))
  refine ⟨S, T, φ, fun t => CommAlgCat.ofHom (IsScalarTower.toAlgHom k W _) ≫ v t,
    inferInstance, fun t => (h t).1, fun p => ?_,
    fun t => (Category.assoc _ _ _).symm.trans (h t).2.2.1⟩
  obtain ⟨q₀, rfl⟩ := surjective_comap_reductionHom R p
  obtain ⟨q₁, rfl⟩ := hW q₀
  obtain ⟨t, ht, hqt⟩ : ∃ t ∈ S, t ∉ q₁.asIdeal := by
    by_contra! h
    exact q₁.isPrime.ne_top (top_unique (hS.symm.le.trans (Ideal.span_le.2 h)))
  obtain ⟨q₂, rfl⟩ : q₁ ∈ Set.range
      (PrimeSpectrum.comap (algebraMap W (Localization.Away t))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away t) t]
    exact hqt
  obtain ⟨q, hq'⟩ := (h ⟨t, ht⟩).2.2.2 q₂
  exact ⟨⟨t, ht⟩, q, hq'⟩

end LanglandsTheory

end
