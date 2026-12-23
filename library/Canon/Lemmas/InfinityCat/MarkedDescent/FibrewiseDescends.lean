import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Descent along fibrewise equivalences of left fibrations

A map of left fibrations over `B` that is a weak equivalence on every fibre has an inverse up to
homotopies over `B`, so coCartesian sections over any map out of `B` descend along it.

## Main results

* `InfinityCat.MarkedPair.descends_of_isWeakEquivalence_fibres`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MarkedPair

variable {T S B X Y : SSet.{u}} [Quasicategory S] {q : T ⟶ S}

/-- **Sections descend along a fibrewise equivalence of left fibrations.** -/
theorem descends_of_isWeakEquivalence_fibres (hq : InnerFibration q) {p : X ⟶ B} {p' : Y ⟶ B}
    (hp : leftFibrations p) (hp' : leftFibrations p') (f : X ⟶ Y) (hf : f ≫ p' = p)
    (hfib : ∀ b : B _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) b) p' (SSet.const b) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (v : B ⟶ S) : Descends q (p' ≫ v) f := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over hp hp' f hf hfib
  have hfv : f ≫ p' ≫ v = p ≫ v := by rw [← Category.assoc, hf]
  have hgv : g ≫ p ≫ v = p' ≫ v := by rw [← Category.assoc, hg]
  have hΦv : Φ ≫ p ≫ v = fst _ _ ≫ p ≫ v := by rw [reassoc_of% hΦ]
  have hΨv : Ψ ≫ p' ≫ v = fst _ _ ≫ p' ≫ v := by rw [reassoc_of% hΨ]
  have := quasicategory_sectionsOver hq (p ≫ v)
  have := quasicategory_sectionsOver hq (p' ≫ v)
  rw [descends_iff_isEquivalence hfv]
  refine ⟨inferInstance, inferInstance, restriction q g hgv, ?_, ?_⟩
  · rw [restriction_comp hfv hgv]
    have h := areNaturallyEquivalent_restriction hq Ψ hΨv hΨ₀ hΨ₁ (Category.id_comp (p' ≫ v))
      (by rw [Category.assoc, hfv, hgv])
    rw [restriction_id] at h
    exact h
  · rw [restriction_comp hgv hfv]
    have h := areNaturallyEquivalent_restriction hq Φ hΦv hΦ₀ hΦ₁
      (by rw [Category.assoc, hgv, hfv]) (Category.id_comp (p ≫ v))
    rw [restriction_id] at h
    exact h

end InfinityCat.MarkedPair
