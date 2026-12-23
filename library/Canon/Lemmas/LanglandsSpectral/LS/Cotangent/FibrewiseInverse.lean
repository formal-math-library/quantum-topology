import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Inverses of fibrewise weak equivalences

A map of left fibrations that is a weak equivalence on all fibres has a map back with the same
property.

## Main results

* `LanglandsSpectral.exists_fibrewiseInverse`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

/-- **A fibrewise weak equivalence of left fibrations has one in the other direction.** -/
theorem exists_fibrewiseInverse {B : SSet.{u}} {X Y : Over B} (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (h : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap f b)) :
    ∃ g : Y ⟶ X, ∀ b, HigherCat.IsWeakEquivalence (overFibreMap g b) := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over hX hY f.left (Over.w f) h
  refine ⟨Over.homMk g hg, fun b => ?_⟩
  let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  have hf := Over.w f
  obtain ⟨H⟩ := mapOver.exists_homotopy_postcomp p (f.left ≫ g) (𝟙 X.left)
    (by rw [Category.assoc, hg, hf]) (Category.id_comp _) Φ hΦ₀ hΦ₁ hΦ
  obtain ⟨H'⟩ := mapOver.exists_homotopy_postcomp p (𝟙 Y.left) (g ≫ f.left) (Category.id_comp _)
    (by rw [Category.assoc, hf, hg]) Ψ hΨ₀ hΨ₁ hΨ
  have key : HigherCat.IsWeakEquivalence (mapOver.postcomp p g hg) := by
    refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (mapOver.postcomp p f.left hf) ?_ ?_
    · rw [mapOver.postcomp_comp, ← HigherCat.HomotopyClass.mk_eq_of_homotopy H',
        mapOver.postcomp_id p (𝟙 Y.left) _ rfl]
    · rw [mapOver.postcomp_comp, HigherCat.HomotopyClass.mk_eq_of_homotopy H,
        mapOver.postcomp_id p (𝟙 X.left) _ rfl]
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso Y.hom b).hom) ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
    (key.comp (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso X.hom b).hom))
  exact mapOver.pointIso_hom_naturality b g hg

end LanglandsSpectral

end
