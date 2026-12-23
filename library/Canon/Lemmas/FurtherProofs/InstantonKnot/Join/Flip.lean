/-
The product of a surface and the circle, reflected.
-/
import Canon.Lemmas.Manifold3.MappingTorus.Basic

/-!
# The reflected circle

## Main result

* `FurtherProofs.InstantonKnot.exists_flip`: the product of a surface and the circle is mapped to
  itself by a reflection of the circle, which reverses the orientation.
-/

open scoped Manifold ContDiff
open Manifold Real
open Manifold3 (realLine IsMappingTorusMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S K : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  [IsManifold (𝓡 3) ∞ K] {oS : Manifold.Orientation (𝓡 2) S} {oK : Manifold.Orientation (𝓡 3) K}
  {q : S × ℝ → K} {e : K ≃ₜ S × Circle}

/-- The product of a surface and the circle, in which the circle is reflected. -/
theorem exists_flip (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x)))) :
    ∃ f : K ≃ₘ⟮𝓡 3, 𝓡 3⟯ K, oK.Reverses oK f ∧ (∀ s x, f (q (s, x)) = q (s, 1 / 2 - x)) ∧
      ∀ y, e (f y) = ((e y).1, -(e y).2⁻¹) := by
  have h0 (x : ℝ) : Circle.exp (-(2 * π * (1 / 2 - x))) = -Circle.exp (2 * π * x) := by
    rw [show -(2 * π * (1 / 2 - x)) = 2 * π * x - π by ring]
    ext
    simp [div_neg]
  let ρ : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    (Diffeomorph.refl (𝓡 2) S ∞).prodCongr ⟨Equiv.subLeft (1 / 2),
      (contDiff_const.sub contDiff_id).contMDiff, (contDiff_neg.add contDiff_const).contMDiff⟩
  have h : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) (-oK) (q ∘ ρ) := by
    refine Manifold3.isMappingTorusMap_iff.2 ⟨?_, fun a => ?_, fun a => ?_⟩
    · have h1 := (MappingTorusB.isPresentation_prod_circle S).homeomorph_comp
        (((Homeomorph.refl S).prodCongr (Homeomorph.neg Circle)).trans e.symm)
      refine Eq.mp (congrArg _ (funext fun p => ?_)) h1
      refine e.injective ?_
      exact (e.apply_symm_apply _).trans ((he p.1 (1 / 2 - p.2)).trans (by rw [h0]; rfl)).symm
    · exact IsLocalDiffeomorphAt.comp _ _ (ρ.isLocalDiffeomorph a) (hq.isLocalDiffeomorph (ρ a))
    · have h1 : HasDerivAt (fun r : ℝ => 1 / 2 - r) (-1) a.2 := (hasDerivAt_id _).const_sub _
      have h2 : (oS.prod realLine).PreservesAt (oS.prod (-realLine)) ρ a :=
        (oS.preservesAt_id a.1).prodMap
          (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg h1 (by norm_num) _)
            mdifferentiableAt_id h1.differentiableAt.mdifferentiableAt
      rw [Manifold.Orientation.prod_neg] at h2
      exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hq.preserves (ρ a))).comp h2
        (hq.mdifferentiableAt (ρ a)) (ρ.mdifferentiable (by simp) a)
  obtain ⟨f, hf, hf'⟩ := hq.exists_diffeomorph h
  refine ⟨f, hf', fun s x => congrFun hf (s, x), fun y => ?_⟩
  obtain ⟨⟨s, x⟩, rfl⟩ := hq.surjective y
  rw [show f (q (s, x)) = q (s, 1 / 2 - x) from congrFun hf (s, x), he, he, h0, Circle.exp_neg,
    inv_inv]

end FurtherProofs.InstantonKnot
