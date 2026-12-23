/-
Legendrian tori given in periodic real parameters.
-/
import Canon.Lemmas.KnotContact.LegendrianTorus.Basic

/-!
# Legendrian tori in real parameters

A smooth map `G` of the plane with both periods `2π` is a smooth map of the torus, and the latter
is a Legendrian embedding if `G` is an immersion into the unit cotangent bundle that is killed by
`p dq` and injective up to the periods.

## Main results

* `KnotContact.isLegendrianEmbedding_of_torusCover`: the criterion in real parameters.
* `KnotContact.legendrianIsotopic_of_periodic`: isotopies in real parameters.
-/

open Manifold Set Real
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- **Criterion in real parameters.** A map of the torus is a Legendrian embedding if in real
parameters it is smooth, injective up to the periods, an immersion, has unit covectors as values
and is killed by the form `p dq`. -/
theorem isLegendrianEmbedding_of_torusCover {φ : Circle × Circle → Phase} {G : ℝ × ℝ → Phase}
    (hφ : ∀ x, φ (torusCover x) = G x) (hG : ContDiff ℝ ∞ G) (hu : ∀ x, ‖(G x).2‖ = 1)
    (hi : ∀ x y, G x = G y → torusCover x = torusCover y)
    (hd : ∀ x, Function.Injective (fderiv ℝ G x))
    (hl : ∀ x v, ⟪(G x).2, (fderiv ℝ G x v).1⟫ = 0) : IsLegendrianEmbedding φ := by
  refine ⟨isSmoothEmbedding_of_torusCover hφ hG hi hd, fun x => ?_, fun x v => ?_⟩
  · obtain ⟨x, rfl⟩ := torusCover_surjective x
    rw [hφ, hu]
  · obtain ⟨x, rfl⟩ := torusCover_surjective x
    obtain ⟨v, rfl⟩ := mfderiv_torusCover_surjective x v
    rw [mfderiv_fst_apply (contMDiff_of_torusCover hφ hG)]
    exact (congrArg (fun w : Phase => ⟪(φ (torusCover x)).2, w.1⟫)
      (mfderiv_torusCover_apply hφ hG x v)).trans (by rw [hφ]; exact hl x v)

/-- **Isotopies in real parameters.** A smooth family of Legendrian tori in real parameters is a
Legendrian isotopy. -/
theorem legendrianIsotopic_of_periodic {G : ℝ → ℝ × ℝ → Phase}
    (hG : ContDiff ℝ ∞ (Function.uncurry G))
    (h₁ : ∀ t a b, G t (a + 2 * π, b) = G t (a, b))
    (h₂ : ∀ t a b, G t (a, b + 2 * π) = G t (a, b)) (hu : ∀ t x, ‖(G t x).2‖ = 1)
    (hi : ∀ t x y, G t x = G t y → torusCover x = torusCover y)
    (hd : ∀ t x, Function.Injective (fderiv ℝ (G t) x))
    (hl : ∀ t x v, ⟪(G t x).2, (fderiv ℝ (G t) x v).1⟫ = 0) :
    LegendrianIsotopic (range (G 0)) (range (G 1)) := by
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_torusFamily hG h₁ h₂
  have hr : ∀ t, range (Φ t) = range (G t) := fun t => by
    rw [← torusCover_surjective.range_comp, show Φ t ∘ torusCover = G t from funext (hΦG t)]
  exact ⟨Φ, hΦ, fun t => isLegendrianEmbedding_of_torusCover (hΦG t)
    (hG.comp (contDiff_const.prodMk contDiff_id)) (hu t) (hi t) (hd t) (hl t), hr 0, hr 1⟩

end KnotContact
