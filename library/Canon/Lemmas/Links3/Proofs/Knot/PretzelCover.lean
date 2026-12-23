import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.Knot.PretzelCover.KnotDiagram
import Canon.Lemmas.Knot.PretzelCover.Branched

/-!
# The double branched cover of a pretzel knot

`Knot.PretzelCover.cover` is a map of a glued space to the 3-sphere.  It is the double covering
branched along a pretzel knot: up to a homeomorphism over the 3-sphere, it is the only one.

## Main results

* `Published3.Links.PretzelCover.isDoubleBranchedCover_iff`
* `Published3.Links.PretzelCover.exists_isPretzel`
-/

open Knot Knot.PretzelCover Manifold3 Metric
open scoped Manifold

namespace Published3.Links.PretzelCover

variable {σ : ℝ} {p : Fin 3 → ℤ} (hσ : 0 < σ) (hσ1 : σ < 1)

/-- Where the branch set is a knot, the double coverings branched along it are the map `cover`, up
to a homeomorphism over the 3-sphere. -/
theorem isDoubleBranchedCover_iff {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Subtype.val '' K.carrier = branchSet σ p) {M : Type*} [TopologicalSpace M]
    (q : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsDoubleBranchedCover q K.carrier ↔ ∃ φ : M ≃ₜ space σ p, ∀ y, cover hσ hσ1 p (φ y) = q y := by
  have h : IsDoubleBranchedCover (cover hσ hσ1 p) K.carrier := by
    rw [← Set.preimage_image_eq K.carrier Subtype.val_injective, hK]
    exact isDoubleBranchedCover_cover hσ hσ1
  refine ⟨fun hq => Link.exists_homeomorph_of_isDoubleBranchedCover_knot K hq h,
    fun ⟨φ, hφ⟩ => ?_⟩
  obtain rfl : cover hσ hσ1 p ∘ φ = q := funext hφ
  exact BranchedCover.isDoubleBranchedCover_comp_homeomorph h φ

/-- For odd `a`, `b`, `c` and small `σ` the map `cover`, with the parameters `-a`, `-c`, `-b`, is
the double covering branched along a pretzel knot `P(a, b, c)`. -/
theorem exists_isPretzel {a : Fin 3 → ℤ} (ha : ∀ i, Odd (a i)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1), σ ≤ σ₀ →
      ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsPretzel [a 0, a 1, a 2] K ∧ ∀ {M : Type*} [TopologicalSpace M]
          (q : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsDoubleBranchedCover q K.carrier ↔
            ∃ φ : M ≃ₜ space σ (fun i => -a (-i)), ∀ y, cover hσ hσ1 _ (φ y) = q y := by
  obtain ⟨σ₀, h0, -, h⟩ := exists_isPretzel_branchSet ha
  refine ⟨σ₀, h0, fun σ hσ hσ1 hle => ?_⟩
  obtain ⟨K, hK, hKb⟩ := h σ hσ hle
  exact ⟨K, hK, isDoubleBranchedCover_iff hσ hσ1 hKb⟩

end Published3.Links.PretzelCover
