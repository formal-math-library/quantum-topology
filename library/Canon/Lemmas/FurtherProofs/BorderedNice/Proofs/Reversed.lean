/-
Bordered manifolds with the orientation reversed.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Existence
import Canon.Lemmas.BorderedFloer.Gluing.Conjugation

/-!
# Reversed bordered manifolds

With its orientation reversed a bordered manifold has the reversed boundary, parametrised through
the conjugation of the disc.  So if a pointed matched circle bounds a manifold, there is a diagram
for the reversed circle.

## Main results

* `FurtherProofs.BorderedNice.isBorderedManifold_neg`: the reversed manifold.
* `FurtherProofs.BorderedNice.nonempty_reverse`: diagrams for the reversed circle.
-/

open scoped Manifold ContDiff
open Set BorderedFloer BorderedFloer.PointedMatchedCircle

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- A bordered manifold with the reversed orientation has the reversed boundary. -/
theorem isBorderedManifold_neg (h : IsBorderedManifold Z o φ) {c : Z.Surface ≃ₜ Z.reverse.Surface}
    (hc : ⇑c = Surface.conj Z) : IsBorderedManifold Z.reverse (-o) (φ ∘ c.symm) where
  compactSpace := h.compactSpace
  connectedSpace := h.connectedSpace
  isEmbedding_boundary := ⟨h.isEmbedding_boundary.1.comp c.symm.isEmbedding, by
    rw [c.symm.surjective.range_comp, h.isEmbedding_boundary.2]⟩
  orientation := by
    have hp : ∀ r t, (φ ∘ c.symm) (Surface.polar Z.reverse r t) = φ (Surface.polar Z r (1 - t)) :=
      fun r t => congrArg φ <| by
        rw [c.symm_apply_eq, hc, Gluing.conj_polar, neg_sub, Surface.polar, Surface.polar]
        split_ifs
        · refine congrArg Surface.mk (Subtype.ext ?_)
          have ht : (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
              ((2 * Real.pi * (t - 1) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
            push_cast
            ring
          simp only [ht, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        · rfl
    have h0 : (φ ∘ c.symm) (Surface.polar Z.reverse 0 0) = φ (Surface.polar Z 0 0) := by
      rw [hp, Surface.polar, Surface.polar, dif_pos (by simp), dif_pos (by simp)]
      exact congrArg (φ ∘ Surface.mk) (Subtype.ext (by simp))
    obtain ⟨b, ε, hb, hε, δ, hδ, H⟩ := h.orientation
    unfold PreservesBoundaryOrientation
    rw [h0]
    refine ⟨b, -ε, hb, ?_, δ, hδ, fun r hr => ?_⟩
    · have h1 : -ε = 1 ↔ ¬ε = 1 := by obtain rfl | rfl := Int.units_eq_one_or ε <;> decide
      exact h1.trans <| (not_congr hε).trans <| ne_comm.trans <|
        (b.orientation_ne_iff_eq_neg _).trans <| eq_comm.trans <|
          neg_eq_iff_eq_neg (a := b.orientation) (b := o.toFun (φ (Surface.polar Z 0 0)))
    · obtain ⟨hs, θ, hθ, h1, ht⟩ := H r hr
      refine ⟨fun t => hp r t ▸ hs _, fun t => θ (1 - t), by fun_prop, ?_, fun t hI => ?_⟩
      · push_cast
        simp only [sub_self, sub_zero]
        linear_combination -h1
      · rw [hp]
        exact ht _ ⟨by linarith [hI.2], by linarith [hI.1]⟩

/-- The reversed circle has diagrams if the circle is the boundary of a manifold. -/
theorem nonempty_reverse (h : IsBorderedManifold Z o φ) :
    Nonempty (AnalyticBorderedDiagram Z.reverse) := by
  obtain ⟨c, hc⟩ := Gluing.conj_homeomorph Z
  obtain ⟨C, -⟩ := (isBorderedManifold_neg h hc).exists_isAdmissible_represents
  exact ⟨C⟩

end FurtherProofs.BorderedNice
