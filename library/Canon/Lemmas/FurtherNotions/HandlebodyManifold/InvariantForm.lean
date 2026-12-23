/-
2-equivalent relative 2-handlebodies have the same intersection form.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CollaredHandlebody
import Canon.Lemmas.MixedLemmas.SmoothManifold.DualCocycle

/-!
# Invariance of the intersection form

The total spaces of 2-equivalent relative 2-handlebodies have isomorphic second homology groups, by
an isomorphism that preserves the intersection numbers.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.TwoEquivalent.exists_linearEquiv_isIntersectionNumber`
-/

open FarTopology.Rho MixedLemmas MixedLemmas.HalfSolvable TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {s t : ℕ} {W W' : Handlebody s t} {X X' : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X] [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) 1 X']
  {o : Manifold.Orientation (𝓡∂ 4) X} {o' : Manifold.Orientation (𝓡∂ 4) X'} {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {k : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
  {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body} {f' : W'.region.Body → X'}
  {k' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'}

/-- A total space is a topological manifold. -/
theorem IsTotalSpace.isTopologicalManifold (hX : W.IsTotalSpace o T f k) :
    IsTopologicalManifold (2 + 2) X := by
  have := hX.t2Space
  have := hX.secondCountableTopology
  exact .of_chartedSpace (n := 4)

/-- **The total spaces of 2-equivalent relative 2-handlebodies have the same intersection form.** -/
theorem TwoEquivalent.exists_linearEquiv_isIntersectionNumber (h : W.TwoEquivalent W')
    (hX : W.IsTotalSpace o T f k) (hX' : W'.IsTotalSpace o' T' f' k')
    {μ : TopManifold.Orientation (2 + 2) X} {μ' : TopManifold.Orientation (2 + 2) X'}
    (hμ : Published3.IsTopologicalOrientation o μ)
    (hμ' : Published3.IsTopologicalOrientation o' μ') :
    ∃ e : H₂ X ≃ₗ[ℤ] H₂ X', ∀ x y m,
      IsIntersectionNumber μ' (e x) (e y) m ↔ IsIntersectionNumber μ x y m := by
  obtain ⟨F, hF⟩ := h.exists_diffeomorph hX hX'
  have hX := hX.isTopologicalManifold
  have hX' := hX'.isTopologicalManifold
  have key : ∀ {x y m}, IsIntersectionNumber μ x y m → IsIntersectionNumber μ'
      (push₂ (F.toHomeomorph : C(X, X')) x) (push₂ (F.toHomeomorph : C(X, X')) y) m :=
    isIntersectionNumber_push (f := F.toHomeomorph) hμ' hμ hX' hX F.injective
      (F.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_interiorInclusion hX))
      (fun p _ => F.mdifferentiable (by simp) p) fun p _ => hF p
  refine ⟨.ofBijective _ (bijective_push_of_homeomorph F.toHomeomorph), fun x y m => ⟨fun hm => ?_,
    key⟩⟩
  obtain ⟨K, α, hα⟩ := exists_isDualCocycle hX μ x
  have h := hα.isIntersectionNumber hX y
  rwa [hm.eq hX' two_pos (key h)]

end FurtherNotions.RelativeHandlebody.Handlebody

end
