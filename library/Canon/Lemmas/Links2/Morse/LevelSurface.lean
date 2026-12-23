/-
Level surfaces that are transverse to a vector field.
-/
import Canon.Lemmas.Links2.Morse.Crossing
import Canon.Published2.VectorField.TransversalSection

/-!
# Level surfaces that are transverse to a vector field

Let a function on a manifold change along a vector field wherever it is zero. Then its zero level is
the boundary of the part where it is negative and of the part where it is positive, and an immersion
of codimension one into the zero level is a transversal section of the field.
-/

open Manifold Module Set
open scoped Manifold ContDiff Topology

namespace Published2.Morse

variable {E H E' H' S M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
  [ChartedSpace H' M] {ι : S → M} {g : M → ℝ} {X : ∀ x : M, TangentSpace J x}

/-- The zero level is the boundary of each of its two sides. -/
theorem frontier_eq_of_mfderiv_ne_zero [CompleteSpace E'] [IsManifold J 1 M]
    [BoundarylessManifold J M]
    (hX : ContMDiff J J.tangent 1 fun x => (⟨x, X x⟩ : TangentBundle J M))
    (hg : MDifferentiable J 𝓘(ℝ, ℝ) g)
    (hgX : ∀ x, g x = 0 → mfderiv J 𝓘(ℝ, ℝ) g x (X x) ≠ (0 : ℝ)) :
    frontier {x | g x < 0} = g ⁻¹' {0} ∧ frontier {x | 0 < g x} = g ⁻¹' {0} := by
  have hcl : ∀ x, g x = 0 → x ∈ closure {y | g y < 0} ∧ x ∈ closure {y | 0 < g y} := fun x hx => by
    simpa only [hx] using mem_closure_of_mfderiv_ne_zero (hX x) (hg x) (hgX x hx)
  constructor
  · refine (frontier_lt_subset_eq hg.continuous continuous_const).antisymm
      fun x (hx : g x = 0) => ⟨(hcl x hx).1, ?_⟩
    rw [(isOpen_lt hg.continuous continuous_const).interior_eq]
    exact fun h => (mem_ofPred.1 h).ne hx
  · refine ((frontier_lt_subset_eq continuous_const hg.continuous).trans fun x hx =>
      (Eq.symm hx : g x = 0)).antisymm fun x (hx : g x = 0) => ⟨(hcl x hx).2, ?_⟩
    rw [(isOpen_lt continuous_const hg.continuous).interior_eq]
    exact fun h => (mem_ofPred.1 h).ne' hx

/-- An immersion of codimension one is a transversal section if it maps a neighbourhood of each
point into the zero level of a function that changes along the field. -/
theorem isTransversalSection_of_eventually_eq_zero [FiniteDimensional ℝ E']
    (hg : ∀ x, ∃ g : M → ℝ, MDifferentiableAt J 𝓘(ℝ, ℝ) g (ι x) ∧
      mfderiv J 𝓘(ℝ, ℝ) g (ι x) (X (ι x)) ≠ (0 : ℝ) ∧ ∀ᶠ y in 𝓝 x, g (ι y) = 0)
    (hι : ContMDiff I J ∞ ι) (hi : ∀ x, Function.Injective (mfderiv I J ι x))
    (hd : finrank ℝ E + 1 = finrank ℝ E') : VectorField.IsTransversalSection I J ι X := by
  have hne : ∀ x, X (ι x) ≠ 0 := fun x h0 => by
    obtain ⟨g, -, h, -⟩ := hg x
    exact h (by rw [h0]; exact map_zero _)
  refine ⟨hι, hi, hne, fun x => ?_⟩
  have : FiniteDimensional ℝ (TangentSpace J (ι x)) := inferInstanceAs (FiniteDimensional ℝ E')
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2
    ((Submodule.disjoint_span_singleton' (hne x)).2 ?_)
  · rw [LinearMap.finrank_range_of_inj (hi x), finrank_span_singleton (hne x)]
    exact hd.ge
  · rintro ⟨v, hv⟩
    obtain ⟨g, h₁, h₂, h₃⟩ := hg x
    have h₄ := (h₁.hasMFDerivAt.comp x ((hι x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [(show g ∘ ι =ᶠ[𝓝 x] fun _ => 0 from h₃).mfderiv_eq, mfderiv_const] at h₄
    exact h₂ (hv ▸ (DFunLike.congr_fun h₄ v).symm)

/-- An immersion of codimension one into the zero level is a transversal section. -/
theorem isTransversalSection_of_comp_eq_zero [FiniteDimensional ℝ E']
    (hg : MDifferentiable J 𝓘(ℝ, ℝ) g) (hgX : ∀ x, g x = 0 → mfderiv J 𝓘(ℝ, ℝ) g x (X x) ≠ (0 : ℝ))
    (hι : ContMDiff I J ∞ ι) (hi : ∀ x, Function.Injective (mfderiv I J ι x))
    (hd : finrank ℝ E + 1 = finrank ℝ E') (hx : ∀ x, g (ι x) = 0) :
    VectorField.IsTransversalSection I J ι X :=
  isTransversalSection_of_eventually_eq_zero
    (fun x => ⟨g, hg _, hgX _ (hx x), .of_forall hx⟩) hι hi hd

end Published2.Morse
