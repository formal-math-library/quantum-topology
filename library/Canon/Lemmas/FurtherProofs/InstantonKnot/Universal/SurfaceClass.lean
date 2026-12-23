/-
All two-forms of a surface on the connections over a manifold differ by exact basic forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TrivectorPrimitive

/-!
# The class of a surface

The two-form of a surface on the connections over a manifold depends on a connection on the bundle
over the connections modulo gauge, such as the horizontal vectors for a metric.  All these forms
differ by the derivatives of basic one-forms, so their integrals over closed spaces of solutions are
the same.

A surface is given by the integrals `τ c` over it, or of the product with a dual closed form, for
the fields `c` with two indices.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSurfacePrimitive F 𝒟 τ Ω γ`: the form `Ω`
  belongs to the surface `τ`, and `γ` shows this.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSurfacePrimitive.isExtDeriv_sub`: two forms of a
  surface differ by the derivative of a basic form.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace QuaternionBundle

/-- The products of the components of two one-forms. -/
def products (b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => ⟪b x i, c x j⟫

/-- The products of a section and the curvature. -/
def curvatureProducts (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (ξ : M → ℍ[ℝ])
    (x : M) : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => ⟪ξ x, F.curvature A i j x⟫

/-- The two-form `Ω` on the connections in `𝒟` is that of the surface `τ`: up to the integral of
`⟪b ∧ c⟫` over the surface it is the derivative of the one-form `γ`, which is invariant under gauge
transformations and has on covariant derivatives of `ξ` the integral of `⟪ξ, F⟫`. -/
structure IsSurfacePrimitive (F : QuaternionBundle T) (𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]))
    (τ : (M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) → ℝ)
    (Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2)
    (γ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1) : Prop where
  exists_isExtDeriv : ∃ Q : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2,
    F.forms.IsExtDeriv 𝒟 γ (Ω + (2 : ℝ) • Q) ∧ ∀ A b c, F.forms.IsSmooth b → F.forms.IsSmooth c →
      Q A ![b, c] = τ (products b c)
  apply_gaugeTransform {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}
    {a : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : A ∈ 𝒟 → F.IsConnection A → u ∈ F.gaugeGroup →
      (∀ i, F.IsConnection (a i)) → γ (F.gaugeTransform u A) (fun i => conjForm u (a i)) = γ A a
  apply_covForm {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : M → ℍ[ℝ]}
    {a : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : A ∈ 𝒟 → F.IsConnection A → F.IsSmooth ξ →
      (∀ x, (ξ x).re = 0) → a 0 = F.covForm A ξ → γ A a = τ (F.curvatureProducts A ξ)

namespace IsSurfacePrimitive

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] {F : QuaternionBundle T}
  {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
  {τ τ' : (M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) → ℝ}
  {Ω Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2}
  {γ γ' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1}
  {ζ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}

/-- **Two forms of a surface** differ by the derivative of a basic form. -/
theorem isExtDeriv_sub (h : F.IsSurfacePrimitive 𝒟 τ Ω γ) (h' : F.IsSurfacePrimitive 𝒟 τ' Ω' γ')
    (hζ : IsTrivector T ζ) (hτ : ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
      τ' c = τ c + ∫ x, ∑ i, ∑ j, (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i j *
        c x i j ∂T.volume) :
    F.forms.IsExtDeriv 𝒟 (γ' - γ + F.trivectorPrimitive ζ) (Ω' - Ω) ∧
      F.IsBasic 𝒟 (γ' - γ + F.trivectorPrimitive ζ) := by
  obtain ⟨Q, hQ, hQs⟩ := h.exists_isExtDeriv
  obtain ⟨Q', hQ', hQs'⟩ := h'.exists_isExtDeriv
  refine ⟨?_, fun {A u a} hA hA' hu ha => ?_, fun {A ξ a i} hA hA' hξ hξ' ha => ?_⟩
  · have h1 := isExtDeriv_trivectorPrimitive (F := F) hζ (Ω := Q' - Q) fun A b c _ hb hc => by
      have h2 := hτ _ (F.isParallelPairing_innerForm.flip.forms.isSmooth hc hb)
      show Q' A ![b, c] - Q A ![b, c] = _
      rw [hQs A b c hb hc, hQs' A b c hb hc, sub_eq_iff_eq_add']
      exact h2
    have h2 := (hQ'.add (hQ.const_smul (-1))).add (h1.mono (subset_univ _))
    have h3 : Ω' + (2 : ℝ) • Q' + (-1 : ℝ) • (Ω + (2 : ℝ) • Q) + (-2 : ℝ) • (Q' - Q) = Ω' - Ω := by
      module
    rwa [h3, neg_one_smul, ← sub_eq_add_neg] at h2
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (h'.apply_gaugeTransform hA hA' hu ha)
      (h.apply_gaugeTransform hA hA' hu ha)) (trivectorPrimitive_gaugeTransform hA' hu)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 := hτ _ (F.isParallelPairing_innerForm.forms.isSmooth hξ (isSmooth_curvatureForm hA'.1))
    refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) (h'.apply_covForm hA hA' hξ hξ' ha)
      (h.apply_covForm hA hA' hξ hξ' ha)) (trivectorPrimitive_covForm hζ hA' hξ ha)).trans ?_
    rw [← sub_eq_add_neg, sub_sub, sub_eq_zero]
    exact h1

end IsSurfacePrimitive

end QuaternionBundle

end FurtherProofs.InstantonKnot
