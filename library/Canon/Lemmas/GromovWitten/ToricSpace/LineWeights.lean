/-
The weights of the torus on the sections and differentials along covers of invariant curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CoverCohomology
import Canon.Lemmas.GromovWitten.ToricSpace.InvariantCurves
import Canon.Lemmas.GromovWitten.ToricSpace.LineForms
import Canon.Lemmas.GromovWitten.ToricSpace.TangentAction

/-!
# Weights of the torus along covers of invariant curves

Along the compact invariant curve of an interior side the tangent bundle of a toric threefold is the
sum of three line bundles, which the torus respects.  So the sections of its pull back to a cover of
the curve have a basis of monomials, and the torus multiplies them by its weights.  The same holds
for the differentials with values in the dual bundle.

## Main results

* `GromovWitten.ToricTriangulation.InteriorSide.sectionParts_tangentSectionAction`,
  `InteriorSide.formParts_tangentFormAction`: the torus on the summands.
* `GromovWitten.ToricTriangulation.InteriorSide.exists_sectionBasis`: the weights on the sections.
* `GromovWitten.ToricTriangulation.InteriorSide.exists_formBasis`: the weights on the differentials.
-/

open Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation.InteriorSide

open FixedMaps (framePole lineForms lineSections mdifferentiable_map_pow)

variable {X : ToricTriangulation} (e : X.InteriorSide) {u : Fin 3 → ℂ}

/-- The weights of the torus on the summands of the tangent bundle at the two ends. -/
theorem torusWeight_tangentAxis (u : Fin 3 → ℂ) (b : Bool) (s : Fin 3) :
    X.torusWeight u (sideEnd e b).1 (e.tangentAxis b s + 1) =
      FixedMaps.frameWeight (X.torusWeight u e.source.1 e.source.2)
        (X.torusWeight u e.source.1 (e.source.2 + s)) (e.tangentDegree s) b := by
  have h (i s : Fin 3) : i + 2 + s + 1 = i + s ∧ i + 2 - s + 1 = i - s := by decide +revert
  cases b
  · exact congrArg _ (h _ _).1
  · exact (congrArg _ (h _ _).2).trans (e.torusWeight_target u s)

section

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {φ : Y → OnePoint ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- A field that lifts the field of the torus along a map to the invariant curve lifts the field of
the sphere. -/
theorem isTorusField (hφ : Continuous φ) (hξ : IsTorusField node (e.line ∘ φ) u ξ) :
    FixedMaps.IsTorusField node φ (X.torusWeight u e.source.1 e.source.2) ξ where
  mem_vectorFields := hξ.mem_vectorFields
  eq_zero := hξ.eq_zero
  fieldDerivative_eq y z hy := by
    have h2 (i : Fin 3) : i + 2 + 1 = i := by decide +revert
    have hy' : φ y ≠ ∞ := hy ▸ OnePoint.coe_ne_infty z
    have h1 := hξ.fieldDerivative_eq e.source.1 (e.source.2 + 2) y (e.line_mem_source_iff.2 hy')
    have h3 (q : OnePoint ℂ) (hq : q ≠ ∞) :
        chart e.source.1 (e.line q) (e.source.2 + 2) = chartZero q := by
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
      rw [line_coe, chart_chartMap, Pi.single_eq_same, chartZero_coe]
    rw [h2, Function.comp_apply, h3 _ hy', hy, chartZero_coe] at h1
    refine Eq.trans (congrArg (_ * ·) (Filter.EventuallyEq.deriv_eq ?_)) h1
    have hs := mem_chart_source ℂ y
    filter_upwards [((chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source hs)).eventually
      (p := fun x => φ x ≠ ∞) (by
        rw [(chartAt ℂ y).left_inv hs]
        exact FixedMaps.eventually_ne_framePole (b := false) hφ hy')] with w hw
    exact (h3 _ hw).symm

variable [RiemannSurface Y]

/-- **The torus on the summands of a section.** -/
theorem sectionParts_tangentSectionAction (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) (e.line ∘ φ))
    (hξ : IsTorusField node (e.line ∘ φ) u ξ) (v : tangentSections node (e.line ∘ φ)) (s : Fin 3) :
    e.sectionParts node φ (tangentSectionAction hf hξ v) s =
      FixedMaps.sectionAction hφ (e.isTorusField hφ.continuous hξ)
        (X.torusWeight u e.source.1 (e.source.2 + s)) (e.tangentDegree s)
          (e.sectionParts node φ v s) := by
  refine Subtype.ext (funext₂ fun b y => ?_)
  by_cases hy : φ y = framePole b
  · rw [(Subtype.property _ : _ ∈ lineSections node φ _).1 b y |>.2 hy,
      (Subtype.property _ : _ ∈ lineSections node φ _).1 b y |>.2 hy]
  · rw [FixedMaps.sectionAction_apply _ _ _ _ _ hy]
    refine (congrArg (tangentSign b s * ·) (tangentSectionAction_apply hf hξ v _
      (e.line_mem_sideEnd_iff.2 hy))).trans ?_
    rw [torusWeight_tangentAxis, mul_sub]
    exact congrArg₂ (· - ·) (mul_left_comm _ _ _) (fieldDerivative_smul _ _ _ _).symm

/-- **The torus on the summands of a differential.** -/
theorem formParts_tangentFormAction [Finite κ] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) (e.line ∘ φ))
    (hξ : IsTorusField node (e.line ∘ φ) u ξ) (θ : tangentForms node (e.line ∘ φ)) (s : Fin 3) :
    e.formParts hn (tangentFormAction hf (fun k => congrArg e.line (hn k)) hξ θ) s =
      FixedMaps.formAction hφ hn (e.isTorusField hφ.continuous hξ)
        (-X.torusWeight u e.source.1 (e.source.2 + s)) (-e.tangentDegree s)
          (e.formParts hn θ s) := by
  refine Subtype.ext (funext₂ fun b c => funext fun z => ?_)
  by_cases hz : z ∈ c.1.target ∩ c.1.symm ⁻¹' (FixedMaps.formPoles node φ b)ᶜ
  · rw [FixedMaps.formAction_apply _ _ _ _ _ _ hz]
    refine (congrArg (tangentSign b s * ·) (tangentFormAction_apply hf _ hξ θ _
      ⟨hz.1, e.line_mem_sideEnd_iff.2 fun h => hz.2 (.inr h), fun h => hz.2 (.inl h)⟩)).trans ?_
    rw [torusWeight_tangentAxis, mul_sub]
    refine congrArg₂ (· - ·) ((mul_left_comm ..).trans (congrArg (· * _) ?_))
      (congrFun₂ (lieDerivative_smul ..) c z).symm
    cases b
    · rfl
    · simp only [FixedMaps.frameWeight, if_true]
      push_cast
      ring
  · rw [((Subtype.property _ : _ ∈ lineForms node φ _).1 b c c).2.1 hz,
      ((Subtype.property _ : _ ∈ lineForms node φ _).1 b c c).2.1 hz]

end

section

variable {κ : Type*} [IsEmpty κ] {node : κ → OnePoint ℂ × OnePoint ℂ} {d : ℕ}
  {ξ : atlas ℂ (OnePoint ℂ) → ℂ → ℂ}

/-- **The sections on a cover** of the invariant curve of a side have a basis of monomials, with
these weights of the torus. -/
theorem exists_sectionBasis (hd : d ≠ 0)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) (e.line ∘ OnePoint.map fun z : ℂ => z ^ d))
    (hξ : IsTorusField node (e.line ∘ OnePoint.map fun z : ℂ => z ^ d) u ξ) :
    ∃ b : Module.Basis (Σ s, Finset.Icc 0 (e.tangentDegree s * d)) ℂ
      (tangentSections node (e.line ∘ OnePoint.map fun z : ℂ => z ^ d)),
      ∀ p, tangentSectionAction hf hξ (b p) = (X.torusWeight u e.source.1 (e.source.2 + p.1) -
        (p.2 : ℤ) * (X.torusWeight u e.source.1 e.source.2 / d)) • b p := by
  choose b hb using fun s => FixedMaps.exists_sectionBasis hd node (e.tangentDegree s)
  refine ⟨(Pi.basis b).map (e.sectionParts node _).symm, fun ⟨s', k⟩ => ?_⟩
  refine (e.sectionParts node _).injective (funext fun s => ?_)
  rw [e.sectionParts_tangentSectionAction (mdifferentiable_map_pow hd), map_smul,
    Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basis_apply, Pi.smul_apply]
  obtain rfl | hs := eq_or_ne s s'
  · rw [Pi.single_eq_same, FixedMaps.sectionAction_eq_smul hd _ _ (hb s k), ← Int.cast_natCast,
      Int.toNat_of_nonneg (Finset.mem_Icc.1 k.2).1]
  · rw [Pi.single_eq_of_ne hs, map_zero, smul_zero]

/-- **The differentials on a cover** of the invariant curve of a side have a basis of monomials,
with these weights of the torus. -/
theorem exists_formBasis (hd : d ≠ 0)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) (e.line ∘ OnePoint.map fun z : ℂ => z ^ d))
    (hξ : IsTorusField node (e.line ∘ OnePoint.map fun z : ℂ => z ^ d) u ξ) :
    ∃ b : Module.Basis (Σ s, Finset.Ioo (e.tangentDegree s * d) 0) ℂ
      (tangentForms node (e.line ∘ OnePoint.map fun z : ℂ => z ^ d)),
      ∀ p, tangentFormAction hf isEmptyElim hξ (b p) =
        -(X.torusWeight u e.source.1 (e.source.2 + p.1) -
          (p.2 : ℤ) * (X.torusWeight u e.source.1 e.source.2 / d)) • b p := by
  choose b hb using fun s => FixedMaps.exists_formBasis hd node (-e.tangentDegree s)
  let r (n : ℤ) : Finset.Icc 0 (-n * d - 2) ≃ Finset.Ioo (n * d) 0 :=
    { toFun := fun k => ⟨-(k + 1), by
        have := Finset.mem_Icc.1 k.2
        rw [Finset.mem_Ioo]
        constructor <;> linarith⟩
      invFun := fun k => ⟨-k - 1, by
        have := Finset.mem_Ioo.1 k.2
        rw [Finset.mem_Icc]
        constructor <;> linarith⟩
      left_inv := fun k => Subtype.ext (by ring)
      right_inv := fun k => Subtype.ext (by ring) }
  have hn : ∀ k : κ, (OnePoint.map fun z : ℂ => z ^ d) (node k).1 =
      (OnePoint.map fun z : ℂ => z ^ d) (node k).2 := isEmptyElim
  refine ⟨(Pi.basis fun s => (b s).reindex (r _)).map (e.formParts hn).symm, fun ⟨s', k⟩ => ?_⟩
  refine (e.formParts hn).injective (funext fun s => ?_)
  refine (e.formParts_tangentFormAction (mdifferentiable_map_pow hd) hn hf hξ _ s).trans ?_
  rw [map_smul, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basis_apply,
    Pi.smul_apply]
  obtain rfl | hs := eq_or_ne s s'
  · obtain ⟨k, rfl⟩ := (r _).surjective k
    rw [Pi.single_eq_same, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      FixedMaps.formAction_eq_smul hd _ _ (hb s k), ← Int.cast_natCast,
      Int.toNat_of_nonneg (Finset.mem_Icc.1 k.2).1]
    congr 1
    simp only [r, Equiv.coe_fn_mk]
    push_cast
    ring
  · rw [Pi.single_eq_of_ne hs, map_zero, smul_zero]

end

end GromovWitten.ToricTriangulation.InteriorSide
