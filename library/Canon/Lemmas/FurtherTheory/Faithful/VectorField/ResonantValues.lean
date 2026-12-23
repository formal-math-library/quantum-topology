/-
Sections over a complex torus of a bundle of one-forms that vanish for one parameter.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointSection
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Resonance

/-!
# Values at resonant points

A holomorphic section over a complex torus of a bundle of one-forms, with given factors, may vanish
for one parameter only.  It is zero if for this parameter the values of the one-forms at the
resonant points are independent.

## Main result

* `FurtherTheory.Faithful.IsTorusSection.eq_zero_of_values`
-/

open Complex MeasureTheory Set
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {G : Type*} [Group G] {ι : G →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- A relation between the forms that represent values at some points is a relation between the
values. -/
theorem IsCutoff.sum_inner_eq_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {R : G →* (W ≃ₗᵢ[ℂ] W)} (hχ : IsCutoff ι χ) {S : Finset ℂ} {Y : ℂ → W} {Φ : ℂ → ℂ → W}
    (hΦ : ∀ y ∈ S, IsPointForm χ ι R y (Y y) (Φ y)) {c : ℂ → ℂ}
    (h0 : ∀ z ∈ upperHalfPlaneSet, ∑ y ∈ S, c y • Φ y z = 0) {φ : ℂ → W}
    (hφ : φ ∈ holomorphicForms ι R) : ∑ y ∈ S, c y * inner ℂ (φ y) (Y y) = 0 := by
  have h1 : ∀ z, ∑ y ∈ S, c y * inner ℂ (φ z) (χ z • Φ y z) = 0 := fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [← inner_smul_right, ← inner_sum, smul_comm (_ : ℂ) (χ z), ← Finset.smul_sum]
      rw [h0 z hz, smul_zero, inner_zero_right]
    · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
      simp [h0]
  have h2 := integral_finsetSum (μ := volume) S fun y hy => (hχ.integrable_inner hφ.2.continuousOn
    (hΦ y hy).mem.2.continuousOn).const_mul (c y)
  simp only [h1, integral_zero] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun y hy => by rw [integral_const_mul, (hΦ y hy).integral_inner φ hφ]

/-- **Sections that vanish for one parameter.**  Let the finite set `S` represent the orbits of the
resonant points.  If the values of the one-forms for the parameter zero are independent at `S`, then
a section that vanishes for the parameter zero is zero. -/
theorem IsTorusSection.eq_zero_of_values {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ} {ψ : V → ℂ}
    {f : V → ℂ → ℂ} (h : IsProperCocompact ι) (T : IsTorusFamily ι Λ Ω R)
    (hΛ : Submodule.span ℝ (Λ : Set V) = ⊤) (hψ : ∀ l ∈ Λ, ‖ψ l‖ = 1) {S : Finset ℂ}
    (hS : ∀ y ∈ S, y ∈ upperHalfPlaneSet ∧ IsResonant Λ Ω ψ y ∧ ∃ v, deriv (Ω v) y ≠ 0)
    (hres : ∀ z ∈ upperHalfPlaneSet, IsResonant Λ Ω ψ z → ∃ y ∈ S, ∃ γ, moebius (ι γ) y = z)
    (hind : ∀ c : ℂ → ℂ, (∀ φ ∈ holomorphicForms ι (characterRep (R 0) (T.norm_eq 0)),
      ∑ y ∈ S, c y * φ y = 0) → ∀ y ∈ S, c y = 0)
    (hf : IsTorusSection ι Λ Ω R ψ f) (h0 : ∀ z ∈ upperHalfPlaneSet, f 0 z = 0) (a : V) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : f a z = 0 := by
  obtain ⟨χ, hχ⟩ := exists_isCutoff h
  choose! σ hσ hσp using fun y (hy : y ∈ S) => T.exists_pointSection h hχ (hS y hy).1
  have key : ∀ c : S → ℂ, (∀ z ∈ upperHalfPlaneSet, ∑ r, c r * σ r 0 z = 0) → c = 0 := by
    intro c hc
    set c' : ℂ → ℂ := Function.extend Subtype.val c 0
    have hcc : ∀ r : S, c' r = c r := Subtype.val_injective.extend_apply c 0
    have h1 : ∀ φ ∈ holomorphicForms ι (characterRep (R 0) (T.norm_eq 0)),
        ∑ y ∈ S, conj (c' y) * φ y = 0 := fun φ hφ => by
      have h2 := hχ.sum_inner_eq_zero (c := c') (fun y hy => hσp y hy 0) (fun z hz => by
        rw [← Finset.sum_coe_sort, ← hc z hz]
        exact Finset.sum_congr rfl fun r _ => by rw [hcc, smul_eq_mul]) hφ
      have h3 := congrArg conj h2
      rw [map_zero, map_sum] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun y hy => ?_
      have h4 : Ω 0 y = 0 := by
        have h5 := T.map_smul 0 0 _ (hS y hy).1
        rwa [zero_smul, zero_mul] at h5
      rw [map_mul, inner_conj_symm, phaseAt, h4]
      simp
    funext r
    rw [← hcc]
    exact (starRingEnd ℂ).injective ((hind _ h1 r r.2).trans (map_zero _).symm)
  obtain ⟨c, hc⟩ := IsTorusSection.exists_eq_sum h T hΛ hψ (fun r : S => (hS r r.2).1)
    (fun r => (hS r r.2).2.2) (fun z hz hzr => by
      obtain ⟨y, hy, h1⟩ := hres z hz hzr
      exact ⟨⟨y, hy⟩, h1⟩) (fun r : S => { hσ r r.2 with
        apply_add := fun l hl a z hz => by
          rw [(hS r r.2).2.1 l hl]
          exact (hσ r r.2).apply_add l hl a z hz }) key hf
  rw [hc a z hz, key c fun z hz => by rw [← hc 0 z hz, h0 z hz]]
  simp

end FurtherTheory.Faithful
