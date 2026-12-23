/-
Another complex structure on a part of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place

/-!
# Another complex structure on a part

The complex structure of a twisted space may be changed on a compact subset of a part along a
homotopy of complex structures on this part.

## Main results

* `FurtherProofs.PropertyP.exists_isComplexField_of_homotopy`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {P : Piece (Fin 2 → ℤˣ) pairTwist} {φ : P → X.toPiece}

/-- **Another complex structure on a part**, which agrees with the old one outside a compact subset
of the part. -/
theorem exists_isComplexField_of_homotopy (hφ : Piece.IsPart φ) {h : ℝ × P → ℍ[ℝ]}
    (hs : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℍ[ℝ]) ∞ h) (h2 : ∀ p, h p * h p = -1)
    (hg : ∀ (g : Fin 2 → ℤˣ) t x, h (t, g • x) = h (t, x))
    (h0 : ∀ x, h (0, x) = X.complexField (φ x)) {χ : P → ℝ} (hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ)
    (hχg : ∀ (g : Fin 2 → ℤˣ) x, χ (g • x) = χ x) {K : Set P} (hK : IsCompact K)
    (hχK : ∀ x ∉ K, χ x = 0) :
    ∃ s, IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) s ∧ (∀ x, s (φ x) = h (χ x, x)) ∧
      ∀ y ∉ φ '' K, s y = X.complexField y := by
  set s : X → ℍ[ℝ] := Function.extend φ (fun x => h (χ x, x)) X.complexField
  have h1 : ∀ x, s (φ x) = h (χ x, x) := fun x => hφ.injective.extend_apply _ _ x
  have h3 : ∀ y ∉ φ '' K, s y = X.complexField y := fun y hy => by
    by_cases hy' : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := hy'
      rw [h1, hχK x fun hx => hy (mem_image_of_mem φ hx), h0]
    · exact Function.extend_apply' _ _ _ hy'
  have hKc : IsCompact (φ '' K) := hK.image hφ.contMDiff.continuous
  have h4 : ∀ y : X, y ∉ φ '' K → s =ᶠ[𝓝 y] X.complexField := fun y hy => by
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with z hz using h3 z hz
  have h5 : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ s := fun y => by
    by_cases hy : y ∈ φ '' K
    · obtain ⟨x, -, rfl⟩ := hy
      exact (hφ.isLocalDiffeomorph x).contMDiffAt_comp_iff.1
        (((hs.comp (hχ.prodMk contMDiff_id)) x).congr_of_eventuallyEq (Eventually.of_forall h1))
    · exact (X.isComplexField.contMDiff y).congr_of_eventuallyEq (h4 y hy)
  have h6 : ∀ (y : X) (i : Fin 4), y ∉ φ '' K →
      frameDeriv X.frame i s y = frameDeriv X.frame i X.complexField y := fun y i hy => by
    unfold frameDeriv
    rw [(h4 y hy).mfderiv_eq]
    rfl
  have hK' : IsCompact (X := X) (φ '' K) := hKc
  obtain ⟨C, hC⟩ := X.isComplexField.exists_bound
  choose D hD using fun i => hK'.exists_bound_of_continuousOn (continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn X.isLocalFrameOn i).continuous h5
      (by simp)).continuousOn
  refine ⟨s, ⟨h5, fun y => ?_, fun g y => ?_, ⟨∑ i, |D i| + C, fun i y => ?_⟩,
    .intro (hK'.union X.isComplexField.hasCompactSupport) fun y hy => ?_⟩, h1, h3⟩
  · by_cases hy : y ∈ φ '' K
    · obtain ⟨x, -, rfl⟩ := hy
      rw [h1, h2]
    · rw [h3 y hy, X.isComplexField.mul_self]
  · by_cases hy : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [h1, ← hg g, ← hχg g, ← h1, hφ.map_smul]
      rfl
    · have hy' : ¬ ∃ x, φ x = g • y := fun ⟨x, hx⟩ => hy ⟨g⁻¹ • x, by
        rw [hφ.map_smul, hx]
        exact inv_smul_smul g y⟩
      exact (Function.extend_apply' _ _ _ hy').trans ((X.isComplexField.smul g y).trans
        (Function.extend_apply' _ _ _ hy).symm)
  · have h7 := Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    by_cases hy : y ∈ φ '' K
    · exact (hD i y hy).trans (((le_abs_self _).trans h7).trans
        (le_add_of_nonneg_right ((norm_nonneg _).trans (hC i y))))
    · rw [h6 y i hy]
      exact (hC i y).trans (le_add_of_nonneg_left ((abs_nonneg _).trans h7))
  · have hy' : y ∉ φ '' K := fun h => hy (.inl h)
    have h7 : leftCommutator X.isLocalFrameOn X.complexField y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy (.inr h)
    rw [← h7, leftCommutator, leftCommutator, h3 y hy']
    simp only [h6 y _ hy']

end FurtherProofs.PropertyP
