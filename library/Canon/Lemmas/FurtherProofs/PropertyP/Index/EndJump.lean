/-
The jump of the index of an operator with a cylindrical end where an eigenvalue of the slices
becomes negative.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.HalfLineShift

/-!
# The jump of the index at an eigenvalue of the end

Let an operator `D` be `d/dt + μ`, with `μ > 0`, on the functions `f(t) φ` of one eigenvector `φ`
of the slices of an end, and let `D'` be `d/dt - μ` on them and equal to `D` on their orthogonal
complement.  The shift of the half line turns `D` into `D'` up to rank one, so the index of `D'` is
one less.

## Main results

* `FurtherProofs.PropertyP.isFredholm_index_sub_halfLine`: the jump.
-/

open Module Set
open ContinuousLinearMap (IsFredholm adjoint)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {𝓔 𝓖 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔] [CompleteSpace 𝓔]
  [NormedAddCommGroup 𝓖] [InnerProductSpace ℝ 𝓖] [CompleteSpace 𝓖]

/-- An isometry of a subspace with range the complement of a line, extended by the identity. -/
private theorem isFredholm_extend {𝓛 : Type*} [NormedAddCommGroup 𝓛] [InnerProductSpace ℝ 𝓛]
    [CompleteSpace 𝓛] (b : 𝓛 →ₗᵢ[ℝ] 𝓖) (T : 𝓛 →ₗᵢ[ℝ] 𝓛) {w : 𝓛} (hw : w ≠ 0)
    (hT : ∀ y, y ∈ T.toLinearMap.range ↔ ⟪w, y⟫ = 0) {S : 𝓖 →L[ℝ] 𝓖}
    (hS : ∀ y, S y = y + b (T (adjoint b.toContinuousLinearMap y) -
      adjoint b.toContinuousLinearMap y)) :
    IsFredholm S ∧ Function.Injective S ∧ S.toLinearMap.index = -1 := by
  set B := adjoint b.toContinuousLinearMap
  have hinner : ∀ x z, ⟪b x, z⟫ = ⟪x, B z⟫ := fun x z =>
    (ContinuousLinearMap.adjoint_inner_right b.toContinuousLinearMap x z).symm
  have hB : ∀ x, B (b x) = x := fun x => ext_inner_left ℝ fun z => by
    rw [← hinner, b.inner_map_map]
  have hBS : ∀ y, B (S y) = T (B y) := fun y => by rw [hS, map_add, hB]; abel
  have hinj : Function.Injective S := (injective_iff_map_eq_zero _).2 fun y hy => by
    have h1 : B y = 0 := T.injective (by rw [← hBS, hy, map_zero, map_zero])
    simpa [hS, h1] using hy
  have hrange : S.range = (ℝ ∙ b w)ᗮ := by
    ext z
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hinner]
    constructor
    · rintro ⟨y, rfl⟩
      show ⟪w, B (S y)⟫ = 0
      rw [hBS]
      exact (hT _).1 ⟨_, rfl⟩
    · intro hz
      obtain ⟨x, hx⟩ := (hT _).2 hz
      replace hx : T x = B z := hx
      have h1 : B (z - b (B z) + b x) = x := by simp [hB]
      refine ⟨z - b (B z) + b x, ?_⟩
      show S (z - b (B z) + b x) = z
      rw [hS, h1, hx, map_sub]
      abel
  have hbw : b w ≠ 0 := fun h0 => hw (b.injective (h0.trans (map_zero b).symm))
  have hker : S.ker = ⊥ := LinearMap.ker_eq_bot.2 hinj
  let e : (𝓖 ⧸ S.range) ≃ₗ[ℝ] (ℝ ∙ b w) := (Submodule.quotEquivOfEq _ _ hrange).trans
    (Submodule.quotientEquivOfIsCompl _ _ (Submodule.isCompl_orthogonal (ℝ ∙ b w)).symm)
  refine ⟨FloerAnalysis.isFredholm_of_semiFredholm (by rw [hker]; infer_instance)
    (by rw [hrange]; exact Submodule.isClosed_orthogonal _) e.symm.finiteDimensional, hinj, ?_⟩
  rw [LinearMap.index, e.finrank_eq, finrank_span_singleton hbw]
  rw [show finrank ℝ S.toLinearMap.ker = 0 by rw [hker]; exact finrank_bot ℝ 𝓖]
  simp

/-- **The jump of the index**: changing the eigenvalue `μ` of the slices of an end to `-μ` lowers
the index by one. -/
theorem isFredholm_index_sub_halfLine {D D' : 𝓔 →L[ℝ] 𝓖} (hD : IsFredholm D)
    (b : HalfLineL2 →ₗᵢ[ℝ] 𝓖) (p : 𝓔 →L[ℝ] HalfLineL2) {μ : ℝ} (hμ : 0 < μ)
    (hp : ∀ u h, ⟪b (halfLineToLp h), D u⟫ = ⟪halfLineToLp (μ • h - halfLineDeriv h), p u⟫)
    (hD' : ∀ u, D' u = D u - (2 * μ) • b (p u)) :
    IsFredholm D' ∧ D'.toLinearMap.index = D.toLinearMap.index - 1 := by
  obtain ⟨T, w, hw, hT, hrel⟩ := exists_halfLineShift hμ
  set B := adjoint b.toContinuousLinearMap
  have hinner : ∀ x z, ⟪b x, z⟫ = ⟪x, B z⟫ := fun x z =>
    (ContinuousLinearMap.adjoint_inner_right b.toContinuousLinearMap x z).symm
  set S : 𝓖 →L[ℝ] 𝓖 := ContinuousLinearMap.id ℝ 𝓖 +
    b.toContinuousLinearMap ∘L (T.toContinuousLinearMap ∘L B - B)
  obtain ⟨hS, hinj, hSi⟩ := isFredholm_extend b T hw hT (S := S) fun y => rfl
  -- the product of the two operators
  have hSD : IsFredholm (S ∘L D) ∧ (S ∘L D).toLinearMap.index = D.toLinearMap.index - 1 := by
    have := hD.finite_ker
    have := hS.finite_ker
    have : FiniteDimensional ℝ (𝓖 ⧸ D.range) := hD.finite_coker
    have : FiniteDimensional ℝ (𝓖 ⧸ S.range) := hS.finite_coker
    refine ⟨FloerAnalysis.isFredholm_of_semiFredholm ?_ ?_ ?_, ?_⟩
    · show FiniteDimensional ℝ (S.toLinearMap ∘ₗ D.toLinearMap).ker
      rw [LinearMap.ker_comp]
      infer_instance
    · obtain ⟨c, hc⟩ := S.antilipschitz_of_injective_of_isClosed_range hinj hS.isClosed_range
      have h := (hc.isClosedEmbedding S.uniformContinuous).isClosedMap _ hD.isClosed_range
      have h' : ((S ∘L D).range : Set 𝓖) = S '' (D.range : Set 𝓖) := by
        ext z
        simp
      rwa [h']
    · show FiniteDimensional ℝ (𝓖 ⧸ (S.toLinearMap ∘ₗ D.toLinearMap).range)
      rw [LinearMap.range_comp]
      infer_instance
    · show (S.toLinearMap ∘ₗ D.toLinearMap).index = _
      rw [LinearMap.index_comp, hSi]
      ring
  have hK : IsCompactOperator (D' - S ∘L D) := by
    have hmem : ∀ u, (D' - S ∘L D) u ∈ ℝ ∙ b w := fun u => by
      obtain ⟨c, hc⟩ := hrel (B (D u)) (p u) fun h => by rw [← hinner, hp]
      refine Submodule.mem_span_singleton.2 ⟨-c, ?_⟩
      have h1 : S (D u) = D u + b (T (B (D u)) - B (D u)) := rfl
      rw [sub_apply, ContinuousLinearMap.comp_apply, h1, hD', neg_smul,
        ← map_smul, ← hc, map_add, map_smul]
      abel
    have h2 : D' - S ∘L D = (ℝ ∙ b w).subtypeL ∘L (D' - S ∘L D).codRestrict _ hmem := rfl
    rw [h2]
    exact (isCompactOperator_of_locallyCompactSpace_dom
      ((D' - S ∘L D).codRestrict _ hmem)).clm_comp (ℝ ∙ b w).subtypeL
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_add_compact hSD.1 hK
  rw [add_sub_cancel] at h1 h2
  exact ⟨h1, h2.trans hSD.2⟩

end FurtherProofs.PropertyP
