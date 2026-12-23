import Canon.Lemmas.Links2.Morse.Line
import Canon.Lemmas.Links2.Morse.Singularity
import Canon.Published2.FramedFunction.Point
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Frames at critical points

Every non-degenerate critical point and every birth–death singularity of a smooth function can be
framed, and a frame is linearly independent.
-/

open scoped Manifold ContDiff

namespace Published2.FramedFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subspace on which a symmetric form is negative definite has a basis `vᵢ` with the values `-2`
and `0` of the form. -/
theorem exists_frame [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {W : Submodule ℝ E} (hW : ∀ w ∈ W, w ≠ 0 → B w w < 0) {k : ℕ} (hk : Module.finrank ℝ W = k) :
    ∃ v : Fin k → E, ∀ i j, B (v i) (v j) = if i = j then -2 else 0 := by
  subst hk
  let b : LinearMap.BilinForm ℝ W := B.toLinearMap₁₂.domRestrict₁₂ W W
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := b) ⟨fun u v => hB u v⟩
  have h1 (i) : B (v i) (v i) < 0 :=
    hW _ (v i).2 fun h => v.ne_zero i (Subtype.ext h)
  refine ⟨fun i => √(2 / -B (v i) (v i)) • (v i : E), fun i j => ?_⟩
  have h2 (r s : ℝ) : B (r • (v i : E)) (s • (v j : E)) = r * s * B (v i) (v j) := by
    simp [mul_comm r, mul_assoc]
  rw [h2]
  split_ifs with h
  · subst h
    rw [Real.mul_self_sqrt (by have := h1 i; exact div_nonneg two_pos.le (by linarith))]
    have := (h1 i).ne
    field_simp
  · rw [show B (v i) (v j) = 0 from hv h, mul_zero]

/-- Vectors with the values `-2` and `0` of a bilinear form are linearly independent. -/
theorem linearIndependent_of_frame {B : E →L[ℝ] E →L[ℝ] ℝ} {k : ℕ} {v : Fin k → E}
    (hv : ∀ i j, B (v i) (v j) = if i = j then -2 else 0) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrArg (fun w => B w (v i)) hg
  simpa [hv] using h1

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {p : M}

/-- The third derivative of a function on the line. -/
theorem thirdDerivative_real {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x w : ℝ) :
    thirdDerivative 𝓘(ℝ, ℝ) f x w = w ^ 3 * iteratedDeriv 3 f x := by
  simp only [thirdDerivative, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, id]
  exact Morse.iteratedDeriv_three_line hf x w

/-- The third derivative is a cubic function of the direction. -/
theorem thirdDerivative_smul (c : ℝ) (w : E) :
    thirdDerivative I f p (c • w) = c ^ 3 * thirdDerivative I f p w := by
  set g : ℝ → ℝ := fun r => f ((extChartAt I p).symm (extChartAt I p p + r • w))
  have h1 (a : ℝ) (h : ℝ → ℝ) :
      (deriv fun r => a * h (c * r)) = fun r => a * c * deriv h (c * r) := by
    ext r
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, mul_assoc]
  have h2 : (fun r : ℝ => f ((extChartAt I p).symm (extChartAt I p p + r • c • w))) =
      fun r => 1 * g (c * r) := by
    ext r
    rw [one_mul, smul_smul, mul_comm]
  rw [thirdDerivative, h2, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h1, h1,
    thirdDerivative, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [mul_zero]
  ring

/-- A frame of a birth–death singularity is linearly independent. -/
theorem IsFramedBirthDeathPoint.linearIndependent [IsManifold I ∞ M] {m : ℕ}
    {v : Fin (m + 1) → E} (h : IsFramedBirthDeathPoint I f p v) : LinearIndependent ℝ v := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have h0 : v (Fin.last m) ≠ 0 := fun h0 => by
    rw [h0, ← zero_smul ℝ (0 : E), thirdDerivative_smul] at h3
    simp at h3
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  have h4 (i : Fin m) : g i.castSucc = 0 := by
    have h5 := congrArg (fun w => Manifold.chartHessianB I f p w (v i.castSucc)) hg
    simpa [h1, h2] using h5
  simp only [h4, zero_smul, Finset.sum_const_zero, zero_add, smul_eq_zero, h0, or_false] at hg
  exact Fin.lastCases hg h4

variable [FiniteDimensional ℝ E]

/-- The negative directions of the Hessian have a frame. -/
theorem exists_chartHessianB_eq (hp : I.IsInteriorPoint p) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p)
    {k : ℕ} (hk : Manifold.morseIndexB I f p = k) : ∃ v : Fin k → E,
      ∀ i j, Manifold.chartHessianB I f p (v i) (v j) = if i = j then -2 else 0 := by
  set Q := LinearMap.BilinMap.toQuadraticMap (Manifold.chartHessianB I f p).toLinearMap₁₂ with hQ
  obtain ⟨W, hW, h1⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  exact exists_frame (Manifold.chartHessian_comm hp (hf.of_le (by norm_cast)))
    (fun w hw h0 => by simpa [hQ] using h1 ⟨w, hw⟩ (fun h => h0 (congrArg Subtype.val h)))
    (hW.trans ((Manifold.morseIndex_eq_sigNeg f hp).symm.trans hk))

/-- Every non-degenerate critical point of a smooth function has a frame. -/
theorem exists_isFramedMorsePoint [IsManifold I ∞ M]
    (h : Manifold.IsNondegenerateCriticalPointB I f p) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p) :
    ∃ v : Fin (Manifold.morseIndexB I f p) → TangentSpace I p, IsFramedMorsePoint I f p v :=
  (exists_chartHessianB_eq h.1 hf rfl).imp fun _ hv => ⟨h, rfl, hv⟩

/-- Every birth–death singularity has a frame. -/
theorem exists_isFramedBirthDeathPoint [IsManifold I ∞ M] {m : ℕ}
    (h : BirthDeath.IsSingularity I f p m) :
    ∃ v : Fin (m + 1) → TangentSpace I p, IsFramedBirthDeathPoint I f p v := by
  obtain ⟨n, φ, -, hp, -, hf⟩ := id h
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hp
  have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p := by
    have h3 : ContDiff ℝ ∞ fun y => f p + BirthDeath.unfolding n m 0 y :=
      contDiff_const.add (BirthDeath.contDiff_unfolding.comp (contDiff_const.prodMk contDiff_id))
    exact (h3.contMDiff.contMDiffAt.comp p h1.contMDiffAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_source.mem_nhds hp) hf)
  obtain ⟨v, hv⟩ := exists_chartHessianB_eq
    ((h1.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint) h2
    h.morseIndexB_eq
  obtain ⟨-, w, -, h3, h4⟩ := h.exists_ker_eq_span
  obtain ⟨u, hu, h5⟩ : ∃ u ∈ ℝ ∙ w, 0 < thirdDerivative I f p u := by
    have h6 : w ∈ ℝ ∙ w := Submodule.mem_span_singleton_self w
    rcases lt_or_gt_of_ne h4 with h5 | h5
    · refine ⟨(-1 : ℝ) • w, Submodule.smul_mem _ _ h6, ?_⟩
      rw [thirdDerivative_smul, thirdDerivative]
      linarith
    · exact ⟨w, h6, h5⟩
  rw [← h3] at hu
  refine ⟨(Fin.snoc v u : Fin (m + 1) → E), h, fun i j => ?_, fun w => ?_, ?_⟩
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hv i j
  · rw [Fin.snoc_last]
    exact DFunLike.congr_fun hu w
  · rwa [Fin.snoc_last]

end Published2.FramedFunction
