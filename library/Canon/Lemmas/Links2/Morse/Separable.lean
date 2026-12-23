import Canon.Lemmas.Manifold.Morse

/-!
# Sums of functions of one coordinate

A function `x ↦ ∑ i, h i (x i)` on Euclidean space has a critical point where all derivatives
`h i'` vanish.  Its Hessian is diagonal with the entries `h i''`, so that its index is the number
of negative ones.
-/

open scoped Manifold

namespace Published2.Morse

variable {m : ℕ} {h h' h'' : Fin m → ℝ → ℝ}

/-- The derivative of `x ↦ ∑ i, h i (x i)`. -/
theorem hasFDerivAt_sum_coord {x : EuclideanSpace ℝ (Fin m)}
    (hh : ∀ i, HasDerivAt (h i) (h' i (x i)) (x i)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h i (x i))
      (∑ i, h' i (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  HasFDerivAt.fun_sum fun i _ =>
    (hh i).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- The second derivative of `x ↦ ∑ i, h i (x i)` is diagonal. -/
theorem fderiv_fderiv_sum_coord (hh : ∀ i t, HasDerivAt (h i) (h' i t) t)
    (hh' : ∀ i t, HasDerivAt (h' i) (h'' i t) t) (x u v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h i (x i)) x u v =
      ∑ i, h'' i (x i) * (u i * v i) := by
  have h1 : (fderiv ℝ fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h i (x i)) =
      fun x => ∑ i, h' i (x i) • EuclideanSpace.proj (𝕜 := ℝ) i :=
    funext fun x => (hasFDerivAt_sum_coord fun i => hh i (x i)).fderiv
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) =>
      ∑ i, h' i (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
      (∑ i, (h'' i (x i) • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ => ((hh' i (x i)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul_const
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  rw [h1, h2.fderiv]
  simp [mul_assoc]

/-- A critical point of `x ↦ ∑ i, h i (x i)` is a point where all derivatives vanish. -/
theorem isCriticalPoint_sum_coord_iff {x : EuclideanSpace ℝ (Fin m)}
    (hh : ∀ i, HasDerivAt (h i) (h' i (x i)) (x i)) :
    Manifold.IsCriticalPoint (𝓡 m) (fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h i (x i)) x ↔
      ∀ i, h' i (x i) = 0 := by
  rw [Manifold.isCriticalPoint_iff_fderiv, (hasFDerivAt_sum_coord hh).fderiv,
    and_iff_right (hasFDerivAt_sum_coord hh).differentiableAt]
  refine ⟨fun h0 i => ?_, fun h0 => by simp [h0]⟩
  have := DFunLike.congr_fun h0 (EuclideanSpace.single i 1)
  simpa [Finset.sum_ite_eq, Pi.single_apply] using this

/-- A critical point of `x ↦ ∑ i, h i (x i)` is non-degenerate exactly if no second derivative
vanishes. -/
theorem isNondegenerateCriticalPointB_sum_coord_iff (hh : ∀ i t, HasDerivAt (h i) (h' i t) t)
    (hh' : ∀ i t, HasDerivAt (h' i) (h'' i t) t) {x : EuclideanSpace ℝ (Fin m)} :
    Manifold.IsNondegenerateCriticalPointB (𝓡 m)
        (fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h i (x i)) x ↔
      ∀ i, h' i (x i) = 0 ∧ h'' i (x i) ≠ 0 := by
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, ← Manifold.isCriticalPoint_iff_fderiv,
    isCriticalPoint_sum_coord_iff fun i => hh i (x i), forall_and]
  refine and_congr_right fun _ => ⟨fun h0 i hi => ?_, fun h0 u hu => ?_⟩
  · obtain ⟨v, hv⟩ := h0 (EuclideanSpace.single i 1) (by simp)
    rw [fderiv_fderiv_sum_coord hh hh'] at hv
    refine hv (Finset.sum_eq_zero fun j _ => ?_)
    by_cases hj : j = i
    · rw [hj, hi, zero_mul]
    · simp [hj]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h1
      exact hu (by ext i; simpa using h1 i)
    refine ⟨EuclideanSpace.single i 1, ?_⟩
    rw [fderiv_fderiv_sum_coord hh hh']
    simpa [Finset.sum_ite_eq, Pi.single_apply] using ⟨h0 i, hi⟩

/-- The index of `x ↦ ∑ i, h i (x i)` is the number of negative second derivatives. -/
theorem morseIndexB_sum_coord (hh : ∀ i t, HasDerivAt (h i) (h' i t) t)
    (hh' : ∀ i t, HasDerivAt (h' i) (h'' i t) t) (x : EuclideanSpace ℝ (Fin m)) :
    Manifold.morseIndexB (𝓡 m) (fun x : EuclideanSpace ℝ (Fin m) => ∑ i, h i (x i)) x =
      {i | h'' i (x i) < 0}.ncard := by
  rw [Manifold.morseIndex_eq_sigNeg_fderiv]
  refine QuadraticForm.sigNeg_of_equiv_weightedSumSquares (w := fun i => h'' i (x i))
    ⟨⟨WithLp.linearEquiv 2 ℝ (Fin m → ℝ), fun p => ?_⟩⟩
  have := fderiv_fderiv_sum_coord hh hh' x p p
  simpa [QuadraticMap.weightedSumSquares_apply] using this.symm

end Published2.Morse
