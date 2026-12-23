/-
The index of a function at the centre of a Morse chart.
-/
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Published2.Morse.GradientLike

/-!
# The index in a Morse chart

The centre of a Morse chart of index `k` is a non-degenerate critical point of index `k`.
-/

open Set Manifold Export.Manifold.DiagQuadratic
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Morse

/-- The signs of the normal form of index `k`. -/
private def sign (n k : ℕ) (i : Fin n) : ℝ := if (i : ℕ) < k then -1 else 1

private theorem sign_ne_zero (n k : ℕ) (i : Fin n) : sign n k i ≠ 0 := by
  rw [sign]
  split <;> simp

private theorem sum_sign {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, if (i : ℕ) < k then -v i ^ 2 else v i ^ 2) = quad (sign n k) v := by
  rw [quad_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [sign]; split <;> ring

private theorem ncard_sign {n k : ℕ} (hk : k ≤ n) : {i | sign n k i < 0}.ncard = k := by
  have : {i | sign n k i < 0} = {i : Fin n | (i : ℕ) < k} := by
    ext i
    simp only [sign, mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  rw [this, Set.ncard_eq_toFinset_card']
  simp [Fin.card_filter_val_lt, hk]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n k : ℕ} {f : M → ℝ} {p : M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A centred chart is a local diffeomorphism at its centre. -/
theorem IsCentredChart.isLocalDiffeomorphAt (h : IsCentredChart I p φ) :
    IsLocalDiffeomorphAt I (𝓡 n) ∞ φ p :=
  PartialDiffeomorph.isLocalDiffeomorphAt I (𝓡 n) ∞
    ⟨φ.toPartialEquiv, φ.open_source, φ.open_target, h.contMDiffOn, h.contMDiffOn_symm⟩ h.mem_source

private theorem eventuallyEq_comp (h : IsMorseChart I f p k φ) :
    f =ᶠ[𝓝 p] (fun v => f p + quad (sign n k) v) ∘ φ := by
  filter_upwards [φ.open_source.mem_nhds h.mem_source] with y hy
  rw [Function.comp_apply, ← sum_sign]
  exact h.apply_eq y hy

private theorem contDiff_const_add_quad (c : ℝ) :
    ContDiff ℝ ∞ fun v => c + quad (sign n k) v := contDiff_const.add (contDiff_quad _)

private theorem fderiv_const_add_quad (c : ℝ) :
    fderiv ℝ (fun v => c + quad (sign n k) v) 0 = 0 := by
  rw [fderiv_const_add]
  exact ((isCriticalPoint_iff_fderiv.1 ((isCriticalPoint_quad_iff _ (sign_ne_zero n k) 0).2 rfl))).2

/-- The index of a Morse chart is the index of the function at its centre. -/
theorem IsMorseChart.morseIndexB_eq (h : IsMorseChart I f p k φ) : morseIndexB I f p = k := by
  have hl := h.toIsCentredChart.isLocalDiffeomorphAt
  have hq := contDiff_const_add_quad (n := n) (k := k) (f p)
  have h0 := fderiv_const_add_quad (n := n) (k := k) (f p)
  rw [← h.apply_eq_zero] at h0
  rw [morseIndex_of_eventuallyEq_comp
    ((hl.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint)
    (hl.contMDiffAt.of_le (by norm_cast))
    (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
    (hq.of_le (by norm_cast)).contDiffAt h0 (eventuallyEq_comp h),
    show fderiv ℝ (fun v => f p + quad (sign n k) v) = fderiv ℝ (quad (sign n k)) from
      funext fun v => fderiv_const_add _,
    ← morseIndex_eq_sigNeg_fderiv, morseIndexB_quad, ncard_sign h.index_le]

/-- The centre of a Morse chart is a non-degenerate critical point. -/
theorem IsMorseChart.isNondegenerateCriticalPointB [FiniteDimensional ℝ E]
    (h : IsMorseChart I f p k φ) : IsNondegenerateCriticalPointB I f p := by
  have hl := h.toIsCentredChart.isLocalDiffeomorphAt
  have hq := contDiff_const_add_quad (n := n) (k := k) (f p)
  have h0 := fderiv_const_add_quad (n := n) (k := k) (f p)
  rw [← h.apply_eq_zero] at h0
  refine isNondegenerateCriticalPoint_of_eventuallyEq_comp
    ((hl.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint)
    (hl.contMDiffAt.of_le (by norm_cast)) (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
    (hq.of_le (by norm_cast)).contDiffAt h0 ?_ (eventuallyEq_comp h)
  rw [show fderiv ℝ (fun v => f p + quad (sign n k) v) = fderiv ℝ (quad (sign n k)) from
      funext fun v => fderiv_const_add _, h.apply_eq_zero]
  exact (isNondegenerateCriticalPoint_iff_fderiv.1
    (isNondegenerateCriticalPointB_quad _ (sign_ne_zero n k))).2

end Published2.Morse

end
