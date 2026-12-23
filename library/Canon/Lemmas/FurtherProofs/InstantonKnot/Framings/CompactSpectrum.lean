/-
The eigenvalues of a compact operator outside a ball are finitely many.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Eigenvalues of compact operators

A compact operator has finitely many eigenvalues outside every ball around zero.

## Main results

* `FurtherProofs.InstantonKnot.finite_setOf_hasEigenvalue`: the finiteness.
* `FurtherProofs.InstantonKnot.finite_setOf_eq_smul_of_comm`: complex eigenvalues of an operator
  on a real space with a complex structure.
-/

open Module Filter

namespace FurtherProofs.InstantonKnot

/-- **The eigenvalues of a compact operator** outside a ball around zero are finitely many. -/
theorem finite_setOf_hasEigenvalue {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) {r : ℝ}
    (hr : 0 < r) : {μ : 𝕜 | r ≤ ‖μ‖ ∧ End.HasEigenvalue (T : End 𝕜 X) μ}.Finite := by
  by_contra hinf
  set μ := Set.Infinite.natEmbedding _ hinf
  choose v hv using fun n => (μ n).2.2.exists_hasEigenvector
  have hli : LinearIndependent 𝕜 v := End.eigenvectors_linearIndependent' (T : End 𝕜 X)
    (fun n => (μ n : 𝕜)) (Subtype.val_injective.comp μ.injective) v hv
  set V : ℕ → Submodule 𝕜 X := fun n => Submodule.span 𝕜 (v '' Set.Iio n)
  have hfd (n : ℕ) : FiniteDimensional 𝕜 (V n) :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_Iio n).image v)
  have hmono : Monotone V := fun m n h =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have hTV (n : ℕ) : ∀ x ∈ V n, T x ∈ V n := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      rw [show T (v k) = (μ k : 𝕜) • v k from (hv k).apply_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hTn (n : ℕ) : ∀ x ∈ V (n + 1), T x - (μ n : 𝕜) • x ∈ V n := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      rw [show T (v k) = (μ k : 𝕜) • v k from (hv k).apply_eq_smul, ← sub_smul]
      obtain h | rfl := (Nat.lt_succ_iff.1 hk).lt_or_eq
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, h, rfl⟩)
      · rw [sub_self, zero_smul]; exact zero_mem _
    | zero => rw [map_zero, smul_zero, sub_zero]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, smul_add, add_sub_add_comm]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul, smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ c hx
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hR (n : ℕ) : ∃ x ∈ V (n + 1), ‖x‖ ≤ ‖c‖ + 1 ∧ ∀ y ∈ V n, 1 ≤ ‖x - y‖ := by
    have h1 : IsClosed ((V n).comap (V (n + 1)).subtype : Set (V (n + 1))) :=
      (V n).closed_of_finiteDimensional.preimage continuous_subtype_val
    have h2 : ∃ x : V (n + 1), x ∉ (V n).comap (V (n + 1)).subtype :=
      ⟨⟨v n, Submodule.subset_span ⟨n, n.lt_succ_self, rfl⟩⟩, fun h =>
        hli.notMem_span_image (s := Set.Iio n) (lt_irrefl n) h⟩
    obtain ⟨⟨x, hx⟩, hxn, hxy⟩ := riesz_lemma_of_norm_lt hc (lt_add_one ‖c‖) h1 h2
    exact ⟨x, hx, hxn, fun y hy => hxy ⟨y, hmono n.le_succ hy⟩ hy⟩
  choose f hfV hfn hf using hR
  obtain ⟨K, hK, hK'⟩ := hT.image_closedBall_subset_compact (‖c‖ + 1)
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => T (f n)) fun n =>
    hK' ⟨f n, mem_closedBall_zero_iff.2 (hfn n), rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hy.cauchySeq r hr
  have h1 : φ N < φ (N + 1) := hφ N.lt_succ_self
  have h2 := hN (N + 1) N.le_succ
  set n := φ (N + 1)
  set z := T (f n) - (μ n : 𝕜) • f n - T (f (φ N))
  have hz : z ∈ V n := sub_mem (hTn n _ (hfV n)) (hTV n _ (hmono h1 (hfV _)))
  have h0 : (μ n : 𝕜) ≠ 0 := norm_pos_iff.1 (hr.trans_le (μ n).2.1)
  have h3 := hf n (-(μ n : 𝕜)⁻¹ • z) (Submodule.smul_mem _ _ hz)
  have h4 : T (f n) - T (f (φ N)) = (μ n : 𝕜) • (f n - -(μ n : 𝕜)⁻¹ • z) := by
    rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ h0]
    simp only [z]
    module
  rw [dist_eq_norm, Function.comp_apply, Function.comp_apply] at h2
  change ‖T (f n) - T (f (φ N))‖ < r at h2
  rw [h4, norm_smul] at h2
  exact (((μ n).2.1.trans (le_mul_of_one_le_right (norm_nonneg _) h3)).trans_lt h2).false

/-- The same for an operator on a real space that commutes with a complex structure. -/
theorem finite_setOf_eq_smul_of_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J K : E →L[ℝ] E} (hJ : ∀ w, J (J w) = -w)
    (hn : ∀ (a b : ℝ) (w : E), ‖a • w + b • J w‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖w‖ ^ 2)
    (hK : IsCompactOperator K) (hKJ : ∀ w, K (J w) = J (K w)) (r : ℝ) :
    {z : ℂ | ‖z‖ ≤ r ∧ ∃ w ≠ 0, w = z.re • K w + z.im • J (K w)}.Finite := by
  let j : {I : End ℝ E // I * I = -1} := ⟨J.toLinearMap, LinearMap.ext hJ⟩
  let _ : Module ℂ E := Module.compHom E (Complex.lift j).toRingHom
  have hs (z : ℂ) (w : E) : z • w = z.re • w + z.im • J w := by
    change Complex.liftAux (j : End ℝ E) j.2 z w = _
    rw [Complex.liftAux_apply]
    rfl
  let _ : NormedSpace ℂ E := ⟨fun z w => by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hs, hn, mul_pow, Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]⟩
  let K' : E →L[ℂ] E :=
    ⟨{ toFun := K, map_add' := map_add K, map_smul' := fun z w => by
        rw [RingHom.id_apply, hs, hs, map_add, map_smul, map_smul, hKJ] }, K.continuous⟩
  have h0 (z : ℂ) (w : E) (hw : w ≠ 0) (h : w = z • K' w) : z ≠ 0 := fun hz =>
    hw (by rw [h, hz, zero_smul])
  refine ((finite_setOf_hasEigenvalue (T := K') hK (r := (max r 1)⁻¹) (by positivity)).preimage
    inv_injective.injOn).subset fun z hz => ?_
  obtain ⟨w, hw, h⟩ := hz.2
  replace h : w = z • K' w := h.trans (hs z _).symm
  have hz0 := h0 z w hw h
  refine ⟨?_, End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.2
    ⟨End.mem_eigenspace_iff.2 ((inv_smul_eq_iff₀ hz0).2 h).symm, hw⟩)⟩
  rw [norm_inv]
  exact inv_anti₀ (norm_pos_iff.2 hz0) (hz.1.trans (le_max_left _ _))

end FurtherProofs.InstantonKnot
