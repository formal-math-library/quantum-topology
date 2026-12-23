/-
Orthonormal frames of a Riemannian metric, one of which is given over an open set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfGram

/-!
# Orthonormal frames with a given one

A Riemannian metric on an oriented manifold has orthonormal frames on the sets of an open cover.  A
positive orthonormal frame over an open set may be one of them.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_frameCover`.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **Orthonormal frames** of the metric with the scalar products `B` on a manifold with the
orientation of `T`.  One of them is the frame `e` over the set `U`. -/
theorem MetricFrame.exists_frameCover (T : MetricFrame I M n)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ}
    (hsymm : ∀ x X Y, B x X Y = B x Y X) (hpos : ∀ x X, X ≠ 0 → 0 < B x X X)
    (hB : ∀ (X : Fin n → (x : M) → TangentSpace I x) (x : M),
      (∀ i, ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x) →
        ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => B x (X i x) (X j x)) x)
    {U : Set M} (hU : IsOpen U) {e : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e U) (hdet : ∀ x ∈ U, ∃ A : Matrix (Fin n) (Fin n) ℝ, 0 < A.det ∧
      ∀ i, e i x = ∑ j, A i j • T.frame j x)
    (horth : ∀ x ∈ U, ∀ i j, B x (e i x) (e j x) = (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    ∃ (C : FrameCover I M n) (k : C.Index), C.source k = U ∧ ∀ x ∈ U, ∀ i,
      C.frame k i x = e i x := by
  let source : Option T.Index → Set M := fun k => k.elim U T.source
  let frame : Option T.Index → Fin n → (x : M) → TangentSpace I x :=
    fun k => k.elim e fun k i x => ∑ j, T.turn k x i j • T.frame j x
  have h1 (k) {x} (hk : x ∈ source k) : ∃ A : Matrix (Fin n) (Fin n) ℝ, 0 < A.det ∧
      ∀ i, frame k i x = ∑ j, A i j • T.frame j x := by
    rcases k with _ | k
    · exact hdet x hk
    · exact ⟨T.turn k x, by simp [(Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2],
        fun i => rfl⟩
  let C : PositiveCover I M n :=
    { Index := Option T.Index
      countable_index := have := T.countable_index; inferInstance
      source := source
      isOpen_source := fun k => k.rec hU T.isOpen_source
      exists_mem_source := fun x => ⟨some (T.index x), T.mem_source_index x⟩
      frame := frame
      isLocalFrameOn := fun k => k.rec he T.isLocalFrameOn
      exists_change := fun k l x hk hl => by
        obtain ⟨A, hA, h2⟩ := h1 k hk
        obtain ⟨D, hD, h3⟩ := h1 l hl
        refine ⟨A * D⁻¹, ?_, fun i => ?_⟩
        · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
          positivity
        · simp only [h3]
          rw [← sum_mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD.ne'.isUnit, mul_one,
            h2] }
  refine ⟨C.toFrameCover (PositiveCover.ofScalar B hsymm hpos fun k i j x hx => ?_), none, rfl,
    fun x hx i => PositiveCover.toFrameCover_frame_eq (C := C) (k := none) _ hx ?_ i⟩
  · exact (hB (C.frame k) x (fun i => (C.isLocalFrameOn k).contMDiffAt (C.isOpen_source k) hx i) i
      j).contMDiffWithinAt
  · refine Matrix.inv_eq_left_inv ?_
    rw [one_mul]
    exact Matrix.ext fun i j => horth x hx i j

end FurtherProofs.InstantonKnot
