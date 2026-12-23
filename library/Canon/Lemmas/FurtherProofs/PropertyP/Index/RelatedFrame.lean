/-
Maps which carry a frame of vector fields to another.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Manifold.FrameCalculus

/-!
# Maps which carry a frame to a frame

The structure functions of two frames agree along a map which carries one to the other.  The two
manifolds may have different model spaces, as a manifold of dimension four and the product of a
line with a manifold of dimension three.

## Main results

* `FurtherProofs.PropertyP.structureFunction_eq_of_mfderiv`: the structure functions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : P) → TangentSpace J x}
  (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn J E' ∞ e' univ) {Φ : P → M} {p : P}

/-- A linear map which carries a frame to a frame preserves the coefficients. -/
theorem coeff_apply_of_map {L : TangentSpace J p →L[ℝ] TangentSpace I (Φ p)}
    (h : ∀ i, L (e' i p) = e i (Φ p)) (k : ι) (v : TangentSpace J p) :
    he.coeff k (Φ p) (L v) = he'.coeff k p v := by
  have h1 := he'.coeff_sum_eq (fun z => (show TangentSpace J z from v)) (mem_univ p)
  have h2 : L v = ∑ i, he'.coeff i p v • e i (Φ p) := by
    conv_lhs => rw [h1]
    rw [map_sum]
    simp only [map_smul, h]
  rw [h2]
  exact he.coeff_sum_smul (mem_univ (Φ p)) (fun i => he'.coeff i p v) k

include he he' in
/-- Such a map is bijective. -/
theorem bijective_of_map {L : TangentSpace J p →L[ℝ] TangentSpace I (Φ p)}
    (h : ∀ i, L (e' i p) = e i (Φ p)) : Function.Bijective L := by
  refine ⟨(injective_iff_map_eq_zero L).2 fun v hv => ?_, fun w => ?_⟩
  · refine (he'.coeff_sum_eq (fun z => (show TangentSpace J z from v)) (mem_univ p)).trans
      (Finset.sum_eq_zero fun i _ => ?_)
    have h1 := coeff_apply_of_map he he' h i v
    rw [hv, map_zero] at h1
    exact (congrArg (· • e' i p) h1.symm).trans (zero_smul ℝ _)
  · refine ⟨∑ i, he.coeff i (Φ p) w • e' i p, ?_⟩
    rw [map_sum]
    simp only [map_smul, h]
    exact (he.coeff_sum_eq (fun z => (show TangentSpace I z from w)) (mem_univ (Φ p))).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **Structure functions agree** along a map which carries one frame to another. -/
theorem structureFunction_eq_of_mfderiv (hΦ : ContMDiffAt J I ∞ Φ p)
    (h : ∀ᶠ q in 𝓝 p, ∀ i, mfderiv J I Φ q (e' i q) = e i (Φ q)) (i j k : ι) :
    structureFunction he' i j k p = structureFunction he i j k (Φ p) := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  have hinv : ∀ q, (∀ i, mfderiv J I Φ q (e' i q) = e i (Φ q)) →
      (mfderiv J I Φ q).IsInvertible := fun q hq =>
    isInvertible_mfderiv_of_bijective (bijective_of_map he he' hq)
  have hpull : ∀ m, VectorField.mpullback J I Φ (e m) =ᶠ[𝓝 p] e' m := fun m => by
    filter_upwards [h] with q hq
    rw [VectorField.mpullback_apply, ← hq m, (hinv q hq).inverse_apply_self]
  have hd : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, e m y⟩ : TangentBundle I M)) (Φ p) := fun m =>
    ((he.contMDiffAt isOpen_univ (mem_univ _) m).mdifferentiableAt (by simp))
  have : IsManifold J (minSmoothness ℝ 2) P := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h1 := VectorField.mpullback_mlieBracket (hd i) (hd j) hΦ
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [(hpull i).mlieBracket_vectorField_eq (hpull j), VectorField.mpullback_apply] at h1
  unfold structureFunction
  rw [← coeff_apply_of_map he he' h.self_of_nhds, ← h1,
    (hinv p h.self_of_nhds).self_apply_inverse]

end FurtherProofs.PropertyP
