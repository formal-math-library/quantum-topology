/-
Isomorphisms of bundles by smooth frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Continuation

/-!
# Isomorphisms of bundles by smooth frames

Smooth isometries between the fibres and a fixed space with an inner product are smooth frames of a
bundle.  Two such frames and a smooth family of isometries give an isomorphism of two bundles over a
partial diffeomorphism.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isCovered_of_frames`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V}

/-- **Isomorphisms by frames.** -/
theorem isCovered_of_frames {P K : N → V ≃ₗᵢ[ℝ] V} {Q : M → V ≃ₗᵢ[ℝ] V}
    (hj : ContMDiffOn I' I ∞ j j.source)
    (hP : ∀ q, ∀ x ∈ j.source, F'.IsSmoothAt (fun y => P y q) x)
    (hQ : ∀ q, ∀ x ∈ j.source, F.IsSmoothAt (fun y => Q y q) (j x))
    (hK : ∀ q, ∀ x ∈ j.source, ContMDiffAt I' 𝓘(ℝ, V) ∞ (fun y => K y q) x) :
    F'.IsCovered F j fun y => (P y).symm.trans ((K y).trans (Q (j y))) := by
  refine isCovered_of_forall fun φ x hx hφ => ?_
  set b := stdOrthonormalBasis ℝ V
  have h1 (y : N) : ((P y).symm.trans ((K y).trans (Q (j y)))).symm (φ (j y)) =
      ∑ a, (∑ c, ⟪K y (b a), b c⟫ * ⟪Q (j y) (b c), φ (j y)⟫) • P y (b a) := by
    obtain ⟨w, hw⟩ := (Q (j y)).surjective (φ (j y))
    obtain ⟨v, rfl⟩ := (K y).surjective w
    simp only [← hw, LinearIsometryEquiv.inner_map_map, b.sum_inner_mul_inner]
    conv_lhs => rw [← b.sum_repr v]
    simp [b.repr_apply_apply]
  simp only [h1]
  refine isSmoothAt_sum _ fun a _ => IsSmoothAt.smul (contMDiffAt_finsetSum fun c _ => ?_)
    (hP _ x hx)
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => ⟪Q z (b c), φ z⟫) (j x) :=
    isSmoothAt_trivial.1 (F.isParallelPairing_inner.isSmoothAt (hQ _ x hx) hφ)
  have h3 : ContMDiffAt I' 𝓘(ℝ) ∞ (fun y => ⟪K y (b a), b c⟫) x :=
    (contDiffAt_id.inner ℝ contDiffAt_const).comp_contMDiffAt (hK (b a) x hx)
  exact h3.mul (h2.comp x (hj.contMDiffAt (j.open_source.mem_nhds hx)))

end FurtherProofs.InstantonKnot.MetricBundle
