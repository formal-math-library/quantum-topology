/-
Identifications of the fibres of a bundle which are given on one set of a cover.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PreferredFrame

/-!
# Bundles with one set of a cover first

On the preferred set of a cover the fibres of a bundle of quaternion algebras are identified as in
the frame which belongs to this set.

## Main definitions

* `FurtherProofs.InstantonKnot.FrameCover.refine`: the same frames on smaller sets.
* `FurtherProofs.InstantonKnot.BundleCover.preferred`: the bundle.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {C : FrameCover I M n}

/-- The same frames on smaller sets. -/
def FrameCover.refine (C : FrameCover I M n) {ι : Type} [Countable ι] {s : ι → Set M}
    (hs : ∀ a, IsOpen (s a)) (h : ∀ x, ∃ a, x ∈ s a) : FrameCover I M n where
  Index := C.Index × ι
  countable_index := have := C.countable_index; inferInstance
  source k := C.source k.1 ∩ s k.2
  isOpen_source k := (C.isOpen_source k.1).inter (hs k.2)
  exists_mem_source x :=
    let ⟨k, hk⟩ := C.exists_mem_source x
    let ⟨a, ha⟩ := h x
    ⟨(k, a), hk, ha⟩
  frame k := C.frame k.1
  isLocalFrameOn k := (C.isLocalFrameOn k.1).mono inter_subset_left
  exists_turn k l x hk hl := C.exists_turn k.1 l.1 x hk.1 hl.1

namespace BundleCover

variable (B : BundleCover C ℍ[ℝ])
  (hmul : ∀ k l x p q, B.change k l x (p * q) = B.change k l x p * B.change k l x q)
  (hder : ∀ k x v p q,
    B.potential k x v (p * q) = B.potential k x v p * q + p * B.potential k x v q)

/-- The bundle of quaternion algebras: on the set `k` its fibres are identified as in the frame on
this set. -/
def preferred (k : C.Index) : QuaternionBundle (C.preferred k) :=
  (B.toQuaternionBundle hmul hder).regauge (C.turn_mem k) (C.toMetricFrame.measurable_turn k)
    (B.turn k) (fun l p => by
      borelize M ℍ[ℝ]
      exact (B.toMetricBundle.stronglyMeasurable_turn l
        (B.toMetricBundle.stronglyMeasurable_turn_symm k stronglyMeasurable_const)).measurable)
    fun x p q => (B.toQuaternionBundle hmul hder).turn_mul k x p q

variable {hmul hder} {k l : C.Index} {x : M}

theorem preferred_turn_self (p : ℍ[ℝ]) : (B.preferred hmul hder k).turn k x p = p :=
  (B.turn k x).apply_symm_apply p

theorem preferred_turn (hk : x ∈ C.source k) (hl : x ∈ C.source l) (p : ℍ[ℝ]) :
    (B.preferred hmul hder k).turn l x p = B.change l k x p := B.turn_symm_turn hl hk p

theorem preferred_form (hk : x ∈ C.source k) (i : Fin n) :
    (B.preferred hmul hder k).form l i x = B.potential l x (C.frame k i x) := by
  rw [C.frame_eq_sum hk, map_sum]
  simp only [map_smul]
  rfl

end BundleCover

end FurtherProofs.InstantonKnot
