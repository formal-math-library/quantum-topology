/-
The part of a sum along a circle with the equation of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Pinch
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeBox

/-!
# The cylindrical part of a sum along a circle

The part of the sum with the equation of the cylinder is open, its metric is the given one, and it
contains the ends.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.isOpen_cylinderPart`
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.selfDualCurvature_eq`: the equation there.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.mem_cylinderPart`: the ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace CircleSum

theorem isOpen_cylinderPart {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] {L M : Type*} [TopologicalSpace L]
    [TopologicalSpace M] {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} (S : CircleSum Y L M u ℓ) :
    IsOpen S.cylinderPart := by
  have h := S.strictMono_size.monotone (Fin.zero_le 2)
  refine S.outer.isOpen_image_of_subset_source
    (S.isTube.isCompact_tubeBox _).isClosed.isOpen_compl ?_
  rw [S.source_outer]
  exact compl_subset_compl.2 fun q hq => ⟨hq.1.trans h, hq.2.imp fun p hp => ⟨hp.1.trans h, hp.2⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {N : SliceDatum (𝓡 3)} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}
  {S : CircleSum N.Slice L M u ℓ} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {x : M}

/-- On the side of the cylinder the metrics agree. -/
theorem IsSplit.selfDualCurvature_eq (h : S.IsSplit W G Q F' Q') {A : M → FormSpace}
    (hA : F.IsConnection A) (hx : x ∈ S.cylinderPart) (m : Fin 3) :
    (F.stretch G).selfDualCurvature (G.components A) m x = F.selfDualCurvature A m x := by
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [QuaternionBundle.selfDualCurvature, PropertyP.selfDual,
    F.curvature_stretch G (hA.1.isSmoothAt _), h.metric_eq_one hq, PropertyP.rotated_one]

/-- The ends lie on the side of the cylinder. -/
theorem IsSplit.mem_cylinderPart (h : S.IsSplit W G Q F' Q') (hx : 0 < W.time x) :
    x ∈ S.cylinderPart := by
  obtain ⟨a, ha, h1, h2⟩ := h.exists_endAt_eq
  have h0 : 0 < a := (S.size_pos.trans_le (S.strictMono_size.monotone (Fin.zero_le 2))).trans ha
  have hq {t : ℝ} (ht : a < |t|) (y : N.Slice) : S.outer (t, y) ∈ S.cylinderPart :=
    mem_image_of_mem _ fun h => (ha.trans ht).not_ge h.1
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  rcases k with k | k <;> obtain rfl := Fin.eq_zero k
  · have ht : t < 0 := by simpa using ((W.endAt (.inl 0)).mem_source_map _).1 hp
    refine (h1 t ht y).symm ▸ hq ?_ y
    rw [abs_of_neg (by linarith)]
    linarith
  · have ht : 0 < t := by simpa using ((W.endAt (.inr 0)).mem_source_map _).1 hp
    refine (h2 t ht y).symm ▸ hq ?_ y
    rw [abs_of_pos (by linarith)]
    linarith

end CircleSum

end FurtherProofs.InstantonKnot
