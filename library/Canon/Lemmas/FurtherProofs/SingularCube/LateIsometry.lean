/-
The last changes of a cube are isometric to the orbifolds of pairs of vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.SingularCube.HasMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.PairMetric
import Canon.Lemmas.FurtherProofs.SingularCube.PairOrbifold

/-!
# The last changes and the orbifolds of pairs of vertices

Let the orbifold of all changes of a cube of links have the metrics of the data of a cube of
resolutions.  Near each point its last changes, and the cylinders over the links of the vertices,
are isometric to the orbifold of a pair of vertices, after translations of the time.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isIsometry_late`: the last
  changes.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isIsometry_still`: the
  cylinders.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Metric SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (translate)

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The orbifold of all changes of the data. -/
private theorem exists_isCobordism_data (X : ResolutionCubeData P o) [Nonempty P.Crossing]
    (τ : P.Crossing → ℝ) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T) (W : ℝ → Set ℍ[ℝ]) (A : PairPath) (B : Gram4),
      IsStructureOf D (dataSurface X τ) (dataMetric X τ) ∧
      IsCobordism W (dataMetric X τ) A B F
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      ∀ {t x}, x ∈ W t → (t, x) ∉ dataSurface X τ := by
  have h : (0 : P.Crossing → Fin 2) < 1 :=
    Pi.lt_def.2 ⟨fun _ => Fin.zero_le _, Classical.arbitrary _, Fin.zero_lt_one⟩
  have h1 : differing (1 : P.Crossing → Fin 2) 0 = Finset.univ := by simp [differing]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsPartition (pieceBall X) (differing (1 : P.Crossing → Fin 2) 0) ψ :=
    exists_isPartition (differing_nonempty h) (fun i _ => isClosed_crossingBall X i)
      (pairwiseDisjoint_pieceBall X _)
  obtain ⟨D, T, F, hD, hF⟩ := exists_isCobordism_pair X h hψ τ
  have h2 : movedSurface (pieceBall X) (differing 1 0) (pairSurface X h) τ = dataSurface X τ := by
    rw [h1]
    rfl
  have h3 : pairMetrics X h τ = dataMetric X τ := by
    rw [pairMetrics, h1]
    rfl
  rw [h2, h3] at hD
  rw [h3] at hF
  refine ⟨D, T, F, _, _, _, hD, hF, fun {t x} hx => ?_⟩
  rw [← h2]
  exact hx.2.1

namespace SaddleCube.Realization.HasMetrics

variable (h : R.HasMetrics X Ψ χ) {q : ℝ × S3} (hq : q ∈ lateRegion 5 Z.ball)
  {v u w : P.Crossing → Fin 2} (huv : u < v) {τ : P.Crossing → ℝ} {a : ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {A : PairPath} {B : Gram4}
  (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
    (pairMetrics X huv τ))
  (hF : IsCobordism W (pairMetrics X huv τ) A B F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
include h hq hD hF

/-- **The last changes** are isometric to the orbifold of a pair of vertices near a point, if in
each ball both are at the same time of the change, or both show the picture of `w`. -/
theorem exists_isIsometry_late (H : ∀ i, (Ψ q).2 ∈ Z.ball i '' closedBall 0 1 →
      v i ≠ u i ∧ a = τ i - eventTime i (0 : Fin 5) ∨
      ((w i = 1 → (Ψ q).1 ≤ eventTime i (0 : Fin 5)) ∧
        (w i = 0 → eventTime i (0 : Fin 5) + 1 ≤ (Ψ q).1)) ∧ (v i = u i → w i = v i) ∧
        (v i ≠ u i → (w i = 1 → a + (Ψ q).1 ≤ τ i) ∧ (w i = 0 → τ i + 1 ≤ a + (Ψ q).1))) :
    ∃ j : OpenPartialHomeomorph (ConeManifold (R.equations.surface Z.isSaddleCube 5))
        (ConeManifold D), q ∈ j.source ∧ (∀ y, j y = (a + (Ψ y).1, (Ψ y).2)) ∧
      R.frame.IsIsometry T j := by
  obtain ⟨i, -⟩ := (Pi.lt_def.1 huv).2
  have : Nonempty P.Crossing := ⟨i⟩
  obtain ⟨D₀, T₀, F₀, W₀, A₀, B₀, hD₀, hF₀, hW₀⟩ :=
    exists_isCobordism_data X fun i => eventTime i (0 : Fin 5)
  obtain ⟨O, hqO, hO⟩ := exists_isMovedOn_pair X huv (w := w) (s := a + (Ψ q).1) (t := (Ψ q).1)
    (x₀ := toQuaternion (Ψ q).2) (τ := τ) (τ₀ := fun i => eventTime i (0 : Fin 5)) fun i hi =>
      (H i (image_mono ball_subset_closedBall (h.isCubeOfData.mem_ball hi))).imp_left
        fun h1 => ⟨h1.1, by linarith [h1.2]⟩
  rw [add_sub_cancel_right] at hO
  obtain ⟨j, hjs, hj, hjT⟩ := hD₀.exists_isIsometry hD hO hF₀ hF hW₀
  have h1 := h.isIsometry hD₀ hF₀ (isOpen_lateRegion Z.isSaddleCube) subset_rfl
  refine ⟨_, ?_, fun y => hj _, h1.trans hjT⟩
  refine ⟨⟨mem_univ _, hq⟩, ?_⟩
  rw [hjs]
  exact hqO

/-- **The cylinders** over the links of the vertices are isometric to the orbifold of a pair of
vertices near a point at which it shows the link. -/
theorem exists_isIsometry_still (hw : q ∈ stillRegion Z.ball (embed (raise _ w))) {t : ℝ}
    (H : ∀ i, q.2 ∈ Z.ball i '' closedBall 0 1 → (v i = u i → w i = v i) ∧
      (v i ≠ u i → (w i = 1 → t + a ≤ τ i) ∧ (w i = 0 → τ i + 1 ≤ t + a))) :
    ∃ j : OpenPartialHomeomorph (ℝ × (R.slice (pictures (embed (raise _ w)))).Space)
        (ConeManifold D), (t, (R.homeo _).symm q.2) ∈ j.source ∧
      (∀ y ∈ j.source, j y = (y.1 + a, χ w (R.homeo _ y.2))) ∧
        (R.slice (pictures (embed (raise _ w)))).frame.cylinder.IsIsometry T j := by
  have h1 := h.apply_of_mem_stillRegion w hw
  have h2 := h.exists_isIsometry_late hq huv (w := w) (a := t + a - q.1) hD hF fun i hi => .inr ?_
  · obtain ⟨j, hqj, hj, hjT⟩ := h2
    let c := (translate (R.slice (pictures (embed (raise _ w)))).Space (q.1 - t)).trans
      (((R.equations.surface Z.isSaddleCube 5).part ((Homeomorph.refl ℝ).prodCongr (R.homeo _))
        (isOpen_stillRegion Z.isSaddleCube (embed (raise _ w)))).trans j)
    have h2 (y : ℝ × (R.slice (pictures (embed (raise _ w)))).Space) : y ∈ c.source ↔
        (y.1 + (q.1 - t), R.homeo _ y.2) ∈ stillRegion Z.ball (embed (raise _ w)) ∧
          (y.1 + (q.1 - t), R.homeo _ y.2) ∈ j.source :=
      ⟨fun h3 => ⟨h3.2.1.2, h3.2.2⟩, fun h3 => ⟨mem_univ _, ⟨mem_univ _, h3.1⟩, h3.2⟩⟩
    refine ⟨c, (h2 _).2 ?_, fun y hy => ?_,
      ((R.slice _).frame.isIdentification_translate (q.1 - t)).isIsometry.trans
        ((R.isStill _).toIsIdentification.isIsometry.trans hjT)⟩
    · rw [Homeomorph.apply_symm_apply, add_sub_cancel]
      exact ⟨hw, hqj⟩
    · refine (hj (y.1 + (q.1 - t), R.homeo _ y.2)).trans ?_
      rw [h.apply_of_mem_stillRegion w ((h2 y).1 hy).1]
      refine Prod.ext ?_ rfl
      ring
  · rw [h1]
    have hi' := (h.mem_ball_iff _ i).1 hi
    have h3 := hw i hi' 0
    have h4 : ((embed (raise _ w) i : Fin 6) : ℕ) = w i := rfl
    refine ⟨⟨fun hw => (h3.2 (Fin.le_def.2 (by rw [h4, hw]; exact le_rfl))).le,
      fun hw => (h3.1 (Fin.le_def.2 (by rw [h4, hw]; exact le_rfl))).le⟩, ?_⟩
    rw [sub_add_cancel]
    exact H i hi'

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
