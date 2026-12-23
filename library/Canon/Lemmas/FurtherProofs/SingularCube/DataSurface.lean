/-
The surface of all changes of a cube of resolutions and that of its cube of links.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeOfData
import Canon.Lemmas.FurtherProofs.SingularCube.CubeSurface
import Canon.Lemmas.FurtherProofs.SingularCube.DataMetric
import Canon.Lemmas.FurtherProofs.SingularCube.LastChanges
import Canon.Lemmas.FurtherProofs.SingularCube.TimeCritical

/-!
# The surfaces of the data and of the cube agree

The last change in each ball of a cube of links is that from the picture `1` to the picture `0`.  So
for the cube of links of the data of a cube of resolutions the surface of the last changes is the
surface of all changes of the data.

## Main results

* `FurtherProofs.SingularCube.IsSaddleCube.mem_totalSurface_iff_of_late`: the last changes.
* `FurtherProofs.SingularCube.SaddleCube.IsCubeOfData.mem_dataSurface_iff`
-/

open Set Metric SingularInstanton InstantonFloer.CubeExample
open scoped Quaternion Manifold ContDiff

namespace FurtherProofs.SingularCube

section Late

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N m : ℕ}
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y} [NeZero m]

/-- **The last change** in each ball is that from the picture `1` to the picture `0`. -/
theorem IsSaddleCube.mem_totalSurface_iff_of_late (h : IsSaddleCube L φ) {i : Fin N} {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) (hp : (t, φ i q) ∈ lateRegion m φ) :
    (t, φ i q) ∈ totalSurface m L φ ↔ turnEquation 1 (t - eventTime i (0 : Fin m), q) = 0 := by
  have hi : φ i q ∈ φ i '' closedBall 0 1 := mem_image_of_mem _ (mem_closedBall_zero_iff.2 hq)
  have h2 : φ i q ∈ φ i '' closedBall 0 2 :=
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by linarith))
  -- the ball shows one picture
  have key {a : Fin (m + 1)} (ha : t ∈ restTimes i a) :
      (t, φ i q) ∈ totalSurface m L φ ↔ turnEquation (a : ℕ) (0, q) = 0 := by
    have hs : (t, φ i q) ∈ stillRegion φ fun _ => a := fun k hk => by
      obtain rfl : k = i := by
        by_contra hne
        exact disjoint_left.1 (h.disjoint hne)
          (image_mono (closedBall_subset_closedBall one_le_two) hk) h2
      exact ha
    rw [h.mem_totalSurface_iff hs, h.mem_iff _ i (by linarith)]
    simp [pictures]
  have hz : ((0 : Fin m) : ℕ) = 0 := Fin.val_zero m
  have hl (j : Fin m) (hj : j ≠ 0) : eventTime i j + 1 < t :=
    hp i hi j (Nat.one_le_iff_ne_zero.2 fun e => hj (Fin.ext (e.trans hz.symm)))
  rcases lt_or_ge t (eventTime i (0 : Fin m)) with h0 | h0
  · have h1 : t ∈ restTimes i (0 : Fin m).succ := fun j =>
      ⟨fun hj => hl j (by rintro rfl; exact (Fin.castSucc_lt_succ.not_ge hj).elim),
        fun hj => by rwa [nonpos_iff_eq_zero.1 (Fin.succ_le_succ_iff.1 hj)]⟩
    rw [key h1, turnEquation_of_le 1 (by linarith), Fin.val_succ, hz, zero_add, Nat.cast_one]
  rcases lt_or_ge (eventTime i (0 : Fin m) + 1) t with h1 | h1
  · have h3 : t ∈ restTimes i (0 : Fin (m + 1)) := fun j =>
      ⟨fun _ => (eq_or_ne j 0).elim (fun e => by rwa [e]) (hl j),
        fun hj => absurd hj (Fin.succ_pos j).not_ge⟩
    rw [key h3, turnEquation_of_ge 1 (by linarith)]
    simp
  · have h3 : t ∈ ball (eventTime i (0 : Fin m) + 1 / 2) (period m i / 2) := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [twenty_le_period m i]
    have h4 := h.apply_mem_totalSurface_iff
      ⟨h3, mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith : ‖q‖ < 3 / 2))⟩ (by linarith)
    rw [h4]
    simp

end Late

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}

/-- In the balls the surface of all changes of the data is the saddle from the picture `1` to the
picture `0`. -/
theorem apply_mem_dataSurface_iff (X : ResolutionCubeData P o) (τ : Fin P.numCrossings → ℝ)
    {i : P.Crossing} {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) (t : ℝ) :
    (t, toQuaternion (Knot.stereoInv (X.chart i q))) ∈ dataSurface X τ ↔
      turnEquation 1 (t - τ i, q) = 0 :=
  apply_mem_movedSurface_iff X (fun _ => Fin.zero_le _) τ (Finset.mem_univ i) one_ne_zero hq t

variable {Z : SaddleCube P.numCrossings}

/-- **The surface of all changes of the data** of a cube of resolutions is that of the last changes
of its cube of links. -/
theorem SaddleCube.IsCubeOfData.mem_dataSurface_iff (h : Z.IsCubeOfData X) {m : ℕ} [NeZero m]
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ lateRegion m Z.ball) :
    (p.1, toQuaternion p.2) ∈ dataSurface X (fun i => eventTime i (0 : Fin m)) ↔
      p ∈ totalSurface m (fun v => (Z.link v).link.carrier) Z.ball := by
  obtain ⟨t, y⟩ := p
  have hZ := Z.isSaddleCube
  by_cases hy : ∃ i, ∃ q, ‖q‖ ^ 2 ≤ 7 / 8 ∧ Z.ball i q = y
  · obtain ⟨i, q, hq, rfl⟩ := hy
    have hq1 : ‖q‖ ≤ 1 := by nlinarith [norm_nonneg q]
    rw [hZ.mem_totalSurface_iff_of_late hq1 hp, h.ball_apply i q hq]
    exact apply_mem_dataSurface_iff X _ hq1 t
  push Not at hy
  have hray {q : EuclideanSpace ℝ (Fin 3)} (hq : 7 / 8 < ‖q‖ ^ 2) (j k : ZMod 3) (s s' : ℝ) :
      turnEquation j (s, q) = 0 ↔ turnEquation k (s', q) = 0 :=
    (turnEquation_eq_zero_iff_ray j (x := (s, q)) hq.le).trans
      (turnEquation_eq_zero_iff_ray k (x := (s', q)) hq.le).symm
  -- both surfaces are the link of the vertex zero
  trans y ∈ (Z.link (raise _ 0)).link.carrier
  · have h1 : y ∈ (Z.link (raise _ 0)).link.carrier ↔
        ∃ i θ, toQuaternion y = toQuaternion ((X.ball 0).arcLink.link i θ) := by
      rw [(h.eq_arcLink 0).1, Knot.Link.mem_carrier]
      exact exists_congr fun i => exists_congr fun θ => ⟨fun e => by rw [e], fun e => Subtype.ext
        (Quaternion.linearIsometryEquivTuple.symm.injective e.symm)⟩
    rw [h1]
    by_cases hb : ∃ i, toQuaternion y ∈ pieceBall X i
    · obtain ⟨i, hi⟩ := hb
      rw [← SingularCube.mem_dataSurface_iff (X := X) (τ := fun i => eventTime i (0 : Fin m))
        (v := 0) (t := eventTime i (0 : Fin m) + 1) fun j hj => by
          obtain rfl : j = i := by
            by_contra hne
            exact disjoint_left.1 (disjoint_crossingBall X hne) hj hi
          exact ⟨fun e => absurd e zero_ne_one, fun _ => le_rfl⟩]
      obtain ⟨k, rfl, hk⟩ := mem_iUnion₂.1 hi
      obtain ⟨q, hq, e⟩ := hk
      have hq := mem_closedBall_zero_iff.1 hq
      have hq' : 7 / 8 < ‖q‖ ^ 2 := not_le.1 fun h2 => hy k q h2 ((h.ball_apply k q h2).trans
        (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective e)))
      simp only [← e]
      rw [apply_mem_dataSurface_iff X _ hq, apply_mem_dataSurface_iff X _ hq]
      exact hray hq' _ _ _ _
    · push Not at hb
      exact SingularCube.mem_dataSurface_iff fun i hi => (hb i hi).elim
  · by_cases hb : y ∈ ⋃ i, Z.ball i '' closedBall 0 1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hb
      have hq := mem_closedBall_zero_iff.1 hq
      rw [hZ.mem_totalSurface_iff_of_late hq hp, hZ.mem_iff _ i (by linarith)]
      exact hray (not_le.1 fun h2 => hy i q h2 rfl) _ _ _ _
    · have h1 : (t, y) ∈ stillRegion Z.ball (0 : Fin P.numCrossings → Fin (m + 1)) :=
        fun i hi => (hb (mem_iUnion.2 ⟨i, hi⟩)).elim
      rw [hZ.mem_totalSurface_iff h1]
      exact hZ.mem_iff_of_notMem _ _ hb

end FurtherProofs.SingularCube
