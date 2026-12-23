/-
The diffeomorphisms of the data of a cube keep the parts between the last links.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.DataMaps
import Canon.Lemmas.FurtherProofs.SingularCube.LastLinks

/-!
# The data of a cube and the parts between the last links

A diffeomorphism carries the surface of all changes of a cube of links to that of the data of a cube
of resolutions.  It keeps the balls, and in a ball it keeps the times at which nothing changes and
the duration of the last change.  So it keeps the part between two of the last links.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.between`: the part between two links.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.fst_apply_eq`,
  `FurtherProofs.SingularCube.SaddleCube.IsDataMap.fst_apply_mem_Icc`: the times in a ball.
* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.apply_mem_between`: **the part between two
  links is kept**.
-/

open scoped Manifold ContDiff
open Set Manifold Metric SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A homeomorphism of a cylinder which keeps a part of its base, and over it the times in a short
interval before the time `e` and all times after `e + 1`, keeps the times in between, too. -/
private theorem fst_apply_mem_Icc {Y : Type*} [TopologicalSpace Y] {Φ : (ℝ × Y) ≃ₜ (ℝ × Y)}
    {B : Set Y} {b e : ℝ} (hbe : b < e) (hB : ∀ p : ℝ × Y, p.2 ∈ B → (Φ p).2 ∈ B)
    (h : ∀ p : ℝ × Y, p.2 ∈ B → b < p.1 ∧ p.1 < e ∨ e + 1 < p.1 → (Φ p).1 = p.1)
    (h' : ∀ p : ℝ × Y, p.2 ∈ B → b < p.1 ∧ p.1 < e ∨ e + 1 < p.1 → (Φ.symm p).1 = p.1)
    {p : ℝ × Y} (hp : p.2 ∈ B) (hpe : p.1 ∈ Icc e (e + 1)) : (Φ p).1 ∈ Icc e (e + 1) := by
  have h1 {t : ℝ} (ht : t ∈ Icc e (e + 1)) :
      ¬(b < (Φ (t, p.2)).1 ∧ (Φ (t, p.2)).1 < e ∨ e + 1 < (Φ (t, p.2)).1) := fun hJ => by
    have h2 := h' _ (hB (t, p.2) hp) hJ
    rw [Φ.symm_apply_apply] at h2
    rw [← h2] at hJ
    rcases hJ with hJ | hJ
    exacts [hJ.2.not_ge ht.1, hJ.not_ge ht.2]
  have hg : Continuous fun t => (Φ (t, p.2)).1 := by fun_prop
  have h2 : (Φ (e, p.2)).1 = e := by
    have h3 : IsClosed {t : ℝ | (Φ (t, p.2)).1 = t} := isClosed_eq hg continuous_id
    have h4 : Ioo b e ⊆ {t : ℝ | (Φ (t, p.2)).1 = t} := fun t ht => h (t, p.2) hp (.inl ht)
    have h5 := h3.closure_subset_iff.2 h4
    rw [closure_Ioo hbe.ne] at h5
    exact h5 ⟨hbe.le, le_rfl⟩
  refine ⟨le_of_not_gt fun h3 => ?_, le_of_not_gt fun h3 => h1 hpe (.inr h3)⟩
  have h4 : (Φ p).1 ≤ b := le_of_not_gt fun h4 => h1 hpe (.inl ⟨h4, h3⟩)
  obtain ⟨t, ht, h5⟩ := intermediate_value_Icc' hpe.1 hg.continuousOn
    (show (b + e) / 2 ∈ Icc (Φ (p.1, p.2)).1 (Φ (e, p.2)).1 from
      ⟨by show (Φ p).1 ≤ _; linarith, by rw [h2]; linarith⟩)
  exact h1 ⟨ht.1, ht.2.trans hpe.2⟩ (.inl ⟨by simp only at h5; linarith,
    by simp only at h5; linarith⟩)

section Between

variable {N : ℕ} {Z : SaddleCube N} (R : Z.Realization 5) {r : ℝ} {v u : Fin N → Fin 6} {i : Fin N}
  {p : ℝ × S3}

/-- The part between the walls of two links. -/
def SaddleCube.Realization.between (r : ℝ) (v u : Fin N → Fin 6) : Set (ℝ × S3) :=
  {p | -R.place r v p < r + 3 ∧ R.place r u p < r + 3}

variable (hr : 0 ≤ r) (hp : p.2 ∈ Z.ball i '' closedBall 0 1)
include hp

/-- Over a ball the part between two links consists of all points of an interval of times. -/
private theorem mem_between_iff : p ∈ R.between r v u ↔
    -(4 * (r + 4) * (p.1 - innerLevel v i)) < r + 3 ∧
      4 * (r + 4) * (p.1 - innerLevel u i) < r + 3 := by
  have h1 (w : Fin N → Fin 6) : R.place r w p = 4 * (r + 4) * (p.1 - innerLevel w i) := by
    rw [SaddleCube.Realization.place, (R.eventually_graph_eq_innerLevel w i).self_of_nhdsSet p.2 hp]
  rw [SaddleCube.Realization.between, mem_ofPred_eq, h1, h1]

include hr

/-- The last change in a ball happens between two links which differ there. -/
theorem SaddleCube.Realization.mem_between (hv : (0 : Fin 5).succ ≤ v i)
    (hu : u i ≤ (0 : Fin 5).castSucc)
    (hpe : p.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
    p ∈ R.between r v u := by
  have h1 := innerLevel_add_nine_le hv
  have h2 := eventTime_add_ten_le hu
  rw [mem_between_iff R hp]
  constructor <;> nlinarith [hpe.1, hpe.2]

variable {R} (h : p ∈ R.between r v u)
include h

/-- The times of the points between two links over a ball. -/
private theorem fst_mem_of_mem_between :
    innerLevel v i - 1 / 4 < p.1 ∧ p.1 < innerLevel u i + 1 / 4 := by
  obtain ⟨h1, h2⟩ := (mem_between_iff R hp).1 h
  constructor <;> by_contra h3 <;> nlinarith

/-- Two links differ in a ball if its last change happens between them. -/
theorem SaddleCube.Realization.le_and_le_of_mem_between
    (hpe : p.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
    (0 : Fin 5).succ ≤ v i ∧ u i ≤ (0 : Fin 5).castSucc := by
  obtain ⟨h1, h2⟩ := fst_mem_of_mem_between hr hp h
  refine ⟨Fin.castSucc_lt_iff_succ_le.1 (lt_of_not_ge fun h3 => ?_),
    Fin.le_castSucc_iff.2 (lt_of_not_ge fun h3 => ?_)⟩
  · linarith [eventTime_add_ten_le h3, hpe.2]
  · linarith [innerLevel_add_nine_le h3, hpe.1]

/-- After one of the last links all changes but the last one are over. -/
theorem SaddleCube.Realization.lt_of_mem_between (hv : v ∈ lastLinks N 5) (j : Fin 5)
    (hj : 1 ≤ (j : ℕ)) : eventTime i j + 1 < p.1 := by
  have h1 : v i ≤ j.castSucc := Fin.le_def.2 ((hv i).trans hj)
  linarith [eventTime_add_ten_le h1, (fst_mem_of_mem_between hr hp h).1]

end Between

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings}
  {X : ResolutionCubeData P o} {Q : SaddleEquations}
  {E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A ball stands still before and after its last change. -/
private theorem mem_stillRegion_of_mem_ball {i : P.Crossing} {p : ℝ × S3}
    (hp : p.2 ∈ Z.ball i '' closedBall 0 1)
    (hl : ∀ j : Fin 5, 1 ≤ (j : ℕ) → eventTime i j + 1 < p.1) {w : P.Crossing → Fin 2}
    (hw : w i = 1 ∧ p.1 < eventTime i (0 : Fin 5) ∨ w i = 0 ∧ eventTime i (0 : Fin 5) + 1 < p.1) :
    p ∈ stillRegion Z.ball (embed (raise _ w)) := fun k hk => by
  obtain rfl : k = i := by
    by_contra hne
    exact disjoint_left.1 (Z.isSaddleCube.disjoint hne)
      (image_mono (closedBall_subset_closedBall one_le_two) hk)
      (image_mono (closedBall_subset_closedBall one_le_two) hp)
  have h0 : ((embed (raise _ w) k : Fin 6) : ℕ) = w k := rfl
  refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  · rw [Fin.le_def, h0, Fin.val_castSucc] at hj
    rcases hw with ⟨hw, -⟩ | ⟨hw, hw'⟩
    · exact hl j (by simpa [hw] using hj)
    · rcases Nat.eq_zero_or_pos j with h1 | h1
      exacts [(Fin.ext h1 : j = 0) ▸ hw', hl j h1]
  · rw [Fin.le_def, h0, Fin.val_succ] at hj
    rcases hw with ⟨hw, hw'⟩ | ⟨hw, -⟩
    · exact (Fin.ext (by simpa [hw] using hj) : j = 0) ▸ hw'
    · simp [hw] at hj

namespace SaddleCube.IsDataMap

variable (h : Z.IsDataMap X E Ψ χ) {i : P.Crossing} {p : ℝ × S3}
  (hp : p.2 ∈ Z.ball i '' closedBall 0 1)
include h hp

/-- **In a ball** the diffeomorphism keeps the times at which nothing changes, -/
theorem fst_apply_eq (hl : ∀ j : Fin 5, 1 ≤ (j : ℕ) → eventTime i j + 1 < p.1)
    (hpe : p.1 ∉ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
    (Ψ p).1 = p.1 ∧ (Ψ.symm p).1 = p.1 := by
  obtain ⟨w, hw⟩ : ∃ w : P.Crossing → Fin 2, w i = 1 ∧ p.1 < eventTime i (0 : Fin 5) ∨
      w i = 0 ∧ eventTime i (0 : Fin 5) + 1 < p.1 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hpe
    exact hpe.elim (fun h => ⟨1, .inl ⟨rfl, h⟩⟩) fun h => ⟨0, .inr ⟨rfl, h⟩⟩
  refine ⟨by rw [h.apply_of_mem_stillRegion w (mem_stillRegion_of_mem_ball hp hl hw)], ?_⟩
  have h1 : (p.1, (χ w).symm p.2) ∈ stillRegion Z.ball (embed (raise _ w)) :=
    mem_stillRegion_of_mem_ball (p := (p.1, (χ w).symm p.2)) (i := i)
      ((h.apply_mem_iff w ((χ w).symm p.2) i).1 (by rwa [(χ w).apply_symm_apply])) hl hw
  have h2 : Ψ (p.1, (χ w).symm p.2) = p := (h.apply_of_mem_stillRegion w h1).trans (by simp)
  rw [← h2, Ψ.symm_apply_apply, h2]

/-- and the duration of the last change. -/
theorem fst_apply_mem_Icc
    (hpe : p.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
    (Ψ p).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1) ∧
      (Ψ.symm p).1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1) := by
  have h0 := twenty_le_period 5 i
  have h1 (j : Fin 5) (hj : 1 ≤ (j : ℕ)) : eventTime i j ≤ eventTime i (0 : Fin 5) - 20 := by
    have h2 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [eventTime, eventTime, Fin.val_zero, Nat.cast_zero]
    nlinarith
  have h2 {q : ℝ × S3} (hq : q.2 ∈ Z.ball i '' closedBall 0 1)
      (hqe : eventTime i (0 : Fin 5) - 19 < q.1 ∧ q.1 < eventTime i (0 : Fin 5) ∨
        eventTime i (0 : Fin 5) + 1 < q.1) : (Ψ q).1 = q.1 ∧ (Ψ.symm q).1 = q.1 :=
    h.fst_apply_eq hq (fun j hj => by rcases hqe with hqe | hqe <;> linarith [h1 j hj])
      fun h3 => by rcases hqe with hqe | hqe <;> linarith [h3.1, h3.2]
  have h3 (q : ℝ × S3) (hq : q.2 ∈ Z.ball i '' closedBall 0 1) :
      (Ψ.symm q).2 ∈ Z.ball i '' closedBall 0 1 :=
    (h.mem_ball_iff _ i).1 (by rwa [Ψ.apply_symm_apply])
  have h4 : eventTime i (0 : Fin 5) - 19 < eventTime i (0 : Fin 5) := by linarith
  exact ⟨SingularCube.fst_apply_mem_Icc (Φ := Ψ.toHomeomorph) h4 (fun q => (h.mem_ball_iff q i).2)
      (fun q hq hqe => (h2 hq hqe).1) (fun q hq hqe => (h2 hq hqe).2) hp hpe,
    SingularCube.fst_apply_mem_Icc (Φ := Ψ.toHomeomorph.symm) h4 h3
      (fun q hq hqe => (h2 hq hqe).2) (fun q hq hqe => (h2 hq hqe).1) hp hpe⟩

omit hp in
/-- **The part between two links** is kept. -/
theorem apply_mem_between {R : Z.Realization 5} {r : ℝ} (hr : 0 ≤ r)
    {v u : Fin P.numCrossings → Fin 6} (hv : v ∈ lastLinks P.numCrossings 5)
    (hp : p ∈ R.between r v u) : Ψ p ∈ R.between r v u ∧ Ψ.symm p ∈ R.between r v u := by
  by_cases hb : ∃ i, p.2 ∈ Z.ball i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := hb
    have h1 : (Ψ.symm p).2 ∈ Z.ball i '' closedBall 0 1 :=
      (h.mem_ball_iff _ i).1 (by rwa [Ψ.apply_symm_apply])
    have key {p' : ℝ × S3} (hi' : p'.2 ∈ Z.ball i '' closedBall 0 1) (h2 : p'.1 = p.1 ∨
        p.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1) ∧
          p'.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)) :
        p' ∈ R.between r v u := by
      rcases h2 with h2 | ⟨h2, h3⟩
      · rwa [mem_between_iff R hi', h2, ← mem_between_iff R hi]
      · obtain ⟨hv, hu⟩ := Realization.le_and_le_of_mem_between hr hi hp h2
        exact R.mem_between hr hi' hv hu h3
    by_cases hpe : p.1 ∈ Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1)
    · obtain ⟨h2, h3⟩ := h.fst_apply_mem_Icc hi hpe
      exact ⟨key ((h.mem_ball_iff p i).2 hi) (.inr ⟨hpe, h2⟩), key h1 (.inr ⟨hpe, h3⟩)⟩
    · obtain ⟨h2, h3⟩ := h.fst_apply_eq hi (Realization.lt_of_mem_between hr hi hp hv) hpe
      exact ⟨key ((h.mem_ball_iff p i).2 hi) (.inl h2), key h1 (.inl h3)⟩
  · have h1 : Ψ p = p := h.apply_eq fun h1 => hb (mem_iUnion.1 h1)
    have h2 : Ψ.symm p = p := by rw [← h1, Ψ.symm_apply_apply, h1]
    exact ⟨h1.symm ▸ hp, h2.symm ▸ hp⟩

end SaddleCube.IsDataMap

end FurtherProofs.SingularCube
