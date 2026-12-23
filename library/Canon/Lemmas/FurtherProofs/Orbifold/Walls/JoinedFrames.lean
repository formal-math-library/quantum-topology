/-
The frames of the metric of a wall, for joined families.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Corners

/-!
# Joined families in the frames of a wall

A wall inside of a part between walls is a neck for another metric.  The metrics of families which
are joined there are straight in the frames of this metric, and on the way to it.

## Main result

* `FurtherProofs.Orbifold.WallPart.Neck.Joins.isStraight`
-/

open scoped Manifold
open Set Manifold
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold.WallPart.Neck

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r t : ℝ} {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {K : SliceDatum (𝓡 3)}
  {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ}
  {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ} {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂}
  {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂} {S : Slab r} {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] {P : Family X.bundle Λ} {l : Λ} {P' : Family Y.bundle Λ'} {l' : Λ'}
  {P'' : Family Z.bundle Λ''} {l'' : Λ''}

/-- Near the wall the metric of joined families only makes the neck longer. -/
private theorem Joins.metric_eq (h : n.Joins S t P l P' l' P'' l'')
    (h' : ∀ x : Y.part, (∃ k, (x : M) ∈ (w₁ k).core) → (P'.metric l').toFun x = 1)
    (h'' : ∀ x : Z.part, (∃ k, (x : M) ∈ (w₂ k).core) → (P''.metric l'').toFun x = 1) {x : X.part}
    (hx : (x : M) ∈ u.core) :
    (P.metric l).toFun x = (n.neck.longer S t).toFun x * n.metric.toFun x := by
  obtain ⟨q, ⟨d, -, hd, h2, h3⟩, h1, -⟩ := h
  suffices h4 : (q.metric ()).toFun x = 1 by
    have h5 : (P.metric l).toFun x * (n.metric.toFun x)⁻¹ =
        (n.neck.longer S t).toFun x * (q.metric ()).toFun x := congrArg (fun G => G.toFun x) h1
    rw [h4, mul_one] at h5
    rw [← h5, Matrix.nonsing_inv_mul_cancel_right _ _ (n.metric.det_pos x).ne'.isUnit]
  rcases le_total (n.neck.time x) 0 with h4 | h4
  · obtain ⟨h5, h6⟩ := n.neck.apply_left_symm (h4.trans_lt n.neck.pos)
    have h7 := n.coe_left _ (n.neck.left.map_target h5)
    rw [n.neck.left.right_inv h5] at h7
    rw [← n.neck.left.right_inv h5, h2.metric_eq (by linarith)]
    exact h' _ (n.exists_mem_core_left _ (.inl (h7 ▸ hx)))
  · have h0 : n.neck.swap.time x ≤ 0 := neg_nonpos.2 h4
    obtain ⟨h5, h6⟩ := n.neck.swap.apply_left_symm (h0.trans_lt n.neck.pos)
    have h7 := n.coe_right _ (n.neck.right.map_target h5)
    rw [n.neck.right.right_inv h5] at h7
    rw [← n.neck.swap.left.right_inv h5, h3.metric_eq (by linarith)]
    exact h'' _ (n.exists_mem_core_right _ (.inl (h7 ▸ hx)))

omit [T2Space M] in
/-- The segment from the metric of the wall to that of a longer neck. -/
private theorem isStraight_segment (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (S : Slab r)
    (ht : 0 ≤ t) (x : X.part) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsStraight ((1 - c) • n.metric.toFun x +
      c • ((n.neck.longer S t).toFun x * n.metric.toFun x)) := by
  rw [n.metric_eq]
  by_cases hx : n.neck.time x + r ∈ Ioo S.lower S.upper
  · have h1 : 0 < (S.left t).slowness (n.neck.time x + r) := (S.left t).slowness_pos _
    rw [n.joinsEnds.longer_eq S ht]
    generalize (S.left t).slowness (n.neck.time x + r) = s at h1
    have h2 : (1 - c) • u.metric.toFun x +
        c • ((1 + (s - 1) • Matrix.single 0 0 1) * u.metric.toFun x) =
          (1 + ((1 - c + c * s) - 1) • Matrix.single 0 0 1) * u.metric.toFun x := by
      rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
      module
    rw [h2]
    refine u.isStraight_mul ?_ (u.mem_target_iff.2 (abs_lt.2 ⟨?_, ?_⟩))
    · rcases hc.1.eq_or_lt with rfl | h3
      · norm_num
      · linarith [mul_pos h3 h1, hc.2]
    · linarith [(n.neg_time_lt_iff x).1 (by linarith [hx.1, S.nonneg])]
    · linarith [(n.time_lt_iff x).1 (by linarith [hx.2, S.le])]
  · rw [n.neck.longer_eq_one S ht hx, one_mul, ← add_smul, sub_add_cancel, one_smul]
    exact u.isStraight x

/-- **The metric of joined families** is straight in the frames of the wall, and on the way to the
metric of the wall. -/
theorem Joins.isStraight (h : n.Joins S t P l P' l' P'' l'') (ht : 0 ≤ t)
    (h' : ∀ x : Y.part, (∃ k, (x : M) ∈ (w₁ k).core) → (P'.metric l').toFun x = 1)
    (h'' : ∀ x : Z.part, (∃ k, (x : M) ∈ (w₂ k).core) → (P''.metric l'').toFun x = 1) {x : X.part}
    (hP : IsStraight ((P.metric l).toFun x)) :
    IsStraight ((P.metric l).toFun x * (n.metric.toFun x)⁻¹) ∧ ∀ c ∈ Icc (0 : ℝ) 1,
      IsStraight ((1 - c) • n.metric.toFun x + c • (P.metric l).toFun x) := by
  by_cases hx : (x : M) ∈ u.core
  · rw [h.metric_eq h' h'' hx,
      Matrix.mul_nonsing_inv_cancel_right _ _ (n.metric.det_pos x).ne'.isUnit]
    exact ⟨(n.neck.isNeckTime.posDef_slowed _ _ x).isStraight,
      fun c hc => n.isStraight_segment S ht x hc⟩
  · rw [n.metric_eq, u.metric_eq_one hx, inv_one, mul_one]
    exact ⟨hP, fun c hc => hP.shrink hc⟩

end FurtherProofs.Orbifold.WallPart.Neck
