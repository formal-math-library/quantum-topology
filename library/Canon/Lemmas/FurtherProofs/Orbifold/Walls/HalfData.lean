/-
Complete data on the halves of a part between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.SingleData
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CarriedBack
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.NeckPlaces

/-!
# Complete data on the halves of a part between walls

A part between walls is cut at a wall inside of it.  A metric on the part, which is the given one
near all these walls, gives a metric on each half, and with a term near the given one this is
complete.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.exists_isComplete_left`,
  `FurtherProofs.Orbifold.WallPart.Neck.exists_isComplete_right`
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.WallPart

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂}
  {K : SliceDatum (𝓡 3)} {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)}
  {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ}
  {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂} {G₁ : X.frame.Stretch} {C : Set X.part} {η : ℝ}

/-- The data on one of the halves. -/
private theorem exists_isComplete [Finite κ₁] {G : X.frame.Stretch}
    {j : OpenPartialHomeomorph Y.part X.part} (hj : Y.frame.IsIdentification (X.frame.stretch G) j)
    (hjM : ∀ x ∈ j.source, (j x : M) = x) {p : M → ℝ} (hp : Continuous p)
    (hpt : ∀ y : X.part, p y ≤ 0 → y ∈ j.target) (hps : ∀ x : Y.part, p x ≤ 0 → x ∈ j.source)
    (hpu : ∀ x : Y.part, 0 < p x → ∃ k, (x : M) ∈ (w₁ k).core)
    (hw : ∀ x : M, (∃ k, x ∈ (w₁ k).core) → x ∈ u.core ∨ ∃ k, x ∈ (w k).core)
    (hN : ∀ k, (N₁ k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₁ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hG₁ : ∀ x, IsStraight (G₁.toFun x)) (hC : IsCompact C) (hG₁C : ∀ x ∉ C, G₁.toFun x = 1)
    (hG₁w : ∀ x : X.part, (x : M) ∈ u.core ∨ (∃ k, (x : M) ∈ (w k).core) → G₁.toFun x = 1)
    (hr : 0 ≤ r) (hη : 0 < η) : ∃ V : Family Y.bundle Unit, Y.IsComplete V 4 ∧
      V.IsIn Y.ends Y.late (Y.ends.lateData 1) ∧
      (∀ x ∈ j.source, (V.metric ()).toFun x = G₁.toFun (j x)) ∧
        ∀ A, Y.bundle.IsConnection A → ∀ x, ‖V.term () A x - Y.late.toFun A x‖ ≤ η := by
  have _ (k) := (hN k).connectedSpace
  have h1 {x : Y.part} (hx : x ∈ j.source) (h : ∃ k, (x : M) ∈ (w₁ k).core) :
      G₁.toFun (j x) = 1 := hG₁w _ (by rw [hjM x hx]; exact hw x h)
  have h2 : IsClosed {x : Y.part | p x ≤ 0} :=
    isClosed_le (hp.comp continuous_subtype_val) continuous_const
  obtain ⟨G', h3, h4⟩ := hj.exists_stretch_source G₁ h2 hps fun x hx hxp =>
    h1 hx (hpu x (not_le.1 hxp))
  -- near the walls this is the given metric
  have h5 (x : Y.part) (hx : ∃ k, (x : M) ∈ (w₁ k).core) : G'.toFun x = 1 := by
    by_cases hp : x ∈ {x : Y.part | p x ≤ 0}
    · rw [h3 x (hps x hp), h1 (hps x hp) hx]
    · exact h4 x hp
  have h6 : IsCompact (j.symm '' (C ∩ {y : X.part | p y ≤ 0})) :=
    (hC.inter_right (isClosed_le (hp.comp continuous_subtype_val)
      continuous_const)).image_of_continuousOn (j.continuousOn_symm.mono fun y hy => hpt y hy.2)
  have h7 (x : Y.part) : IsStraight (G'.toFun x) := by
    by_cases hp : x ∈ {x : Y.part | p x ≤ 0}
    · exact h3 x (hps x hp) ▸ hG₁ _
    · exact h4 x hp ▸ .one
  have h8 (x : Y.part) (hx : x ∉ j.symm '' (C ∩ {y : X.part | p y ≤ 0})) : G'.toFun x = 1 := by
    by_cases hp : x ∈ {x : Y.part | p x ≤ 0}
    · rw [h3 x (hps x hp)]
      refine hG₁C _ fun h => hx ⟨j x, ⟨h, ?_⟩, j.left_inv (hps x hp)⟩
      show p (j x) ≤ 0
      rwa [hjM x (hps x hp)]
    · exact h4 x hp
  have h9 (x : Y.part) (hx : 0 < Y.ends.time x) : G'.toFun x = 1 := by
    obtain ⟨k, q, hq, rfl⟩ := Y.ends.isEndSystem.exists_map_eq hx
    exact h5 _ ⟨k, Y.isPiece.mem_core k hr ((Y.ends.endAt k).map.map_source hq)⟩
  obtain ⟨V, h10, h11, h12, h13, h14⟩ := Y.isLateTerm.exists_isComplete one_pos one_le_two
    Y.isSliceTermAfter (fun U hU => Y.exists_time_pos U (isClopenOnStrata hU)) hN h𝓣 h7 h6 h8 h9 hη
  norm_num at h11
  exact ⟨V, ⟨⟨h10.toIsOver, fun l =>
    ⟨QuaternionBundle.Ends.lateData_subset_layeredData one_pos (h10.mem l),
      fun x hx => h13 ▸ h5 x hx⟩⟩, h11, h12⟩, h10, fun x hx => h13 ▸ h3 x hx, h14⟩

namespace Neck

variable (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (hG₁ : ∀ x, IsStraight (G₁.toFun x))
  (hC : IsCompact C) (hG₁C : ∀ x ∉ C, G₁.toFun x = 1)
  (hG₁w : ∀ x : X.part, (x : M) ∈ u.core ∨ (∃ k, (x : M) ∈ (w k).core) → G₁.toFun x = 1)
  (hη : 0 < η)
include n hG₁ hC hG₁C hG₁w hη

/-- **Complete data before the neck**, with the given metric and a term near the given one. -/
theorem exists_isComplete_left [Finite κ₁] (hN : ∀ k, (N₁ k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₁ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) :
    ∃ V : Family Y.bundle Unit, Y.IsComplete V 4 ∧ V.IsIn Y.ends Y.late (Y.ends.lateData 1) ∧
      (∀ x ∈ n.neck.left.source, (V.metric ()).toFun x = G₁.toFun (n.neck.left x)) ∧
        ∀ A, Y.bundle.IsConnection A → ∀ x, ‖V.term () A x - Y.late.toFun A x‖ ≤ η := by
  refine exists_isComplete (u := u) (p := u.place) n.neck.isNeckHalf_left.toIsIdentification
    n.coe_left u.continuous_place (fun y hy => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_ hN h𝓣 hG₁ hC
      hG₁C hG₁w n.neck.pos.le hη
  · rw [n.neck.isNeckHalf_left.target_eq]
    exact (n.time_lt_iff y).2 (hy.trans_lt n.neck.pos)
  · exact (n.mem_source_left x).2 (hx.trans_lt n.neck.pos)
  · refine n.exists_mem_core_left x (.inl (u.target_subset (u.mem_target_iff.2 ?_)))
    rw [abs_of_pos hx]
    linarith [(n.mem_left_iff.1 x.2).2]
  · rintro x ⟨k, hx⟩
    obtain ⟨k | k, rfl⟩ := i₁.surjective k
    · exact .inl ((Wall.eq_of_heq (n.isReindexed_leftEnds.slice_eq (.inl ())).symm
        n.heq_left).2.subset hx)
    · exact .inr ⟨_, (Wall.eq_of_heq ((n.isReindexed_leftEnds.slice_eq (.inr k)).symm.trans
        (n.isReindexed_outerEnds.slice_eq (.inl k))) (n.heq_left_inr k)).2.subset hx⟩

/-- **Complete data after the neck**, with the given metric and a term near the given one. -/
theorem exists_isComplete_right [Finite κ₂] (hN : ∀ k, (N₂ k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₂ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) :
    ∃ V : Family Z.bundle Unit, Z.IsComplete V 4 ∧ V.IsIn Z.ends Z.late (Z.ends.lateData 1) ∧
      (∀ x ∈ n.neck.right.source, (V.metric ()).toFun x = G₁.toFun (n.neck.right x)) ∧
        ∀ A, Z.bundle.IsConnection A → ∀ x, ‖V.term () A x - Z.late.toFun A x‖ ≤ η := by
  refine exists_isComplete (u := u) (p := fun x => -u.place x)
    n.neck.isNeckHalf_right.toIsIdentification n.coe_right u.continuous_place.neg (fun y hy => ?_)
      (fun x hx => ?_) (fun x hx => ?_) ?_ hN h𝓣 hG₁ hC hG₁C hG₁w n.neck.pos.le hη
  · rw [n.neck.isNeckHalf_right.target_eq]
    exact (n.neg_time_lt_iff y).2 (hy.trans_lt n.neck.pos)
  · exact (n.mem_source_right x).2 (hx.trans_lt n.neck.pos)
  · refine n.exists_mem_core_right x (.inl (u.target_subset (u.mem_target_iff.2 ?_)))
    rw [← abs_neg, abs_of_pos hx]
    linarith [(n.mem_right_iff.1 x.2).2]
  · rintro x ⟨k, hx⟩
    obtain ⟨k | k, rfl⟩ := i₂.surjective k
    · exact .inl ((Wall.eq_of_heq (n.isReindexed_rightEnds.slice_eq (.inl ())).symm
        n.heq_right).2.subset hx)
    · exact .inr ⟨_, (Wall.eq_of_heq ((n.isReindexed_rightEnds.slice_eq (.inr k)).symm.trans
        (n.isReindexed_outerEnds.slice_eq (.inr k))) (n.heq_right_inr k)).2.subset hx⟩

end Neck

end FurtherProofs.Orbifold.WallPart
