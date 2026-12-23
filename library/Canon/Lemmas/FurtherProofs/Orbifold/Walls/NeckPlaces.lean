/-
The places of the points of a part between walls with a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage

/-!
# The places of a neck between walls

A part between walls has a neck at a wall inside of it, and the halves of the neck are the parts on
both sides of this wall.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.mem_left_iff`,
  `FurtherProofs.Orbifold.WallPart.Neck.mem_right_iff`: the points of the smaller parts.
* `FurtherProofs.Orbifold.WallPart.Neck.mem_source_left`,
  `FurtherProofs.Orbifold.WallPart.Neck.mem_source_right`: the points of the halves.
* `FurtherProofs.Orbifold.WallPart.Neck.areNested`: **two walls inside of a part**.
-/

open scoped Manifold ContDiff
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Equal walls have the same places and the same core. -/
theorem Wall.eq_of_heq {N N' : SliceDatum (𝓡 3)} (hN : N = N') {w : Wall F N r} {w' : Wall F N' r}
    (h : HEq w w') : w.place = w'.place ∧ w.core = w'.core := by
  subst hN
  cases h
  exact ⟨rfl, rfl⟩

namespace WallPart.Neck

variable {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂}
  {K : SliceDatum (𝓡 3)} {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)}
  {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ}
  {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂} (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂)
include n

/-- The part before the neck. -/
theorem mem_left_iff {x : M} : x ∈ Y.part ↔ x ∈ X.part ∧ u.place x < r + 3 := by
  have h1 := (Wall.eq_of_heq (n.isReindexed_leftEnds.slice_eq (.inl ())).symm n.heq_left).1
  have h2 : (1 : ℝ) = ε₁ (i₁ (.inl ())) := n.isReindexed_leftEnds.sign_eq (.inl ())
  have h3 (k : κ') := (Wall.eq_of_heq ((n.isReindexed_leftEnds.slice_eq (.inr k)).symm.trans
    (n.isReindexed_outerEnds.slice_eq (.inl k))) (n.heq_left_inr k)).1
  have h4 (k : κ') : ε₁ (i₁ (.inr k)) = ε (i (.inl k)) :=
    (n.isReindexed_leftEnds.sign_eq (.inr k)).symm.trans (n.isReindexed_outerEnds.sign_eq (.inl k))
  rw [Y.isPiece.mem_iff, X.isPiece.mem_iff, ← i₁.forall_congr_right, ← i.forall_congr_right,
    Sum.forall, Sum.forall]
  simp only [h1, ← h2, h3, h4, one_mul, forall_const]
  refine ⟨fun hx => ⟨⟨hx.2, fun k => ?_⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.1⟩⟩
  linarith [(n.areApart_right k).place_le (x := x) (by linarith [hx.1]), n.neck.pos]

/-- The part after the neck. -/
theorem mem_right_iff {x : M} : x ∈ Z.part ↔ x ∈ X.part ∧ -u.place x < r + 3 := by
  have h1 := (Wall.eq_of_heq (n.isReindexed_rightEnds.slice_eq (.inl ())).symm n.heq_right).1
  have h2 : (-1 : ℝ) = ε₂ (i₂ (.inl ())) := n.isReindexed_rightEnds.sign_eq (.inl ())
  have h3 (k : κ'') := (Wall.eq_of_heq ((n.isReindexed_rightEnds.slice_eq (.inr k)).symm.trans
    (n.isReindexed_outerEnds.slice_eq (.inr k))) (n.heq_right_inr k)).1
  have h4 (k : κ'') : ε₂ (i₂ (.inr k)) = ε (i (.inr k)) :=
    (n.isReindexed_rightEnds.sign_eq (.inr k)).symm.trans (n.isReindexed_outerEnds.sign_eq (.inr k))
  rw [Z.isPiece.mem_iff, X.isPiece.mem_iff, ← i₂.forall_congr_right, ← i.forall_congr_right,
    Sum.forall, Sum.forall]
  simp only [h1, ← h2, h3, h4, neg_one_mul, forall_const]
  refine ⟨fun hx => ⟨⟨fun k => ?_, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
  linarith [(n.areApart_left k).place_le (x := x) (by linarith [hx.1]), n.neck.pos]

/-- The points of the half before the neck. -/
theorem mem_source_left (x : Y.part) : x ∈ n.neck.left.source ↔ u.place x < r := by
  rw [n.neck.isNeckHalf_left.source_eq]
  exact placeTime_lt_iff n.neck.pos (n.mem_left_iff.1 x.2).2

/-- The points of the half after the neck. -/
theorem mem_source_right (x : Z.part) : x ∈ n.neck.right.source ↔ -u.place x < r := by
  rw [n.neck.isNeckHalf_right.source_eq]
  exact placeTime_lt_iff n.neck.pos (n.mem_right_iff.1 x.2).2

/-- The cores in the part before the neck are those of its walls. -/
theorem exists_mem_core_left (x : Y.part) (hx : (x : M) ∈ u.core ∨ ∃ k, (x : M) ∈ (w k).core) :
    ∃ k, (x : M) ∈ (w₁ k).core := by
  obtain hx | ⟨k, hx⟩ := hx
  · exact ⟨_, (Wall.eq_of_heq (n.isReindexed_leftEnds.slice_eq (.inl ())).symm
      n.heq_left).2.superset hx⟩
  obtain ⟨k | k, rfl⟩ := i.surjective k
  · exact ⟨_, (Wall.eq_of_heq ((n.isReindexed_leftEnds.slice_eq (.inr k)).symm.trans
      (n.isReindexed_outerEnds.slice_eq (.inl k))) (n.heq_left_inr k)).2.superset hx⟩
  · linarith [(n.areApart_right k).le_place_of_mem_core hx, (n.mem_left_iff.1 x.2).2]

/-- The cores in the part after the neck are those of its walls. -/
theorem exists_mem_core_right (x : Z.part) (hx : (x : M) ∈ u.core ∨ ∃ k, (x : M) ∈ (w k).core) :
    ∃ k, (x : M) ∈ (w₂ k).core := by
  obtain hx | ⟨k, hx⟩ := hx
  · exact ⟨_, (Wall.eq_of_heq (n.isReindexed_rightEnds.slice_eq (.inl ())).symm
      n.heq_right).2.superset hx⟩
  obtain ⟨k | k, rfl⟩ := i.surjective k
  · linarith [(n.areApart_left k).le_place_of_mem_core hx, (n.mem_right_iff.1 x.2).2]
  · exact ⟨_, (Wall.eq_of_heq ((n.isReindexed_rightEnds.slice_eq (.inr k)).symm.trans
      (n.isReindexed_outerEnds.slice_eq (.inr k))) (n.heq_right_inr k)).2.superset hx⟩

/-- The points before the end of the neck. -/
theorem time_lt_iff (x : X.part) : n.neck.time x < r ↔ u.place x < r := by
  have h1 : n.neck.time x < r ↔ x ∈ n.neck.left.target := by
    rw [n.neck.isNeckHalf_left.target_eq]
    rfl
  refine h1.trans ⟨fun hx => ?_, fun hx => ?_⟩
  · have h2 := n.neck.left.map_target hx
    have h3 := (n.mem_source_left _).1 h2
    rwa [← n.coe_left _ h2, n.neck.left.right_inv hx] at h3
  · have h2 : (x : M) ∈ Y.part := n.mem_left_iff.2 ⟨x.2, by linarith⟩
    have h3 : (⟨x, h2⟩ : Y.part) ∈ n.neck.left.source := (n.mem_source_left _).2 hx
    have h4 : n.neck.left ⟨x, h2⟩ = x := Subtype.ext (n.coe_left _ h3)
    exact h4 ▸ n.neck.left.map_source h3

/-- The points after the beginning of the neck. -/
theorem neg_time_lt_iff (x : X.part) : -n.neck.time x < r ↔ -u.place x < r := by
  have h1 : -n.neck.time x < r ↔ x ∈ n.neck.right.target := by
    rw [n.neck.isNeckHalf_right.target_eq]
    rfl
  refine h1.trans ⟨fun hx => ?_, fun hx => ?_⟩
  · have h2 := n.neck.right.map_target hx
    have h3 := (n.mem_source_right _).1 h2
    rwa [← n.coe_right _ h2, n.neck.right.right_inv hx] at h3
  · have h2 : (x : M) ∈ Z.part := n.mem_right_iff.2 ⟨x.2, by linarith⟩
    have h3 : (⟨x, h2⟩ : Z.part) ∈ n.neck.right.source := (n.mem_source_right _).2 hx
    have h4 : n.neck.right ⟨x, h2⟩ = x := Subtype.ext (n.coe_right _ h3)
    exact h4 ▸ n.neck.right.map_source h3

/-- The walls of the part are far away from the neck. -/
theorem notMem_core (x : X.part) (hx : ∃ k, (x : M) ∈ (w k).core) :
    (x : M) ∉ u.core ∧ r ≤ |n.neck.time x| := by
  obtain ⟨k, hx⟩ := hx
  obtain ⟨k | k, rfl⟩ := i.surjective k
  · have h1 := (n.areApart_left k).le_place_of_mem_core hx
    refine ⟨fun h => disjoint_left.1 (n.areApart_left k).disjoint_core h hx, le_abs.2 (.inr ?_)⟩
    exact not_lt.1 fun h => by linarith [(n.neg_time_lt_iff x).1 h]
  · have h1 := (n.areApart_right k).le_place_of_mem_core hx
    refine ⟨fun h => disjoint_left.1 (n.areApart_right k).disjoint_core h hx, le_abs.2 (.inl ?_)⟩
    exact not_lt.1 fun h => by linarith [(n.time_lt_iff x).1 h]

end WallPart.Neck

section Row

variable {κ κ₁₂ κ₂₃ κ₁ κ₂ κ₃ : Type} {N : κ → SliceDatum (𝓡 3)} {N₁₂ : κ₁₂ → SliceDatum (𝓡 3)}
  {N₂₃ : κ₂₃ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)}
  {N₃ : κ₃ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {w₁₂ : ∀ k, Wall F (N₁₂ k) r}
  {w₂₃ : ∀ k, Wall F (N₂₃ k) r} {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r}
  {w₃ : ∀ k, Wall F (N₃ k) r} {ε : κ → ℝ} {ε₁₂ : κ₁₂ → ℝ} {ε₂₃ : κ₂₃ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {ε₃ : κ₃ → ℝ} {X : WallPart w ε} {X₁₂ : WallPart w₁₂ ε₁₂} {X₂₃ : WallPart w₂₃ ε₂₃}
  {X₁ : WallPart w₁ ε₁} {X₂ : WallPart w₂ ε₂} {X₃ : WallPart w₃ ε₃} {K K' : SliceDatum (𝓡 3)}
  {u : Wall F K r} {v : Wall F K' r} {η₁ η₂ η₃ η₄ η₅ η₆ η₇ η₈ : Type} {L₁ : η₁ → SliceDatum (𝓡 3)}
  {L₂ : η₂ → SliceDatum (𝓡 3)} {L₃ : η₃ → SliceDatum (𝓡 3)} {L₄ : η₄ → SliceDatum (𝓡 3)}
  {L₅ : η₅ → SliceDatum (𝓡 3)} {L₆ : η₆ → SliceDatum (𝓡 3)} {L₇ : η₇ → SliceDatum (𝓡 3)}
  {L₈ : η₈ → SliceDatum (𝓡 3)} {δ₁ : η₁ → ℝ} {δ₂ : η₂ → ℝ} {δ₃ : η₃ → ℝ} {δ₄ : η₄ → ℝ}
  {δ₅ : η₅ → ℝ} {δ₆ : η₆ → ℝ} {δ₇ : η₇ → ℝ} {δ₈ : η₈ → ℝ} {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃}

/-- **Two walls inside of a part**, one after the other: the part has a neck at each of them, and
the two parts which end at the second or at the first one have one neck. -/
theorem WallPart.Neck.areNested (A : X.Neck X₁₂ X₃ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃)
    (B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃) (C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃)
    (D : X₂₃.Neck X₂ X₃ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃) (huv : u.AreApart v 1 1) :
    A.neck.AreNested B.neck C.neck D.neck := by
  have h1 (x : M) (hx : u.place x < r) : v.place x ≤ -(r + 4) := by
    linarith [huv.place_le (x := x) (by linarith)]
  have h2 (x : M) (hx : -v.place x < r) : r + 4 ≤ u.place x := by
    linarith [huv.le_place (x := x) (by linarith)]
  have hr := A.neck.pos
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hx' => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun y => ?_⟩
  · have h3 := (B.mem_source_left x).1 hx
    have h4 := B.coe_left x hx
    refine ⟨(placeTime_of_le (by rw [h4]; linarith [h1 x h3])).trans_le (by norm_num),
      Subtype.ext ?_⟩
    rw [A.coe_left _ ((A.mem_source_left _).2 (by rw [h4]; linarith [h1 x h3])), h4,
      C.coe_left _ ((C.mem_source_left _).2 h3)]
  · have h3 := (D.mem_source_right x).1 hx
    have h4 := D.coe_right x hx
    refine ⟨(placeTime_of_le (by rw [h4]; linarith [h2 x h3])).trans_le (by norm_num),
      Subtype.ext ?_⟩
    rw [C.coe_right _ ((C.mem_source_right _).2 (by rw [h4]; linarith [h2 x h3])), h4,
      A.coe_right _ ((A.mem_source_right _).2 h3)]
  · rw [B.coe_right x hx]
  · rw [D.coe_left x hx]
  · have h3 := (B.mem_source_right x).1 hx
    have h4 := (D.mem_source_left x).1 hx'
    refine Subtype.ext ?_
    rw [A.coe_left _ ((A.mem_source_left _).2 (by rwa [B.coe_right x hx])), B.coe_right x hx,
      C.coe_right _ ((C.mem_source_right _).2 (by rwa [D.coe_left x hx'])), D.coe_left x hx']
  · rw [C.metric_eq, B.metric_eq, A.coe_left x hx]
  · rw [C.metric_eq, A.coe_right x hx, u.metric_eq_one fun h => ?_]
    linarith [huv.place_le_of_mem_core h, (A.mem_source_right x).1 hx]
  · rw [A.metric_eq, C.coe_left x hx, v.metric_eq_one fun h => ?_]
    linarith [huv.le_place_of_mem_core h, (C.mem_source_left x).1 hx]
  · rw [A.metric_eq, D.metric_eq, C.coe_right x hx]
  · rw [C.metric_eq, A.metric_eq]
    by_cases hy : (y : M) ∈ u.core
    · exact .inr (v.metric_eq_one (disjoint_left.1 huv.disjoint_core hy))
    · exact .inl (u.metric_eq_one hy)

end Row

end FurtherProofs.Orbifold
