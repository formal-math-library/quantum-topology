/-
Faces of the times of the changes between two links of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.DoubleTimes

/-!
# The times of the changes between two links

The vertices of a cube are links, and between two links there are changes in balls.  We consider
links in one tower with at most two changes in its ball, and so at most one in each of the others.
The times of the changes have a face for each link in between.  If two changes happen in one ball,
then their order is given, and there is one more face at which both would happen in the wrong order.
On this face the two changes happen together.

## Main definitions

* `FurtherProofs.SingularCube.HappenBetween z v u`,
  `FurtherProofs.SingularCube.IsDouble z v u`: two changes in one ball.
* `FurtherProofs.SingularCube.IsShort v u`: at most two changes in the ball of a tower.
* `FurtherProofs.SingularCube.order v u`: times in the right order.

## Main results

* `FurtherProofs.SingularCube.exists_isFace`: the faces at the links in between.
* `FurtherProofs.SingularCube.exists_corner`: corners between them.
* `FurtherProofs.SingularCube.cocompact_le_iSup_comap_links`,
  `FurtherProofs.SingularCube.IsDouble.cocompact_le_iSup_comap`: **far out the times are near a
  face**.
-/

open scoped ContDiff
open Filter Finset

noncomputable section

namespace FurtherProofs.SingularCube

section Links

variable {n m : ℕ} {z z' : Fin n × Fin m} {v w w' u : Fin n → Fin (m + 2)}

theorem mem_tower_of_le {k : Fin n} (hv : v ∈ tower (m + 1) k) (hu : u ∈ tower (m + 1) k)
    (huw : u ≤ w) (hwv : w ≤ v) : w ∈ tower (m + 1) k := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
  obtain ⟨-, -, h3⟩ := mem_filter.1 hu
  exact mem_filter.2 ⟨mem_univ _, fun i hi => (Fin.le_def.1 (hwv i)).trans (h1 i hi), fun i hi =>
    le_antisymm ((Fin.le_def.1 (hwv i)).trans_eq (h2 i hi))
      ((h3 i hi).symm.trans_le (Fin.le_def.1 (huw i)))⟩

/-- In each of the other balls there is at most one change between two links of a tower. -/
theorem le_add_one_of_mem_tower {k : Fin n} (hv : v ∈ tower (m + 1) k) (hu : u ∈ tower (m + 1) k)
    {i : Fin n} (hi : i ≠ k) : (v i : ℕ) ≤ u i + 1 := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
  obtain ⟨-, -, h3⟩ := mem_filter.1 hu
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact (h1 i hi).trans (Nat.le_add_left _ _)
  · rw [h2 i hi, h3 i hi]
    exact Nat.le_succ _

/-- The two successive changes `z` in the ball `z.1`, from the picture `z.2 + 2` to the picture
`z.2`, happen between the links `v` and `u` in the tower of this ball. -/
structure HappenBetween (z : Fin n × Fin m) (v u : Fin n → Fin (m + 2)) : Prop where
  left_mem : v ∈ tower (m + 1) z.1
  right_mem : u ∈ tower (m + 1) z.1
  le : u ≤ v
  add_two_le : (z.2 : ℕ) + 2 ≤ v z.1
  le_snd : (u z.1 : ℕ) ≤ z.2

/-- The two successive changes `z`, and no others in the same ball, happen between the links `v` and
`u`. -/
structure IsDouble (z : Fin n × Fin m) (v u : Fin n → Fin (m + 2)) : Prop where
  happenBetween : HappenBetween z v u
  le_add_two : (v z.1 : ℕ) ≤ u z.1 + 2

/-- The first of the two changes `z`. -/
def firstChange (z : Fin n × Fin m) : Fin n × Fin (m + 1) := (z.1, z.2.succ)

/-- The second of the two changes `z`. -/
def secondChange (z : Fin n × Fin m) : Fin n × Fin (m + 1) := (z.1, z.2.castSucc)

/-- The links `v` and `u` lie in one tower, and at most two of the changes between them happen in
its ball. -/
def IsShort (v u : Fin n → Fin (m + 2)) : Prop :=
  ∃ k, v ∈ tower (m + 1) k ∧ u ∈ tower (m + 1) k ∧ (v k : ℕ) ≤ u k + 2

theorem firstChange_ne_secondChange (z : Fin n × Fin m) : firstChange z ≠ secondChange z := fun h =>
  Fin.castSucc_lt_succ.ne' (congrArg Prod.snd h)

theorem firstChange_mem_changes : firstChange z ∈ changes v u ↔
    (u z.1 : ℕ) ≤ z.2 + 1 ∧ (z.2 : ℕ) + 1 < v z.1 := by
  rw [mem_changes]
  simp [firstChange]

theorem secondChange_mem_changes : secondChange z ∈ changes v u ↔
    (u z.1 : ℕ) ≤ z.2 ∧ (z.2 : ℕ) < v z.1 := by
  rw [mem_changes]
  simp [secondChange]

theorem card_changes_left_lt (huw : u < w) (hwv : w < v) :
    (changes v w).card < (changes v u).card := by
  have h := isCut_changes huw hwv
  rw [← h.union_eq, card_union_of_disjoint h.disjoint]
  exact Nat.lt_add_of_pos_right h.nonempty_right.card_pos

theorem card_changes_right_lt (huw : u < w) (hwv : w < v) :
    (changes w u).card < (changes v u).card := by
  have h := isCut_changes huw hwv
  rw [← h.union_eq, card_union_of_disjoint h.disjoint]
  exact Nat.lt_add_of_pos_left h.nonempty_left.card_pos

theorem HappenBetween.lt (h : HappenBetween z v u) : u < v := lt_of_le_of_ne h.le fun h' => by
  have h1 := h.add_two_le
  have h2 := h.le_snd
  rw [h'] at h2
  omega

namespace IsDouble

theorem lt (h : IsDouble z v u) : u < v := h.happenBetween.lt

theorem eq_add_two (h : IsDouble z v u) : (v z.1 : ℕ) = z.2 + 2 :=
  le_antisymm (h.le_add_two.trans (Nat.add_le_add_right h.happenBetween.le_snd 2))
    h.happenBetween.add_two_le

theorem eq (h : IsDouble z v u) : (u z.1 : ℕ) = z.2 :=
  le_antisymm h.happenBetween.le_snd
    (Nat.le_of_add_le_add_right (h.happenBetween.add_two_le.trans h.le_add_two))

/-- Both changes happen between links in between if these have the same pictures in the ball. -/
theorem of_le (h : IsDouble z v u) (hu : u ≤ w) (hw : w ≤ w') (hv : w' ≤ v)
    (hw' : (w' z.1 : ℕ) = z.2 + 2) (hw'' : (w z.1 : ℕ) = z.2) : IsDouble z w' w where
  happenBetween := ⟨mem_tower_of_le h.happenBetween.left_mem h.happenBetween.right_mem
    (hu.trans hw) hv, mem_tower_of_le h.happenBetween.left_mem h.happenBetween.right_mem hu
      (hw.trans hv), hw, hw'.ge, hw''.le⟩
  le_add_two := by rw [hw', hw'']

theorem firstChange_mem (h : IsDouble z v u) : firstChange z ∈ changes v u := by
  rw [firstChange_mem_changes, h.eq, h.eq_add_two]
  omega

theorem secondChange_mem (h : IsDouble z v u) : secondChange z ∈ changes v u := by
  rw [secondChange_mem_changes, h.eq, h.eq_add_two]
  omega

theorem isPair (h : IsDouble z v u) : IsPair (firstChange z) (secondChange z) (changes v u) :=
  ⟨firstChange_ne_secondChange z, h.firstChange_mem, h.secondChange_mem⟩

end IsDouble

namespace IsShort

theorem left (h : IsShort v u) (huw : u ≤ w) (hwv : w ≤ v) : IsShort v w := by
  obtain ⟨k, hv, hu, hk⟩ := h
  exact ⟨k, hv, mem_tower_of_le hv hu huw hwv, hk.trans (Nat.add_le_add_right (huw k) 2)⟩

theorem right (h : IsShort v u) (huw : u ≤ w) (hwv : w ≤ v) : IsShort w u := by
  obtain ⟨k, hv, hu, hk⟩ := h
  exact ⟨k, mem_tower_of_le hv hu huw hwv, hu, (Fin.le_def.1 (hwv k)).trans hk⟩

theorem le_add_two (h : IsShort v u) (i : Fin n) : (v i : ℕ) ≤ u i + 2 := by
  obtain ⟨k, hv, hu, hk⟩ := h
  by_cases hi : i = k
  · rwa [hi]
  · exact (le_add_one_of_mem_tower hv hu hi).trans (Nat.le_succ _)

theorem isDouble (h : IsShort v u) (huv : u ≤ v) (hv : (z.2 : ℕ) + 2 ≤ v z.1)
    (hu : (u z.1 : ℕ) ≤ z.2) : IsDouble z v u := by
  obtain ⟨k, hv', hu', hk⟩ := h
  obtain rfl : z.1 = k := by
    by_contra h1
    have h2 := le_add_one_of_mem_tower hv' hu' h1
    omega
  exact ⟨⟨hv', hu', huv, hv, hu⟩, hk⟩

theorem card_changes_le (h : IsShort v u) (huv : u ≤ v) : (changes v u).card ≤ n + 1 := by
  obtain ⟨k, hv, hu, hk⟩ := h
  have h3 : ∑ i, (v i : ℕ) ≤ ∑ i, ((u i : ℕ) + 1 + if i = k then 1 else 0) :=
    sum_le_sum fun i _ => by
      by_cases hi : i = k
      · subst hi
        simpa using hk
      · simpa [hi] using le_add_one_of_mem_tower hv hu hi
  simp only [sum_add_distrib, sum_ite_eq' univ k, mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at h3
  have h4 := sum_eq_add_card_changes huv
  omega

/-- There is at most one ball with two changes. -/
theorem eq_of_isDouble (h : IsShort v u) (hz : IsDouble z v u) (hz' : IsDouble z' v u) :
    z = z' := by
  obtain ⟨k, hv, hu, -⟩ := h
  have h3 {z : Fin n × Fin m} (hz : IsDouble z v u) : z.1 = k := by
    by_contra h4
    have h5 := le_add_one_of_mem_tower hv hu h4
    rw [hz.eq_add_two, hz.eq] at h5
    omega
  have h4 : z.1 = z'.1 := (h3 hz).trans (h3 hz').symm
  exact Prod.ext h4 (Fin.ext (hz.eq.symm.trans (h4 ▸ hz'.eq)))

end IsShort

open Classical in
/-- Times in the right order: if two of the changes between the links `v` and `u` happen in one ball
in the wrong order, their times become equal. -/
def order (v u : Fin n → Fin (m + 2)) (τ : Fin n × Fin (m + 1) → ℝ) : Fin n × Fin (m + 1) → ℝ :=
  if h : ∃ z, IsDouble z v u then reorder (firstChange h.choose) (secondChange h.choose) τ else τ

theorem order_of_isDouble (h : IsShort v u) (hz : IsDouble z v u) :
    order v u = reorder (firstChange z) (secondChange z) := by
  have h1 : ∃ z, IsDouble z v u := ⟨z, hz⟩
  funext τ
  rw [order, dif_pos h1, h.eq_of_isDouble h1.choose_spec hz]

theorem order_of_not_isDouble (h : ∀ z, ¬IsDouble z v u) (τ : Fin n × Fin (m + 1) → ℝ) :
    order v u τ = τ := dif_neg (not_exists.2 h)

end Links

section Faces

variable {n m : ℕ} {z : Fin n × Fin m} {v w w' u v' u' : Fin n → Fin (m + 2)}
  {τ : Fin n × Fin (m + 1) → ℝ}

/-- Two changes in one ball between some of the links happen between all of them. -/
theorem IsShort.isDouble_of_isDouble (h : IsShort v u) (hu : u ≤ u') (hv : v' ≤ v)
    (hz : IsDouble z v' u') : IsDouble z v u :=
  h.isDouble (hu.trans (hz.lt.le.trans hv)) (hz.eq_add_two.symm.trans_le (hv z.1))
    ((Fin.le_def.1 (hu z.1)).trans_eq hz.eq)

/-- If two changes in one ball do not both happen between two links, their order does not matter. -/
theorem IsShort.order_eq_id (h : IsShort v u) (hz : IsDouble z v u) (hu : u ≤ u') (hv : v' ≤ v)
    (h' : ¬IsDouble z v' u') : order v' u' = id :=
  funext (order_of_not_isDouble fun _ hz' =>
    h' (h.eq_of_isDouble hz (h.isDouble_of_isDouble hu hv hz') ▸ hz'))

/-- The times of some of the changes in the right order. -/
private theorem order_part (h : IsShort v u) (hu : u ≤ u') (hv : v' ≤ v) (huv : u' ≤ v')
    (hτ : (∀ z, IsDouble z v u →
      (firstChange z ∈ changes v' u' ↔ secondChange z ∈ changes v' u')) ∨ order v u τ = τ ∧
        ∀ z, ¬IsDouble z v' u') {i : Fin n × Fin (m + 1)} (hi : i ∈ changes v' u') :
    order v' u' (part (changes v' u') τ).1 i = order v u τ i + -mean (changes v' u') τ := by
  have h0 : IsShort v' u' := (h.left hu (huv.trans hv)).right huv hv
  rcases hτ with hτ | ⟨h1, h2⟩
  · by_cases h1 : ∃ z, IsDouble z v u
    · obtain ⟨z, hz⟩ := h1
      by_cases h2 : IsDouble z v' u'
      · rw [order_of_isDouble h hz, order_of_isDouble h0 h2]
        exact reorder_part (hτ z hz) τ hi
      · rw [order_of_not_isDouble fun z' hz' => h2
          ((h.eq_of_isDouble hz (h.isDouble_of_isDouble hu hv hz')) ▸ hz'), order_of_isDouble h hz,
          part_apply_of_mem _ hi, sub_eq_add_neg]
        have h3 : firstChange z ∉ changes v' u' := fun h3 => h2 <| by
          have h4 := (hτ z hz).1 h3
          rw [firstChange_mem_changes] at h3
          rw [secondChange_mem_changes] at h4
          have h5 : (v' z.1 : ℕ) ≤ v z.1 := hv z.1
          have h6 : (u z.1 : ℕ) ≤ u' z.1 := hu z.1
          rw [hz.eq_add_two] at h5
          rw [hz.eq] at h6
          exact hz.of_le hu huv hv (by omega) (by omega)
        have h4 : i ≠ firstChange z := fun h => h3 (h ▸ hi)
        have h5 : i ≠ secondChange z := fun h => h3 ((hτ z hz).2 (h ▸ hi))
        simp [reorder, h4, h5]
    · rw [not_exists] at h1
      rw [order_of_not_isDouble h1, order_of_not_isDouble fun z hz =>
        h1 z (h.isDouble_of_isDouble hu hv hz), part_apply_of_mem _ hi, sub_eq_add_neg]
  · rw [h1, order_of_not_isDouble h2, part_apply_of_mem _ hi, sub_eq_add_neg]

/-- Far out along a face the times are in the right order. -/
private theorem order_eq_self (h : IsShort v u) (hz : IsDouble z v u) (hw : (w z.1 : ℕ) = z.2 + 1)
    (hτ : 2 ≤ gap (changes v w) (changes w u) (order v u τ)) : order v u τ = τ := by
  rw [order_of_isDouble h hz] at hτ ⊢
  refine reorder_eq_self (firstChange_ne_secondChange z) (add_one_le_of_le_gap hτ ?_ ?_)
  · rw [firstChange_mem_changes, hw, hz.eq_add_two]
    omega
  · rw [secondChange_mem_changes, hw, hz.eq]
    omega

/-- Both changes in one ball belong to the same part, or the link lies between them. -/
private theorem mem_iff_or_eq (hz : IsDouble z v u) (huw : u ≤ w) (hwv : w ≤ v) :
    ((firstChange z ∈ changes v w ↔ secondChange z ∈ changes v w) ∧
      (firstChange z ∈ changes w u ↔ secondChange z ∈ changes w u)) ∨ (w z.1 : ℕ) = z.2 + 1 := by
  have h1 : (u z.1 : ℕ) ≤ w z.1 := huw z.1
  have h2 : (w z.1 : ℕ) ≤ v z.1 := hwv z.1
  simp only [firstChange_mem_changes, secondChange_mem_changes, hz.eq_add_two, hz.eq] at h1 h2 ⊢
  omega

/-- **The faces at the links** between `v` and `u`. -/
theorem exists_isFace (h : IsShort v u) (huw : u < w) (hwv : w < v) :
    ∃ g, IsFace (changes v w) (changes w u) (order v u) (isCut_changes huw hwv).equiv g := by
  by_cases h1 : ∃ z, IsDouble z v u ∧ (w z.1 : ℕ) ≠ z.2 + 1
  · obtain ⟨z, hz, hw⟩ := h1
    obtain ⟨hA, hB⟩ := (mem_iff_or_eq hz huw.le hwv.le).resolve_right hw
    refine ⟨(isCut_changes huw hwv).reorderedFace (firstChange z) (secondChange z),
      (isCut_changes huw hwv).contDiff_reorderedFace, fun _ => rfl, fun _ => rfl, fun τ _ => ?_⟩
    rw [order_of_isDouble h hz]
    exact (isCut_changes huw hwv).faceTime_reorderedFace hA hB τ
  · refine ⟨_, (isCut_changes huw hwv).contDiff_face, fun _ => rfl, fun _ => rfl, fun τ hτ => ?_⟩
    rw [IsCut.faceTime_eq] at hτ ⊢
    by_cases h2 : ∃ z, IsDouble z v u
    · obtain ⟨z, hz⟩ := h2
      have hw : (w z.1 : ℕ) = z.2 + 1 := by_contra fun hw => h1 ⟨z, hz, hw⟩
      refine congrArg _ (Eq.symm (hτ.elim (fun hτ => ?_) (order_eq_self h hz hw)))
      rw [order_of_isDouble h hz]
      refine reorder_of_le (add_one_le_of_le_gap hτ ?_ ?_)
      · rw [firstChange_mem_changes, hw, hz.eq_add_two]
        omega
      · rw [secondChange_mem_changes, hw, hz.eq]
        omega
    · rw [order_of_not_isDouble (not_exists.1 h2)]

/-- The order of the times of the earlier and of the later changes. -/
private theorem exists_order_eq (h : IsShort v u) (huw : u < w) (hwv : w < v)
    (hτ : 2 ≤ gap (changes v w) (changes w u) (order v u τ)) :
    (∃ c, ∀ i ∈ changes v w, order v w (part (changes v w) τ).1 i = order v u τ i + c) ∧
      ∃ c, ∀ i ∈ changes w u, order w u (part (changes w u) τ).1 i = order v u τ i + c := by
  by_cases h1 : ∃ z, IsDouble z v u ∧ (w z.1 : ℕ) = z.2 + 1
  · obtain ⟨z, hz, hw⟩ := h1
    have h2 := order_eq_self h hz hw hτ
    refine ⟨⟨_, fun i => order_part h huw.le le_rfl hwv.le (.inr ⟨h2, fun z' hz' => ?_⟩)⟩,
      ⟨_, fun i => order_part h le_rfl hwv.le huw.le (.inr ⟨h2, fun z' hz' => ?_⟩)⟩⟩
    · obtain rfl := h.eq_of_isDouble hz (h.isDouble_of_isDouble huw.le le_rfl hz')
      have h3 := hz'.eq
      omega
    · obtain rfl := h.eq_of_isDouble hz (h.isDouble_of_isDouble le_rfl hwv.le hz')
      have h3 := hz'.eq_add_two
      omega
  · have h2 (z) (hz : IsDouble z v u) :=
      (mem_iff_or_eq hz huw.le hwv.le).resolve_right fun hw => h1 ⟨z, hz, hw⟩
    exact ⟨⟨_, fun i => order_part h huw.le le_rfl hwv.le (.inl fun z hz => (h2 z hz).1)⟩,
      ⟨_, fun i => order_part h le_rfl hwv.le huw.le (.inl fun z hz => (h2 z hz).2)⟩⟩

/-- **Corners between the faces at two links.** -/
theorem exists_corner (h : IsShort v u) (h₁ : u < w') (h₂ : w' < w) (h₃ : w < v)
    {g : Times (changes v w) × Times (changes w u) → ℝ}
    (hg : IsFace (changes v w) (changes w u) (order v u) (isCut_changes (h₁.trans h₂) h₃).equiv g)
    {g' : Times (changes v w') × Times (changes w' u) → ℝ} (hg' : IsFace (changes v w')
      (changes w' u) (order v u) (isCut_changes h₁ (h₂.trans h₃)).equiv g')
    {g₁₂ : Times (changes v w) × Times (changes w w') → ℝ}
    (hg₁₂ : IsFace (changes v w) (changes w w') (order v w') (isCut_changes h₂ h₃).equiv g₁₂)
    {g₂₃ : Times (changes w w') × Times (changes w' u) → ℝ}
    (hg₂₃ : IsFace (changes w w') (changes w' u) (order w u) (isCut_changes h₁ h₂).equiv g₂₃)
    {τ : Times (changes v u)} (ht : 2 ≤ faceTime (isCut_changes (h₁.trans h₂) h₃).equiv g τ)
    (ht' : 2 ≤ faceTime (isCut_changes h₁ (h₂.trans h₃)).equiv g' τ) :
    ∃ τ₂, ((isCut_changes (h₁.trans h₂) h₃).equiv.symm τ).1.2 =
        faceMap (isCut_changes h₁ h₂).equiv g₂₃
          (faceTime (isCut_changes h₁ (h₂.trans h₃)).equiv g' τ)
          (τ₂, ((isCut_changes h₁ (h₂.trans h₃)).equiv.symm τ).1.2) ∧
      ((isCut_changes h₁ (h₂.trans h₃)).equiv.symm τ).1.1 =
        faceMap (isCut_changes h₂ h₃).equiv g₁₂
          (faceTime (isCut_changes (h₁.trans h₂) h₃).equiv g τ)
          (((isCut_changes (h₁.trans h₂) h₃).equiv.symm τ).1.1, τ₂) := by
  exact hg.exists_corner hg' hg₁₂ hg₂₃ (changes_nonempty h₃) (changes_nonempty h₂)
    (changes_nonempty h₁) (isCut_changes h₂ h₃).union_eq (isCut_changes h₁ h₂).union_eq ht ht'
    (exists_order_eq h h₁ (h₂.trans h₃) (hg'.time_eq τ (.inl ht') ▸ ht')).1
    (exists_order_eq h (h₁.trans h₂) h₃ (hg.time_eq τ (.inl ht) ▸ ht)).2

/-- **Cuts are links**, if two changes in one ball stay in their order. -/
theorem IsShort.exists_eq_changes (h : IsShort v u) (huv : u ≤ v)
    {A B : Finset (Fin n × Fin (m + 1))} (hAB : IsCut A B (changes v u))
    (hz : ∀ z, IsDouble z v u → secondChange z ∈ A → firstChange z ∈ A) :
    ∃ w, u < w ∧ w < v ∧ A = changes v w ∧ B = changes w u := by
  have hC {x} (hx : x ∈ A) : (u x.1 : ℕ) ≤ x.2 ∧ (x.2 : ℕ) < v x.1 :=
    mem_changes.1 (hAB.union_eq ▸ mem_union_left B hx)
  have h1 (i : Fin n) : ∃ a : Fin (m + 2), (u i : ℕ) ≤ a ∧ (a : ℕ) ≤ v i ∧
      ∀ j, (i, j) ∈ A ↔ (a : ℕ) ≤ j ∧ (j : ℕ) < v i := by
    by_cases h2 : ∃ j, (i, j) ∈ A
    · obtain ⟨j, hj, hj'⟩ := wellFounded_lt.has_min {j | (i, j) ∈ A} h2
      refine ⟨j.castSucc, (hC hj).1, (hC hj).2.le, fun l => ⟨fun hl => ⟨not_lt.1 (hj' l hl),
        (hC hl).2⟩, fun hl => ?_⟩⟩
      rcases eq_or_lt_of_le (Fin.le_def.2 hl.1 : j ≤ l) with rfl | h3
      · exact hj
      · have h4 : (j : ℕ) < l := h3
        have h5 := (hC hj).1
        have h6 : (v i : ℕ) = u i + 2 ∧ (u i : ℕ) = j ∧ (l : ℕ) = j + 1 := by
          have h8 := h.le_add_two i
          dsimp only at h5
          omega
        have h7 : (j : ℕ) < m := by omega
        have h8 := hz (i, ⟨j, h7⟩)
          (h.isDouble huv (by dsimp only; omega) (by dsimp only; omega)) hj
        exact (Fin.ext h6.2.2.symm : Fin.succ ⟨(j : ℕ), h7⟩ = l) ▸ h8
    · exact ⟨v i, huv i, le_rfl, fun j => ⟨fun hj => (h2 ⟨j, hj⟩).elim, fun hj => by omega⟩⟩
  choose w hu hv hw using h1
  have hA : A = changes v w := by
    ext x
    rw [mem_changes]
    exact hw x.1 x.2
  have hB : B = changes w u := by
    ext x
    have h2 : x ∈ A ∨ x ∈ B ↔ (u x.1 : ℕ) ≤ x.2 ∧ (x.2 : ℕ) < v x.1 := by
      rw [← mem_union, hAB.union_eq, mem_changes]
    have h3 : x ∈ A → x ∉ B := fun h => disjoint_left.1 hAB.disjoint h
    have h4 := hw x.1 x.2
    have h5 := hu x.1
    have h6 := hv x.1
    rw [Prod.mk.eta] at h4
    rw [mem_changes]
    constructor
    · intro h7
      have h8 := h2.1 (.inr h7)
      have h9 : ¬(x ∈ A) := fun h => h3 h h7
      rw [h4] at h9
      omega
    · intro h7
      refine (h2.2 (by omega)).resolve_left fun h8 => ?_
      have h9 := h4.1 h8
      omega
  have hne {v w : Fin n → Fin (m + 2)} (h : (changes v w).Nonempty) : v ≠ w := by
    rintro rfl
    obtain ⟨x, hx⟩ := h
    rw [mem_changes] at hx
    omega
  exact ⟨w, lt_of_le_of_ne hu (hne (hB ▸ hAB.nonempty_right)).symm,
    lt_of_le_of_ne hv (hne (hA ▸ hAB.nonempty_left)).symm, hA, hB⟩

private theorem comap_le_comap {X : Type*} {f f' : X → ℝ} (h : ∀ x, 2 ≤ f x → f' x = f x) :
    comap f atTop ≤ comap f' atTop := by
  rintro s ⟨t, ht, hts⟩
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 ht
  refine ⟨Set.Ici (max a 2), Ici_mem_atTop _, fun x hx => hts ?_⟩
  rw [Set.mem_preimage, h x (le_of_max_le_right hx)]
  exact ha _ (le_of_max_le_left hx)

/-- **Far out the times are near a face** at a link, or two changes in one ball are in the wrong
order. -/
theorem cocompact_le_iSup_comap_links (h : IsShort v u) (huv : u < v)
    {g : ∀ w : Fin n → Fin (m + 2), Times (changes v w) × Times (changes w u) → ℝ}
    (hg : ∀ w (h₁ : u < w) (h₂ : w < v), IsFace (changes v w) (changes w u) (order v u)
      (isCut_changes h₁ h₂).equiv (g w)) : cocompact (Times (changes v u)) ≤
      (⨆ w : {w : Fin n → Fin (m + 2) // u < w ∧ w < v},
        comap (faceTime (isCut_changes w.2.1 w.2.2).equiv (g w)) atTop) ⊔
      ⨆ z : {z // IsDouble z v u}, comap (faceTime z.2.isPair.equiv fun _ => 0) atTop := by
  have key {A B : Finset (Fin n × Fin (m + 1))} (hAB : IsCut A B (changes v u))
      (hz : ∀ z, IsDouble z v u → secondChange z ∈ A → firstChange z ∈ A) :
      comap (fun τ : Times (changes v u) => gap A B (order v u τ.1)) atTop ≤
        ⨆ w : {w : Fin n → Fin (m + 2) // u < w ∧ w < v},
          comap (faceTime (isCut_changes w.2.1 w.2.2).equiv (g w)) atTop := by
    obtain ⟨w, hw, hw', rfl, rfl⟩ := h.exists_eq_changes huv.le hAB hz
    exact (comap_le_comap fun τ hτ => (hg w hw hw').time_eq τ (.inr hτ)).trans
      (le_iSup (fun w : {w : Fin n → Fin (m + 2) // u < w ∧ w < v} =>
        comap (faceTime (isCut_changes w.2.1 w.2.2).equiv (g w)) atTop) ⟨w, hw, hw'⟩)
  by_cases h1 : ∃ z, IsDouble z v u
  · obtain ⟨z, hz⟩ := h1
    refine (cocompact_le_iSup_comap_reorder (firstChange_ne_secondChange z) hz.firstChange_mem
      hz.secondChange_mem).trans (sup_le_sup (iSup_le fun p => ?_) ?_)
    · rw [← order_of_isDouble h hz]
      exact key p.2.1 fun z' hz' => h.eq_of_isDouble hz hz' ▸ p.2.2
    · rw [← funext hz.isPair.faceTime_equiv]
      exact le_iSup (fun z : {z // IsDouble z v u} =>
        comap (faceTime z.2.isPair.equiv fun _ => 0) atTop) ⟨z, hz⟩
  · rw [not_exists] at h1
    refine (cocompact_le_iSup_comap (changes v u)).trans (le_sup_of_le_left (iSup_le fun p => ?_))
    have h2 := key p.2 fun z hz => (h1 z hz).elim
    simpa only [order_of_not_isDouble h1] using h2

/-- **Far out the times are near a face** at a link if two changes in one ball happen together. -/
theorem IsDouble.cocompact_le_iSup_comap (hz : IsDouble z v u) (h : IsShort v u)
    {f : {w : Fin n → Fin (m + 2) // u < w ∧ w < v ∧ (w z.1 : ℕ) ≠ z.2 + 1} →
      EqualTimes (firstChange z) (secondChange z) (changes v u) → ℝ}
    (hf : ∀ w τ, 2 ≤ gap (changes v w.1) (changes w.1 u) τ.1 →
      f w τ = gap (changes v w.1) (changes w.1 u) τ.1) :
    cocompact (EqualTimes (firstChange z) (secondChange z) (changes v u)) ≤
      ⨆ w, comap (f w) atTop := by
  refine (cocompact_le_iSup_comap_equalTimes hz.firstChange_mem hz.secondChange_mem).trans
    (iSup_le ?_)
  rintro ⟨⟨A, B⟩, hAB, hxy⟩
  obtain ⟨w, hw, hw', rfl, rfl⟩ := h.exists_eq_changes hz.lt.le hAB fun z' hz' =>
    h.eq_of_isDouble hz hz' ▸ hxy.2
  have h1 : (w z.1 : ℕ) ≠ z.2 + 1 := fun h1 => by
    have h2 : (z.2 : ℕ) + 1 < v z.1 := by
      rw [hz.eq_add_two]
      omega
    exact absurd (secondChange_mem_changes.1 (hxy.1 (firstChange_mem_changes.2 ⟨h1.le, h2⟩))).1
      (by omega)
  exact (comap_le_comap (hf ⟨w, hw, hw', h1⟩)).trans (le_iSup (fun w => comap (f w) atTop) _)

/-- Where the faces at two links meet, these follow each other. -/
theorem le_or_le_of_le_gap (huw : u ≤ w) (hwv : w ≤ v) (huw' : u ≤ w') (hwv' : w' ≤ v)
    (h : 2 ≤ gap (changes v w) (changes w u) τ) (h' : 2 ≤ gap (changes v w') (changes w' u) τ) :
    w ≤ w' ∨ w' ≤ w := by
  by_contra! h1
  simp only [Pi.le_def, not_forall, not_le, Fin.lt_def] at h1
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h1
  have h2 : (w i : ℕ) ≤ v i := hwv i
  have h3 : (w' j : ℕ) ≤ v j := hwv' j
  have h4 : (u i : ℕ) ≤ w' i := huw' i
  have h5 : (u j : ℕ) ≤ w j := huw j
  have h6 := add_one_le_of_le_gap h (i := (j, ⟨w j, by omega⟩)) (j := (i, ⟨w' i, by omega⟩))
    (mem_changes.2 ⟨le_rfl, hj.trans_le h3⟩) (mem_changes.2 ⟨h4, hi⟩)
  have h7 := add_one_le_of_le_gap h' (i := (i, ⟨w' i, by omega⟩)) (j := (j, ⟨w j, by omega⟩))
    (mem_changes.2 ⟨le_rfl, hi.trans_le h2⟩) (mem_changes.2 ⟨h5, hj⟩)
  linarith

end Faces

end FurtherProofs.SingularCube
