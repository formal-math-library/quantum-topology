/-
The complex of the block states of a block sum.
-/
import Canon.Lemmas.Grid.Torsion.BlockInner

/-!
# The complex of the block states of a block sum

The block states of a block sum are the pairs of a state of the first diagram and one of the
inner lines of the second, and on them the differential is the sum of the two differentials: no
rectangle without `X` joins the two sorts of lines, one among the first lines sees the second
diagram as the top right square of the first, and one among the others sees the first diagram as
the bottom left corner of the second.

## Main definitions

* `Grid.Diagram.glueStates`: the pairing of the two free modules.

## Main results

* `Grid.Diagram.isInsertion_blockSum`, `Grid.Diagram.sameCycle_next_blockSum`: a block sum of
  knot diagrams is an insertion and the diagram of a knot.
* `Grid.Diagram.totalOp_glueStates`: the differential.
-/

open Fin Polynomial

namespace Grid

variable {o k : ℕ}

section Arcs

theorem inArc_castAdd_iff (a b i : Fin (o + 1)) :
    InArc (castAdd k a) (castAdd k b) (castAdd k i) ↔ InArc a b i := by
  simp only [InArc, Fin.le_def, Fin.lt_def, val_castAdd]

theorem inArc_castAdd_natAdd_iff (a b : Fin (o + 1)) (j : Fin k) :
    InArc (castAdd k a) (castAdd k b) (natAdd (o + 1) j) ↔ b < a := by
  simp only [InArc, Fin.le_def, Fin.lt_def, val_castAdd, val_natAdd]
  omega

theorem inArc_last_iff (a b : Fin (o + 1)) : InArc a b (last o) ↔ b < a := by
  simp only [InArc, Fin.le_def, Fin.lt_def, val_last]
  omega

theorem inArc_natAdd_iff (a b j : Fin k) :
    InArc (natAdd (o + 1) a) (natAdd (o + 1) b) (natAdd (o + 1) j) ↔ InArc a b j := by
  simp only [InArc, Fin.le_def, Fin.lt_def, val_natAdd]
  omega

theorem inArc_natAdd_castAdd_iff (a b : Fin k) (i : Fin (o + 1)) :
    InArc (natAdd (o + 1) a) (natAdd (o + 1) b) (castAdd k i) ↔ b < a := by
  simp only [InArc, Fin.le_def, Fin.lt_def, val_castAdd, val_natAdd]
  omega

theorem inOpenArc_castAdd_iff (a b i : Fin (o + 1)) :
    InOpenArc (castAdd k a) (castAdd k b) (castAdd k i) ↔ InOpenArc a b i := by
  simp only [InOpenArc, Fin.lt_def, val_castAdd]

theorem inOpenArc_castAdd_natAdd_iff (a b : Fin (o + 1)) (j : Fin k) :
    InOpenArc (castAdd k a) (castAdd k b) (natAdd (o + 1) j) ↔ b < a := by
  simp only [InOpenArc, Fin.lt_def, val_castAdd, val_natAdd]
  omega

theorem inOpenArc_natAdd_iff (a b j : Fin k) :
    InOpenArc (natAdd (o + 1) a) (natAdd (o + 1) b) (natAdd (o + 1) j) ↔ InOpenArc a b j := by
  simp only [InOpenArc, Fin.lt_def, val_natAdd]
  omega

theorem inOpenArc_natAdd_castAdd_iff (a b : Fin k) (i : Fin (o + 1)) :
    InOpenArc (natAdd (o + 1) a) (natAdd (o + 1) b) (castAdd k i) ↔ b < a := by
  simp only [InOpenArc, Fin.lt_def, val_castAdd, val_natAdd]
  omega

end Arcs

/-- An invariance of a proposition under a permutation off one index holds at that one too. -/
theorem apply_iff_of_forall_ne {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (f : α → Prop) (b : α) (h : ∀ i, i ≠ b → (f (p i) ↔ f i)) : f (p b) ↔ f b := by
  classical
  suffices key : ∀ g : α → Prop, (∀ i, i ≠ b → (g (p i) ↔ g i)) → g (p b) → g b from
    ⟨key f h, fun hb => by_contra fun hpb =>
      key (fun i => ¬ f i) (fun i hi => not_congr (h i hi)) hpb hb⟩
  intro g hg hpb
  by_contra hb
  set s := Finset.univ.filter g
  have hsub : (insert b s).image p ⊆ s := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hpb
    · have hi : g i := (Finset.mem_filter.1 hi).2
      exact (hg i fun e => hb (e ▸ hi)).2 hi
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ p.injective,
    Finset.card_insert_of_notMem (by simp [s, hb])] at this
  omega

namespace Diagram

theorem rectVec_eq_zero_iff {n : ℕ} {σ x : Equiv.Perm (Fin n)} {a b : Fin n} :
    rectVec σ x a b = 0 ↔ ∀ i, ¬ (InArc a b i ∧ InArc (x a) (x b) (σ i)) := by
  refine ⟨fun h i => not_inArc_of_rectVec_eq_zero h i, fun h => funext fun i => ?_⟩
  simp [rectVec, h i]

variable {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

theorem exists_blockTop_eq (h₂ : G₂.IsBlockRight) :
    ∃ l : Fin k, blockTop o k = natAdd (o + 1) l ∧ l.succ = last k := by
  have := h₂.k_ne_zero
  refine ⟨⟨k - 1, by omega⟩, blockTop_eq_natAdd (by simp only; omega), Fin.ext ?_⟩
  simp only [val_succ, val_last]
  omega

/-- A block sum is an insertion. -/
theorem isInsertion_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) :
    (blockSum G₁ h₂).IsInsertion := by
  obtain ⟨l, hl, hls⟩ := exists_blockTop_eq (o := o) h₂
  have hlow : ∀ c : Fin (o + 1 + k), (c : ℕ) < o →
      ∃ i : Fin (o + 1), i ≠ last o ∧ c = castAdd k i := fun c hc =>
    ⟨⟨c, by omega⟩, fun h => hc.ne (congrArg Fin.val h), rfl⟩
  refine ⟨h₂.k_ne_zero, ?_, ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
  · exact (blockPerm_castAdd _ _ _).trans (congrArg _ h₁)
  · have h : (tailPerm G₂.X l).succ = l.succ := by rw [succ_tailPerm _ h₂.1, hls, h₂.2.1]
    change blockPerm G₁.X (tailPerm G₂.X) _ = _
    rw [hl, blockPerm_natAdd, succ_injective _ h]
  · obtain ⟨i, hi, rfl⟩ := hlow c hc
    change (blockO G₁ G₂ _ : ℕ) ≤ o
    rw [blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun h => hi (castAdd_injective _ _ h)) (hl ▸ (castAdd_lt_natAdd _ _).ne),
      blockPerm_castAdd, val_castAdd]
    exact Nat.lt_succ_iff.1 (G₁.O i).isLt
  · obtain ⟨i, -, rfl⟩ := hlow c hc
    change (blockX G₁ G₂ _ : ℕ) ≤ o
    rw [blockX, blockPerm_castAdd, val_castAdd]
    exact Nat.lt_succ_iff.1 (G₁.X i).isLt
  · change (blockO G₁ G₂ _ : ℕ) ≤ o
    rw [blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_right, blockPerm_castAdd, val_castAdd]
    exact Nat.lt_succ_iff.1 (G₁.O _).isLt

/-- **A block sum of two knot diagrams is the diagram of a knot.** -/
theorem sameCycle_next_blockSum (h₂ : G₂.IsBlockRight)
    (hG₁ : ∀ i j, G₁.next.SameCycle i j) (hG₂ : ∀ i j, G₂.next.SameCycle i j)
    (i j : Fin (o + 1 + k)) : (blockSum G₁ h₂).next.SameCycle i j := by
  obtain ⟨l, hl, hls⟩ := exists_blockTop_eq (o := o) h₂
  set S := blockSum G₁ h₂
  set A := castAdd k (last o)
  set T := tailPerm (G₂.O * Equiv.swap 0 (last k))
  set y₂ := (tailPerm G₂.X)⁻¹ * T
  let f : Fin (o + 1 + k) → Prop := S.next.SameCycle A
  have hf : ∀ i, f (S.next i) ↔ f i := fun i => Equiv.Perm.sameCycle_apply_right
  have hA : f A := Equiv.Perm.SameCycle.refl _ _
  have hq : ∀ i, S.next (Equiv.swap A (blockTop o k) i) = blockPerm G₁.next y₂ i := by
    intro i
    change (blockX G₁ G₂)⁻¹ (blockO G₁ G₂ _) = _
    rw [blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_self, Equiv.Perm.inv_eq_iff_eq]
    induction i using Fin.addCases with
    | left i => rw [blockPerm_castAdd, blockPerm_castAdd, blockX, blockPerm_castAdd]; simp [next]
    | right j => rw [blockPerm_natAdd, blockPerm_natAdd, blockX, blockPerm_natAdd]; simp [y₂, T]
  -- the first lines
  have hne₁ : ∀ i, i ≠ last o → (f (castAdd k (G₁.next i)) ↔ f (castAdd k i)) := fun i hi => by
    rw [← hf (castAdd k i), ← blockPerm_castAdd G₁.next y₂, ← hq, Equiv.swap_apply_of_ne_of_ne
      (fun h => hi (castAdd_injective _ _ h)) (hl ▸ (castAdd_lt_natAdd _ _).ne)]
  have hall₁ : ∀ i, f (castAdd k i) := fun i => by
    have hinv : ∀ i, f (castAdd k (G₁.next i)) ↔ f (castAdd k i) := fun i => by
      by_cases hi : i = last o
      · subst hi
        exact apply_iff_of_forall_ne G₁.next (fun i => f (castAdd k i)) _ hne₁
      · exact hne₁ i hi
    obtain ⟨e, -, -, he⟩ := (hG₁ (last o) i).exists_pow_eq''
    subst he
    induction e with
    | zero => simpa using hA
    | succ e ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hinv _).2 ih
  have htop : f (blockTop o k) := by
    rw [← hf, show S.next (blockTop o k) = castAdd k (G₁.next (last o)) by
      rw [← blockPerm_castAdd G₁.next y₂, ← hq, Equiv.swap_apply_left]]
    exact hall₁ _
  -- the other lines, with a line for the corner
  let f₂ : Fin (k + 1) → Prop := Fin.cases (f (blockTop o k)) fun j => f (natAdd (o + 1) j)
  have hy₂ : ∀ j : Fin k, (y₂ j).succ = G₂.next (Equiv.swap 0 (last k) j.succ) := fun j => by
    rw [← G₂.X.injective.eq_iff, ← succ_tailPerm _ h₂.1]
    simp [y₂, T, next, succ_tailPerm _ h₂.O_mul_swap_zero]
  have hinv₂ : ∀ i, f₂ (G₂.next i) ↔ f₂ i := by
    intro i
    by_cases hi : i = last k
    · subst hi
      rw [show G₂.next (last k) = 0 by
        rw [next, Equiv.Perm.mul_apply, h₂.2.2, Equiv.Perm.inv_eq_iff_eq, h₂.1], ← hls]
      simp only [f₂, cases_zero, cases_succ, ← hl]
    · induction i using Fin.cases with
      | zero =>
        have h := hy₂ l
        rw [hls, Equiv.swap_apply_right] at h
        rw [← h]
        simp only [f₂, cases_zero, cases_succ]
        rw [← blockPerm_natAdd G₁.next y₂, ← hq, ← hl, Equiv.swap_apply_right, hf]
        exact iff_of_true hA htop
      | succ j =>
        have hj : j ≠ l := fun h => hi (h ▸ hls)
        have h := hy₂ j
        rw [Equiv.swap_apply_of_ne_of_ne (succ_ne_zero _) hi] at h
        rw [← h]
        simp only [f₂, cases_succ]
        rw [← blockPerm_natAdd G₁.next y₂, ← hq, Equiv.swap_apply_of_ne_of_ne
          (castAdd_lt_natAdd _ _).ne' (hl ▸ fun h => hj (natAdd_injective _ _ h)), hf]
  have hall₂ : ∀ i, f₂ i := fun i => by
    obtain ⟨e, -, -, he⟩ := (hG₂ 0 i).exists_pow_eq''
    subst he
    induction e with
    | zero => simpa [f₂] using htop
    | succ e ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hinv₂ _).2 ih
  have hall : ∀ i, f i := fun i => by
    induction i using Fin.addCases with
    | left i => exact hall₁ i
    | right j => simpa [f₂] using hall₂ j.succ
  exact (hall i).symm.trans (hall j)

/-- A rectangle among the first lines counts as in the first diagram. -/
theorem outer_rect_iff (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight)
    (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) (a b : Fin (o + 1)) :
    (castAdd k a ≠ castAdd k b ∧
        (∀ i, InOpenArc (castAdd k a) (castAdd k b) i →
          ¬ InOpenArc (blockPerm x y (castAdd k a)) (blockPerm x y (castAdd k b))
            (blockPerm x y i)) ∧
        rectVec (blockSum G₁ h₂).X (blockPerm x y) (castAdd k a) (castAdd k b) = 0) ↔
      a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        rectVec G₁.X x a b = 0 := by
  simp only [rectVec_eq_zero_iff, forall_fin_add (m := o + 1) (n := k)]
  change (_ ∧ _ ∧ (∀ i, ¬ (_ ∧ InArc _ _ (blockX G₁ G₂ _))) ∧
    ∀ j, ¬ (_ ∧ InArc _ _ (blockX G₁ G₂ _))) ↔ _
  simp only [blockX, blockPerm_castAdd, blockPerm_natAdd, inArc_castAdd_iff,
    inArc_castAdd_natAdd_iff, inOpenArc_castAdd_iff, inOpenArc_castAdd_natAdd_iff, ne_eq,
    (castAdd_injective _ _).eq_iff]
  have hc : (∀ i, ¬ (InArc a b i ∧ InArc (x a) (x b) (G₁.X i))) → ¬ (b < a ∧ x b < x a) := by
    intro h hba
    refine h (last o) ⟨(inArc_last_iff _ _).2 hba.1, ?_⟩
    rw [show G₁.X (last o) = last o from h₁, inArc_last_iff]
    exact hba.2
  exact ⟨fun ⟨h1, ⟨h2, _⟩, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, ⟨h2, fun _ h h' => hc h3 ⟨h, h'⟩⟩, h3, fun _ => hc h3⟩⟩

/-- A rectangle among the first lines has as many `O`s as in the first diagram. -/
theorem rectNumO_outer (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight)
    (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) {a b : Fin (o + 1)}
    (hv : rectVec G₁.X x a b = 0) :
    (blockSum G₁ h₂).rectNumO (blockPerm x y) (castAdd k a) (castAdd k b) =
      G₁.rectNumO x a b := by
  obtain ⟨l, hl, -⟩ := exists_blockTop_eq (o := o) h₂
  have hc : ¬ (InArc a b (last o) ∧ InArc (x a) (x b) (last o)) := by
    have := not_inArc_of_rectVec_eq_zero hv (last o)
    rwa [show G₁.X (last o) = last o from h₁] at this
  simp only [rectNumO, Finset.card_filter]
  rw [← Equiv.sum_comp (Equiv.swap (castAdd k (last o)) (blockTop o k)), Fin.sum_univ_add]
  simp only [blockSum, blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_self, blockPerm_castAdd,
    blockPerm_natAdd, inArc_castAdd_iff, inArc_castAdd_natAdd_iff]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_eq_zero fun j _ => if_neg fun h => hc ⟨?_, (inArc_last_iff _ _).2 h.2⟩)).trans
    (add_zero _)
  · refine if_congr (and_congr_left fun _ => ?_) rfl rfl
    by_cases hi : i = last o
    · subst hi
      rw [Equiv.swap_apply_left, hl, inArc_castAdd_natAdd_iff, inArc_last_iff]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi (castAdd_injective _ _ h))
        (hl ▸ (castAdd_lt_natAdd _ _).ne), inArc_castAdd_iff]
  · have h := h.1
    rw [inArc_last_iff]
    by_cases hj : j = l
    · subst hj
      rw [← hl, Equiv.swap_apply_right, inArc_castAdd_iff, inArc_last_iff] at h
      exact h
    · rwa [Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd _ _).ne'
        (hl ▸ fun h => hj (natAdd_injective _ _ h)), inArc_castAdd_natAdd_iff] at h

section Inner

variable {D : Diagram (o + 1 + k)} {p : Equiv.Perm (Fin (o + 1))} {q : Equiv.Perm (Fin k)}

/-- A rectangle among the lines of the block sees the rest as one corner. -/
theorem inner_rect_iff (hX : D.X = blockPerm p q) (x : Equiv.Perm (Fin (o + 1)))
    (y : Equiv.Perm (Fin k)) (a b : Fin k) :
    (natAdd (o + 1) a ≠ natAdd (o + 1) b ∧
        (∀ i, InOpenArc (natAdd (o + 1) a) (natAdd (o + 1) b) i →
          ¬ InOpenArc (blockPerm x y (natAdd (o + 1) a)) (blockPerm x y (natAdd (o + 1) b))
            (blockPerm x y i)) ∧
        rectVec D.X (blockPerm x y) (natAdd (o + 1) a) (natAdd (o + 1) b) = 0) ↔
      a ≠ b ∧ (∀ j, InOpenArc a b j → ¬ InOpenArc (y a) (y b) (y j)) ∧
        (∀ j, ¬ (InArc a b j ∧ InArc (y a) (y b) (q j))) ∧ ¬ (b < a ∧ y b < y a) := by
  simp only [rectVec_eq_zero_iff, hX, forall_fin_add (m := o + 1) (n := k)]
  simp only [blockPerm_castAdd, blockPerm_natAdd, inArc_natAdd_iff,
    inArc_natAdd_castAdd_iff, inOpenArc_natAdd_iff, inOpenArc_natAdd_castAdd_iff, ne_eq,
    (natAdd_injective _ _).eq_iff, forall_const, not_and]
  tauto

/-- The `O`s of a rectangle among the lines of the block. -/
theorem rectNumO_inner {p' : Equiv.Perm (Fin (o + 1))} {T : Equiv.Perm (Fin k)} {l : Fin k}
    (hl : blockTop o k = natAdd (o + 1) l)
    (hO : D.O = blockPerm p' T * Equiv.swap (castAdd k (last o)) (blockTop o k))
    (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) {a b : Fin k}
    (hc : ¬ (b < a ∧ y b < y a)) :
    D.rectNumO (blockPerm x y) (natAdd (o + 1) a) (natAdd (o + 1) b) =
      (if InArc a b l ∧ y b < y a then 1 else 0) + ∑ j, if (if j = l then b < a else InArc a b j) ∧
        InArc (y a) (y b) (T j) then 1 else 0 := by
  simp only [rectNumO, Finset.card_filter, hO]
  rw [← Equiv.sum_comp (Equiv.swap (castAdd k (last o)) (blockTop o k)), Fin.sum_univ_add]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self, blockPerm_castAdd, blockPerm_natAdd,
    inArc_natAdd_iff, inArc_natAdd_castAdd_iff]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fintype.sum_eq_single (last o) fun i hi => if_neg ?_]
    · refine if_congr (and_congr_left fun _ => ?_) rfl rfl
      rw [Equiv.swap_apply_left, hl, inArc_natAdd_iff]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi (castAdd_injective _ _ h))
        (hl ▸ (castAdd_lt_natAdd _ _).ne), inArc_natAdd_castAdd_iff]
      exact hc
  · refine if_congr (and_congr_left fun _ => ?_) rfl rfl
    split_ifs with hj
    · subst hj
      rw [← hl, Equiv.swap_apply_right, inArc_natAdd_castAdd_iff]
    · rw [Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd _ _).ne'
        (hl ▸ fun h => hj (natAdd_injective _ _ h)), inArc_natAdd_iff]

theorem shiftIndex_X_eq (h₂ : G₂.IsBlockRight) :
    (shiftIndex G₂).X = blockPerm 1 (tailPerm G₂.X) := by
  ext i
  rw [val_shiftIndex_X]
  induction i using Fin.addCases with
  | left i =>
    rw [show (⟨(castAdd k i : ℕ), _⟩ : Fin (k + 1)) = 0 from Fin.ext (by simp), h₂.1]
    simp
  | right j =>
    rw [show (⟨(natAdd (0 + 1) j : ℕ), _⟩ : Fin (k + 1)) = j.succ from Fin.ext (by simp; omega),
      ← succ_tailPerm _ h₂.1]
    simp
    omega

theorem shiftIndex_O_eq (h₂ : G₂.IsBlockRight) :
    (shiftIndex G₂).O = blockPerm 1 (tailPerm (G₂.O * Equiv.swap 0 (last k))) *
      Equiv.swap (castAdd k (last 0)) (blockTop 0 k) := by
  obtain ⟨l, hl, hls⟩ := exists_blockTop_eq (o := 0) h₂
  have hO := h₂.O_mul_swap_zero
  rw [eq_comm, ← eq_mul_inv_iff_mul_eq, Equiv.swap_inv]
  ext i
  rw [Equiv.Perm.mul_apply, val_shiftIndex_O]
  induction i using Fin.addCases with
  | left i =>
    obtain rfl : i = last 0 := Subsingleton.elim (α := Fin 1) _ _
    simp only [Equiv.swap_apply_left, blockPerm_castAdd]
    rw [show (⟨(blockTop 0 k : ℕ), _⟩ : Fin (k + 1)) = last k from Fin.ext (by simp), h₂.2.2]
    simp
  | right j =>
    rw [blockPerm_natAdd]
    have h := congrArg Fin.val (succ_tailPerm _ hO j)
    simp only [val_succ, Equiv.Perm.mul_apply] at h
    rw [val_natAdd, show (0 + 1 + (tailPerm (G₂.O * Equiv.swap 0 (last k)) j : ℕ)) =
      (tailPerm (G₂.O * Equiv.swap 0 (last k)) j : ℕ) + 1 by omega, h]
    congr 2
    by_cases hj : j = l
    · subst hj
      rw [hls, Equiv.swap_apply_right]
      ext
      simp [← hl]
    · rw [Equiv.swap_apply_of_ne_of_ne (succ_ne_zero _)
        (fun h => hj (succ_injective _ (h.trans hls.symm)))]
      ext
      change _ = ((Equiv.swap _ _ _ : Fin (0 + 1 + k)) : ℕ)
      rw [Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd (last 0) j).ne'
        (hl ▸ fun h => hj (natAdd_injective _ _ h))]
      simp only [val_succ, val_natAdd]
      omega

end Inner

/-- A state of each part as a state of the whole, on the free modules. -/
noncomputable def glueStates (o k : ℕ) :
    States (o + 1) →ₗ[(ZMod 2)[X]] States k →ₗ[(ZMod 2)[X]] States (o + 1 + k) :=
  Finsupp.linearCombination (ZMod 2)[X] fun x =>
    Finsupp.lmapDomain (ZMod 2)[X] (ZMod 2)[X] (blockPerm x)

theorem glueStates_single (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k))
    (p q : (ZMod 2)[X]) :
    glueStates o k (Finsupp.single x p) (Finsupp.single y q) =
      Finsupp.single (blockPerm x y) (p * q) := by
  simp [glueStates, Finsupp.mapDomain_single]

/-- **The differential of the block states is the sum of the differentials of the parts.** -/
theorem totalOp_glueStates (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) (w : States (o + 1))
    (v : States k) :
    (blockSum G₁ h₂).totalOp 0 (glueStates o k w v) =
      glueStates o k (G₁.totalOp 0 w) v + glueStates o k w (innerOp (shiftIndex G₂) v) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  | single x p =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | single y q =>
      rw [← Finsupp.smul_single_one x p, ← Finsupp.smul_single_one y q]
      simp only [map_smul, LinearMap.smul_apply]
      rw [← smul_add, ← smul_add, glueStates_single, mul_one, totalOp_single, one_smul,
        totalOp_single, one_smul, innerOp, Finsupp.linearCombination_single, one_smul]
      congr 2
      simp only [map_sum, LinearMap.sum_apply, Fin.sum_univ_add (a := o + 1) (b := k),
        Finset.sum_add_distrib]
      have hS := isInsertion_blockSum h₁ h₂
      have hxy := isBlockState_blockPerm x y
      obtain ⟨l, hl, -⟩ := exists_blockTop_eq (o := o) h₂
      obtain ⟨l₀, hl₀, hls₀⟩ := exists_blockTop_eq (o := 0) h₂
      obtain rfl : l₀ = l := Fin.ext (by
        have h := congrArg Fin.val hl
        have h' := congrArg Fin.val hl₀
        simp only [val_blockTop, val_natAdd] at h h'
        omega)
      have hcross : ∀ a b, (castAdd k a ≠ natAdd (o + 1) b) ∧
          rectVec (blockSum G₁ h₂).X (blockPerm x y) (castAdd k a) (natAdd (o + 1) b) ≠ 0 ∧
          rectVec (blockSum G₁ h₂).X (blockPerm x y) (natAdd (o + 1) b) (castAdd k a) ≠ 0 :=
        fun a b => ⟨(castAdd_lt_natAdd a b).ne, fun hv => by
          have := (hS.le_iff_le hxy hv).1 (by simp only [val_castAdd]; omega)
          simp only [val_natAdd] at this
          omega, fun hv => by
          have := (hS.le_iff_le hxy hv).2 (by simp only [val_castAdd]; omega)
          simp only [val_natAdd] at this
          omega⟩
      rw [Finset.sum_eq_zero (f := fun i => ∑ j, ite (castAdd k i ≠ natAdd (o + 1) j ∧ _) _ _)
          fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h => (hcross a b).2.1 h.2.2,
        Finset.sum_eq_zero (f := fun j => ∑ i, ite (natAdd (o + 1) j ≠ castAdd k i ∧ _) _ _)
          fun b _ => Finset.sum_eq_zero fun a _ => if_neg fun h => (hcross a b).2.2 h.2.2,
        add_zero, zero_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
        (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
      · rw [apply_ite (glueStates o k), map_zero,
          apply_ite fun g : States k →ₗ[(ZMod 2)[X]] States (o + 1 + k) => g (Finsupp.single y 1),
          LinearMap.zero_apply]
        refine if_ctx_congr (outer_rect_iff h₁ h₂ x y a b) (fun h => ?_) fun _ => rfl
        rw [glueStates_single, mul_one, blockPerm_mul_swap_castAdd,
          rectNumO_outer h₁ h₂ x y h.2.2]
      · rw [apply_ite (glueStates o k (Finsupp.single x 1)), map_zero]
        have hO : (blockSum G₁ h₂).O = blockPerm G₁.O _ * _ := rfl
        refine if_ctx_congr ((inner_rect_iff rfl x y a b).trans
          (inner_rect_iff (shiftIndex_X_eq h₂) 1 y a b).symm) (fun h => ?_) fun _ => rfl
        have hc := ((inner_rect_iff (shiftIndex_X_eq h₂) 1 y a b).1 h).2.2.2
        rw [glueStates_single, one_mul, blockPerm_mul_swap_natAdd, rectNumO_inner hl hO x y hc,
          rectNumO_inner hl₀ (shiftIndex_O_eq h₂) 1 y hc]

end Diagram

end Grid
