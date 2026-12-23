/-
The Maslov and Alexander functions of the block states of a block sum.
-/
import Canon.Lemmas.Grid.Concordance.PlacementDegree
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.StabilizationMaslov
import Canon.Lemmas.Grid.Torsion.BlockSumComplex
import Mathlib.Tactic.Ring

/-!
# The gradings of the block states

A block state of a block sum of `G₁` and `G₂` is a pair of a state `x` of `G₁` and a permutation
`y` of the lines of `G₂` other than the first; `y` is read as the state of `G₂` with the point at
the lower left corner and the points of `y` on the other lines.  The Maslov function of the pair
is the sum of the Maslov functions of the two states.  For diagrams of knots the total Alexander
function is the sum of the two as well.

## Main definitions

* `GridConcordance.cornerState`: the state of `G₂` through the lower left corner.

## Main results

* `GridConcordance.maslov_blockSum`, `GridConcordance.totalAlexander_blockSum`.
* `GridConcordance.maslov_blockSum_of_exchange`,
  `GridConcordance.totalAlexander_blockSum_of_exchange`: the same when both kinds of decorations
  are exchanged in the three diagrams.
-/

open Fin Equiv Finset

namespace GridConcordance

open Grid

variable {n o k : ℕ}

/-- The state of a diagram of size `k + 1` with a point at the lower left corner and the points
of `y` on the other lines. -/
def cornerState (y : Perm (Fin k)) : Perm (Fin (k + 1)) :=
  Perm.decomposeFin.symm (0, y)

/-- The corner state has a point at the lower left corner. -/
@[simp]
theorem cornerState_zero (y : Perm (Fin k)) : cornerState y 0 = 0 :=
  Perm.decomposeFin_symm_apply_zero 0 y

/-- On the other lines the corner state has the points of the permutation. -/
@[simp]
theorem cornerState_succ (y : Perm (Fin k)) (j : Fin k) : cornerState y j.succ = (y j).succ := by
  simp [cornerState]

/-- A permutation that fixes `0` is the corner state of its tail. -/
theorem cornerState_tailPerm {σ : Perm (Fin (k + 1))} (h : σ 0 = 0) :
    cornerState (Diagram.tailPerm σ) = σ := by
  ext i
  induction i using Fin.cases with
  | zero => simp [h]
  | succ j => rw [cornerState_succ, Diagram.succ_tailPerm σ h]

/-- A sum over the indices of a block splits into the two parts. -/
theorem sum_block {M : Type*} [AddCommMonoid M] (f : Fin (o + 1 + k) → M) :
    ∑ i, f i = ∑ i, f (castAdd k i) + ∑ j, f (natAdd (o + 1) j) :=
  Fin.sum_univ_add f

/-- A double sum over the indices of a block splits into four parts. -/
theorem sum_sum_block {M : Type*} [AddCommMonoid M] (f : Fin (o + 1 + k) → Fin (o + 1 + k) → M) :
    ∑ i, ∑ j, f i j =
      (∑ i, ∑ j, f (castAdd k i) (castAdd k j) + ∑ i, ∑ j, f (castAdd k i) (natAdd (o + 1) j)) +
        (∑ i, ∑ j, f (natAdd (o + 1) i) (castAdd k j) +
          ∑ i, ∑ j, f (natAdd (o + 1) i) (natAdd (o + 1) j)) := by
  simp only [sum_block, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- A double sum over `Fin (k + 1)` splits off the first index. -/
theorem sum_sum_succ {M : Type*} [AddCommMonoid M] (f : Fin (k + 1) → Fin (k + 1) → M) :
    ∑ i, ∑ j, f i j =
      (f 0 0 + ∑ j : Fin k, f 0 j.succ) +
        (∑ i : Fin k, f i.succ 0 + ∑ i : Fin k, ∑ j : Fin k, f i.succ j.succ) := by
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- A permutation made of two parts on the indices of the first part. -/
theorem val_blockPerm_castAdd (a : Perm (Fin (o + 1))) (b : Perm (Fin k)) (i : Fin (o + 1)) :
    (Diagram.blockPerm a b (castAdd k i) : ℕ) = a i := by simp

/-- A permutation made of two parts on the indices of the second part. -/
theorem val_blockPerm_natAdd (a : Perm (Fin (o + 1))) (b : Perm (Fin k)) (j : Fin k) :
    (Diagram.blockPerm a b (natAdd (o + 1) j) : ℕ) = o + 1 + b j := by simp

/-- The Maslov count of two placements made of two parts is the sum of the counts of the parts. -/
theorem maslovSum_blockPerm (a x : Perm (Fin (o + 1))) (b y : Perm (Fin k)) :
    maslovSum ⇑(Diagram.blockPerm a b) ⇑(Diagram.blockPerm x y) =
      maslovSum ⇑a ⇑x + maslovSum ⇑b ⇑y := by
  unfold maslovSum
  simp only [sum_block, Finset.sum_add_distrib, Fin.lt_def, Fin.le_def,
    val_blockPerm_castAdd, val_blockPerm_natAdd, val_castAdd, val_natAdd]
  have h₂ : ∀ (i : Fin (o + 1)) (j : Fin k),
      ((i : ℕ) < o + 1 + j) ∧ ((i : ℕ) ≤ o + 1 + j) := fun i j => by omega
  have h₃ : ∀ u : ℕ, ∀ i : Fin (o + 1), ¬ (o + 1 + u < i) ∧ ¬ (o + 1 + u ≤ i) :=
    fun u i => by omega
  simp only [h₂, h₃, true_and, false_and, if_true, if_false, Nat.add_lt_add_iff_left,
    Nat.add_le_add_iff_left, sub_self, Finset.sum_const_zero, add_zero]
  simp
  ring

/-- The Maslov count at a corner state, for a placement that fixes `0`. -/
theorem maslovSum_cornerState (b y : Perm (Fin k)) :
    maslovSum ⇑(cornerState b) ⇑(cornerState y) = maslovSum ⇑b ⇑y - 1 := by
  unfold maslovSum
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib, Fin.lt_def, Fin.le_def,
    cornerState_zero, cornerState_succ, val_zero, val_succ]
  simp
  ring

/-- The Maslov count of a placement with its columns permuted, reindexed. -/
theorem maslovSum_mul (σ s z : Perm (Fin n)) :
    maslovSum ⇑(σ * s⁻¹) ⇑z =
      ∑ i, ∑ j, ((if i < j ∧ z i < z j then (1 : ℤ) else 0)
        - (if i ≤ s j ∧ z i ≤ σ j then 1 else 0)
        - (if s i < j ∧ σ i < z j then 1 else 0)
        + (if s i < s j ∧ σ i < σ j then 1 else 0)) := by
  unfold maslovSum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp s (fun j => if i ≤ j ∧ z i ≤ (σ * s⁻¹) j then (1 : ℤ) else 0)]
      simp
    · rw [← Equiv.sum_comp s (fun i => ∑ j, if i < j ∧ (σ * s⁻¹) i < z j then (1 : ℤ) else 0)]
      simp
  · rw [← Equiv.sum_comp s
      (fun i => ∑ j, if i < j ∧ (σ * s⁻¹) i < (σ * s⁻¹) j then (1 : ℤ) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp s]
    simp

/-- The column of a decoration of the block sum that comes from a column of the first part. -/
theorem val_swap_castAdd (i : Fin (o + 1)) :
    (swap (castAdd k (last o)) (Diagram.blockTop o k) (castAdd k i) : ℕ) =
      if (i : ℕ) = o then o + k else i := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, val_castAdd, val_last, Diagram.val_blockTop]
  split_ifs <;> simp
  omega

/-- The column of a decoration of the block sum that comes from a column of the second part. -/
theorem val_swap_natAdd (j : Fin k) :
    (swap (castAdd k (last o)) (Diagram.blockTop o k) (natAdd (o + 1) j) : ℕ) =
      if (j : ℕ) + 1 = k then o else o + 1 + j := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, val_castAdd, val_natAdd, val_last, Diagram.val_blockTop]
  split_ifs <;> simp <;> omega

/-- The column of a decoration of the second diagram after the exchange of its first and last
columns. -/
theorem val_swap_succ (j : Fin k) :
    (swap 0 (last k) j.succ : ℕ) = if (j : ℕ) + 1 = k then 0 else (j : ℕ) + 1 := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

variable {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

/-- **The Maslov function of a block state is the sum** of the Maslov functions of the two
states. -/
theorem maslov_blockSum (h₂ : G₂.IsBlockRight) (x : Perm (Fin (o + 1))) (y : Perm (Fin k)) :
    (Diagram.blockSum G₁ h₂).maslov (Diagram.blockPerm x y) =
      G₁.maslov x + G₂.maslov (cornerState y) := by
  set t := Diagram.tailPerm (G₂.O * swap 0 (last k)) with ht
  have hk := h₂.k_ne_zero
  have hO : G₂.O = cornerState t * (swap 0 (last k))⁻¹ := by
    rw [ht, cornerState_tailPerm h₂.O_mul_swap_zero, mul_inv_cancel_right]
  have hblock : (Diagram.blockSum G₁ h₂).O =
      Diagram.blockPerm G₁.O t * (swap (castAdd k (last o)) (Diagram.blockTop o k))⁻¹ := by
    rw [Equiv.swap_inv]; rfl
  rw [Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum,
    hblock, hO, maslovSum_mul, maslovSum_mul]
  unfold maslovSum
  rw [sum_sum_block, sum_sum_succ (k := k)]
  clear_value t
  have key : ∀ a b c d a' p q r e : ℤ, b = 0 → c = 0 → p = -1 → q = 0 → r = 0 → a = a' → d = e →
      a + b + (c + d) + 1 = a' + 1 + (p + q + (r + e) + 1) := by intros; linarith
  apply key
  on_goal 4 => refine Finset.sum_eq_zero fun j _ => ?_
  on_goal 5 => refine Finset.sum_eq_zero fun i _ => ?_
  on_goal 1 => refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  on_goal 2 => refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  on_goal 6 => refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  on_goal 7 => refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  all_goals
    simp only [Fin.lt_def, Fin.le_def, val_blockPerm_castAdd, val_blockPerm_natAdd,
      cornerState_zero, cornerState_succ, val_swap_castAdd, val_swap_natAdd, val_swap_succ,
      Equiv.swap_apply_left, val_castAdd, val_natAdd, val_zero, val_succ, val_last]
  · have h1 : ∀ p : Fin k, (i : ℕ) ≤ o ∧ (x i : ℕ) < o + 1 + p ∧ (G₁.O i : ℕ) < o + 1 + p :=
      fun p => by omega
    simp only [(h1 (y j)).2, (h1 (t j)).2, Nat.le_of_lt, and_true]
    by_cases hi : (i : ℕ) = o <;> by_cases hj : (j : ℕ) + 1 = k <;>
      simp only [hi, hj, if_true, if_false] <;> split_ifs <;> omega
  · have h1 : ∀ p : Fin k, ∀ r : Fin (o + 1),
        ¬ o + 1 + (p : ℕ) < r ∧ ¬ o + 1 + (p : ℕ) ≤ r := fun p r => by omega
    simp only [h1, and_false, if_false]
    norm_num
  · simp
  · simp only [Nat.zero_le, and_self, Nat.succ_pos, and_true, if_true]
    by_cases hj : (j : ℕ) + 1 = k <;> simp only [hj, if_true, if_false] <;> split_ifs <;> omega
  · simp
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_ <;>
      refine if_congr (and_congr ?_ Iff.rfl) rfl rfl <;> split_ifs <;> omega
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_ <;>
      refine if_congr (and_congr ?_ ?_) rfl rfl <;> (try split_ifs) <;> omega

/-- The Maslov count of the `X`s at a block state is the sum of the counts, up to the one of the
shared square. -/
theorem maslovSum_X_blockSum (h₂ : G₂.IsBlockRight) (x : Perm (Fin (o + 1))) (y : Perm (Fin k)) :
    maslovSum ⇑(Diagram.blockSum G₁ h₂).X ⇑(Diagram.blockPerm x y) =
      maslovSum ⇑G₁.X ⇑x + maslovSum ⇑G₂.X ⇑(cornerState y) + 1 := by
  conv_rhs => rw [← cornerState_tailPerm h₂.1, maslovSum_cornerState]
  change maslovSum ⇑(Diagram.blockPerm G₁.X (Diagram.tailPerm G₂.X)) _ = _
  rw [maslovSum_blockPerm]
  ring

/-- A diagram of a knot has one component. -/
theorem card_component_eq_one {G : Diagram n} (i : Fin n) (hG : ∀ i j, G.next.SameCycle i j) :
    Fintype.card G.Component = 1 := by
  have := Diagram.subsingleton_component_of_forall_comp_eq G fun i j =>
    G.comp_eq_comp_iff.2 (hG i j)
  exact Fintype.card_eq_one_iff.2 ⟨G.comp i, fun c => Subsingleton.elim _ _⟩

/-- For diagrams of knots the total Alexander function of a block state is the sum. -/
theorem totalAlexander_blockSum (h₂ : G₂.IsBlockRight)
    (hG₁ : ∀ i j, G₁.next.SameCycle i j) (hG₂ : ∀ i j, G₂.next.SameCycle i j)
    (x : Perm (Fin (o + 1))) (y : Perm (Fin k)) :
    (Diagram.blockSum G₁ h₂).totalAlexander (Diagram.blockPerm x y) =
      G₁.totalAlexander x + G₂.totalAlexander (cornerState y) := by
  have h := maslov_blockSum (G₁ := G₁) h₂ x y
  rw [Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum] at h
  have hX := maslovSum_X_blockSum (G₁ := G₁) h₂ x y
  have e := (Diagram.blockSum G₁ h₂).two_mul_totalAlexander_add (Diagram.blockPerm x y)
  have e₁ := G₁.two_mul_totalAlexander_add x
  have e₂ := G₂.two_mul_totalAlexander_add (cornerState y)
  rw [card_component_eq_one (Diagram.blockTop o k)
    (Diagram.sameCycle_next_blockSum h₂ hG₁ hG₂)] at e
  rw [card_component_eq_one 0 hG₁] at e₁
  rw [card_component_eq_one 0 hG₂] at e₂
  push_cast at e e₁ e₂
  linarith

/-- With the decorations exchanged in the three diagrams, the Maslov function of a block state is
again the sum. -/
theorem maslov_blockSum_of_exchange (h₂ : G₂.IsBlockRight) {G : Diagram (o + 1 + k)}
    {F₁ : Diagram (o + 1)} {F₂ : Diagram (k + 1)} (hG : G.O = (Diagram.blockSum G₁ h₂).X)
    (hF₁ : F₁.O = G₁.X) (hF₂ : F₂.O = G₂.X) (x : Perm (Fin (o + 1))) (y : Perm (Fin k)) :
    G.maslov (Diagram.blockPerm x y) = F₁.maslov x + F₂.maslov (cornerState y) := by
  rw [Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum, hG,
    hF₁, hF₂, maslovSum_X_blockSum h₂]
  ring

/-- Exchanging the decorations of a diagram of a knot negates the total Alexander function, up to
the number of columns less one. -/
theorem totalAlexander_of_exchange {G H : Diagram n} (hO : G.O = H.X) (hX : G.X = H.O)
    (i : Fin n) (hH : ∀ i j, H.next.SameCycle i j) (x : Perm (Fin n)) :
    G.totalAlexander x + H.totalAlexander x + ((n : ℤ) - 1) = 0 := by
  have hG : ∀ i j, G.next.SameCycle i j := fun i j => G.comp_eq_comp_iff.1
    ((Diagram.comp_eq_comp_iff_of_exchange hO hX i j).2 (H.comp_eq_comp_iff.2 (hH i j)))
  have e₁ := G.two_mul_totalAlexander_add x
  have e₂ := H.two_mul_totalAlexander_add x
  rw [hO, hX, card_component_eq_one i hG] at e₁
  rw [card_component_eq_one i hH] at e₂
  push_cast at e₁ e₂
  linarith

/-- With the decorations exchanged in three diagrams of knots, the total Alexander function of a
block state is again the sum. -/
theorem totalAlexander_blockSum_of_exchange (h₂ : G₂.IsBlockRight) {G : Diagram (o + 1 + k)}
    {F₁ : Diagram (o + 1)} {F₂ : Diagram (k + 1)} (hGO : G.O = (Diagram.blockSum G₁ h₂).X)
    (hGX : G.X = (Diagram.blockSum G₁ h₂).O) (hF₁O : F₁.O = G₁.X) (hF₁X : F₁.X = G₁.O)
    (hF₂O : F₂.O = G₂.X) (hF₂X : F₂.X = G₂.O)
    (hG₁ : ∀ i j, G₁.next.SameCycle i j) (hG₂ : ∀ i j, G₂.next.SameCycle i j)
    (x : Perm (Fin (o + 1))) (y : Perm (Fin k)) :
    G.totalAlexander (Diagram.blockPerm x y) =
      F₁.totalAlexander x + F₂.totalAlexander (cornerState y) := by
  have e := totalAlexander_of_exchange hGO hGX (Diagram.blockTop o k)
    (Diagram.sameCycle_next_blockSum h₂ hG₁ hG₂) (Diagram.blockPerm x y)
  have e₁ := totalAlexander_of_exchange hF₁O hF₁X 0 hG₁ x
  have e₂ := totalAlexander_of_exchange hF₂O hF₂X 0 hG₂ (cornerState y)
  have h := totalAlexander_blockSum (G₁ := G₁) h₂ hG₁ hG₂ x y
  push_cast at e e₁ e₂
  linarith

end GridConcordance
