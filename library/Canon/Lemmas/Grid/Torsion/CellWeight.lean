/-
Rectangle counts weighted by the multiplicities at chosen cells, on the grid complexes over the
field with two elements.
-/
import Canon.Lemmas.Grid.BlockedSq
import Canon.Lemmas.Grid.WeightedChainOp
import Mathlib.Data.ZMod.Basic

/-!
# Rectangle counts weighted by cells

Over the field with two elements, let `c` be a function on the cells of a grid diagram `G` and
`Z` a set of columns.  The operator `Grid.Diagram.cellOp` counts every empty rectangle without
`X` and without `O` of `Z` with the sum of `c` over its cells.  It is a chain map, and its class
up to homotopy is unchanged when `c` is changed by the four corners of a box.  For `Z` the set of
all columns it is the action of a class of the first homology of the torus minus the link on the
tilde complex.

## Main results

* `Grid.Diagram.markOp`: counts of rectangles without `X` and without `O` of `Z`, with weights.
* `Grid.Diagram.blockedBoundary_comp_cellOp`: the weighted count is a chain map.
* `Grid.Diagram.cellOp_eq_zero_of_marked`: a cell with a blocked marking weighs nothing.
* `Grid.Diagram.cellOp_box`: the weights of the four corners of a box are null-homotopic.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The sum of a function on the cells over a 2-chain, modulo two. -/
def chainWeight (c : Fin n × Fin n → ZMod 2) (C : Fin n × Fin n → ℤ) : ZMod 2 :=
  ∑ p, c p * (C p : ZMod 2)

theorem chainWeight_add (c : Fin n × Fin n → ZMod 2) (C D : Fin n × Fin n → ℤ) :
    chainWeight c (C + D) = chainWeight c C + chainWeight c D := by
  simp [chainWeight, mul_add, Finset.sum_add_distrib]

theorem add_chainWeight (c d : Fin n × Fin n → ZMod 2) (C : Fin n × Fin n → ℤ) :
    chainWeight (c + d) C = chainWeight c C + chainWeight d C := by
  simp [chainWeight, add_mul, Finset.sum_add_distrib]

theorem chainWeight_single (p : Fin n × Fin n) (C : Fin n × Fin n → ℤ) :
    chainWeight (Pi.single p 1) C = (C p : ZMod 2) := by
  simp [chainWeight, Pi.single_apply]

/-- The number of points of a state in a box, modulo two, the box being between the circles that
follow the columns `a₁`, `a₂` and between those that follow the rows `b₁`, `b₂`. -/
def boxCount (a₁ a₂ b₁ b₂ : Fin n) (x : Equiv.Perm (Fin n)) : ZMod 2 :=
  ∑ i, ((if i ≤ a₁ then 1 else 0) + if i ≤ a₂ then 1 else 0) *
    ((if x i ≤ b₁ then 1 else 0) + if x i ≤ b₂ then 1 else 0)

/-- The multiplicities of a rectangle at the four corners of a box add up to the change of the
number of points in the box. -/
theorem boxCount_src_add_tgt (a₁ a₂ b₁ b₂ : Fin n) (r : EmptyRectB n) :
    boxCount a₁ a₂ b₁ b₂ r.src + boxCount a₁ a₂ b₁ b₂ r.tgt =
      chainWeight (Pi.single (a₁, b₁) 1 + Pi.single (a₁, b₂) 1 + Pi.single (a₂, b₁) 1 +
        Pi.single (a₂, b₂) 1) r.rect.chain := by
  have harc : ∀ l t a : Fin n, ((arcInd l t a : ℤ) : ZMod 2) =
      ((if l ≤ a then 1 else 0) + if t ≤ a then 1 else 0) + if t < l then 1 else 0 := by
    intro l t a
    have h : arcInd l t a =
        (if l ≤ a then 1 else 0) - (if t ≤ a then 1 else 0) + if t < l then 1 else 0 := by
      unfold arcInd
      simp only [InArc]
      split_ifs <;> omega
    rw [h]
    push_cast
    rw [CharTwo.sub_eq_add]
  simp only [add_chainWeight, chainWeight_single, RectB.chain_apply, Int.cast_mul, harc,
    boxCount]
  rw [← Finset.sum_add_distrib, Fintype.sum_eq_add r.rect.left r.rect.right r.rect.left_ne_right]
  · rw [r.src_left, r.src_right, r.tgt_left, r.tgt_right]
    ring_nf
    simp [CharTwo.two_eq_zero, show (4 : ZMod 2) = 0 by decide]
  · rintro i ⟨hl, hr⟩
    rw [r.agree i hl hr]
    exact CharTwo.add_self_eq_zero _

namespace Diagram

variable (G : Diagram n)

/-- `1` if a 2-chain contains no `O` of a column of `Z`, and `0` otherwise. -/
def oAvoid (Z : Finset (Fin n)) (C : Fin n × Fin n → ℤ) : ZMod 2 :=
  if ∀ i ∈ Z, C (i, G.O i) = 0 then 1 else 0

theorem oAvoid_add (Z : Finset (Fin n)) {C D : Fin n × Fin n → ℤ} (hC : ∀ p, 0 ≤ C p)
    (hD : ∀ p, 0 ≤ D p) : G.oAvoid Z (C + D) = G.oAvoid Z C * G.oAvoid Z D := by
  unfold oAvoid
  by_cases h : ∀ i ∈ Z, (C + D) (i, G.O i) = 0
  · have h' : ∀ i ∈ Z, C (i, G.O i) = 0 ∧ D (i, G.O i) = 0 := fun i hi => by
      have := h i hi
      have := hC (i, G.O i)
      have := hD (i, G.O i)
      simp only [Pi.add_apply] at *
      omega
    rw [if_pos h, if_pos fun i hi => (h' i hi).1, if_pos fun i hi => (h' i hi).2, one_mul]
  · rw [if_neg h]
    by_cases h1 : ∀ i ∈ Z, C (i, G.O i) = 0
    · rw [if_pos h1, if_neg, one_mul]
      exact fun h2 => h fun i hi => by simp [h1 i hi, h2 i hi]
    · rw [if_neg h1, zero_mul]

/-- The generator `U^(m + O(C)) z` if the 2-chain `C` contains no `X` and no `O` of `Z`, and
zero otherwise. -/
noncomputable def markTerm (Z : Finset (Fin n)) (m : Fin n → ℕ) (C : Fin n × Fin n → ℤ)
    (z : Equiv.Perm (Fin n)) : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2 :=
  G.oAvoid Z C • G.chainTermOn (ZMod 2) univ m C z

theorem markTerm_eq_ite (Z : Finset (Fin n)) (m : Fin n → ℕ) (C : Fin n × Fin n → ℤ)
    (z : Equiv.Perm (Fin n)) :
    G.markTerm Z m C z =
      if G.ChainCond Z 0 C then Finsupp.single (z, m + G.chainExponent C) 1 else 0 := by
  unfold markTerm oAvoid chainTermOn
  by_cases h : G.ChainCond Z 0 C
  · have hX : ∀ i ∈ (univ : Finset (Fin n)), C (i, G.X i) = 0 := fun i _ => congrFun h.1 i
    rw [if_pos h, if_pos h.2, if_pos hX, one_smul]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨funext fun i => h2 i (mem_univ i), h1⟩ h
    · exact smul_zero _
    · exact zero_smul _ _
    · exact zero_smul _ _

/-- The count of the empty rectangles that satisfy `cond` and whose attached 2-chain contains no
`X` and no `O` of `Z`, each with the weight `w`. -/
noncomputable def markOp (Z : Finset (Fin n)) (w : EmptyRectB n → ZMod 2) (cond : RectB n → Prop)
    [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
  G.weightedChainOp (ZMod 2) univ (fun r => w r * G.oAvoid Z (ch r.rect)) cond ch

theorem markOp_single (Z : Finset (Fin n)) (w : EmptyRectB n → ZMod 2) (cond : RectB n → Prop)
    [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) :
    G.markOp Z w cond ch (Finsupp.single (x, m) 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if cond r.rect then w r • G.markTerm Z m (ch r.rect) r.tgt else 0 := by
  simp only [markOp, weightedChainOp_single, markTerm, smul_smul]

/-- The composite of two weighted counts on a generator. -/
theorem markOp_markOp_single (Z : Finset (Fin n)) (w₁ w₂ : EmptyRectB n → ZMod 2)
    (cond₁ cond₂ : RectB n → Prop) [DecidablePred cond₁] [DecidablePred cond₂]
    (ch₁ ch₂ : RectB n → Fin n × Fin n → ℤ)
    (h₁ : ∀ r, cond₁ r → ∀ p, 0 ≤ ch₁ r p) (h₂ : ∀ r, cond₂ r → ∀ p, 0 ≤ ch₂ r p)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.markOp Z w₂ cond₂ ch₂ (G.markOp Z w₁ cond₁ ch₁ (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          if cond₁ r₁.rect ∧ cond₂ r₂.rect then
            (w₁ r₁ * w₂ r₂) • G.markTerm Z m (ch₁ r₁.rect + ch₂ r₂.rect) r₂.tgt
          else 0 := by
  simp only [markOp]
  rw [G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _ h₁ h₂]
  refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_
  split_ifs with h
  · rw [markTerm, G.oAvoid_add Z (h₁ _ h.1) (h₂ _ h.2), smul_smul]
    congr 1
    ring
  · rfl

/-- The differential is the count with weight one. -/
theorem blockedBoundary_one_eq_markOp (Z : Finset (Fin n)) :
    G.blockedBoundary (ZMod 2) (fun _ => 1) Z =
      G.markOp Z (fun _ => 1) (fun _ => True) RectB.chain := by
  refine lhom_ext_single_one fun x m => ?_
  rw [blockedBoundary_one_eq_countOp, countOp_single, one_smul, markOp_single]
  simp only [markTerm_eq_ite, if_true, one_smul]

/-- The count of the rectangles without `X` and without `O` of `Z`, each weighted by the sum of
`c` over its cells. -/
noncomputable def cellOp (Z : Finset (Fin n)) (c : Fin n × Fin n → ZMod 2) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
  G.markOp Z (fun r => chainWeight c r.rect.chain) (fun _ => True) RectB.chain

theorem cellOp_add (Z : Finset (Fin n)) (c d : Fin n × Fin n → ZMod 2) :
    G.cellOp Z (c + d) = G.cellOp Z c + G.cellOp Z d := by
  refine lhom_ext_single_one fun x m => ?_
  simp only [cellOp, LinearMap.add_apply, markOp_single, if_true, add_chainWeight, add_smul,
    sum_add_distrib]

/-- **The weighted count of rectangles is a chain map.** -/
theorem blockedBoundary_comp_cellOp (Z : Finset (Fin n)) (c : Fin n × Fin n → ZMod 2) :
    G.blockedBoundary (ZMod 2) (fun _ => 1) Z ∘ₗ G.cellOp Z c +
      G.cellOp Z c ∘ₗ G.blockedBoundary (ZMod 2) (fun _ => 1) Z = 0 := by
  refine lhom_ext_single_one fun x m => ?_
  simp only [blockedBoundary_one_eq_markOp, cellOp, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply,
    G.markOp_markOp_single Z _ _ _ _ _ _ (fun r _ p => r.chain_nonneg p)
      (fun r _ p => r.chain_nonneg p), and_self, if_true, mul_one, one_mul]
  simp only [← sum_add_distrib, ← add_smul, ← chainWeight_add]
  refine (sum_juxt_of_add_self (fun y => ?_)
    (fun D z => chainWeight c D • G.markTerm Z m D z) x).trans (sum_eq_zero fun i _ => ?_)
  · ext g
    simp [CharTwo.add_self_eq_zero]
  · simp only [markTerm_eq_ite, if_neg (G.not_chainCond_zero_hAnnulus Z i),
      if_neg (G.not_chainCond_zero_vAnnulus Z i), smul_zero, add_zero]

/-- A cell that contains an `X` or a blocked `O` weighs nothing. -/
theorem cellOp_eq_zero_of_marked (Z : Finset (Fin n)) {p : Fin n × Fin n}
    (h : p.2 = G.X p.1 ∨ p.1 ∈ Z ∧ p.2 = G.O p.1) : G.cellOp Z (Pi.single p 1) = 0 := by
  refine lhom_ext_single_one fun x m => ?_
  rw [cellOp, markOp_single, LinearMap.zero_apply]
  refine sum_eq_zero fun r _ => ?_
  rw [if_pos trivial, markTerm_eq_ite, chainWeight_single]
  split_ifs with hC
  · have h0 : r.rect.chain p = 0 := by
      obtain ⟨a, b⟩ := p
      rcases h with h | ⟨hZ, h⟩
      · obtain rfl : b = G.X a := h
        exact congrFun hC.1 a
      · obtain rfl : b = G.O a := h
        exact hC.2 a hZ
    rw [h0, Int.cast_zero, zero_smul]
  · exact smul_zero _

/-- Multiplication of every generator by a function of its state. -/
noncomputable def stateScale (f : Equiv.Perm (Fin n) → ZMod 2) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun g => Finsupp.single g (f g.1)

theorem stateScale_single (f : Equiv.Perm (Fin n) → ZMod 2) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) :
    stateScale f (Finsupp.single (x, m) 1) = f x • Finsupp.single (x, m) 1 := by
  rw [stateScale, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- **The four corners of a box weigh a null-homotopic map.** -/
theorem cellOp_box (Z : Finset (Fin n)) (a₁ a₂ b₁ b₂ : Fin n) :
    G.cellOp Z (Pi.single (a₁, b₁) 1 + Pi.single (a₁, b₂) 1 + Pi.single (a₂, b₁) 1 +
        Pi.single (a₂, b₂) 1) =
      G.blockedBoundary (ZMod 2) (fun _ => 1) Z ∘ₗ stateScale (boxCount a₁ a₂ b₁ b₂) +
        stateScale (boxCount a₁ a₂ b₁ b₂) ∘ₗ G.blockedBoundary (ZMod 2) (fun _ => 1) Z := by
  refine lhom_ext_single_one fun x m => ?_
  rw [cellOp, blockedBoundary_one_eq_markOp, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, stateScale_single, map_smul, markOp_single, markOp_single, smul_sum,
    map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hsrc : r.src = x := (mem_filter.1 hr).2
  simp only [if_true, one_smul]
  rw [← boxCount_src_add_tgt, hsrc, add_smul]
  congr 1
  rw [markTerm_eq_ite]
  split_ifs
  · rw [stateScale_single]
  · rw [map_zero, smul_zero]

end Diagram

end Grid
