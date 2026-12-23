/-
The cube of resolutions is a complex: an abstract proof that the Khovanov differential squares to
zero.

The cube is given abstractly by a finite set `X` of points of a diagram, for every state
`s : Fin n → Bool` a map `circleOf s` from the points to the circles of the smoothing `s`, and two
points `p c`, `q c` on the two strands at every crossing `c`. Enhanced states are pairs of a state
and a labelling of its circles by `false` (the unit `1`) and `true` (the generator `x`).

The proof embeds the enhanced states of every smoothing into one ambient module, the integer
functions on the labellings of the points: an enhanced state goes to the sum of the point
labellings that have no `1` on a circle labelled `x` and exactly one `1` on a circle labelled `1`.
There a split becomes the identity and a merge becomes multiplication by the sum of the variables
of `p c` and `q c`; these operators commute, and on the two kinds of faces where a crossing changes
its type the two sums of variables act in the same way. No planarity enters: the only hypothesis is
that every edge of the cube is a merge or a split.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace KhovanovB

namespace CubeCommutes

/-- Structure constants of the multiplication of `A = ℤ[x]/(x²)` on the basis `1 = false`,
`x = true`: `mulCoeff a b c` is the coefficient of `c` in `a * b`. -/
def mulCoeff (a b c : Bool) : ℤ :=
  if a && b then 0 else if c = (a || b) then 1 else 0

/-- Structure constants of the comultiplication: `comulCoeff a b c` is the coefficient of `b ⊗ c`
in `Δ a`, with `Δ 1 = 1 ⊗ x + x ⊗ 1` and `Δ x = x ⊗ x`. -/
def comulCoeff (a b c : Bool) : ℤ :=
  if a then (if b && c then 1 else 0) else (if b != c then 1 else 0)

open Finset

section Local

variable {X A B : Type*}

/-- `fine` is obtained from `coarse` by cutting the circle through `p` and `q` in two, one part
through `p` and one through `q`; equivalently `coarse` merges these two circles of `fine`. -/
def Refines (fine : X → A) (coarse : X → B) (p q : X) : Prop :=
  fine p ≠ fine q ∧ coarse p = coarse q ∧
    ∀ u v, coarse u = coarse v ↔
      fine u = fine v ∨ ((fine u = fine p ∨ fine u = fine q) ∧ (fine v = fine p ∨ fine v = fine q))

theorem Refines.coarse_eq_iff {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q) (z : X) :
    ψ z = ψ p ↔ φ z = φ p ∨ φ z = φ q := by
  rw [h.2.2 z p]
  constructor
  · rintro (h1 | ⟨h1, -⟩)
    · exact Or.inl h1
    · exact h1
  · intro h1
    exact Or.inr ⟨h1, Or.inl rfl⟩

theorem Refines.of_fine_eq {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q) {u v : X}
    (huv : φ u = φ v) : ψ u = ψ v :=
  (h.2.2 u v).2 (Or.inl huv)

/-- One of the two strands at the crossing is cut, or two are joined. -/
def MergeOrSplit (f : X → A) (g : X → B) (p q : X) : Prop :=
  Refines f g p q ∨ Refines g f p q

theorem MergeOrSplit.merge {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (hne : f p ≠ f q) :
    Refines f g p q :=
  h.resolve_right fun h' => hne h'.2.1

theorem MergeOrSplit.split {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (he : f p = f q) :
    Refines g f p q :=
  h.resolve_left fun h' => h'.1 he

variable [Fintype X] [DecidableEq X] [DecidableEq A] [DecidableEq B]

/-- The number of points of the circle `a` that carry the label `false` (the label `1`). -/
def count1 (f : X → A) (L : X → Bool) (a : A) : ℕ :=
  (univ.filter fun x => f x = a ∧ L x = false).card

omit [DecidableEq X] in
/-- Away from the two circles through `p` and `q` the counts agree. -/
theorem Refines.count1_off {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q) (L : X → Bool)
    {z : X} (hz : ψ z ≠ ψ p) : count1 ψ L (ψ z) = count1 φ L (φ z) := by
  unfold count1
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases (h.2.2 x z).1 h1 with h3 | ⟨-, h3⟩
    · exact h3
    · exact absurd ((h.coarse_eq_iff z).2 h3) hz
  · rintro ⟨h1, h2⟩
    exact ⟨h.of_fine_eq h1, h2⟩

/-- On the merged circle the count is the sum of the two counts. -/
theorem Refines.count1_on {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q) (L : X → Bool) :
    count1 ψ L (ψ p) = count1 φ L (φ p) + count1 φ L (φ q) := by
  unfold count1
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    rw [h.coarse_eq_iff x]
    tauto
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    exact h.1 (hx.1.symm.trans hx'.1)

/-- Relabelling a point from `x` to `1` raises the count of its circle by one. -/
theorem count1_update (f : X → A) (L : X → Bool) (e : X) (he : L e = true) (a : A) :
    count1 f (Function.update L e false) a = count1 f L a + if a = f e then 1 else 0 := by
  unfold count1
  by_cases ha : a = f e
  · rw [if_pos ha]
    have : (univ.filter fun x => f x = a ∧ Function.update L e false x = false) =
        insert e (univ.filter fun x => f x = a ∧ L x = false) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hx : x = e
      · subst hx; simp [ha]
      · simp [hx]
    rw [this, card_insert_of_notMem]
    simp [he]
  · rw [if_neg ha, add_zero]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    by_cases hx : x = e
    · subst hx
      constructor
      · rintro ⟨h1, -⟩; exact absurd h1.symm ha
      · rintro ⟨h1, -⟩; exact absurd h1.symm ha
    · rw [Function.update_of_ne hx]

omit [DecidableEq X] in
theorem count1_pos_of_false (f : X → A) (L : X → Bool) (e : X) (he : L e = false) :
    0 < count1 f L (f e) := by
  unfold count1
  rw [card_pos]
  exact ⟨e, by simp [he]⟩

variable [Fintype A] [Fintype B]

/-- `L` is one of the point labellings that make up the image of the enhanced state `ℓ`:
no point labelled `1` on a circle labelled `x`, exactly one on a circle labelled `1`. -/
def InImage (f : X → A) (ℓ : A → Bool) (L : X → Bool) : Prop :=
  ∀ a, count1 f L a = if ℓ a then 0 else 1

instance (f : X → A) (ℓ : A → Bool) (L : X → Bool) : Decidable (InImage f ℓ L) := by
  unfold InImage; infer_instance

/-- The image of the enhanced state `ℓ` in the ambient module of functions on point labellings. -/
def image (f : X → A) (ℓ : A → Bool) (L : X → Bool) : ℤ :=
  if InImage f ℓ L then 1 else 0

omit [DecidableEq X] [Fintype A] in
theorem inImage_iff (f : X → A) (ℓ : A → Bool) (L : X → Bool) :
    InImage f ℓ L ↔ (∀ a, count1 f L a ≤ 1) ∧ ℓ = fun a => decide (count1 f L a = 0) := by
  unfold InImage
  constructor
  · intro h
    refine ⟨fun a => ?_, ?_⟩
    · rw [h a]; split_ifs <;> omega
    · funext a
      have := h a
      by_cases hℓ : ℓ a = true
      · rw [if_pos hℓ] at this; simp [this, hℓ]
      · rw [if_neg hℓ] at this; simp [this] at hℓ ⊢; exact hℓ
  · rintro ⟨h1, h2⟩ a
    have := h1 a
    rw [h2]
    by_cases h0 : count1 f L a = 0
    · simp [h0]
    · simp [h0]; omega

omit [DecidableEq X] in
/-- A sum against the images of all enhanced states of one smoothing has at most one term. -/
theorem sum_mul_image (f : X → A) (L : X → Bool) (F : (A → Bool) → ℤ) :
    ∑ ℓ : A → Bool, F ℓ * image f ℓ L =
      if ∀ a, count1 f L a ≤ 1 then F (fun a => decide (count1 f L a = 0)) else 0 := by
  by_cases h : ∀ a, count1 f L a ≤ 1
  · rw [if_pos h, Finset.sum_eq_single (fun a => decide (count1 f L a = 0))]
    · have : InImage f (fun a => decide (count1 f L a = 0)) L := (inImage_iff _ _ _).2 ⟨h, rfl⟩
      simp [image, this]
    · intro ℓ _ hℓ
      have : ¬InImage f ℓ L := fun h' => hℓ ((inImage_iff _ _ _).1 h').2
      simp [image, this]
    · intro h'; exact absurd (mem_univ _) h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro ℓ _
    have : ¬InImage f ℓ L := fun h' => h ((inImage_iff _ _ _).1 h').1
    simp [image, this]

/-- Multiplication by the variable of the point `e` in the ambient module. -/
def mulVar (e : X) (F : (X → Bool) → ℤ) : (X → Bool) → ℤ :=
  fun L => if L e then F (Function.update L e false) else 0

theorem mulVar_image (f : X → A) (ℓ : A → Bool) (e : X) (L : X → Bool) :
    mulVar e (image f ℓ) L =
      if ∀ a, count1 f L a + (if a = f e then 1 else 0) = if ℓ a then 0 else 1 then 1 else 0 := by
  unfold mulVar image InImage
  by_cases he : L e = true
  · rw [if_pos he]
    simp only [count1_update f L e he]
  · rw [if_neg he]
    rw [if_neg]
    intro h
    have h1 := h (f e)
    have h2 := count1_pos_of_false f L e (by simpa using he)
    rw [if_pos rfl] at h1
    split_ifs at h1
    omega

/-- The variables of two points on one circle act in the same way on the image of an enhanced
state. -/
theorem mulVar_image_congr (f : X → A) (ℓ : A → Bool) {e e' : X} (h : f e = f e') :
    mulVar e (image f ℓ) = mulVar e' (image f ℓ) := by
  funext L
  rw [mulVar_image, mulVar_image, h]

omit [Fintype X] in
theorem mulVar_comm (e e' : X) (F : (X → Bool) → ℤ) :
    mulVar e (mulVar e' F) = mulVar e' (mulVar e F) := by
  funext L
  unfold mulVar
  by_cases h : e = e'
  · subst h; rfl
  · by_cases h1 : L e = true <;> by_cases h2 : L e' = true <;>
      simp [h1, h2, Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
        Function.update_comm h]


/-- The coefficient of the enhanced state `ℓ'` of the smoothing `g` in the image of the enhanced
state `ℓ` of the smoothing `f` under the edge map at a crossing with strands through `p` and `q`:
labels away from the crossing must agree, and at the crossing the structure constants apply. -/
def edgeCoeff (f : X → A) (g : X → B) (p q : X) (m Δ : Bool → Bool → Bool → ℤ)
    (ℓ : A → Bool) (ℓ' : B → Bool) : ℤ :=
  if ∀ z : X, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) then
    (if f p = f q then Δ (ℓ (f p)) (ℓ' (g p)) (ℓ' (g q))
      else m (ℓ (f p)) (ℓ (f q)) (ℓ' (g p)))
  else 0

theorem comulCoeff_arith (O : Prop) [Decidable O] (c : Bool) (np nq : ℕ) :
    (if O ∧ np ≤ 1 ∧ nq ≤ 1 then comulCoeff c (decide (np = 0)) (decide (nq = 0)) else 0) =
      if O ∧ np + nq = (if c then 0 else 1) then 1 else 0 := by
  by_cases hO : O
  · rcases Nat.lt_or_ge np 2 with hp | hp
    · rcases Nat.lt_or_ge nq 2 with hq | hq
      · interval_cases np <;> interval_cases nq <;> cases c <;> simp [hO, comulCoeff]
      · have h1 : ¬(O ∧ np ≤ 1 ∧ nq ≤ 1) := by omega
        have h2 : ¬(O ∧ np + nq = (if c then 0 else 1)) := by
          rintro ⟨-, h⟩; split_ifs at h <;> omega
        rw [if_neg h1, if_neg h2]
    · have h1 : ¬(O ∧ np ≤ 1 ∧ nq ≤ 1) := by omega
      have h2 : ¬(O ∧ np + nq = (if c then 0 else 1)) := by
        rintro ⟨-, h⟩; split_ifs at h <;> omega
      rw [if_neg h1, if_neg h2]
  · simp [hO]

theorem mulCoeff_arith (O : Prop) [Decidable O] (a b : Bool) (np nq : ℕ) :
    (if O ∧ np + nq ≤ 1 then mulCoeff a b (decide (np + nq = 0)) else 0) =
      (if O ∧ a = false ∧ np = 0 ∧ nq = (if b then 0 else 1) then 1 else 0) +
        (if O ∧ b = false ∧ nq = 0 ∧ np = (if a then 0 else 1) then 1 else 0) := by
  by_cases hO : O
  · rcases Nat.lt_or_ge np 2 with hp | hp
    · rcases Nat.lt_or_ge nq 2 with hq | hq
      · interval_cases np <;> interval_cases nq <;> cases a <;> cases b <;> simp [hO, mulCoeff]
      · have h1 : ¬(O ∧ np + nq ≤ 1) := by omega
        have h2 : ¬(O ∧ a = false ∧ np = 0 ∧ nq = (if b then 0 else 1)) := by
          rintro ⟨-, -, -, h⟩; split_ifs at h <;> omega
        have h3 : ¬(O ∧ b = false ∧ nq = 0 ∧ np = (if a then 0 else 1)) := by
          rintro ⟨-, -, h, -⟩; omega
        rw [if_neg h1, if_neg h2, if_neg h3]; rfl
    · have h1 : ¬(O ∧ np + nq ≤ 1) := by omega
      have h2 : ¬(O ∧ a = false ∧ np = 0 ∧ nq = (if b then 0 else 1)) := by
        rintro ⟨-, -, h, -⟩; omega
      have h3 : ¬(O ∧ b = false ∧ nq = 0 ∧ np = (if a then 0 else 1)) := by
        rintro ⟨-, -, -, h⟩; split_ifs at h <;> omega
      rw [if_neg h1, if_neg h2, if_neg h3]; rfl
  · simp [hO]

theorem le_one_and_decide_iff (n : ℕ) (b : Bool) :
    (n ≤ 1 ∧ decide (n = 0) = b) ↔ n = if b then 0 else 1 := by
  cases b <;> simp <;> omega


/-- Edge map of a split, seen in the ambient module: the images of the enhanced states that occur
in the comultiplication of `ℓc` add up to the image of `ℓc` itself. -/
theorem sum_edgeCoeff_split {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (m : Bool → Bool → Bool → ℤ)
    (ℓc : B → Bool) (L : X → Bool) :
    ∑ ℓf : A → Bool, edgeCoeff ψ φ p q m comulCoeff ℓc ℓf * image φ ℓf L = image ψ ℓc L := by
  rw [sum_mul_image]
  have hon : count1 ψ L (ψ p) = count1 φ L (φ p) + count1 φ L (φ q) := h.count1_on L
  have hoff : ∀ z, ψ z ≠ ψ p → count1 ψ L (ψ z) = count1 φ L (φ z) := fun z hz => h.count1_off L hz
  set np := count1 φ L (φ p) with hnp
  set nq := count1 φ L (φ q) with hnq
  -- the condition away from the crossing
  let O : Prop := ∀ z, ψ z ≠ ψ p → count1 φ L (φ z) = if ℓc (ψ z) then 0 else 1
  have claim1 : InImage ψ ℓc L ↔ O ∧ np + nq = (if ℓc (ψ p) then 0 else 1) := by
    unfold InImage
    constructor
    · intro hR
      refine ⟨fun z hz => ?_, ?_⟩
      · rw [← hoff z hz]; exact hR _
      · rw [← hon]; exact hR _
    · rintro ⟨hO, hpq⟩ b
      obtain ⟨z, rfl⟩ := hψ b
      by_cases hz : ψ z = ψ p
      · rw [hz, hon]; exact hpq
      · rw [hoff z hz]; exact hO z hz
  have claim2 : ((∀ a, count1 φ L a ≤ 1) ∧
      (∀ z, ψ z ≠ ψ p → ψ z ≠ ψ q → decide (count1 φ L (φ z) = 0) = ℓc (ψ z))) ↔
      (O ∧ np ≤ 1 ∧ nq ≤ 1) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun z hz => ?_, h1 _, h1 _⟩
      exact (le_one_and_decide_iff _ _).1 ⟨h1 _, h2 z hz (by rwa [← h.2.1])⟩
    · rintro ⟨hO, hp, hq⟩
      refine ⟨fun a => ?_, fun z hz _ => ?_⟩
      · obtain ⟨z, rfl⟩ := hφ a
        by_cases hz : ψ z = ψ p
        · rcases (h.coarse_eq_iff z).1 hz with h1 | h1
          · rw [h1]; exact hp
          · rw [h1]; exact hq
        · exact ((le_one_and_decide_iff _ _).2 (hO z hz)).1
      · exact ((le_one_and_decide_iff _ _).2 (hO z hz)).2
  classical
  have key := comulCoeff_arith O (ℓc (ψ p)) np nq
  unfold image
  by_cases hc : O ∧ np ≤ 1 ∧ nq ≤ 1
  · rw [if_pos hc] at key
    obtain ⟨h1, h2⟩ := claim2.2 hc
    rw [if_pos h1]
    unfold edgeCoeff
    rw [if_pos h2, if_pos h.2.1, key]
    by_cases h3 : O ∧ np + nq = (if ℓc (ψ p) then 0 else 1)
    · rw [if_pos h3, if_pos (claim1.2 h3)]
    · rw [if_neg h3, if_neg (fun h4 => h3 (claim1.1 h4))]
  · rw [if_neg hc] at key
    have h3 : ¬InImage ψ ℓc L := by
      intro h4
      have h5 := claim1.1 h4
      have : ¬(O ∧ np + nq = if ℓc (ψ p) = true then 0 else 1) := by
        intro h6; rw [if_pos h6] at key; exact absurd key (by norm_num)
      exact this h5
    rw [if_neg h3]
    by_cases h1 : ∀ a, count1 φ L a ≤ 1
    · rw [if_pos h1]
      unfold edgeCoeff
      rw [if_neg]
      intro h2
      exact hc (claim2.1 ⟨h1, h2⟩)
    · rw [if_neg h1]

/-- Edge map of a merge, seen in the ambient module: the images of the enhanced states that occur
in the product add up to the image of `ℓf` multiplied by the sum of the variables of `p` and
`q`. -/
theorem sum_edgeCoeff_merge {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (Δ : Bool → Bool → Bool → ℤ)
    (ℓf : A → Bool) (L : X → Bool) :
    ∑ ℓc : B → Bool, edgeCoeff φ ψ p q mulCoeff Δ ℓf ℓc * image ψ ℓc L =
      mulVar p (image φ ℓf) L + mulVar q (image φ ℓf) L := by
  rw [sum_mul_image, mulVar_image, mulVar_image]
  have hon : count1 ψ L (ψ p) = count1 φ L (φ p) + count1 φ L (φ q) := h.count1_on L
  have hoff : ∀ z, ψ z ≠ ψ p → count1 ψ L (ψ z) = count1 φ L (φ z) := fun z hz => h.count1_off L hz
  have hoff' : ∀ z, φ z ≠ φ p → φ z ≠ φ q → ψ z ≠ ψ p := by
    intro z h1 h2 h3
    rcases (h.coarse_eq_iff z).1 h3 with h4 | h4
    · exact h1 h4
    · exact h2 h4
  set np := count1 φ L (φ p) with hnp
  set nq := count1 φ L (φ q) with hnq
  let O : Prop := ∀ z, φ z ≠ φ p → φ z ≠ φ q → count1 φ L (φ z) = if ℓf (φ z) then 0 else 1
  have claimL : ((∀ b, count1 ψ L b ≤ 1) ∧
      (∀ z, φ z ≠ φ p → φ z ≠ φ q → decide (count1 ψ L (ψ z) = 0) = ℓf (φ z))) ↔
      (O ∧ np + nq ≤ 1) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun z hz hz' => ?_, ?_⟩
      · rw [← hoff z (hoff' z hz hz')]
        exact (le_one_and_decide_iff _ _).1 ⟨h1 _, h2 z hz hz'⟩
      · rw [← hon]; exact h1 _
    · rintro ⟨hO, hpq⟩
      refine ⟨fun b => ?_, fun z hz hz' => ?_⟩
      · obtain ⟨z, rfl⟩ := hψ b
        by_cases hz : ψ z = ψ p
        · rw [hz, hon]; exact hpq
        · rw [hoff z hz]
          have h1 : φ z ≠ φ p := fun h1 => hz ((h.coarse_eq_iff z).2 (Or.inl h1))
          have h2 : φ z ≠ φ q := fun h2 => hz ((h.coarse_eq_iff z).2 (Or.inr h2))
          exact ((le_one_and_decide_iff _ _).2 (hO z h1 h2)).1
      · rw [hoff z (hoff' z hz hz')]
        exact ((le_one_and_decide_iff _ _).2 (hO z hz hz')).2
  have claimP : (∀ a, count1 φ L a + (if a = φ p then 1 else 0) = if ℓf a then 0 else 1) ↔
      (O ∧ ℓf (φ p) = false ∧ np = 0 ∧ nq = (if ℓf (φ q) then 0 else 1)) := by
    constructor
    · intro hR
      refine ⟨fun z hz hz' => ?_, ?_, ?_, ?_⟩
      · have := hR (φ z); rw [if_neg hz, add_zero] at this; exact this
      · have := hR (φ p); rw [if_pos rfl] at this
        by_contra hl
        rw [if_pos (by simpa using hl)] at this; omega
      · have := hR (φ p); rw [if_pos rfl] at this
        split_ifs at this
        omega
      · have := hR (φ q); rw [if_neg (Ne.symm h.1), add_zero] at this; exact this
    · rintro ⟨hO, hl, hp, hq⟩ a
      obtain ⟨z, rfl⟩ := hφ a
      by_cases hz : φ z = φ p
      · rw [hz, if_pos rfl, hl, ← hnp, hp]; rfl
      · rw [if_neg hz, add_zero]
        by_cases hz' : φ z = φ q
        · rw [hz']; exact hq
        · exact hO z hz hz'
  have claimQ : (∀ a, count1 φ L a + (if a = φ q then 1 else 0) = if ℓf a then 0 else 1) ↔
      (O ∧ ℓf (φ q) = false ∧ nq = 0 ∧ np = (if ℓf (φ p) then 0 else 1)) := by
    constructor
    · intro hR
      refine ⟨fun z hz hz' => ?_, ?_, ?_, ?_⟩
      · have := hR (φ z); rw [if_neg hz', add_zero] at this; exact this
      · have := hR (φ q); rw [if_pos rfl] at this
        by_contra hl
        rw [if_pos (by simpa using hl)] at this; omega
      · have := hR (φ q); rw [if_pos rfl] at this
        split_ifs at this
        omega
      · have := hR (φ p); rw [if_neg h.1, add_zero] at this; exact this
    · rintro ⟨hO, hl, hq, hp⟩ a
      obtain ⟨z, rfl⟩ := hφ a
      by_cases hz : φ z = φ q
      · rw [hz, if_pos rfl, hl, ← hnq, hq]; rfl
      · rw [if_neg hz, add_zero]
        by_cases hz' : φ z = φ p
        · rw [hz']; exact hp
        · exact hO z hz' hz
  classical
  have key := mulCoeff_arith O (ℓf (φ p)) (ℓf (φ q)) np nq
  have e1 : (if ∀ a, count1 φ L a + (if a = φ p then 1 else 0) = if ℓf a then 0 else 1 then (1 : ℤ)
      else 0) = if O ∧ ℓf (φ p) = false ∧ np = 0 ∧ nq = (if ℓf (φ q) then 0 else 1) then 1
      else 0 := by
    by_cases h1 : O ∧ ℓf (φ p) = false ∧ np = 0 ∧ nq = (if ℓf (φ q) then 0 else 1)
    · rw [if_pos h1, if_pos (claimP.2 h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (claimP.1 h2))]
  have e2 : (if ∀ a, count1 φ L a + (if a = φ q then 1 else 0) = if ℓf a then 0 else 1 then (1 : ℤ)
      else 0) = if O ∧ ℓf (φ q) = false ∧ nq = 0 ∧ np = (if ℓf (φ p) then 0 else 1) then 1
      else 0 := by
    by_cases h1 : O ∧ ℓf (φ q) = false ∧ nq = 0 ∧ np = (if ℓf (φ p) then 0 else 1)
    · rw [if_pos h1, if_pos (claimQ.2 h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (claimQ.1 h2))]
  rw [e1, e2, ← key]
  by_cases hc : O ∧ np + nq ≤ 1
  · obtain ⟨h1, h2⟩ := claimL.2 hc
    rw [if_pos hc, if_pos h1]
    unfold edgeCoeff
    rw [if_pos h2, if_neg h.1]
    simp only [hon]
  · rw [if_neg hc]
    by_cases h1 : ∀ b, count1 ψ L b ≤ 1
    · rw [if_pos h1]
      unfold edgeCoeff
      rw [if_neg]
      intro h2
      exact hc (claimL.1 ⟨h1, h2⟩)
    · rw [if_neg h1]


omit [Fintype A] in
/-- Every enhanced state has a nonzero image: some point labelling lies in it. -/
theorem exists_inImage {f : X → A} (hf : Function.Surjective f) (ℓ : A → Bool) :
    ∃ L : X → Bool, InImage f ℓ L := by
  classical
  let σ : A → X := Function.surjInv hf
  have hσ : ∀ a, f (σ a) = a := Function.surjInv_eq hf
  refine ⟨fun x => !(!(ℓ (f x)) && decide (x = σ (f x))), fun a => ?_⟩
  unfold count1
  by_cases hℓ : ℓ a = true
  · rw [if_pos hℓ, card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨rfl, h2⟩
    simp [hℓ] at h2
  · rw [if_neg hℓ]
    have : (univ.filter fun x => f x = a ∧
        (!(!(ℓ (f x)) && decide (x = σ (f x)))) = false) = {σ a} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨rfl, h2⟩
        simp at h2
        exact h2.2
      · rintro rfl
        refine ⟨hσ a, ?_⟩
        simp [hσ a, hℓ]
    rw [this, card_singleton]

omit [DecidableEq X] in
/-- The image of an enhanced state determines it. -/
theorem image_eq_ite (f : X → A) (ℓ ℓ' : A → Bool) {L : X → Bool} (hL : InImage f ℓ L) :
    image f ℓ' L = if ℓ' = ℓ then 1 else 0 := by
  unfold image
  by_cases h : ℓ' = ℓ
  · subst h; rw [if_pos hL, if_pos rfl]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (((inImage_iff _ _ _).1 h').2.trans ((inImage_iff _ _ _).1 hL).2.symm)

/-- Coefficients of a combination of images of enhanced states can be read off. -/
theorem coeff_eq_of_sum_mul_image_eq {f : X → A} (hf : Function.Surjective f)
    (F G : (A → Bool) → ℤ)
    (h : ∀ L : X → Bool, ∑ ℓ : A → Bool, F ℓ * image f ℓ L = ∑ ℓ : A → Bool, G ℓ * image f ℓ L) :
    F = G := by
  funext ℓ
  obtain ⟨L, hL⟩ := exists_inImage hf ℓ
  have := h L
  simp only [image_eq_ite f ℓ _ hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    mem_univ, if_true] at this
  exact this

/-- The ambient operator of an edge: the identity for a split, multiplication by the sum of the
two variables for a merge. -/
def edgeOp (f : X → A) (p q : X) (F : (X → Bool) → ℤ) : (X → Bool) → ℤ :=
  if f p = f q then F else fun L => mulVar p F L + mulVar q F L

/-- The edge map, seen in the ambient module. -/
theorem sum_edgeCoeff {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (ℓ : A → Bool) (L : X → Bool) :
    ∑ ℓ' : B → Bool, edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' * image g ℓ' L =
      edgeOp f p q (image f ℓ) L := by
  unfold edgeOp
  by_cases he : f p = f q
  · rw [if_pos he]
    exact sum_edgeCoeff_split (h.split he) hg hf mulCoeff ℓ L
  · rw [if_neg he]
    exact sum_edgeCoeff_merge (h.merge he) hf hg comulCoeff ℓ L

omit [Fintype X] in
theorem mulVar_sum {ι : Type*} (t : Finset ι) (a : ι → ℤ) (F : ι → (X → Bool) → ℤ) (e : X)
    (L : X → Bool) :
    mulVar e (fun L' => ∑ i ∈ t, a i * F i L') L = ∑ i ∈ t, a i * mulVar e (F i) L := by
  unfold mulVar
  by_cases h : L e = true
  · simp [h]
  · simp [h]

omit [Fintype X] [Fintype A] in
theorem edgeOp_sum {ι : Type*} (t : Finset ι) (a : ι → ℤ) (F : ι → (X → Bool) → ℤ) (f : X → A)
    (p q : X) (L : X → Bool) :
    edgeOp f p q (fun L' => ∑ i ∈ t, a i * F i L') L = ∑ i ∈ t, a i * edgeOp f p q (F i) L := by
  unfold edgeOp
  by_cases h : f p = f q
  · simp [h]
  · simp only [if_neg h]
    rw [mulVar_sum, mulVar_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

end Local


section Face

variable {X A00 A10 A01 A11 : Type*}
variable {f00 : X → A00} {f10 : X → A10} {f01 : X → A01} {f11 : X → A11}
variable {p1 q1 p2 q2 : X}

/-- If the first crossing joins two circles of the initial smoothing but cuts one after the second
crossing has been changed, then the second crossing joins the same two circles, and it cuts after
the first has been changed. -/
theorem linked_merge (h1 : MergeOrSplit f00 f10 p1 q1) (h2 : MergeOrSplit f00 f01 p2 q2)
    (hne : f00 p1 ≠ f00 q1) (he' : f01 p1 = f01 q1) :
    f00 p2 ≠ f00 q2 ∧ f10 p2 = f10 q2 ∧
      ((f00 p1 = f00 p2 ∧ f00 q1 = f00 q2) ∨ (f00 p1 = f00 q2 ∧ f00 q1 = f00 p2)) := by
  have hne2 : f00 p2 ≠ f00 q2 := by
    intro he2
    exact hne ((h2.split he2).of_fine_eq he')
  have R2 := h2.merge hne2
  have hcl : (f00 p1 = f00 p2 ∧ f00 q1 = f00 q2) ∨ (f00 p1 = f00 q2 ∧ f00 q1 = f00 p2) := by
    rcases (R2.2.2 p1 q1).1 he' with h | ⟨ha | ha, hb | hb⟩
    · exact absurd h hne
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (ha.trans hb.symm) hne
  refine ⟨hne2, ?_, hcl⟩
  have R1 := h1.merge hne
  rw [R1.2.2 p2 q2]
  right
  rcases hcl with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨Or.inl ha.symm, Or.inr hb.symm⟩
  · exact ⟨Or.inr hb.symm, Or.inl ha.symm⟩

/-- If the first crossing cuts a circle of the initial smoothing but joins two circles after the
second crossing has been changed, then the second crossing cuts the same circle, and it joins
after the first has been changed. -/
theorem linked_split (h2 : MergeOrSplit f00 f01 p2 q2) (h1' : MergeOrSplit f01 f11 p1 q1)
    (h2' : MergeOrSplit f10 f11 p2 q2)
    (he : f00 p1 = f00 q1) (hne' : f01 p1 ≠ f01 q1) :
    f00 p2 = f00 q2 ∧ f10 p2 ≠ f10 q2 ∧ f00 p1 = f00 p2 := by
  have he2 : f00 p2 = f00 q2 := by
    by_contra hne2
    exact hne' ((h2.merge hne2).of_fine_eq he)
  have R2 := h2.split he2
  have hcl : (f01 p1 = f01 p2 ∧ f01 q1 = f01 q2) ∨ (f01 p1 = f01 q2 ∧ f01 q1 = f01 p2) := by
    rcases (R2.2.2 p1 q1).1 he with h | ⟨ha | ha, hb | hb⟩
    · exact absurd h hne'
    · exact absurd (ha.trans hb.symm) hne'
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (ha.trans hb.symm) hne'
  refine ⟨he2, ?_, ?_⟩
  · intro he2'
    have R2' := h2'.split he2'
    have R1' := h1'.merge hne'
    apply R2'.1
    rw [R1'.2.2 p2 q2]
    right
    rcases hcl with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨Or.inl ha.symm, Or.inr hb.symm⟩
    · exact ⟨Or.inr hb.symm, Or.inl ha.symm⟩
  · rcases hcl with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact R2.of_fine_eq ha
    · exact (R2.of_fine_eq ha).trans he2.symm

/-- The three possible patterns of a face of the cube. -/
theorem face_types (h1 : MergeOrSplit f00 f10 p1 q1) (h2 : MergeOrSplit f00 f01 p2 q2)
    (h1' : MergeOrSplit f01 f11 p1 q1)
    (h2' : MergeOrSplit f10 f11 p2 q2) :
    ((f00 p1 = f00 q1 ↔ f01 p1 = f01 q1) ∧ (f00 p2 = f00 q2 ↔ f10 p2 = f10 q2)) ∨
    (f00 p1 ≠ f00 q1 ∧ f01 p1 = f01 q1 ∧ f00 p2 ≠ f00 q2 ∧ f10 p2 = f10 q2 ∧
      ((f00 p1 = f00 p2 ∧ f00 q1 = f00 q2) ∨ (f00 p1 = f00 q2 ∧ f00 q1 = f00 p2))) ∨
    (f00 p1 = f00 q1 ∧ f01 p1 ≠ f01 q1 ∧ f00 p2 = f00 q2 ∧ f10 p2 ≠ f10 q2 ∧
      f00 p1 = f00 p2) := by
  by_cases S1 : f00 p1 = f00 q1 <;> by_cases S1' : f01 p1 = f01 q1
  · -- the first crossing is stable
    by_cases S2 : f00 p2 = f00 q2 <;> by_cases S2' : f10 p2 = f10 q2
    · exact Or.inl ⟨⟨fun _ => S1', fun _ => S1⟩, ⟨fun _ => S2', fun _ => S2⟩⟩
    · exact absurd S1' (linked_split h1 h2' h1' S2 S2').2.1
    · exact absurd S1 (linked_merge h2 h1 S2 S2').1
    · exact Or.inl ⟨⟨fun _ => S1', fun _ => S1⟩, ⟨fun h => absurd h S2, fun h => absurd h S2'⟩⟩
  · obtain ⟨a, b, c⟩ := linked_split h2 h1' h2' S1 S1'
    exact Or.inr (Or.inr ⟨S1, S1', a, b, c⟩)
  · obtain ⟨a, b, c⟩ := linked_merge h1 h2 S1 S1'
    exact Or.inr (Or.inl ⟨S1, S1', a, b, c⟩)
  · by_cases S2 : f00 p2 = f00 q2 <;> by_cases S2' : f10 p2 = f10 q2
    · exact Or.inl ⟨⟨fun h => absurd h S1, fun h => absurd h S1'⟩, ⟨fun _ => S2', fun _ => S2⟩⟩
    · exact absurd (linked_split h1 h2' h1' S2 S2').1 S1
    · exact absurd (linked_merge h2 h1 S2 S2').2.1 S1'
    · exact Or.inl ⟨⟨fun h => absurd h S1, fun h => absurd h S1'⟩,
        ⟨fun h => absurd h S2, fun h => absurd h S2'⟩⟩

variable [Fintype X] [DecidableEq X] [DecidableEq A00] [DecidableEq A10] [DecidableEq A01]
  [DecidableEq A11] [Fintype A00]

omit [DecidableEq A11] in
/-- Every face of the cube commutes in the ambient module. -/
theorem face_commutes (h1 : MergeOrSplit f00 f10 p1 q1) (h2 : MergeOrSplit f00 f01 p2 q2)
    (h1' : MergeOrSplit f01 f11 p1 q1)
    (h2' : MergeOrSplit f10 f11 p2 q2) (ℓ : A00 → Bool) :
    edgeOp f10 p2 q2 (edgeOp f00 p1 q1 (image f00 ℓ)) =
        edgeOp f01 p1 q1 (edgeOp f00 p2 q2 (image f00 ℓ)) := by
  rcases face_types h1 h2 h1' h2' with ⟨hs1, hs2⟩ | ⟨n1, e1', n2, e2', hcl⟩ |
    ⟨e1, n1', e2, n2', hall⟩
  · by_cases S1 : f00 p1 = f00 q1 <;> by_cases S2 : f00 p2 = f00 q2
    · simp only [edgeOp, if_pos S1, if_pos S2, if_pos (hs1.1 S1), if_pos (hs2.1 S2)]
    · simp only [edgeOp, if_pos S1, if_neg S2, if_pos (hs1.1 S1), if_neg (fun h => S2 (hs2.2 h))]
    · simp only [edgeOp, if_neg S1, if_pos S2, if_neg (fun h => S1 (hs1.2 h)), if_pos (hs2.1 S2)]
    · simp only [edgeOp, if_neg S1, if_neg S2, if_neg (fun h => S1 (hs1.2 h)),
        if_neg (fun h => S2 (hs2.2 h))]
      funext L
      have a1 : ∀ (e : X) (F G : (X → Bool) → ℤ) (L : X → Bool),
          mulVar e (fun L' => F L' + G L') L = mulVar e F L + mulVar e G L := by
        intro e F G L
        unfold mulVar
        by_cases h : L e = true <;> simp [h]
      rw [a1, a1, a1, a1]
      rw [mulVar_comm p2 p1, mulVar_comm p2 q1, mulVar_comm q2 p1, mulVar_comm q2 q1]
      ring
  · simp only [edgeOp, if_neg n1, if_pos e1', if_neg n2, if_pos e2']
    funext L
    rcases hcl with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [mulVar_image_congr f00 ℓ ha, mulVar_image_congr f00 ℓ hb]
    · rw [mulVar_image_congr f00 ℓ ha, mulVar_image_congr f00 ℓ hb, add_comm]
  · simp only [edgeOp, if_pos e1, if_neg n1', if_pos e2, if_neg n2']
    funext L
    rw [mulVar_image_congr f00 ℓ hall.symm,
        mulVar_image_congr f00 ℓ (e2.symm.trans (hall.symm.trans e1))]

end Face


section Global

variable {n : ℕ}

/-- The sign of the cube edge that changes crossing `c` in state `s`: `-1` to the number of
crossings before `c` that carry the `1`-smoothing. -/
def edgeSign (s : Fin n → Bool) (c : Fin n) : ℤ :=
  (-1) ^ (univ.filter fun k : Fin n => k < c ∧ s k = true).card

theorem edgeSign_update (s : Fin n → Bool) (k c : Fin n) (hk : s k = false) :
    edgeSign (Function.update s k true) c = if k < c then -edgeSign s c else edgeSign s c := by
  unfold edgeSign
  by_cases hkc : k < c
  · rw [if_pos hkc]
    have : (univ.filter fun j : Fin n => j < c ∧ Function.update s k true j = true) =
        insert k (univ.filter fun j : Fin n => j < c ∧ s j = true) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hj : j = k
      · subst hj; simp [hkc]
      · simp [hj]
    rw [this, card_insert_of_notMem (by simp [hk]), pow_succ]
    ring
  · rw [if_neg hkc]
    congr 2
    ext j
    simp only [mem_filter, mem_univ, true_and]
    by_cases hj : j = k
    · subst hj; simp [hkc, hk]
    · rw [Function.update_of_ne hj]

theorem edgeSign_antisymm (s : Fin n → Bool) {c c' : Fin n} (hne : c ≠ c') (hc : s c = false)
    (hc' : s c' = false) :
    edgeSign s c * edgeSign (Function.update s c true) c' =
      -(edgeSign s c' * edgeSign (Function.update s c' true) c) := by
  rw [edgeSign_update s c c' hc, edgeSign_update s c' c hc']
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt_of_gt h)]; ring
  · rw [if_neg (not_lt_of_gt h), if_pos h]; ring

variable {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]

/-- The incidence number of a cube of resolutions given abstractly: `X` is a set of points of the
diagram, `circleOf s x` the circle of the smoothing `s` through `x`, and `p c`, `q c` two points
on the two strands at the crossing `c`. The entry at `(x, y)` is the coefficient of the enhanced
state `y` in the differential of `x`. -/
def cubeIncidence (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ) (x y : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  ∑ c : Fin n,
    if x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
        ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) → circleOf x.1 z ≠ circleOf x.1 (q c) →
          y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) then
      edgeSign x.1 c *
        (if circleOf x.1 (p c) = circleOf x.1 (q c) then
          Δ (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c)))
        else
          m (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c))))
    else 0

/-- The unsigned coefficient of the cube edge at the crossing `c`. -/
def edgeEntry (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (m Δ : Bool → Bool → Bool → ℤ)
    (c : Fin n) (x y : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  if x.1 c = false ∧ y.1 = Function.update x.1 c true then
    edgeCoeff (circleOf x.1) (circleOf y.1) (p c) (q c) m Δ x.2 y.2
  else 0

theorem cubeIncidence_eq (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ) (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    cubeIncidence circleOf p q m Δ x y =
      ∑ c : Fin n, edgeSign x.1 c * edgeEntry circleOf p q m Δ c x y := by
  unfold cubeIncidence
  apply Finset.sum_congr rfl
  intro c _
  unfold edgeEntry edgeCoeff
  by_cases h1 : x.1 c = false ∧ y.1 = Function.update x.1 c true
  · by_cases h2 : ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) →
        circleOf x.1 z ≠ circleOf x.1 (q c) → y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z)
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.2.2), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, mul_zero]

theorem edgeEntry_mul_edgeEntry_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ) {c c' : Fin n} {x y z : Σ s : Fin n → Bool, Circ s → Bool}
    (h : edgeEntry circleOf p q m Δ c x y * edgeEntry circleOf p q m Δ c' y z ≠ 0) :
    x.1 c = false ∧ x.1 c' = false ∧ c ≠ c' ∧
      z.1 = Function.update (Function.update x.1 c true) c' true := by
  have h1 : x.1 c = false ∧ y.1 = Function.update x.1 c true := by
    by_contra h1
    apply h
    unfold edgeEntry
    rw [if_neg h1, zero_mul]
  have h2 : y.1 c' = false ∧ z.1 = Function.update y.1 c' true := by
    by_contra h2
    apply h
    unfold edgeEntry
    rw [if_neg h2, mul_zero]
  have hne : c ≠ c' := by
    rintro rfl
    have := h2.1
    rw [h1.2, Function.update_self] at this
    exact Bool.noConfusion this
  refine ⟨h1.1, ?_, hne, ?_⟩
  · have := h2.1
    rwa [h1.2, Function.update_of_ne (Ne.symm hne)] at this
  · rw [h2.2, h1.2]

variable [DecidableEq X] [∀ s, Fintype (Circ s)]

omit [DecidableEq X] in
theorem sum_edgeEntry_mul_edgeEntry (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ)
    {s : Fin n → Bool} {c c' : Fin n} (hc : s c = false) (hc' : s c' = false) (hne : c ≠ c')
    (s11 : Fin n → Bool) (h11 : s11 = Function.update (Function.update s c true) c' true)
    (ℓ : Circ s → Bool) (ℓ'' : Circ s11 → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        edgeEntry circleOf p q m Δ c ⟨s, ℓ⟩ y * edgeEntry circleOf p q m Δ c' y ⟨s11, ℓ''⟩ =
      ∑ ℓ' : Circ (Function.update s c true) → Bool,
        edgeCoeff (circleOf s) (circleOf (Function.update s c true)) (p c) (q c) m Δ ℓ ℓ' *
          edgeCoeff (circleOf (Function.update s c true)) (circleOf s11) (p c') (q c') m Δ ℓ'
            ℓ'' := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Function.update s c true)]
  · apply Finset.sum_congr rfl
    intro ℓ' _
    unfold edgeEntry
    have hc'' : Function.update s c true c' = false := by
      rw [Function.update_of_ne (Ne.symm hne)]; exact hc'
    rw [if_pos ⟨hc, rfl⟩, if_pos ⟨hc'', h11⟩]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro ℓ' _
    unfold edgeEntry
    rw [if_neg (fun h => ht h.2), zero_mul]
  · intro h; exact absurd (mem_univ _) h

theorem sum_sum_edgeEntry_mul_image (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {s : Fin n → Bool} {c c' : Fin n} (hc : s c = false) (hc' : s c' = false) (hne : c ≠ c')
    (s11 : Fin n → Bool) (h11 : s11 = Function.update (Function.update s c true) c' true)
    (ℓ : Circ s → Bool) (L : X → Bool) :
    ∑ ℓ'' : Circ s11 → Bool,
        (∑ y : Σ s : Fin n → Bool, Circ s → Bool,
          edgeEntry circleOf p q mulCoeff comulCoeff c ⟨s, ℓ⟩ y *
            edgeEntry circleOf p q mulCoeff comulCoeff c' y ⟨s11, ℓ''⟩) *
                image (circleOf s11) ℓ'' L =
      edgeOp (circleOf (Function.update s c true)) (p c') (q c')
        (edgeOp (circleOf s) (p c) (q c) (image (circleOf s) ℓ)) L := by
  have hc'' : Function.update s c true c' = false := by
    rw [Function.update_of_ne (Ne.symm hne)]; exact hc'
  have e1 := fun L' => sum_edgeCoeff (hMS s _ c hc rfl) (hsurj s) (hsurj _) ℓ L'
  have e2 := fun ℓ' => sum_edgeCoeff (hMS (Function.update s c true) s11 c' hc'' h11) (hsurj _)
    (hsurj s11) ℓ' L
  simp only [sum_edgeEntry_mul_edgeEntry circleOf p q mulCoeff comulCoeff hc hc' hne s11 h11]
  calc ∑ ℓ'' : Circ s11 → Bool, (∑ ℓ' : Circ (Function.update s c true) → Bool,
          edgeCoeff (circleOf s) (circleOf (Function.update s c true)) (p c) (q c) mulCoeff
            comulCoeff ℓ ℓ' *
          edgeCoeff (circleOf (Function.update s c true)) (circleOf s11) (p c') (q c') mulCoeff
            comulCoeff ℓ' ℓ'') * image (circleOf s11) ℓ'' L
      = ∑ ℓ' : Circ (Function.update s c true) → Bool,
          edgeCoeff (circleOf s) (circleOf (Function.update s c true)) (p c) (q c) mulCoeff
            comulCoeff ℓ ℓ' *
          ∑ ℓ'' : Circ s11 → Bool,
            edgeCoeff (circleOf (Function.update s c true)) (circleOf s11) (p c') (q c') mulCoeff
              comulCoeff ℓ' ℓ'' * image (circleOf s11) ℓ'' L := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ℓ' _
        apply Finset.sum_congr rfl
        intro ℓ'' _
        ring
    _ = ∑ ℓ' : Circ (Function.update s c true) → Bool,
          edgeCoeff (circleOf s) (circleOf (Function.update s c true)) (p c) (q c) mulCoeff
            comulCoeff ℓ ℓ' *
          edgeOp (circleOf (Function.update s c true)) (p c') (q c')
            (image (circleOf (Function.update s c true)) ℓ') L := by
        simp only [e2]
    _ = edgeOp (circleOf (Function.update s c true)) (p c') (q c')
          (fun L' => ∑ ℓ' : Circ (Function.update s c true) → Bool,
            edgeCoeff (circleOf s) (circleOf (Function.update s c true)) (p c) (q c) mulCoeff
              comulCoeff ℓ ℓ' * image (circleOf (Function.update s c true)) ℓ' L') L := by
        rw [edgeOp_sum]
    _ = _ := by
        simp only [e1]

/-- Every square face of the abstract cube commutes at the level of coefficients. -/
theorem sum_edgeEntry_mul_edgeEntry_comm (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c c' : Fin n} (hne : c ≠ c') (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        edgeEntry circleOf p q mulCoeff comulCoeff c x y *
            edgeEntry circleOf p q mulCoeff comulCoeff c' y z =
      ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        edgeEntry circleOf p q mulCoeff comulCoeff c' x y *
            edgeEntry circleOf p q mulCoeff comulCoeff c y z := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨s11, ℓ''⟩ := z
  by_cases hT : s c = false ∧ s c' = false ∧
      s11 = Function.update (Function.update s c true) c' true
  · obtain ⟨hc, hc', h11⟩ := hT
    have h11' : s11 = Function.update (Function.update s c' true) c true := by
      rw [h11, Function.update_comm hne]
    have hc1 : Function.update s c true c' = false := by
      rw [Function.update_of_ne (Ne.symm hne)]; exact hc'
    have hc2 : Function.update s c' true c = false := by
      rw [Function.update_of_ne hne]; exact hc
    have key := coeff_eq_of_sum_mul_image_eq (hsurj s11)
      (fun ℓ'' => ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        edgeEntry circleOf p q mulCoeff comulCoeff c ⟨s, ℓ⟩ y *
          edgeEntry circleOf p q mulCoeff comulCoeff c' y ⟨s11, ℓ''⟩)
      (fun ℓ'' => ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        edgeEntry circleOf p q mulCoeff comulCoeff c' ⟨s, ℓ⟩ y *
          edgeEntry circleOf p q mulCoeff comulCoeff c y ⟨s11, ℓ''⟩)
      (fun L => by
        rw [sum_sum_edgeEntry_mul_image circleOf p q hsurj hMS hc hc' hne s11 h11 ℓ L,
          sum_sum_edgeEntry_mul_image circleOf p q hsurj hMS hc' hc (Ne.symm hne) s11 h11' ℓ L,
          face_commutes (hMS s _ c hc rfl) (hMS s _ c' hc' rfl)
            (hMS (Function.update s c' true) s11 c hc2 h11')
            (hMS (Function.update s c true) s11 c' hc1 h11) ℓ])
    exact congrFun key ℓ''
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro y _
      by_contra h
      obtain ⟨h1, h2, -, h4⟩ := edgeEntry_mul_edgeEntry_ne_zero circleOf p q _ _ h
      exact hT ⟨h2, h1, (show s11 = _ from h4).trans
        (Function.update_comm (Ne.symm hne) true true s)⟩
    · intro y _
      by_contra h
      obtain ⟨h1, h2, -, h4⟩ := edgeEntry_mul_edgeEntry_ne_zero circleOf p q _ _ h
      exact hT ⟨h1, h2, h4⟩


/-- **The abstract cube is a complex.** If every circle has a point and every edge of the cube
merges two circles or cuts one in two, then the incidence matrix of the cube with the structure
constants of `ℤ[x]/(x²)` squares to zero. -/
theorem cubeIncidence_comp_self_aux (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        cubeIncidence circleOf p q mulCoeff comulCoeff x y *
          cubeIncidence circleOf p q mulCoeff comulCoeff y z = 0 := by
  set T : Fin n → Fin n → ℤ := fun c c' =>
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
      edgeEntry circleOf p q mulCoeff comulCoeff c x y *
          edgeEntry circleOf p q mulCoeff comulCoeff c' y z
    with hT
  set W : Fin n → Fin n → ℤ := fun c c' =>
    edgeSign x.1 c * edgeSign (Function.update x.1 c true) c' * T c c' with hW
  have step : ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        cubeIncidence circleOf p q mulCoeff comulCoeff x y *
          cubeIncidence circleOf p q mulCoeff comulCoeff y z = ∑ c, ∑ c', W c c' := by
    simp only [cubeIncidence_eq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c' _
    rw [hW, hT]
    simp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x.1 c = false ∧ y.1 = Function.update x.1 c true
    · have : edgeSign y.1 c' = edgeSign (Function.update x.1 c true) c' := by rw [h.2]
      rw [this]; ring
    · have : edgeEntry circleOf p q mulCoeff comulCoeff c x y = 0 := by
        unfold edgeEntry; rw [if_neg h]
      rw [this]; ring
  have T0 : ∀ c c', T c c' ≠ 0 → x.1 c = false ∧ x.1 c' = false ∧ c ≠ c' := by
    intro c c' h
    by_contra hcon
    apply h
    apply Finset.sum_eq_zero
    intro y _
    by_contra hy
    obtain ⟨h1, h2, h3, -⟩ := edgeEntry_mul_edgeEntry_ne_zero circleOf p q _ _ hy
    exact hcon ⟨h1, h2, h3⟩
  have anti : ∀ c c', W c c' = -W c' c := by
    intro c c'
    by_cases hcc : c = c'
    · subst hcc
      have : T c c = 0 := by
        by_contra h
        exact (T0 c c h).2.2 rfl
      simp only [hW, this, mul_zero, neg_zero]
    · have hTT : T c c' = T c' c := sum_edgeEntry_mul_edgeEntry_comm circleOf p q hsurj hMS hcc x z
      by_cases h0 : T c c' = 0
      · have h0' : T c' c = 0 := hTT ▸ h0
        simp only [hW, h0, h0', mul_zero, neg_zero]
      · obtain ⟨h1, h2, -⟩ := T0 c c' h0
        simp only [hW]
        rw [edgeSign_antisymm x.1 hcc h1 h2, hTT]
        ring
  rw [step]
  have : ∑ c, ∑ c', W c c' = -∑ c, ∑ c', W c c' := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c' _
    exact anti c' c
  omega


omit [Fintype X] [∀ s, DecidableEq (Circ s)] [DecidableEq X] [∀ s, Fintype (Circ s)] in
/-- The literal form of the merge-or-split hypothesis. -/
theorem mergeOrSplit_of_forall (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hms : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      (circleOf s (p c) ≠ circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) = circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ↔
          circleOf s u = circleOf s v ∨
            ((circleOf s u = circleOf s (p c) ∨ circleOf s u = circleOf s (q c)) ∧
              (circleOf s v = circleOf s (p c) ∨ circleOf s v = circleOf s (q c)))) ∨
      (circleOf s (p c) = circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) ≠ circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf s u = circleOf s v ↔
          circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ∨
            ((circleOf (Function.update s c true) u = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) u = circleOf (Function.update s c true) (q c)) ∧
              (circleOf (Function.update s c true) v = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) v =
                  circleOf (Function.update s c true) (q c)))))
    (s s' : Fin n → Bool) (c : Fin n) (hc : s c = false) (hs' : s' = Function.update s c true) :
    MergeOrSplit (circleOf s) (circleOf s') (p c) (q c) := by
  subst hs'
  rcases hms s c hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h2, h1, h3⟩

omit [DecidableEq X] [∀ s, Fintype (Circ s)] in
/-- The span of the enhanced states whose circle through the point `pt` is labelled `x` is stable
under the differential: there is no incidence from such a state to one whose circle through `pt`
is labelled `1`. -/
theorem cubeIncidence_eq_zero_of_marked_aux (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (pt : X) (y z : Σ s : Fin n → Bool, Circ s → Bool) (hy : y.2 (circleOf y.1 pt) = true)
    (hz : z.2 (circleOf z.1 pt) = false) :
    cubeIncidence circleOf p q mulCoeff comulCoeff y z = 0 := by
  rw [cubeIncidence_eq]
  apply Finset.sum_eq_zero
  intro c _
  unfold edgeEntry
  by_cases h : y.1 c = false ∧ z.1 = Function.update y.1 c true
  · rw [if_pos h]
    have hms := hMS y.1 z.1 c h.1 h.2
    unfold edgeCoeff
    by_cases hcompat : ∀ w : X, circleOf y.1 w ≠ circleOf y.1 (p c) →
        circleOf y.1 w ≠ circleOf y.1 (q c) → z.2 (circleOf z.1 w) = y.2 (circleOf y.1 w)
    · rw [if_pos hcompat]
      have hon : circleOf y.1 pt = circleOf y.1 (p c) ∨ circleOf y.1 pt = circleOf y.1 (q c) := by
        by_contra hoff
        rw [not_or] at hoff
        have := hcompat pt hoff.1 hoff.2
        rw [hy, hz] at this
        exact Bool.noConfusion this
      by_cases he : circleOf y.1 (p c) = circleOf y.1 (q c)
      · rw [if_pos he]
        have R := hms.split he
        have h1 : y.2 (circleOf y.1 (p c)) = true := by
          rcases hon with h1 | h1
          · rw [← h1]; exact hy
          · rw [he, ← h1]; exact hy
        have h2 : circleOf z.1 pt = circleOf z.1 (p c) ∨ circleOf z.1 pt = circleOf z.1 (q c) := by
          apply (R.coarse_eq_iff pt).1
          rcases hon with h2 | h2
          · exact h2
          · exact h2.trans he.symm
        rw [h1]
        rcases h2 with h2 | h2
        · rw [← h2, hz]; simp [comulCoeff]
        · rw [← h2, hz]; simp [comulCoeff]
      · rw [if_neg he]
        have R := hms.merge he
        have h2 : circleOf z.1 pt = circleOf z.1 (p c) := (R.coarse_eq_iff pt).2 hon
        rw [← h2, hz]
        rcases hon with h1 | h1
        · rw [← h1, hy]; simp [mulCoeff]
        · rw [← h1, hy]; simp [mulCoeff]
    · rw [if_neg hcompat, mul_zero]
  · rw [if_neg h, mul_zero]

end Global


section Main

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]
  [Fintype (Σ s : Fin n → Bool, Circ s → Bool)]

/-- **The cube of resolutions is a complex.** Let `circleOf s : X → Circ s` send each point of a
diagram to its circle in the smoothing `s`, every circle having a point, and let `p c`, `q c` be
points on the two strands at the crossing `c`. If changing any crossing from the `0`- to the
`1`-smoothing either joins the two circles through `p c` and `q c` or cuts their common circle in
two, then the incidence matrix built from the multiplication and comultiplication of `ℤ[x]/(x²)`
squares to zero. -/
theorem cubeIncidence_comp_self (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hms : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      (circleOf s (p c) ≠ circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) = circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ↔
          circleOf s u = circleOf s v ∨
            ((circleOf s u = circleOf s (p c) ∨ circleOf s u = circleOf s (q c)) ∧
              (circleOf s v = circleOf s (p c) ∨ circleOf s v = circleOf s (q c)))) ∨
      (circleOf s (p c) = circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) ≠ circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf s u = circleOf s v ↔
          circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ∨
            ((circleOf (Function.update s c true) u = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) u = circleOf (Function.update s c true) (q c)) ∧
              (circleOf (Function.update s c true) v = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) v =
                  circleOf (Function.update s c true) (q c)))))
    (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        cubeIncidence circleOf p q mulCoeff comulCoeff x y *
          cubeIncidence circleOf p q mulCoeff comulCoeff y z = 0 := by
  classical
  have h := cubeIncidence_comp_self_aux circleOf p q hsurj
    (mergeOrSplit_of_forall circleOf p q hms) x z
  convert h

omit [∀ s, Fintype (Circ s)] [Fintype (Σ s : Fin n → Bool, Circ s → Bool)] in
/-- **The marked circle.** Under the merge-or-split hypothesis there is no incidence from an
enhanced state whose circle through a point `pt` is labelled `x` to one whose circle through `pt`
is labelled `1`: the enhanced states with the marked circle labelled `x` span a subcomplex, and
the reduced complex is the quotient by it. -/
theorem cubeIncidence_eq_zero_of_marked (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hms : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      (circleOf s (p c) ≠ circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) = circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ↔
          circleOf s u = circleOf s v ∨
            ((circleOf s u = circleOf s (p c) ∨ circleOf s u = circleOf s (q c)) ∧
              (circleOf s v = circleOf s (p c) ∨ circleOf s v = circleOf s (q c)))) ∨
      (circleOf s (p c) = circleOf s (q c) ∧
        circleOf (Function.update s c true) (p c) ≠ circleOf (Function.update s c true) (q c) ∧
        ∀ u v, circleOf s u = circleOf s v ↔
          circleOf (Function.update s c true) u = circleOf (Function.update s c true) v ∨
            ((circleOf (Function.update s c true) u = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) u = circleOf (Function.update s c true) (q c)) ∧
              (circleOf (Function.update s c true) v = circleOf (Function.update s c true) (p c) ∨
                circleOf (Function.update s c true) v =
                  circleOf (Function.update s c true) (q c)))))
    (pt : X) (y z : Σ s : Fin n → Bool, Circ s → Bool) (hy : y.2 (circleOf y.1 pt) = true)
    (hz : z.2 (circleOf z.1 pt) = false) :
    cubeIncidence circleOf p q mulCoeff comulCoeff y z = 0 :=
  cubeIncidence_eq_zero_of_marked_aux circleOf p q (mergeOrSplit_of_forall circleOf p q hms)
    pt y z hy hz

end Main

end CubeCommutes
end KhovanovB
