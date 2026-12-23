/-
Flows along segments between integer points, compared with natural numbers.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.InsideFlows
import Canon.Lemmas.FloerLinks.Reidemeister.PointCodes
import Canon.Lemmas.Logic.Numerals

/-!
# Flows compared with natural numbers

A segment between integer points is coded by a natural number each way.  When the codes of two
lists of weighted segments are computed once, the kernel compares their flows fast.

* `FloerLinks.IsListing`: a list of all elements of a type.
* `FloerLinks.intFlowAt_eq_of_sameFlow`: the comparison.
-/

open GlFoam GlFoam.Witness Numerals

namespace FloerLinks

variable {ι κ : Type}

/-- An integer handed on as a numeral. -/
def intThen {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => numeralThen n fun n => k (.ofNat n)
  | .negSucc n => numeralThen n fun n => k (.negSucc n)

/-- Weighted segments between integer points, handed on with their codes each way. -/
def codedThen {α : Type} (w : ι → ℤ) (a b : ι → ℤ × ℤ) : List ι → (List (ℕ × ℕ × ℤ) → α) → α
  | [], k => k []
  | i :: l, k => numeralThen (pointCode (a i)) fun x => numeralThen (pointCode (b i)) fun y =>
      numeralThen (Nat.pair x y) fun m => numeralThen (Nat.pair y x) fun n =>
        intThen (w i) fun v => codedThen w a b l fun M => k ((m, n, v) :: M)

/-- What is handed on. -/
theorem codedThen_eq {α : Type} (w : ι → ℤ) (a b : ι → ℤ × ℤ) : ∀ (l : List ι)
    (k : List (ℕ × ℕ × ℤ) → α), codedThen w a b l k =
      k (l.map fun i => (Nat.pair (pointCode (a i)) (pointCode (b i)),
        Nat.pair (pointCode (b i)) (pointCode (a i)), w i))
  | [], _ => rfl
  | i :: l, k => by
    have h : ∀ (z : ℤ) (k : ℤ → α), intThen z k = k z := fun z k => by
      cases z <;> simp only [intThen, numeralThen_eq]
    simp only [codedThen, numeralThen_eq, h, codedThen_eq w a b l, List.map_cons]

/-- The flow of coded segments along one of them. -/
def codedFlow (M : List (ℕ × ℕ × ℤ)) (k : ℕ) : ℤ :=
  List.rec 0 (fun e _ s => cond (Nat.beq e.1 k) (cond (Nat.beq e.2.1 k) s (e.2.2 + s))
    (cond (Nat.beq e.2.1 k) (s - e.2.2) s)) M

/-- Two lists of coded segments have the same flow along all of them. -/
def sameFlow (M M' : List (ℕ × ℕ × ℤ)) : Bool :=
  (M ++ M').all fun e => decide (codedFlow M e.1 = codedFlow M' e.1)

/-- Every element of a type is on the list once. -/
def IsListing (l : List ι) : Prop := l.Nodup ∧ ∀ i, i ∈ l

/-- The numbers below `n` are listed. -/
theorem isListing_finRange (n : ℕ) : IsListing (List.finRange n) :=
  ⟨List.nodup_finRange n, List.mem_finRange⟩

/-- Two types listed one after the other. -/
theorem IsListing.sum {l : List ι} {l' : List κ} (h : IsListing l) (h' : IsListing l') :
    IsListing (l.map Sum.inl ++ l'.map Sum.inr) :=
  ⟨(h.1.map Sum.inl_injective).append (h'.1.map Sum.inr_injective) (by simp [List.Disjoint]), by
    rintro (i | j)
    · simpa using h.2 i
    · simpa using h'.2 j⟩

/-- The pieces of a diagram with `m` segments and `n` crossings are listed. -/
theorem isListing_pieces (m n : ℕ) : IsListing
    ((List.finRange m).map Sum.inl ++ (List.finRange n ×ˢ List.finRange 8).map Sum.inr) :=
  (isListing_finRange m).sum ⟨(List.nodup_finRange n).product (List.nodup_finRange 8), fun _ =>
    List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩⟩

variable [Fintype ι] [Fintype κ]

/-- It is the flow between the ends. -/
theorem codedFlow_eq (w : ι → ℤ) (a b : ι → ℤ × ℤ) {l : List ι} (hl : IsListing l)
    (x y : ℤ × ℤ) : codedFlow (l.map fun i => (Nat.pair (pointCode (a i)) (pointCode (b i)),
      Nat.pair (pointCode (b i)) (pointCode (a i)), w i)) (Nat.pair (pointCode x) (pointCode y)) =
      intFlowAt w a b x y := by
  classical
  have key : ∀ l : List ι, codedFlow (l.map fun i =>
      (Nat.pair (pointCode (a i)) (pointCode (b i)), Nat.pair (pointCode (b i)) (pointCode (a i)),
        w i)) (Nat.pair (pointCode x) (pointCode y)) =
      (l.map fun i => ((if a i = x ∧ b i = y then w i else 0) -
        if a i = y ∧ b i = x then w i else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h : ∀ u v : ℤ × ℤ, Nat.beq (Nat.pair (pointCode u) (pointCode v))
          (Nat.pair (pointCode x) (pointCode y)) = decide (u = x ∧ v = y) := fun u v => by
        rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.pair_eq_pair, pointCode_injective.eq_iff,
          pointCode_injective.eq_iff, decide_eq_true_iff]
      rw [List.map_cons, List.map_cons, List.sum_cons, ← ih]
      show cond (Nat.beq _ _) (cond (Nat.beq _ _) (codedFlow _ _) (w i + codedFlow _ _))
        (cond (Nat.beq _ _) (codedFlow _ _ - w i) (codedFlow _ _)) = _
      rw [h, h, show decide (b i = x ∧ a i = y) = decide (a i = y ∧ b i = x) from
        decide_eq_decide.2 and_comm]
      by_cases h₁ : a i = x ∧ b i = y <;> by_cases h₂ : a i = y ∧ b i = x
      · rw [decide_eq_true h₁, decide_eq_true h₂, if_pos h₁, if_pos h₂]; simp
      · rw [decide_eq_true h₁, decide_eq_false h₂, if_pos h₁, if_neg h₂]; simp
      · rw [decide_eq_false h₁, decide_eq_true h₂, if_neg h₁, if_pos h₂]; simp; ring
      · rw [decide_eq_false h₁, decide_eq_false h₂, if_neg h₁, if_neg h₂]; simp
  rw [key, intFlowAt, ← List.sum_toFinset _ hl.1]
  exact congrArg₂ _ (Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hl.2 i)) rfl

/-- **Flows compared with natural numbers** agree along the segments of both. -/
theorem intFlowAt_eq_of_sameFlow {w : ι → ℤ} {a b : ι → ℤ × ℤ} {w' : κ → ℤ} {a' b' : κ → ℤ × ℤ}
    {l : List ι} {l' : List κ} (hl : IsListing l) (hl' : IsListing l')
    (h : (codedThen w a b l fun M => codedThen w' a' b' l' (sameFlow M)) = true) :
    (∀ i, intFlowAt w a b (a i) (b i) = intFlowAt w' a' b' (a i) (b i)) ∧
      ∀ j, intFlowAt w a b (a' j) (b' j) = intFlowAt w' a' b' (a' j) (b' j) := by
  simp only [codedThen_eq, sameFlow, List.all_append, Bool.and_eq_true, List.all_map,
    List.all_eq_true, Function.comp_apply, decide_eq_true_eq, codedFlow_eq _ _ _ hl,
    codedFlow_eq _ _ _ hl'] at h
  exact ⟨fun i => h.1 i (hl.2 i), fun j => h.2 j (hl'.2 j)⟩

end FloerLinks
