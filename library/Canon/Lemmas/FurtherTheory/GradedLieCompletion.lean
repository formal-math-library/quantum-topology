import Canon.RingTheory.GradedCompletion
import Mathlib.Algebra.Lie.Graded

/-!
# The completion of a graded Lie algebra

The formal sums of homogeneous elements of a graded Lie algebra form a Lie algebra, for the bracket
that is taken term by term.

## Main results

* `FurtherTheory.completedLieRing`: the Lie ring of formal sums.
* `FurtherTheory.sum_lie_single`: the bracket of two homogeneous elements.
* `FurtherTheory.exists_linearEquiv_single`: the completion of a Lie algebra in one degree.
-/

namespace FurtherTheory

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] {ℳ : ℕ → Submodule k L}

/-- A homogeneous element gives a formal sum with a single term. -/
theorem exists_eq_single {i : ℕ} {a : L} (ha : a ∈ ℳ i) :
    ∃ v : GradedCompletion.space ℳ, v.1 = Pi.single i a :=
  ⟨⟨Pi.single i a, fun d => by
    rcases eq_or_ne d i with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _⟩, rfl⟩

variable (k L) in
/-- The completion of a Lie algebra that lies in one degree is the Lie algebra. -/
theorem exists_linearEquiv_single (i : ℕ) :
    ∃ e : L ≃ₗ[k] GradedCompletion.space fun d => if d = i then (⊤ : Submodule k L) else ⊥,
      ∀ x, (e x).1 = Pi.single i x := by
  have h : ∀ x, Pi.single i x ∈ GradedCompletion.space fun d =>
      if d = i then (⊤ : Submodule k L) else ⊥ := fun x => by
    obtain ⟨v, hv⟩ := exists_eq_single (ℳ := fun d => if d = i then (⊤ : Submodule k L) else ⊥)
      (a := x) (i := i) (by rw [if_pos rfl]; exact Submodule.mem_top)
    exact hv ▸ v.2
  refine ⟨LinearEquiv.ofBijective ((LinearMap.single k (fun _ => L) i).codRestrict _ h)
    ⟨fun x y hxy => Pi.single_injective i (congrArg Subtype.val hxy), fun v => ⟨v.1 i, ?_⟩⟩,
    fun _ => rfl⟩
  refine Subtype.ext (funext fun d => ?_)
  change (Pi.single i (v.1 i) : ℕ → L) d = v.1 d
  rcases eq_or_ne d i with rfl | hd
  · rw [Pi.single_eq_same]
  · have h0 : v.1 d ∈ if d = i then (⊤ : Submodule k L) else ⊥ := v.2 d
    rw [if_neg hd, Submodule.mem_bot] at h0
    rw [Pi.single_eq_of_ne hd, h0]

/-- The bracket of two formal sums with a single term. -/
theorem sum_lie_single (i j : ℕ) (a b : L) (d : ℕ) :
    ∑ q ∈ Finset.antidiagonal d, ⁅(Pi.single i a : ℕ → L) q.1, (Pi.single j b : ℕ → L) q.2⁆ =
      (Pi.single (i + j) ⁅a, b⁆ : ℕ → L) d := by
  rcases eq_or_ne d (i + j) with rfl | h
  · rw [Finset.sum_eq_single_of_mem (i, j) (Finset.mem_antidiagonal.2 rfl), Pi.single_eq_same,
      Pi.single_eq_same, Pi.single_eq_same]
    intro q hq hne
    rw [Finset.mem_antidiagonal] at hq
    have h : q.1 ≠ i := fun h => hne (Prod.ext h (by omega))
    rw [Pi.single_eq_of_ne h, zero_lie]
  · rw [Pi.single_eq_of_ne h]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    rcases eq_or_ne q.1 i with h1 | h1
    · rw [Pi.single_eq_of_ne (by omega : q.2 ≠ j), lie_zero]
    · rw [Pi.single_eq_of_ne h1, zero_lie]

/-- Two ways of summing over the triples with a given sum. -/
theorem sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M) (d : ℕ) :
    ∑ q ∈ Finset.antidiagonal d, ∑ s ∈ Finset.antidiagonal q.2, f q.1 s.1 s.2 =
      ∑ q ∈ Finset.antidiagonal d, ∑ s ∈ Finset.antidiagonal q.1, f s.1 s.2 q.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => rfl <;>
  · obtain ⟨⟨a, b⟩, c, d⟩ := x
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    obtain ⟨rfl, rfl⟩ := hx
    simp [add_assoc]

/-- The bracket of a formal sum with itself vanishes. -/
theorem sum_lie_self (v : ℕ → L) (d : ℕ) :
    ∑ q ∈ Finset.antidiagonal d, ⁅v q.1, v q.2⁆ = 0 := by
  refine Finset.sum_involution (fun q _ => q.swap) (fun q _ => ?_) (fun q _ h h' => h ?_)
    (fun q hq => ?_) fun q _ => q.swap_swap
  · rw [Prod.fst_swap, Prod.snd_swap, ← lie_skew, neg_add_cancel]
  · have h1 : q.2 = q.1 := congrArg Prod.fst h'
    rw [h1, lie_self]
  · rw [Finset.mem_antidiagonal] at hq ⊢
    rw [Prod.fst_swap, Prod.snd_swap, add_comm, hq]

/-- The Jacobi identity for formal sums. -/
theorem sum_lie_sum_lie (u v w : ℕ → L) (d : ℕ) :
    ∑ q ∈ Finset.antidiagonal d, ⁅u q.1, ∑ s ∈ Finset.antidiagonal q.2, ⁅v s.1, w s.2⁆⁆ =
      ∑ q ∈ Finset.antidiagonal d, ⁅∑ s ∈ Finset.antidiagonal q.1, ⁅u s.1, v s.2⁆, w q.2⁆ +
        ∑ q ∈ Finset.antidiagonal d, ⁅v q.1, ∑ s ∈ Finset.antidiagonal q.2, ⁅u s.1, w s.2⁆⁆ := by
  simp only [lie_sum, sum_lie]
  rw [← sum_antidiagonal_assoc fun a b c => ⁅⁅u a, v b⁆, w c⁆,
    sum_antidiagonal_assoc fun a b c => ⁅v a, ⁅u b, w c⁆⁆]
  have h : ∀ q : ℕ × ℕ, ∑ s ∈ Finset.antidiagonal q.1, ⁅v s.1, ⁅u s.2, w q.2⁆⁆ =
      ∑ s ∈ Finset.antidiagonal q.1, ⁅v s.2, ⁅u s.1, w q.2⁆⁆ := fun q =>
    (Finset.Nat.sum_antidiagonal_swap (f := fun s => ⁅v s.1, ⁅u s.2, w q.2⁆⁆)).symm
  simp only [h]
  rw [← sum_antidiagonal_assoc fun a b c => ⁅v b, ⁅u a, w c⁆⁆, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => leibniz_lie _ _ _

variable (ℳ) in
/-- **The completed Lie algebra.**  The formal sums of homogeneous elements of a graded Lie algebra
form a Lie ring, for the bracket that is taken term by term. -/
@[reducible] def completedLieRing [SetLike.GradedBracket ℳ] :
    LieRing (GradedCompletion.space ℳ) where
  bracket v w := ⟨fun d => ∑ q ∈ Finset.antidiagonal d, ⁅v.1 q.1, w.1 q.2⁆, fun d =>
    sum_mem fun q hq => Finset.mem_antidiagonal.1 hq ▸
      SetLike.GradedBracket.bracket_mem (v.2 q.1) (w.2 q.2)⟩
  add_lie u v w := Subtype.ext <| funext fun d => by
    simp [Finset.sum_add_distrib]
  lie_add u v w := Subtype.ext <| funext fun d => by
    simp [Finset.sum_add_distrib]
  lie_self v := Subtype.ext <| funext fun d => sum_lie_self v.1 d
  leibniz_lie u v w := Subtype.ext <| funext fun d => sum_lie_sum_lie u.1 v.1 w.1 d

end FurtherTheory
