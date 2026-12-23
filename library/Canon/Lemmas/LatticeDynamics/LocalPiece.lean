/-
Decomposition of an almost local element into strictly local pieces.
-/
import Canon.Lemmas.LatticeDynamics.LocalNet

/-!
# Telescopic decomposition into local pieces

For an element of the algebra of a finite set `Λ` of sites and an increasing sequence `B n` of
sets, the differences of the conditional expectations onto `Λ ∩ B n` are pieces supported in
`Λ ∩ B n` that sum to the element once `Λ ⊆ B n`, and they are small where the element almost
commutes with the observables outside `B n`.

* `LatticeDynamics.IsLocalNet.localPiece`: the pieces.
* `LatticeDynamics.IsLocalNet.norm_localPiece_succ_le`: their bound.
-/

namespace LatticeDynamics.IsLocalNet

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P)

/-- The pieces of `a`: the expectation onto `Λ ∩ B 0`, then the differences of the expectations
onto `Λ ∩ B (n + 1)` and `Λ ∩ B n`. -/
noncomputable def localPiece (Λ : Finset V) (B : ℕ → Finset V) (a : A) : ℕ → A
  | 0 => hP.expect (Λ \ B 0) a
  | n + 1 => hP.expect (Λ \ B (n + 1)) a - hP.expect (Λ \ B n) a

variable {Λ : Finset V} {B : ℕ → Finset V} {a : A}

/-- The first pieces sum to the expectation onto the last set. -/
theorem sum_localPiece (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), hP.localPiece Λ B a k = hP.expect (Λ \ B n) a := by
  induction n with
  | zero => simp [localPiece]
  | succ n ih => rw [Finset.sum_range_succ, ih, localPiece, add_sub_cancel]

/-- The pieces sum to the element once the sets cover the region. -/
theorem sum_localPiece_eq_self {n : ℕ} (hn : Λ ⊆ B n) :
    ∑ k ∈ Finset.range (n + 1), hP.localPiece Λ B a k = a := by
  rw [sum_localPiece, Finset.sdiff_eq_empty_iff_subset.2 hn, expect_empty]
  rfl

/-- The piece of index `n` is supported in `Λ ∩ B n`. -/
theorem localPiece_mem (hB : Monotone B) (ha : a ∈ P Λ) (n : ℕ) :
    hP.localPiece Λ B a n ∈ P (Λ ∩ B n) := by
  have h : ∀ m, hP.expect (Λ \ B m) a ∈ P (Λ ∩ B m) := fun m => by
    simpa [sdiff_sdiff_right_self] using hP.expect_mem (T := Λ \ B m) ha
  cases n with
  | zero => exact h 0
  | succ n =>
    exact sub_mem (h (n + 1))
      (hP.mono (Finset.inter_subset_inter le_rfl (hB n.le_succ)) (h n))

/-- The pieces of a self-adjoint element are self-adjoint. -/
theorem isSelfAdjoint_localPiece (ha : IsSelfAdjoint a) (n : ℕ) :
    IsSelfAdjoint (hP.localPiece Λ B a n) := by
  cases n with
  | zero => exact hP.isSelfAdjoint_expect _ ha
  | succ n => exact (hP.isSelfAdjoint_expect _ ha).sub (hP.isSelfAdjoint_expect _ ha)

/-- The first piece is bounded by the element. -/
theorem norm_localPiece_zero_le : ‖hP.localPiece Λ B a 0‖ ≤ ‖a‖ := hP.norm_expect_le _ a

/-- A piece is bounded by the commutators of the element with the unitaries outside the two sets
that define it. -/
theorem norm_localPiece_succ_le {φ : ℕ → ℝ} {n : ℕ}
    (h : ∀ m, n ≤ m → m ≤ n + 1 →
      ∀ u ∈ unitary A, u ∈ P (Λ \ B m) → ‖a * u - u * a‖ ≤ φ m) :
    ‖hP.localPiece Λ B a (n + 1)‖ ≤ φ n + φ (n + 1) := by
  rw [localPiece, show hP.expect (Λ \ B (n + 1)) a - hP.expect (Λ \ B n) a
    = (hP.expect (Λ \ B (n + 1)) a - a) - (hP.expect (Λ \ B n) a - a) by abel, add_comm (φ n)]
  exact (norm_sub_le _ _).trans (add_le_add
    (hP.norm_expect_sub_le (h (n + 1) n.le_succ le_rfl))
    (hP.norm_expect_sub_le (h n le_rfl n.le_succ)))

end LatticeDynamics.IsLocalNet
