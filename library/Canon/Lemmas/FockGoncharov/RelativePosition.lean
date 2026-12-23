/-
Two complete flags have exactly one relative position.
-/
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality

/-!
# The relative position of two flags

Two complete flags of `K^m` have exactly one relative position: there is a basis adapted to both
flags, and the order in which its vectors give the second flag is determined. This is the Bruhat
decomposition of the general linear group.

## Main results

* `FockGoncharov.existsUnique_hasRelativePosition`
-/

open scoped MatrixGroups
open Matrix HigherTeichmuller

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- A permutation that lowers no index is the identity. -/
theorem _root_.Equiv.Perm.eq_one_of_forall_le {w : Equiv.Perm (Fin m)} (h : ∀ j, w j ≤ j) :
    w = 1 := by
  refine Equiv.ext fun j => ?_
  rw [Equiv.Perm.coe_one, id_eq]
  by_contra hne
  have hsum : ∑ j, ((w j : Fin m) : ℕ) < ∑ j : Fin m, (j : ℕ) :=
    Finset.sum_lt_sum (fun i _ => h i)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h j) fun e => hne (Fin.ext e)⟩
  exact hsum.ne (Equiv.sum_comp w fun j : Fin m => (j : ℕ))

/-- The index `i` is the last one at which the vector `v` does not vanish. -/
def IsLastIndex (v : Fin m → K) (i : Fin m) : Prop :=
  v i ≠ 0 ∧ ∀ j, i < j → v j = 0

theorem exists_isLastIndex {v : Fin m → K} (hv : v ≠ 0) : ∃ i, IsLastIndex v i := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := ⟨i, by simpa using hi⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra hne'
  exact absurd (Finset.le_max' _ j (by simpa using hne')) (not_le.2 hj)

/-- A matrix whose column `j` ends at the index `j` is an invertible upper triangular matrix. -/
theorem exists_borelUpper_of_isLastIndex {b : Matrix (Fin m) (Fin m) K}
    (h : ∀ j, IsLastIndex (fun i => b i j) j) :
    ∃ u ∈ borelUpper m K, (u : Matrix (Fin m) (Fin m) K) = b := by
  have ht : b.BlockTriangular id := fun i j hij => (h j).2 i hij
  have hd : b.det ≠ 0 := by
    rw [det_of_isUpperTriangular ht]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (h j).1
  exact ⟨GeneralLinearGroup.mkOfDetNeZero b hd, ht, rfl⟩

/-- The diagonal entries of an invertible upper triangular matrix do not vanish. -/
theorem apply_self_ne_zero {u : GL (Fin m) K} (hu : u ∈ borelUpper m K) (i : Fin m) :
    (u : Matrix (Fin m) (Fin m) K) i i ≠ 0 := by
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  rw [det_of_isUpperTriangular hu] at hd
  exact Finset.prod_ne_zero_iff.1 hd i (Finset.mem_univ i)

theorem IsLastIndex.eq {v : Fin m → K} {i j : Fin m} (hi : IsLastIndex v i)
    (hj : IsLastIndex v j) : i = j :=
  le_antisymm (not_lt.1 fun h => hi.1 (hj.2 i h)) (not_lt.1 fun h => hj.1 (hi.2 j h))

/-- Two positions of the same pair of flags agree. -/
theorem HasRelativePosition.unique {F F' : Flag K m} {w w' : Equiv.Perm (Fin m)}
    (h : HasRelativePosition F F' w) (h' : HasRelativePosition F F' w') : w = w' := by
  obtain ⟨a, a', rfl, rfl, e⟩ := h
  obtain ⟨c, c', hc, hc', e'⟩ := h'
  have hu : a⁻¹ * c ∈ borelUpper m K := QuotientGroup.eq.1 hc.symm
  have hu' : a'⁻¹ * c' ∈ borelUpper m K := QuotientGroup.eq.1 hc'.symm
  obtain ⟨u, rfl⟩ : ∃ u, c = a * u := ⟨a⁻¹ * c, by group⟩
  obtain ⟨u', rfl⟩ : ∃ u', c' = a' * u' := ⟨a'⁻¹ * c', by group⟩
  rw [inv_mul_cancel_left] at hu hu'
  have key : (u : Matrix (Fin m) (Fin m) K).submatrix id w' =
      (u' : Matrix (Fin m) (Fin m) K).submatrix (w⁻¹ : Equiv.Perm (Fin m)) id := by
    have h₁ : (a : Matrix (Fin m) (Fin m) K) * (u : Matrix (Fin m) (Fin m) K).submatrix id w' =
        (a : Matrix (Fin m) (Fin m) K) *
          (u' : Matrix (Fin m) (Fin m) K).submatrix (w⁻¹ : Equiv.Perm (Fin m)) id := by
      have h₂ : (a' : Matrix (Fin m) (Fin m) K) * (u' : Matrix (Fin m) (Fin m) K) =
          ((a : Matrix (Fin m) (Fin m) K) * (u : Matrix (Fin m) (Fin m) K)).submatrix id w' := by
        simpa using e'
      ext i j
      have h₃ := congrFun (congrFun h₂ i) j
      rw [e, mul_apply, submatrix_apply, mul_apply] at h₃
      rw [mul_apply, mul_apply, ← Equiv.sum_comp w fun k =>
        (a : Matrix (Fin m) (Fin m) K) i k *
          (u' : Matrix (Fin m) (Fin m) K).submatrix (w⁻¹ : Equiv.Perm (Fin m)) id k j]
      simpa using h₃.symm
    have h₄ := congrArg (fun M => ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * M) h₁
    simpa [← mul_assoc] using h₄
  have hle : ∀ j, (w⁻¹ * w') j ≤ j := fun j => le_of_not_gt fun hlt => by
    have h₁ := congrFun (congrFun key (w' j)) j
    have h₂ : (u' : Matrix (Fin m) (Fin m) K) ((w⁻¹ * w') j) j = 0 := hu' hlt
    rw [submatrix_apply, submatrix_apply, id_eq, id_eq] at h₁
    exact apply_self_ne_zero hu (w' j) (h₁.trans h₂)
  exact (inv_mul_eq_one.1 (Equiv.Perm.eq_one_of_forall_le hle))

/-- **The relative position of two complete flags exists and is unique** (the Bruhat decomposition):
there is a basis whose first `a` vectors span the `a`-dimensional member of the first flag and
whose vectors `w 0, …, w (a - 1)` span that of the second, and the permutation `w` is determined
by the two flags. -/
theorem existsUnique_hasRelativePosition (F F' : Flag K m) : ∃! w, HasRelativePosition F F' w := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h h' => h.unique h'
  induction F using QuotientGroup.induction_on with
  | H g =>
  induction F' using QuotientGroup.induction_on with
  | H g' =>
  obtain ⟨h, rfl⟩ : ∃ h, g' = g * h := ⟨g⁻¹ * g', by group⟩
  have hne (x : Fin m → K) (hx : x ≠ 0) : (h : Matrix (Fin m) (Fin m) K) *ᵥ x ≠ 0 := fun h₀ =>
    hx <| by
      have := congrArg (fun y => ((h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ y) h₀
      simpa using this
  -- among the vectors that end at `j`, one whose image under `h` ends as early as possible
  have key (j : Fin m) : ∃ (x : Fin m → K) (i : Fin m), IsLastIndex x j ∧
      IsLastIndex ((h : Matrix (Fin m) (Fin m) K) *ᵥ x) i ∧
      ∀ (y : Fin m → K) (k : Fin m), IsLastIndex y j →
        IsLastIndex ((h : Matrix (Fin m) (Fin m) K) *ᵥ y) k → i ≤ k := by
    have h₁ : IsLastIndex (Pi.single j 1 : Fin m → K) j :=
      ⟨by simp, fun k hk => Pi.single_eq_of_ne hk.ne' _⟩
    obtain ⟨k, hk⟩ := exists_isLastIndex (hne _ fun h₀ => h₁.1 (congrFun h₀ j))
    obtain ⟨i, ⟨x, hx, hi⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m))
      {i | ∃ x, IsLastIndex x j ∧ IsLastIndex ((h : Matrix (Fin m) (Fin m) K) *ᵥ x) i}
      ⟨k, _, h₁, hk⟩
    exact ⟨x, i, hx, hi, fun y l hy hl => not_lt.1 (hmin l ⟨y, hy, hl⟩)⟩
  choose x w hx hw hmin using key
  have hlt (j k : Fin m) (hjk : j < k) : w j ≠ w k := fun hwjk => by
    set c : K := ((h : Matrix (Fin m) (Fin m) K) *ᵥ x k) (w k) /
      ((h : Matrix (Fin m) (Fin m) K) *ᵥ x j) (w j) with hc
    have hy : IsLastIndex (x k - c • x j) k :=
      ⟨by simpa [(hx j).2 k hjk] using (hx k).1,
        fun l hl => by simp [(hx k).2 l hl, (hx j).2 l (hjk.trans hl)]⟩
    obtain ⟨i, hi⟩ := exists_isLastIndex (hne _ fun h₀ => hy.1 (congrFun h₀ k))
    refine hi.1 ?_
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases (hmin k _ i hy hi).eq_or_lt with h₁ | h₁
    · rw [← h₁, hc, hwjk, div_mul_cancel₀ _ (hwjk ▸ (hw j).1), sub_self]
    · rw [(hw k).2 i h₁, (hw j).2 i (hwjk ▸ h₁), mul_zero, sub_zero]
  have hinj : Function.Injective w := fun j k hjk => by
    rcases lt_trichotomy j k with h₁ | h₁ | h₁
    · exact (hlt j k h₁ hjk).elim
    · exact h₁
    · exact (hlt k j h₁ hjk.symm).elim
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective w (Finite.injective_iff_bijective.1 hinj)
  obtain ⟨u', hu', e'⟩ := exists_borelUpper_of_isLastIndex (b := of fun i j => x j i) hx
  obtain ⟨u, hu, e⟩ := exists_borelUpper_of_isLastIndex
    (b := of fun i j => ((h : Matrix (Fin m) (Fin m) K) *ᵥ x (σ.symm j)) i) fun j => by
      have h₁ := hw (σ.symm j)
      rwa [show w (σ.symm j) = j from σ.apply_symm_apply j] at h₁
  refine ⟨σ, g * u, g * h * u', QuotientGroup.mk_mul_of_mem g hu,
    QuotientGroup.mk_mul_of_mem (g * h) hu', ?_⟩
  rw [Units.val_mul, Units.val_mul, Units.val_mul, e, e', mul_assoc]
  ext i j
  rw [submatrix_apply, mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [of_apply, id_eq, σ.symm_apply_apply]
  rfl

end FockGoncharov
