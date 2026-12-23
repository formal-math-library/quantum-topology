import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.Lemmas.FurtherNotions.RingSpectrumUnit

/-!
# The unit of a ring spectrum is central

The unit map of an orthogonal ring spectrum is central in every dimension, up to the exchange of two
blocks of coordinates. In dimension one this is a law.
-/

open CategoryTheory MatrixGroupSpectrum FurtherTheory

namespace FurtherNotions

namespace UnitCentral

/-- The orthogonal matrix that permutes the coordinates by `γ`. -/
def permutationMatrix {n : ℕ} (γ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨γ.permMatrix ℝ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

theorem permutationMatrix_mul {n : ℕ} (γ τ : Equiv.Perm (Fin n)) :
    permutationMatrix γ * permutationMatrix τ = permutationMatrix (τ * γ) :=
  Subtype.ext (Matrix.permMatrix_mul ..).symm

theorem permutationMatrix_one (n : ℕ) : permutationMatrix (1 : Equiv.Perm (Fin n)) = 1 :=
  Subtype.ext Matrix.permMatrix_one

variable {n m k : ℕ} (h : n + m = k) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))

/-- Permutations of two blocks of coordinates as one permutation. -/
def blockPermutation : Equiv.Perm (Fin k) :=
  (finSumFinEquiv.trans (finCongr h)).permCongr (γ.sumCongr τ)

theorem blockPermutation_apply (i : Fin k) : (blockPermutation h γ τ i : ℕ) =
    if hi : i.1 < n then (γ ⟨i, hi⟩ : ℕ) else n + τ ⟨i - n, by omega⟩ := by
  subst h
  induction i using Fin.addCases <;> simp [blockPermutation, Equiv.permCongr_apply]

theorem permMatrix_blockPermutation : (permutationMatrix (blockPermutation h γ τ)).1 =
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks (permutationMatrix γ).1 0 0 (permutationMatrix τ).1) := by
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  cases i <;> cases j <;> simp [permutationMatrix, blockPermutation, Equiv.permCongr_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right]

variable (A : OrthogonalRing)

theorem mul_act (x : A.X n) (y : A.X m) :
    A.μ n m k h (A.act n (permutationMatrix γ) x) (A.act m (permutationMatrix τ) y) =
      A.act k (permutationMatrix (blockPermutation h γ τ)) (A.μ n m k h x y) :=
  A.μ_equivariant n m k h _ _ _ (permMatrix_blockPermutation h γ τ) x y

/-- The unit map is central, up to a permutation `s` that exchanges two blocks of coordinates. -/
theorem mul_unit_comm (m : ℕ) : ∀ {n k : ℕ} (h : n + m = k) (h' : m + n = k)
    (s : Equiv.Perm (Fin k)) (_ : ∀ i, (s i : ℕ) = if (i : ℕ) < n then i + m else i - n)
    (x : A.X n) (v : OnePoint (Fin m → ℝ)),
    A.μ n m k h x (A.σ 0 m m (Nat.zero_add m) A.ι v) = A.act k (permutationMatrix s)
      (A.μ m n k h' (A.σ 0 m m (Nat.zero_add m) A.ι v) x) := by
  induction m with
  | zero =>
    rintro n _ rfl h' s hs x v
    obtain rfl : s = 1 := Equiv.ext fun i => Fin.ext ((hs i).trans (if_pos i.2))
    rw [permutationMatrix_one, A.act_one]
    induction v using OnePoint.rec with
    | infty =>
      rw [A.σ_infty]
      exact (A.μ_base n 0 n rfl x A.ι).2.trans (A.μ_base 0 n n _ A.ι x).1.symm
    | coe v =>
      rw [Subsingleton.elim v 0, A.σ_zero]
      exact (A.μ_unit n x).2.trans (A.μ_unit n x).1.symm
  | succ m ih =>
    intro n k h h' s hs x v
    induction v using OnePoint.rec with
    | infty =>
      rw [A.σ_infty, (A.μ_base n (m + 1) k h x (A.base _)).2,
        (A.μ_base (m + 1) n k h' (A.base _) x).1, A.act_base]
    | coe w =>
      let w₁ : OnePoint (Fin m → ℝ) := (fun i => w i.castSucc : Fin m → ℝ)
      let w₂ : OnePoint (Fin 1 → ℝ) := (fun _ => w (Fin.last m) : Fin 1 → ℝ)
      let a : A.X m := A.σ 0 m m (Nat.zero_add m) A.ι w₁
      let b : A.X 1 := A.σ 0 1 1 rfl A.ι w₂
      have hab : A.σ 0 (m + 1) (m + 1) (Nat.zero_add _) A.ι w = A.μ m 1 (m + 1) rfl a b := by
        refine Eq.trans ?_ ((ringSpectrumUnit A).f_μ m 1 (m + 1) rfl w₁ w₂)
        refine congrArg (fun u : Fin (m + 1) → ℝ => A.σ 0 (m + 1) _ _ A.ι u)
          (funext fun i => Eq.trans ?_ (SphereRing.concat_apply rfl _ _ i).symm)
        induction i using Fin.lastCases <;> simp
      let s₁ : Equiv.Perm (Fin (n + m)) := finAddFlip.trans (finCongr (Nat.add_comm m n))
      have hs₁ (i : Fin (n + m)) : (s₁ i : ℕ) = if (i : ℕ) < n then i + m else i - n := by
        induction i using Fin.addCases <;> simp [s₁, Nat.add_comm]
      have hq (q : ℕ) (hq : 1 + n = q) : A.μ m q k (by omega) a (A.μ 1 n q hq b x) =
          A.μ (m + 1) n k h' (A.μ m 1 (m + 1) rfl a b) x := by
        subst hq
        exact (A.μ_assoc m 1 n (m + 1) k rfl h' a b x).symm
      have hs₂ : permutationMatrix (blockPermutation (show n + m + 1 = k by omega) s₁ 1) *
          permutationMatrix (blockPermutation (show m + (n + 1) = k by omega) 1
            (finRotate (n + 1))) = permutationMatrix s := by
        refine (permutationMatrix_mul _ _).trans
          (congrArg permutationMatrix (Equiv.ext fun i => Fin.ext ?_))
        rw [Equiv.Perm.mul_apply, blockPermutation_apply, hs]
        simp only [blockPermutation_apply, hs₁, Equiv.Perm.one_apply, coe_finRotate, Fin.ext_iff,
          Fin.val_last]
        have := i.2
        split_ifs <;> omega
      rw [hab, ← hq (n + 1) (Nat.add_comm 1 n), ← hs₂, A.act_mul]
      calc A.μ n (m + 1) k h x (A.μ m 1 (m + 1) rfl a b)
      _ = A.μ (n + m) 1 k (by omega) (A.μ n m (n + m) rfl x a) b :=
        (A.μ_assoc n m 1 (n + m) k rfl (by omega) x a b).symm
      _ = A.μ (n + m) 1 k (by omega) (A.act (n + m) (permutationMatrix s₁)
          (A.μ m n (n + m) (Nat.add_comm m n) a x)) (A.act 1 (permutationMatrix 1) b) := by
        rw [ih rfl (Nat.add_comm m n) s₁ hs₁ x w₁, permutationMatrix_one, A.act_one]
      _ = _ := by
        rw [mul_act, A.μ_assoc m n 1 (n + m) k (Nat.add_comm m n) (by omega) a x b,
          A.central n (permutationMatrix (finRotate (n + 1))) rfl x w₂, ← mul_act,
          permutationMatrix_one, A.act_one]

end UnitCentral

/-- The unit map is central, up to the exchange of two blocks of coordinates. -/
theorem mul_unit_comm (A : OrthogonalRing) {n m k : ℕ} (h : n + m = k) (h' : m + n = k)
    (x : A.X n) (v : OnePoint (Fin m → ℝ)) :
    A.μ n m k h x (A.σ 0 m m (Nat.zero_add m) A.ι v) =
      A.act k (OrthogonalSpectrum.blockSwap n m k h)
        (A.μ m n k h' (A.σ 0 m m (Nat.zero_add m) A.ι v) x) := by
  refine UnitCentral.mul_unit_comm A m h h' _ (fun i => ?_) x v
  subst h
  induction i using Fin.addCases <;> simp [Nat.add_comm]

end FurtherNotions
