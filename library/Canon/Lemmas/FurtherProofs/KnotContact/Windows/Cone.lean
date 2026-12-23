import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Relative
import Mathlib.Data.Matrix.Block

/-!
# Linear parts and cones

The integral matrix of the linear part of a differential squares to zero, and the cone of a homotopy
equivalence of complexes of integral matrices is contractible, hence exact.

* `KnotContact.Windows.linearCoeff R x`: the coefficient of the generator `x`.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA Matrix

variable {R : Type*} [CommRing R] {X Y Q W : Type*}

section Linear

/-- The coefficient of the generator `x`. -/
def linearCoeff (R : Type*) [CommRing R] [DecidableEq W] (x : W) : FreeAlgebra R W →ₗ[R] R :=
  twistedDer (FreeAlgebra.lift R fun _ => 0) (FreeAlgebra.lift R fun _ => 0) (Pi.single x 1)

/-- The coefficient of a generator in an element on other generators vanishes. -/
theorem linearCoeff_eq_zero [DecidableEq W] {x : W} {s : Set W} (hx : x ∉ s) {p : FreeAlgebra R W}
    (hp : p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' s)) : linearCoeff R x p = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    have : y ≠ x := fun e => hx (e ▸ hy)
    simp [linearCoeff, this]
  | algebraMap r => simp [linearCoeff]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mul a b _ _ ha hb =>
    rw [linearCoeff, twistedDer_mul, ← linearCoeff, ha, hb, mul_zero, zero_mul, add_zero]

end Linear

variable [Fintype Q] {deg : X → ℕ} {d : X → FreeAlgebra R X} {degQ w : Q → ℕ} {m : Matrix Q Q ℤ}
  {D : X ⊕ Q → FreeAlgebra R (X ⊕ Q)}

/-- The linear part of the differential squares to zero. -/
theorem mul_self_eq_zero_of_isSemifree [CharZero R] (hD : IsSemifree (Sum.elim deg degQ) D)
    (hX : ∀ x, D (.inl x) = rename R Sum.inl (d x))
    (hQ : ∀ p, D (.inr p) - ∑ q, (m p q : R) • FreeAlgebra.ι R (Sum.inr q) ∈
      below R (relRank w) (w p + 1))
    (hw : ∀ p q, m p q ≠ 0 → w q = w p ∧ degQ p = degQ q + 1) : m * m = 0 := by
  classical
  have hbelow : ∀ r, ∀ p ∈ below R (relRank (X := X) w) r,
      signedDer (Sum.elim deg degQ) D p ∈ below R (relRank w) r := by
    intro r p hp
    have hz : ∀ z : X ⊕ Q, relRank w z < r → D z ∈ below R (relRank w) r := by
      rintro (x | q) hr
      · rw [hX]
        exact rename_mem_adjoin (f := Sum.inl) (s := Set.univ) (t := {z | relRank w z < r})
          (fun _ _ => hr) (by simp [FreeAlgebra.adjoin_range_ι])
      · have h1 := below_mono (R := R) (show w q + 1 ≤ r from hr.le) (hQ q)
        rw [← sub_add_cancel (D (.inr q)) (∑ s, (m q s : R) • FreeAlgebra.ι R (Sum.inr s))]
        refine add_mem h1 (Subalgebra.sum_mem _ fun s _ => ?_)
        by_cases h0 : m q s = 0
        · simp [h0]
        · refine Subalgebra.smul_mem _ (ι_mem_below ?_) _
          simpa [relRank, (hw q s h0).1] using hr
    have hpar : ∀ q ∈ below R (relRank (X := X) w) r,
        parity R (Sum.elim deg degQ) q ∈ below R (relRank w) r := by
      intro q hq
      have : below R (relRank (X := X) w) r ≤
          (below R (relRank w) r).comap (parity R (Sum.elim deg degQ)) := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨z, hz, rfl⟩
        simpa using Subalgebra.smul_mem _ (ι_mem_below hz) _
      exact this hq
    induction hp using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      rw [signedDer_ι]
      exact hz y hy
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b ha' hb' ha hb =>
      rw [signedDer_mul]
      exact add_mem (mul_mem (hpar a ha') hb) (mul_mem ha hb')
  ext p r
  by_cases hr : w r = w p
  · have h1 := hD.signedDer_eq_zero (.inr p)
    have h2 := hbelow _ _ (hQ p)
    rw [map_sub, h1, zero_sub, neg_mem_iff, map_sum] at h2
    simp only [map_smul, signedDer_ι] at h2
    have h3 : ∑ q, (m p q : R) • (D (.inr q) - ∑ s, (m q s : R) • FreeAlgebra.ι R (Sum.inr s)) ∈
        below R (relRank w) (w p + 1) := by
      refine Subalgebra.sum_mem _ fun q _ => ?_
      by_cases h0 : m p q = 0
      · simp [h0]
      · rw [← (hw p q h0).1]
        exact Subalgebra.smul_mem _ (hQ q) _
    have h4 := sub_mem h2 h3
    simp only [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel, sum_mul_smul] at h4
    have h5 := linearCoeff_eq_zero (x := Sum.inr r) (by simp [relRank, hr]) h4
    simpa [linearCoeff, Pi.single_apply] using h5
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_contra h0
    have h1 := hw _ _ (left_ne_zero_of_mul h0)
    have h2 := hw _ _ (right_ne_zero_of_mul h0)
    omega

/-- A contractible complex is exact. -/
theorem exact_of_contraction [DecidableEq Q] {s : Matrix Q Q ℤ} (hm : m * m = 0)
    (hs : m * s + s * m = 1) : Function.Exact (fun v : Q → ℤ => v ᵥ* m) fun v => v ᵥ* m := by
  refine fun v => ⟨fun hv => ⟨v ᵥ* s, ?_⟩, ?_⟩
  · simp only at hv ⊢
    have h := congrArg (v ᵥ* ·) hs
    simp only [vecMul_add, ← vecMul_vecMul, hv, zero_vecMul, zero_add, vecMul_one] at h
    exact h
  · rintro ⟨u, rfl⟩
    simp only [vecMul_vecMul, hm, vecMul_zero]

/-- The cone of a homotopy equivalence is contractible. -/
theorem exists_contraction_cone [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {a : Matrix X X ℤ} {b : Matrix Y Y ℤ} {φ : Matrix X Y ℤ} (haφ : a * φ = φ * b)
    {ψ : Matrix Y X ℤ} {h : Matrix X X ℤ} {k : Matrix Y Y ℤ} (hψ : b * ψ = ψ * a)
    (hh : φ * ψ = 1 + (a * h + h * a)) (hk : ψ * φ = 1 + (b * k + k * b)) :
    ∃ s, fromBlocks b 0 (-φ) (-a) * s + s * fromBlocks b 0 (-φ) (-a) = 1 := by
  let E := φ * k - h * φ
  have hE : a * E + E * b = 0 := by
    have h1 : φ * (ψ * φ) = (φ * ψ) * φ := (Matrix.mul_assoc _ _ _).symm
    rw [hk, hh] at h1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, add_right_inj,
      ← Matrix.mul_assoc] at h1
    simp only [E, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, haφ]
    rw [Matrix.mul_assoc h φ b, ← haφ, ← Matrix.mul_assoc]
    rw [sub_add_sub_comm, haφ, h1, sub_self]
  refine ⟨fromBlocks (-(k - ψ * E)) (-ψ) (-(h * E)) h, ?_⟩
  have e1 : b * (ψ * E) + ψ * E * b = 0 := by
    rw [← Matrix.mul_assoc, hψ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hE,
      Matrix.mul_zero]
  have e2 : φ * ψ * E = E + (a * h * E + h * a * E) := by
    rw [hh, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul]
  have e3 : h * a * E + h * E * b = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hE, Matrix.mul_zero]
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one]
  congr 1
  · simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_sub, Matrix.sub_mul, hk]
    linear_combination (norm := abel) e1
  · simp [hψ]
  · simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_sub, ← Matrix.mul_assoc, e2]
    linear_combination (norm := (simp only [E]; abel)) -e3
  · simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_zero, hh]
    abel

end KnotContact.Windows
