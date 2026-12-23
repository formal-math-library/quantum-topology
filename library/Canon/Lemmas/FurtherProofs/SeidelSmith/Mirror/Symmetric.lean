import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Arches
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.DoubleLocus
import Canon.Lemmas.FurtherProofs.SeidelSmith.MirrorLagrangian

/-!
# Configurations symmetric to the imaginary axis

The fibre of the slice over points that are symmetric to the imaginary axis is its own mirror image.
The ends of an arc that is symmetric to this axis stay symmetric while they come together along it.

## Main definitions and results

* `FurtherTheory.SymplecticKhovanov.AreSymmetric`
* `FurtherTheory.SymplecticKhovanov.mirror_mem_fibre_of_symmetric`
* `FurtherTheory.SymplecticKhovanov.AreSymmetric.collision_swapEnds`
-/

open Function Polynomial FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ComplexConjugate

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The fibre over a symmetric configuration is its own mirror image. -/
theorem mirror_mem_fibre_of_symmetric {c : Fin (2 * n) → ℂ} {e : Equiv.Perm (Fin (2 * n))}
    (hc : ∀ k, c (e k) = -conj (c k)) {y : Slice n} (hy : y ∈ fibre n c) :
    mirror n y ∈ fibre n c := by
  have h := mirror_mem_fibre hy
  simp only [← hc] at h
  exact SeidelSmith.fibre_comp_perm c e ▸ h

/-- The embedding of the slice commutes with the mirror image. -/
theorem mirror_extendByZero (y : Slice n) :
    mirror (n + 1) (extendByZero n y) = extendByZero n (mirror n y) := by
  refine Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => ?_)
  rw [mirror_apply]
  by_cases h : i.val < n
  · simp [extendByZero, h, mirror_apply]
  · simp [extendByZero, h]

/-- The double locus over symmetric points is its own mirror image. -/
theorem mirror_mem_doubleLocus_of_symmetric {d : ℂ} {c : Fin (2 * n) → ℂ}
    {e : Equiv.Perm (Fin (2 * n))} (hd : conj d = -d) (hc : ∀ k, c (e k) = -conj (c k))
    {z : Slice (n + 1)} (hz : z ∈ doubleLocus n d c) : mirror (n + 1) z ∈ doubleLocus n d c := by
  refine ⟨?_, (two_le_finrank_ker_iff _ d).2 fun a b => ?_⟩
  · have h : ∀ k, ((X - C (c k)).map (starRingEnd ℂ)).comp (-X) = -1 * (X - C (c (e k))) :=
      fun k => by
        simp [hc]
        ring
    have h1 : ((X - C d).map (starRingEnd ℂ)).comp (-X) = -1 * (X - C d) := by
      simp [hd]
      ring
    rw [charpoly_sliceMatrix, det_blockPolynomial_mirror, ← charpoly_sliceMatrix, hz.1,
      Polynomial.map_mul, Polynomial.map_pow, mul_comp, pow_comp, h1, Polynomial.map_prod,
      Polynomial.prod_comp, Finset.prod_congr rfl fun k _ => h k, Finset.prod_mul_distrib,
      Equiv.prod_comp e fun k => X - C (c k)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, neg_one_sq, one_pow]
    ring
  · have h := (two_le_finrank_ker_iff z d).1 hz.2 a.rev b.rev
    rw [blockPolynomial_mirror, eval_mul, eval_comp, eval_neg, eval_X, ← hd, eval_map,
      eval₂_at_apply, h, map_zero, mul_zero]

/-- The arcs are symmetric to the imaginary axis. -/
def AreSymmetric (δ : Fin n → ℝ → ℂ) : Prop :=
  ∀ k s, δ k (1 - s) = -conj (δ k s)

/-- The nested arcs of symmetric points are symmetric. -/
theorem areSymmetric_nestedArcs {μ : Fin (2 * n) → ℝ} (hμ : ∀ k, μ k.rev = -μ k) :
    AreSymmetric (nestedArcs μ) := fun k s => by
  have h : μ ⟨n - 1 - k.val, by omega⟩ = -μ ⟨n + k.val, by omega⟩ := by
    rw [← hμ]
    exact congrArg μ (Fin.ext (by simp only [Fin.val_rev]; omega))
  refine Complex.ext ?_ ?_
  · rw [Complex.neg_re, Complex.conj_re, re_nestedArcs, re_nestedArcs, h]
    ring
  · rw [Complex.neg_im, Complex.conj_im, im_nestedArcs, im_nestedArcs, arch_symm, neg_neg]

/-- The exchange of the two endpoints of each arc. -/
def swapEnds (n : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  Involutive.toPerm (fun j => ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by
    split_ifs <;> omega⟩) fun j => Fin.ext (by
      dsimp only
      split_ifs <;> omega)

namespace AreSymmetric

/-- The endpoints of symmetric arcs are symmetric. -/
theorem endpoints_swapEnds {δ : Fin n → ℝ → ℂ} (h : AreSymmetric δ) (j : Fin (2 * n)) :
    endpoints δ (swapEnds n j) = -conj (endpoints δ j) := by
  have h1 : (swapEnds n j).val = if j.val % 2 = 0 then j.val + 1 else j.val - 1 := rfl
  have h2 : (swapEnds n j).val / 2 = j.val / 2 := by
    rw [h1]
    split_ifs <;> omega
  have h3 : (swapEnds n j).val % 2 = 1 - j.val % 2 := by
    rw [h1]
    split_ifs <;> omega
  simp only [endpoints, h2, h3]
  rw [Nat.cast_sub (by omega), Nat.cast_one, h]

variable {δ : Fin (n + 1) → ℝ → ℂ} (h : AreSymmetric δ)
include h

/-- The later arcs are symmetric. -/
theorem succ : AreSymmetric fun k => δ k.succ := fun k => h k.succ

/-- The endpoints stay symmetric during the collision. -/
theorem collision_swapEnds (s : ℝ) (j : Fin (2 * (n + 1))) :
    collision δ s (swapEnds (n + 1) j) = -conj (collision δ s j) := by
  refine endpoints_swapEnds (fun k r => ?_) j
  rcases eq_or_ne k 0 with rfl | hk
  · rw [update_self, ← h]
    ring_nf
  · rw [update_of_ne hk, h]

end AreSymmetric

end FurtherTheory.SymplecticKhovanov
