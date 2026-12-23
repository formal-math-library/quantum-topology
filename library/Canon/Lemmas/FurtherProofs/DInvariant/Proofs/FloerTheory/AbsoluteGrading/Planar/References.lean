import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.Conjugacy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Generation
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star

/-!
# Two reference twists

Planar elements realise every permutation of the sides that commutes with their exchange, so any
twist of two sides is conjugate, among planar elements, to that of the two sides of the first
circle or to that of the second side of the first circle and the first side of the second.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.eq_zero_of_two_references`: the vanishing.
-/

open Braid Braid.PureBraidGroup Equiv

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- The permutation of the sides given by one of the circles and one of the two sides of each. -/
def sidePerm (e : Perm (Fin g)) (σ : Fin g → Perm (Fin 2)) : Perm (Fin (g * 2)) :=
  finProdFinEquiv.permCongr (Equiv.prodShear e σ)

theorem sidePerm_apply (e : Perm (Fin g)) (σ : Fin g → Perm (Fin 2)) (i : Fin g) (x : Fin 2) :
    sidePerm e σ (finProdFinEquiv (i, x)) = finProdFinEquiv (e i, σ i x) := by
  simp only [sidePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodShear_apply]

/-- A permutation of circles with exchanges of sides commutes with the exchange of all sides. -/
theorem commute_sidePerm (e : Perm (Fin g)) (σ : Fin g → Perm (Fin 2)) :
    Commute (sidePerm e σ) (sideFlip g) := by
  refine Equiv.ext fun k => ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hflip : ∀ j y, sideFlip g (finProdFinEquiv (j, y)) = finProdFinEquiv (j, swap 0 1 y) :=
    fun j y => by
      simp only [sideFlip, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply]
  have hfin : ∀ (p : Perm (Fin 2)) y, p (swap 0 1 y) = swap 0 1 (p y) := by decide
  simp only [Perm.mul_apply, sidePerm_apply, hflip, hfin]

/-- **An additive function vanishes on the planar elements** as soon as it vanishes on the twists
of the circles and on a lift of each of two reference twists of sides. -/
theorem eq_zero_of_two_references {ψ : planarStabilizer g → ℚ}
    (hψ : ∀ x y, ψ (x * y) = ψ x + ψ y) {τ : Fin g → wordStabilizer g} (hτ : AreCircleTwists τ)
    (hτψ : ∀ i (h : τ i ∈ planarStabilizer g), ψ ⟨τ i, h⟩ = 0)
    (hsame : ∀ hg : 0 < g, ∃ x, planarBraid g x = A (sideA ⟨0, hg⟩) (sideB ⟨0, hg⟩) ∧ ψ x = 0)
    (hdiff : ∀ hg : 1 < g,
      ∃ x, planarBraid g x = A (sideB ⟨0, by omega⟩) (sideA ⟨1, hg⟩) ∧ ψ x = 0)
    (x : planarStabilizer g) : ψ x = 0 := by
  have hconj : ∀ (s t s' t' : Fin (g * 2)), s' ≠ t' → ∀ π, Commute π (sideFlip g) → π s' = s →
      π t' = t → (∃ y, planarBraid g y = A s' t' ∧ ψ y = 0) →
      ∃ y, planarBraid g y = A s t ∧ ψ y = 0 := by
    rintro s t s' t' h' π hπ hs ht ⟨y, hy, hy0⟩
    obtain ⟨q, rfl, hq'⟩ := exists_conj_A_eq h' π hs ht
    obtain ⟨z, hz⟩ := exists_planarBraid_eq q hπ
    refine ⟨z * y * z⁻¹, by rw [map_mul, map_mul, map_inv, hz, hy, hq'], ?_⟩
    have h1 : ψ (1 : planarStabilizer g) = 0 := by simpa using hψ 1 1
    have hinv : ψ z + ψ z⁻¹ = 0 := by rw [← hψ, mul_inv_cancel, h1]
    rw [hψ, hψ, hy0]
    linarith
  refine eq_zero_of_pure_generators hψ hτ hτψ (fun s t hst => ?_) x
  obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨l, b⟩, rfl⟩ := finProdFinEquiv.surjective t
  have hfin : ∀ p q : Fin 2, p ≠ q → swap 0 p 1 = q := by decide
  rcases eq_or_ne j l with rfl | hjl
  · have hab : a ≠ b := fun e => (e ▸ hst).false
    refine hconj _ _ _ _ (sideA_ne_sideB _ _) (sidePerm (swap ⟨0, j.pos⟩ j) fun _ => swap 0 a)
      (commute_sidePerm _ _) ?_ ?_ (hsame j.pos)
    · rw [sideA, sidePerm_apply, swap_apply_left, swap_apply_left]
    · rw [sideB, sidePerm_apply, swap_apply_left, hfin a b hab]
  · have hg : 1 < g := by
      rcases lt_or_gt_of_ne hjl with h | h <;>
        · have := j.isLt; have := l.isLt; have := Fin.lt_def.1 h; omega
    let i₀ : Fin g := ⟨0, by omega⟩
    let i₁ : Fin g := ⟨1, hg⟩
    have h01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
    let e : Perm (Fin g) := swap (swap i₀ j i₁) l * swap i₀ j
    have he₀ : e i₀ = j := by
      show swap (swap i₀ j i₁) l (swap i₀ j i₀) = j
      rw [swap_apply_left, swap_apply_of_ne_of_ne _ hjl]
      exact fun h => h01 ((swap i₀ j).injective (h.symm.trans (swap_apply_left i₀ j).symm))
    have he₁ : e i₁ = l := by
      show swap (swap i₀ j i₁) l (swap i₀ j i₁) = l
      rw [swap_apply_left]
    refine hconj _ _ _ _ (sideA_ne_sideB _ _).symm
      (sidePerm e fun i => if i = i₀ then swap 1 a else swap 0 b)
      (commute_sidePerm _ _) ?_ ?_ (hdiff hg)
    · rw [sideB, sidePerm_apply, if_pos rfl, swap_apply_left, he₀]
    · rw [sideA, sidePerm_apply, if_neg h01, swap_apply_left, he₁]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
