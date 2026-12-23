import Canon.Lemmas.FloerTheory.InfinityLarge.GradedMatrix
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.LargePlus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.LevelRegion
import Mathlib.Tactic.Eval
import Mathlib.Tactic.Polynomial.Basic

/-!
# Maps over `K[U]` at `U = 1`

At `U = 1` a differential over `F₂[U]` becomes the folded differential of its coefficients.  A map
of bounded level and of one degree with bijective part onto the hook becomes a bijection: in the
degree of the generators, lowered on the target by twice the exponent of the hook, its part of
one degree is that onto the hook.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.atOne`: the map at `U = 1`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.atOne_comp`: it respects composition.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.atOne_eq_foldedDifferential`: a differential
  becomes folded.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.bijective_atOne`: a map bijective onto the
  hook becomes bijective. -/

open Finsupp FurtherProofs.DInvariant.KnotFloer.SurgeryFormula FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open _root_.FloerTheory.InfinityLarge

variable {K : Type*} [Field K] {X G H : Type*}

/-- The map over `K[U]` at `U = 1`. -/
def atOne (f : (X →₀ MvPolynomial (Fin 1) K) →ₗ[MvPolynomial (Fin 1) K]
    (G →₀ MvPolynomial (Fin 1) K)) : (X →₀ K) →ₗ[K] (G →₀ K) :=
  linearCombination K fun x =>
    mapRange (MvPolynomial.eval fun _ : Fin 1 => (1 : K)) (map_zero _) (f (single x 1))

/-- The entries at `U = 1`. -/
theorem atOne_single (f : (X →₀ MvPolynomial (Fin 1) K) →ₗ[MvPolynomial (Fin 1) K]
    (G →₀ MvPolynomial (Fin 1) K)) (x : X) (v : G) :
    atOne f (single x 1) v = (f (single x 1) v).eval fun _ => (1 : K) := by
  rw [atOne, linearCombination_single, one_smul, mapRange_apply]

/-- Setting `U = 1` commutes with the map. -/
theorem atOne_mapRange (f : (X →₀ MvPolynomial (Fin 1) K) →ₗ[MvPolynomial (Fin 1) K]
    (G →₀ MvPolynomial (Fin 1) K)) (u : X →₀ MvPolynomial (Fin 1) K) :
    atOne f (mapRange (MvPolynomial.eval fun _ : Fin 1 => (1 : K)) (map_zero _) u) =
      mapRange (MvPolynomial.eval fun _ : Fin 1 => (1 : K)) (map_zero _) (f u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, mapRange_add (map_add _), ha, hb]
  | single x r =>
    rw [mapRange_single, atOne, linearCombination_single, ← smul_single_one x r, map_smul]
    ext v
    simp

/-- Setting `U = 1` respects composition. -/
theorem atOne_comp (g : (G →₀ MvPolynomial (Fin 1) K) →ₗ[MvPolynomial (Fin 1) K]
    (H →₀ MvPolynomial (Fin 1) K))
    (f : (X →₀ MvPolynomial (Fin 1) K) →ₗ[MvPolynomial (Fin 1) K]
      (G →₀ MvPolynomial (Fin 1) K)) : atOne g ∘ₗ atOne f = atOne (g ∘ₗ f) := by
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [show atOne f (single x 1) = mapRange (MvPolynomial.eval fun _ : Fin 1 => (1 : K)) (map_zero _)
      (f (single x 1)) from Finsupp.ext fun v => by rw [atOne_single, mapRange_apply],
    atOne_mapRange]
  exact Finsupp.ext fun v => by rw [atOne_single, mapRange_apply, LinearMap.comp_apply]

/-- The value at one of a polynomial of one variable is the sum of its coefficients, read over
the integers. -/
theorem eval_one_eq_finsum (P : MvPolynomial (Fin 1) K) {c : ℤ → K}
    (hc : ∀ k : ℕ, P.coeff (single 0 k) = c k) (hneg : ∀ n < 0, c n = 0) :
    P.eval (fun _ => (1 : K)) = ∑ᶠ n, c n := by
  classical
  have hm : ∀ m : Fin 1 →₀ ℕ, m = single 0 (m 0) := fun m =>
    Finsupp.unique_ext single_eq_same.symm
  rw [MvPolynomial.eval_eq, finsum_eq_sum_of_support_subset c
    (s := P.support.image fun m => ((m 0 : ℕ) : ℤ)) fun n hn => ?_, Finset.sum_image]
  · exact Finset.sum_congr rfl fun m _ => by simp [← hc, ← hm]
  · intro m _ m' _ e
    rw [hm m, hm m', show m 0 = m' 0 by simpa using e]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le
      (not_lt.1 fun h => hn (hneg n h) : (0 : ℤ) ≤ n)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨single 0 k,
      MvPolynomial.mem_support_iff.2 ((hc k).trans_ne hn), by simp⟩)

/-- **At `U = 1` a differential is the folded one of its coefficients.** -/
theorem atOne_eq_foldedDifferential [Finite G]
    {δ : (G →₀ MvPolynomial (Fin 1) K) →ₗ[MvPolynomial (Fin 1) K]
      (G →₀ MvPolynomial (Fin 1) K)} {c : G → G → ℤ → K}
    (hc : ∀ x y (k : ℕ), (δ (single x 1) y).coeff (single 0 k) = c x y k)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) : atOne δ = foldedDifferential c := by
  refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [atOne_single, foldedDifferential_single_apply, one_mul,
    eval_one_eq_finsum _ (hc x y) (hneg x y)]

variable [Finite X] [Finite G]
  {f : (X →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))} {A : G → ℤ} {s : ℤ} {M : G → ℤ} {Mx : X → ℤ} {e : ℤ}

/-- **A map bijective onto the hook is bijective at `U = 1`**, when it has one degree. -/
theorem bijective_atOne (hlev : HasLevelLE f A s)
    (hH : Function.Bijective (hookPart f A s))
    (hdeg : ∀ x v (k : ℕ), (f (single x 1) v).coeff (single 0 k) ≠ 0 →
      M v - 2 * (k : ℤ) = Mx x + e) : Function.Bijective (atOne f) := by
  classical
  have hm : ∀ m : Fin 1 →₀ ℕ, m = single 0 (m 0) := fun m =>
    Finsupp.unique_ext single_eq_same.symm
  have hk : ∀ x v (k : ℕ), (f (single x 1) v).coeff (single 0 k) ≠ 0 →
      M v - 2 * (k : ℤ) = Mx x + e ∧ (A v - s).toNat ≤ k := fun x v k h => by
    refine ⟨hdeg x v k h, ?_⟩
    have := hlev x v _ (MvPolynomial.mem_support_iff.2 h)
    simp only [single_eq_same] at this
    omega
  refine bijective_of_bijective_degreePart (q := fun x => Mx x + e)
    (p := fun v => M v - 2 * ((A v - s).toNat : ℤ)) _ _ (fun x v hne => ?_) (fun x v he => ?_)
    (fun x v hne => ?_) hH
  · rw [atOne_single, MvPolynomial.eval_eq] at hne
    obtain ⟨m, hms, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨h₁, h₂⟩ := hk x v (m 0) (hm m ▸ MvPolynomial.mem_support_iff.1 hms)
    omega
  · rw [hookPart_single, atOne_single, MvPolynomial.eval_eq]
    refine Eq.trans ?_ (Finset.sum_eq_single (single 0 (A v - s).toNat) (fun m hms hne => ?_)
      fun h => ?_).symm
    · simp
    · obtain ⟨h₁, h₂⟩ := hk x v (m 0) (hm m ▸ MvPolynomial.mem_support_iff.1 hms)
      exact absurd ((hm m).trans (congrArg (single 0) (by omega))) hne
    · rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]
  · rw [hookPart_single]
    by_contra h
    exact hne (by have := (hk x v _ h).1; omega)

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
