/-
Numbers with insertions in several necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Cross
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Rate
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Insertions in several necks

The numbers of a twisted space with copies of a surface in several disjoint necks are a linear form
on polynomials, with one variable for each neck.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.allPlaces`: copies of the surface in several necks.
* `FurtherProofs.PropertyP.SurfaceNeck.neckForm`: the linear form.
* `FurtherProofs.PropertyP.formIdeal φ`: the largest ideal on which a linear form is zero.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.HasRate.exists_mem_formIdeal`
-/

open Set Function MvPolynomial

noncomputable section

namespace FurtherProofs.PropertyP

/-- The largest ideal on which a linear form is zero. -/
def formIdeal {J : Type*} (φ : MvPolynomial J ℂ →ₗ[ℂ] ℂ) : Ideal (MvPolynomial J ℂ) where
  carrier := {p | ∀ q, φ (p * q) = 0}
  add_mem' hp hp' q := by rw [add_mul, map_add, hp, hp', add_zero]
  zero_mem' q := by rw [zero_mul, map_zero]
  smul_mem' a p hp q := by rw [smul_eq_mul, mul_comm a, mul_assoc, hp]

/-- Polynomials which agree up to the ideal have the same value. -/
theorem eq_of_mk_eq {J : Type*} {φ : MvPolynomial J ℂ →ₗ[ℂ] ℂ} {p p' : MvPolynomial J ℂ}
    (h : Ideal.Quotient.mk (formIdeal φ) p = Ideal.Quotient.mk (formIdeal φ) p') : φ p = φ p' := by
  have h1 := (Ideal.Quotient.eq.1 h) 1
  rwa [mul_one, map_sub, sub_eq_zero] at h1

namespace SurfaceNeck

variable {K : SurfaceNeck} {J : Type} [Fintype J] {X : TwistedSpace} {e : J → K.piece → X.toPiece}
  (he : ∀ j, Piece.IsPart (e j))

variable (K) in
/-- The places of `m j` parallel copies of the surface in the neck `e j`, for all `j`. -/
def allPlaces (m : J → ℕ) : List (Place X.toPiece) :=
  Finset.univ.toList.flatMap fun j => K.places (he j) (m j)

theorem mem_allPlaces {m : J → ℕ} {p : Place X.toPiece} :
    p ∈ K.allPlaces he m ↔ ∃ j, p ∈ K.places (he j) (m j) := by
  simp [allPlaces]

/-- The copies in one of the necks are put first. -/
theorem allPlaces_perm [DecidableEq J] (m : J → ℕ) (j : J) :
    (K.allPlaces he m).Perm (K.places (he j) (m j) ++ K.allPlaces he (update m j 0)) := by
  have h1 : (Finset.univ : Finset J).toList.Perm (j :: (Finset.univ.erase j).toList) := by
    rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact (Finset.toList_insert (Finset.notMem_erase _ _)).trans (by simp)
  refine ((h1.flatMap_right _).trans ?_).trans ((h1.flatMap_right _).symm.append_left _)
  simp only [List.flatMap_cons, update_self]
  refine List.Perm.append_left _ (List.Perm.of_eq ?_)
  show _ = [] ++ _
  rw [List.nil_append]
  refine List.flatMap_congr fun i hi => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hi))]

variable (hd : Pairwise (Disjoint on fun j => range (e j))) {l : List (Place X.toPiece)}
  (hl : IsSeparated l) (hle : ∀ p ∈ l, ∀ j, Disjoint p.zeros (range (e j)))

include hd hl hle in
/-- All surfaces are disjoint. -/
theorem isSeparated_allPlaces (m : J → ℕ) : IsSeparated (K.allPlaces he m ++ l) := by
  refine List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun j _ => isSeparated_places _ _,
    (Finset.nodup_toList _).imp fun hij p hp p' hp' => (hd hij).mono
      (zeros_subset_of_mem_places _ hp) (zeros_subset_of_mem_places _ hp')⟩, hl, fun p hp p' hp' => ?_⟩
  obtain ⟨j, hj⟩ := (mem_allPlaces he).1 hp
  exact ((hle p' hp' j).mono_right (zeros_subset_of_mem_places _ hj)).symm

variable (n : Counting) (l) in
/-- **The numbers with copies of the surface in several necks** as a linear form on polynomials. -/
def neckForm : MvPolynomial J ℂ →ₗ[ℂ] ℂ :=
  (basisMonomials J ℂ).constr ℂ fun m => (n X (K.allPlaces he m ++ l) : ℂ)

variable {n : Counting}

theorem neckForm_monomial (m : J →₀ ℕ) :
    neckForm he l n (monomial m 1) = n X (K.allPlaces he m ++ l) := by
  have h1 := (basisMonomials J ℂ).constr_basis ℂ (fun m => (n X (K.allPlaces he m ++ l) : ℂ)) m
  rwa [coe_basisMonomials] at h1

include hd hl hle

theorem number_update [DecidableEq J] (hn : IsInvariant n) (hX : X.IsConnected) (m : J → ℕ) (j : J)
    (i : ℕ) : n X (K.allPlaces he (update m j i) ++ l) =
      n X (K.places (he j) i ++ (K.allPlaces he (update m j 0) ++ l)) := by
  have h1 := allPlaces_perm he (update m j i) j
  rw [update_self, update_idem] at h1
  rw [hn.perm hX (isSeparated_allPlaces he hd hl hle _) (h1.append_right l), List.append_assoc]

/-- Four further insertions in each neck multiply the numbers by a constant. -/
theorem HasRate.exists_mem_formIdeal {R : ℚ} (hR : K.HasRate n R) (hn : IsInvariant n)
    (hX : X.IsConnected) (j : J) : ∃ c : ℚ, |c| = R ∧
      MvPolynomial.X j ^ 5 - C (c : ℂ) * MvPolynomial.X j ∈ formIdeal (neckForm he l n) := by
  classical
  obtain ⟨c, hc, h1⟩ := hR (he j) hX
  refine ⟨c, hc, fun q => ?_⟩
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    have h2 : (MvPolynomial.X j ^ 5 - C (c : ℂ) * MvPolynomial.X j) * monomial m a =
        a • (monomial (m + Finsupp.single j 5) 1 - (c : ℂ) • monomial (m + Finsupp.single j 1) 1) := by
      rw [X_pow_eq_monomial, MvPolynomial.X, sub_mul, mul_assoc, monomial_mul, monomial_mul,
        smul_sub, smul_monomial, smul_monomial, smul_monomial, C_mul_monomial]
      simp only [one_mul, smul_eq_mul, mul_one, add_comm m]
      rw [mul_comm a]
    have h3 : ∀ i : ℕ, ⇑(m + Finsupp.single j i : J →₀ ℕ) = update m j (m j + i) := fun i => by
      ext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]
    have h4 := isSeparated_allPlaces he hd hl hle (update m j 0)
    have h5 : ∀ p ∈ K.allPlaces he (update m j 0) ++ l, Disjoint p.zeros (range (e j)) := by
      refine List.forall_mem_append.2 ⟨fun p hp => ?_, fun p hp => hle p hp j⟩
      obtain ⟨i, hi⟩ := (mem_allPlaces he).1 hp
      have hij : i ≠ j := by
        rintro rfl
        rw [update_self] at hi
        exact List.not_mem_nil hi
      exact (hd hij).mono_left (zeros_subset_of_mem_places _ hi)
    have h6 := congrArg (fun x : ℚ => (x : ℂ)) (h1 _ h4 h5 (m j))
    push_cast at h6
    rw [h2, map_smul, map_sub, map_smul, neckForm_monomial, neckForm_monomial, h3, h3,
      number_update he hd hl hle hn hX, number_update he hd hl hle hn hX, h6, smul_eq_mul,
      smul_eq_mul, sub_self, mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

end SurfaceNeck

end FurtherProofs.PropertyP
