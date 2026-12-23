/-
The sum over lists of pieces weighted by iterated integrals of any family of densities.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Expansions in iterated integrals

A family of densities on the pieces gives in each degree a sum of products of classes, weighted by
iterated integrals.  It is determined by a recursion on the first piece of a list.  So a map of
algebras carries one such sum to another as soon as it carries each class to a combination of
classes and the densities of the target are the same combination of those of the source, read as
measures on the parameters.

## Main definitions

* `Jacobi.Strands.familyTerm`: the sum of one degree.

## Main results

* `Jacobi.Strands.dual_familyTerm`: the recursion on the first piece.
* `Jacobi.Strands.map_familyTerm`: maps of algebras carry sums to sums.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {n n' : ℕ}

/-- The space of diagrams on `m` upward lines. -/
abbrev LineSpace (m : ℕ) : Type _ := TangleSpace ℝ (fun _ : Fin m => SiteKind.interval)

/-- The sum over the lists of pieces of degree `d` of the iterated integral of the densities times
the product of the classes. -/
def familyTerm (g π : ∀ P : Piece n, Coord (Piece.t P) (Piece.s P + 1) → ℝ)
    (d : ℕ) (a b : ℝ) : LineSpace n :=
  ∑ L ∈ (finite_pieceLists (n := n) d).toFinset,
    iterated g π L a b • (L.map Piece.value).prod

variable {g π : ∀ P : Piece n, Coord (Piece.t P) (Piece.s P + 1) → ℝ}

/-- In degree zero the sum is one. -/
theorem familyTerm_zero (a b : ℝ) : familyTerm g π 0 a b = 1 := by
  rw [familyTerm, Finset.sum_eq_single ([] : List (Piece n))]
  · simp [iterated_nil]
  · intro L hL hne
    obtain ⟨P, M, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := P.degree_pos
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL
    simp at hL
    omega
  · simp

/-- A functional of the sum is continuous in the ends and bounded. -/
theorem continuous_dual_familyTerm (h : IsDensityFamily g π) (ℓ : LineSpace n →ₗ[ℝ] ℝ) (d : ℕ) :
    (Continuous fun q : ℝ × ℝ => ℓ (familyTerm g π d q.1 q.2)) ∧
      ∃ C, ∀ a b, |ℓ (familyTerm g π d a b)| ≤ C := by
  simp only [familyTerm, map_sum, map_smul, smul_eq_mul]
  refine ⟨continuous_finsetSum _ fun L _ => (continuous_iterated h L).mul continuous_const,
    ∑ L ∈ (finite_pieceLists (n := n) d).toFinset,
      (L.map fun i => ∫ x, |g i x|).prod * |ℓ (L.map Piece.value).prod|, fun a b => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_iterated_le h L a b) (abs_nonneg _)

/-- **The recursion on the first piece.** -/
theorem dual_familyTerm (h : IsDensityFamily g π) (ℓ : LineSpace n →ₗ[ℝ] ℝ) {d : ℕ} (hd : d ≠ 0)
    (a b : ℝ) : ℓ (familyTerm g π d a b) =
      ∑ P ∈ (finite_piece_degree (n := n) d).toFinset, ∫ x,
        g P x * (Ioo a b).indicator
          (fun t => ℓ (P.value * familyTerm g π (d - P.degree) t b)) (π P x) := by
  have hterm : ∀ P : Piece n,
      (∫ x, g P x * (Ioo a b).indicator
          (fun t => ℓ (P.value * familyTerm g π (d - P.degree) t b)) (π P x)) =
        ∑ L ∈ (finite_pieceLists (n := n) (d - P.degree)).toFinset,
          iterated g π (P :: L) a b * ℓ ((P :: L).map Piece.value).prod := by
    intro P
    simp only [iterated_cons_eq_indicator h, ← integral_mul_const]
    refine Eq.trans ?_ (integral_finsetSum _ fun L _ => ((integrable_step h P L b).indicator
      (h.measurable P measurableSet_Ioo)).mul_const _)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : π P x ∈ Ioo a b
    · rw [indicator_of_mem hx]
      simp only [familyTerm, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [indicator_of_mem (show x ∈ {x | π P x ∈ Ioo a b} from hx), List.map_cons,
        List.prod_cons]
      ring
    · rw [indicator_of_notMem hx, mul_zero]
      refine (Finset.sum_eq_zero fun L _ => ?_).symm
      rw [indicator_of_notMem (show x ∉ {x | π P x ∈ Ioo a b} from hx), zero_mul]
  simp only [hterm]
  rw [Finset.sum_sigma', familyTerm, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine (Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ fun x _ => rfl).symm
  · rintro ⟨P, L⟩ hx
    simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, mem_ofPred_eq] at hx ⊢
    simp only [List.map_cons, List.sum_cons]
    omega
  · rintro ⟨P, L⟩ _ ⟨P', L'⟩ _ e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    rfl
  · intro M hM
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hM
    cases M with
    | nil => exact absurd hM.symm hd
    | cons P L =>
      simp only [List.map_cons, List.sum_cons] at hM
      refine ⟨⟨P, L⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, mem_ofPred_eq]
      omega

variable {g' π' : ∀ Q : Piece n', Coord (Piece.t Q) (Piece.s Q + 1) → ℝ}

/-- **A map of algebras carries one expansion to another** when it carries the classes to
combinations of classes and the densities of the target are those combinations of the densities
of the source, read on the parameters. -/
theorem map_familyTerm (h : IsDensityFamily g π) (h' : IsDensityFamily g' π')
    (φ : LineSpace n →ₐ[ℝ] LineSpace n') (c : Piece n → Piece n' → ℝ)
    (hdeg : ∀ P Q, c P Q ≠ 0 → Q.degree = P.degree)
    (hval : ∀ P : Piece n, φ P.value =
      ∑ Q ∈ (finite_piece_degree (n := n') P.degree).toFinset, c P Q • Q.value)
    (hint : ∀ (Q : Piece n') (F : ℝ → ℝ), Measurable F → (∃ C, ∀ t, |F t| ≤ C) →
      ∫ x, g' Q x * F (π' Q x) =
        ∑ P ∈ (finite_piece_degree (n := n) Q.degree).toFinset,
          c P Q * ∫ x, g P x * F (π P x))
    (d : ℕ) (a b : ℝ) : φ (familyTerm g π d a b) = familyTerm g' π' d a b := by
  induction d using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · rw [familyTerm_zero, familyTerm_zero, map_one]
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ℓ => ?_)
    rw [map_sub, sub_eq_zero]
    set D := (finite_piece_degree (n := n) d).toFinset
    set D' := (finite_piece_degree (n := n') d).toFinset
    set F : Piece n' → ℝ → ℝ := fun Q => (Ioo a b).indicator
      fun t => ℓ (Q.value * familyTerm g' π' (d - Q.degree) t b) with hF
    have hFm : ∀ Q, Measurable (F Q) ∧ ∃ C, ∀ t, |F Q t| ≤ C := fun Q => by
      obtain ⟨hc, C, hC⟩ := continuous_dual_familyTerm h'
        (ℓ.comp (LinearMap.mulLeft ℝ Q.value)) (d - Q.degree)
      refine ⟨((hc.comp (continuous_id.prodMk continuous_const)).measurable.indicator
        measurableSet_Ioo), C, fun t => ?_⟩
      rw [← Real.norm_eq_abs]
      refine (norm_indicator_le_norm_self _ t).trans ?_
      rw [Real.norm_eq_abs]
      exact hC t b
    have hI : ∀ P Q, Integrable fun x => g P x * F Q (π P x) := fun P Q => by
      obtain ⟨hm, C, hC⟩ := hFm Q
      exact (h.integrable P).mul_bdd (c := C) (hm.comp (h.measurable P)).aestronglyMeasurable
        (ae_of_all _ fun x => hC _)
    have hsrc : ∀ P ∈ D, (∫ x, g P x * (Ioo a b).indicator
          (fun t => (ℓ.comp φ.toLinearMap) (P.value * familyTerm g π (d - P.degree) t b))
            (π P x)) = ∑ Q ∈ D', c P Q * ∫ x, g P x * F Q (π P x) := by
      intro P hP
      rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hP
      have hsum : φ P.value = ∑ Q ∈ D', c P Q • Q.value := by
        rw [hval]
        refine Finset.sum_subset (fun Q hQ => ?_) fun Q _ hQ => ?_
        · simp only [D', Set.Finite.mem_toFinset, mem_ofPred_eq] at hQ ⊢
          omega
        · by_cases hc : c P Q = 0
          · rw [hc, zero_smul]
          · exact absurd (by simpa using (hdeg P Q hc).le) hQ
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun Q _ => (hI P Q).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : π P x ∈ Ioo a b
      · have hlt : d - P.degree < d := by have := P.degree_pos; omega
        simp only [hF, indicator_of_mem hx, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          map_mul, ih _ hlt, hsum, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        by_cases hc : c P Q = 0
        · simp [hc]
        · rw [hdeg P Q hc]
          ring
      · simp [hF, indicator_of_notMem hx]
    change (ℓ.comp φ.toLinearMap) (familyTerm g π d a b) = _
    rw [dual_familyTerm h _ hd, Finset.sum_congr rfl hsrc, dual_familyTerm h' _ hd,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hQ
    refine Eq.trans ?_ (hint Q (F Q) (hFm Q).1 (hFm Q).2).symm
    refine (Finset.sum_subset (fun P hP => ?_) fun P _ hP => ?_).symm
    · simp only [D, Set.Finite.mem_toFinset, mem_ofPred_eq] at hP ⊢
      omega
    · by_cases hc : c P Q = 0
      · rw [hc, zero_mul]
      · exact absurd (by simpa using (hdeg P Q hc).ge) hP

end Jacobi.Strands

end
