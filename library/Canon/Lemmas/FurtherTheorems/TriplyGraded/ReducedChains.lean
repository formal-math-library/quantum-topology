import Canon.Lemmas.KhovanovRozansky.Rasmussen.WritheSums
import Canon.Lemmas.FurtherTheorems.TriplyGraded.ReducedPieces

/-!
# From the reduced cube to the Koszul chains over the differences

For a braid word `w` on `N + 1` strands, the value at `a = 0` maps the reduced cube to the cube of
resolutions over the polynomials on the marks, and from there to the Koszul chains of the Rouquier
complex over the differences. This map carries the graded pieces of the reduced cube onto the graded
pieces of the Koszul chains.

## Main results

* `FurtherTheorems.TriplyGraded.exists_reducedChains`.
-/

open MvPolynomial Soergel Soergel.BimoduleComplex KhovanovRozansky
open KhovanovRozansky.Rasmussen hiding Mark homology

noncomputable section

namespace FurtherTheorems.TriplyGraded

section Word

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The writhe as a sum over the letters. -/
theorem writhe_eq_sum : writhe w = ∑ j : Fin w.length, if (w.get j).2 then (1 : ℤ) else -1 := by
  have h := sum_map_ite w 1 (-1)
  rw [← Fin.sum_univ_fun_getElem w fun l => if l.2 then (1 : ℤ) else -1] at h
  rw [writhe, sub_eq_add_neg, ← one_mul ((w.countP fun a => a.2 : ℕ) : ℤ), ← neg_one_mul]
  exact h.symm

/-- The third degree of a resolution in terms of the homological degree of the cube of
resolutions. -/
theorem resolutionDegree_eq (ε : Fin w.length → Bool) :
    resolutionDegree (fun j => !(w.get j).2) ε = cubeDegree w ε + writhe w := by
  rw [resolutionDegree, cubeDegree, writhe_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases (w.get j).2 <;> cases ε j <;> simp

/-- The degree of the generator of a resolution at the sets of marks of level `0`. -/
theorem degreeShift_outer_eq (ε : Fin w.length → Bool) (J : Finset (Fin m)) :
    degreeShift (fun j => (w.get j).1) (fun j => !(w.get j).2) ε (outer w J) =
      -2 * writhe w - 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) := by
  rw [degreeShift_outer, writhe_eq_sum, Finset.card_filter, Nat.cast_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases (w.get j).2 <;> cases ε j <;> simp

/-- The substitution of the differences for the marks changes a polynomial by a multiple of the sum
of the marks of level `0`. -/
theorem evalMarks_centred_sub_mem (p : MvPolynomial (Mark w.length m) ℚ) :
    evalMarks w.length m (centred w.length m p) - p ∈ Ideal.span {∑ s, X (outerMark w s)} := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p r hp =>
    have h : evalMarks w.length m (centred w.length m (X r)) - X r ∈
        Ideal.span {∑ s, X (outerMark w s)} := by
      have h1 : evalMarks w.length m (centred w.length m (X r)) - X r =
          C (-(m : ℚ)⁻¹) * ∑ s, X (outerMark w s) := by
        rw [centred, aeval_X, map_sub, evalMarks_X_some, map_smul, map_sum]
        simp only [evalMarks_X_some]
        rw [sub_sub_cancel_left, smul_eq_C_mul, map_neg, neg_mul]
        rfl
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    have h2 : evalMarks w.length m (centred w.length m (p * X r)) - p * X r =
        (evalMarks w.length m (centred w.length m p) - p) *
          evalMarks w.length m (centred w.length m (X r)) +
        p * (evalMarks w.length m (centred w.length m (X r)) - X r) := by
      rw [map_mul, map_mul]
      ring
    rw [h2]
    exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ h)

end Word

/-- There is a linear map from the cube of resolutions over the polynomials on `a` and the marks to
the Koszul chains over the differences that carries the two differentials to those of the Koszul
chains, that maps the graded pieces of the reduced cube onto the graded pieces of the Koszul chains,
and whose kernel is described by the contraction with the covector of the marks of level `0`. -/
theorem exists_reducedChains {N : ℕ} (w : List (Fin (N + 1 - 1) × Bool)) :
    ∃ π : Cube w.length (N + 1) (MarkRing w.length (N + 1)) →ₗ[ℚ]
        (Finset (Fin N) → (diffModel ℚ (N + 1) w).carrier),
      (∀ z, π (dFactorization (fun j => (w.get j).1) z) =
        (diffModel ℚ (N + 1) w).hochschildDiff (π z)) ∧
      (∀ z, π (dCube (fun j => (w.get j).1) (fun j => !(w.get j).2) z) =
        (diffModel ℚ (N + 1) w).vert (π z)) ∧
      (∀ z, π z = 0 ↔ ∀ ε J, evalMarks _ _ (contract (outerCovector w (MarkRing w.length (N + 1)))
        (z ε) (outer w J)) ∈ innerIdeal 0 w ε ⊔ Ideal.span {∑ s, X (outerMark w s)}) ∧
      ∀ i j k, (piece (fun j => (w.get j).1) (fun j => !(w.get j).2)
        (differenceRing w.length (N + 1)) i j k).map π =
          (diffModel ℚ (N + 1) w).koszulChains (-1 - i) (j + i + writhe w) k := by
  obtain ⟨Ω, hΩD, hΩE, hΩ0, hΩP, hΩs⟩ := exists_outerChains w 0
  set ev := evalMarks w.length (N + 1)
  let e : Cube w.length (N + 1) (MarkRing w.length (N + 1)) →ₗ[ℚ]
      CubeSpace w (MvPolynomial (Rasmussen.Mark w) ℚ) :=
    (ev.toLinearMap.compLeft (Finset (Mark w.length (N + 1)))).compLeft (Fin w.length → Bool)
  have he : ∀ z ε I, e z ε I = ev (z ε I) := fun z ε I => rfl
  have hker : ∀ z, Ω (e z) = 0 ↔ ∀ ε J, ev (contract
      (outerCovector w (MarkRing w.length (N + 1))) (z ε) (outer w J)) ∈
        innerIdeal 0 w ε ⊔ Ideal.span {∑ s, X (outerMark w s)} := fun z => by
    rw [hΩ0]
    refine forall_congr' fun ε => forall_congr' fun J => ?_
    rw [map_contract]
    simp only [map_outerCovector w ev]
    rfl
  have hb : ∀ ε r, ev (rowPair 0 w (fun r => X (some r)) ε r).2 = (rowPair 0 w X ε r).2 :=
    fun ε => map_rowPair_snd 0 (fun r r' => by rw [evalMarks_X_some, evalMarks_X_some]) ε
  refine ⟨Ω ∘ₗ e, fun z => ?_, fun z => hΩE _ _ fun ε J => ?_, hker, fun i j k => ?_⟩
  · have h : e (dFactorization (fun j => (w.get j).1) z) = dPlus 0 w X (e z) := by
      funext ε I
      rw [he, dFactorization_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
        evalMarks_X_none, zero_mul, add_zero, map_contract, dPlus_eq_contract]
      simp only [hb]
      rfl
    rw [LinearMap.comp_apply, h, hΩD]
    rfl
  · have h : dCube (fun j => (w.get j).1) (fun j => !(w.get j).2) z ε (outer w J) =
        cubeDiff (fun j => (w.get j).1) (fun j => !(w.get j).2) markVar z ε (outer w J) := rfl
    rw [he, h, cubeDiff_apply, map_sum, resolutionDiff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : toLex (j.succ, rightPos (w.get j).1) ∉ outer w J := fun h =>
      Fin.succ_ne_zero j ((mem_outer w).1 h).1
    have hf : ev (if decide (toLex (j.succ, rightPos (w.get j).1) ∈ outer w J) = !(w.get j).2 then 1
        else markVar (toLex (j.castSucc, leftPos (w.get j).1)) -
          markVar (toLex (j.succ, rightPos (w.get j).1))) =
        if (w.get j).2 then 1 else chiFactor w X j := by
      rw [decide_eq_false hj]
      cases (w.get j).2
      · rw [if_neg (by simp), if_neg (by simp), map_sub, evalMarks_X_some, evalMarks_X_some]
        rfl
      · rw [if_pos (by simp), if_pos rfl, map_one]
    by_cases hε : ε j = !(w.get j).2
    · rw [if_pos hε, if_pos hε, map_mul, map_mul, hf, map_pow, map_neg, map_one, mul_assoc,
        Bool.not_not, he]
    · rw [if_neg hε, if_neg hε, map_zero]
  · -- the number of wide edges at inverses of generators
    set c : (Fin w.length → Bool) → ℤ := fun ε => ((Finset.univ.filter
      fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)
    refine le_antisymm ?_ fun f hf => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hz := (mem_piece_iff _ _).1 hz
      have h1 : ∀ ε J, ((J.card : ℤ) ≠ -i → ev (z ε (outer w J)) = 0) ∧
          MatrixFactorization.HasDegree (ev (z ε (outer w J)))
            (j + i + writhe w + writhe w + 2 * c ε) := by
        intro ε J
        by_cases hk : resolutionDegree (fun j => !(w.get j).2) ε = k
        · obtain ⟨h1, h2⟩ := evalMarks_of_isWeightedHomogeneous ((hz ε (outer w J)).1 hk).2
          rw [card_outer] at h1 h2
          by_cases hJ : (J.card : ℤ) = -i
          · refine ⟨fun h => absurd hJ h, ?_⟩
            have h3 : j + i + writhe w + writhe w + 2 * c ε = j - J.card -
                degreeShift (fun j => (w.get j).1) (fun j => !(w.get j).2) ε (outer w J) := by
              rw [degreeShift_outer_eq, hJ]
              ring
            rw [h3]
            exact h2
          · have h3 := h1 fun h => hJ (by simp only at h; omega)
            rw [h3]
            exact ⟨fun _ => rfl, isWeightedHomogeneous_zero _ _ _⟩
        · rw [(hz ε _).2 hk, map_zero]
          exact ⟨fun _ => rfl, isWeightedHomogeneous_zero _ _ _⟩
      refine hΩP _ _ _ _ (fun J ε => ⟨fun hk => ?_, (h1 ε J).2⟩)
        fun J hJ ε => (h1 ε J).1 (by omega)
      change ev (z ε (outer w J)) = 0
      rw [(hz ε _).2 (by rwa [resolutionDegree_eq]), map_zero]
    · obtain ⟨z, hz, hz0, rfl⟩ := hΩs _ _ _ f hf
      refine ⟨fun ε I => centred _ _ (z ε I), (mem_piece_iff _ _).2 fun ε I => ?_, ?_⟩
      · by_cases hI : ∃ J : Finset (Fin (N + 1)), (J.card : ℤ) = -1 - i + 1 ∧ I = outer w J
        · obtain ⟨J, hJ, rfl⟩ := hI
          refine ⟨fun hk => ⟨centred_mem (Nat.succ_ne_zero N) _, ?_⟩, fun hk => ?_⟩
          · have h1 := isWeightedHomogeneous_centred (hz J ε).2
            have h2 : (i + (outer w J).card, j - (outer w J).card - degreeShift
                (fun j => (w.get j).1) (fun j => !(w.get j).2) ε (outer w J)) =
                ((0, j + i + writhe w + writhe w + 2 * c ε) : ℤ × ℤ) := by
              rw [degreeShift_outer_eq, card_outer, hJ]
              ext
              · simp only; ring
              · simp only; ring
            rw [h2]
            exact h1
          · exact (congrArg (centred _ _) ((hz J ε).1 (by rwa [resolutionDegree_eq] at hk))).trans
              (map_zero _)
        · rw [hz0 ε I fun J hJ h => hI ⟨J, hJ, h⟩, map_zero]
          exact ⟨fun _ => ⟨zero_mem _, isWeightedHomogeneous_zero _ _ _⟩, fun _ => rfl⟩
      · rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, hΩ0]
        intro ε J
        rw [contract_outerCovector_outer]
        exact sum_mem fun s _ => Ideal.mul_mem_left _ _
          (Ideal.mem_sup_right (evalMarks_centred_sub_mem w _))

end FurtherTheorems.TriplyGraded
