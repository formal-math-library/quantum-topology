import Canon.Lemmas.FurtherTheorems.TriplyGraded.ReducedCube

/-!
# The graded pieces of the reduced cube

The cube of resolutions over the polynomials on `a` and the marks of a closed braid is graded. This
file contains the projections onto its pieces and shows that the kernel of the map from the reduced
cube to the Koszul chains over the differences is acyclic in every tridegree.

## Main results

* `FurtherTheorems.TriplyGraded.dFactorization_gradedPart`
* `FurtherTheorems.TriplyGraded.exists_mem_piece_dFactorization_eq`
-/

open MvPolynomial KhovanovRozansky
open KhovanovRozansky.Rasmussen hiding Mark homology

noncomputable section

namespace FurtherTheorems.TriplyGraded

section Projection

variable {L m : ℕ} (p : Fin L → Fin (m - 1)) (b : Fin L → Bool) (i j k : ℤ)

/-- The part of an element of the cube in a tridegree. -/
def gradedPart (u : Cube L m (MarkRing L m)) : Cube L m (MarkRing L m) := fun ε I =>
  if resolutionDegree b ε = k then
    weightedHomogeneousComponent bidegree (i + I.card, j - I.card - degreeShift p b ε I) (u ε I)
  else 0

variable {i j k}

/-- The part of an element with coefficients in the ring of the differences lies in the piece of the
reduced cube. -/
theorem gradedPart_mem (hm : m ≠ 0) {u : Cube L m (MarkRing L m)}
    (hu : ∀ ε I, u ε I ∈ differenceRing L m) :
    gradedPart p b i j k u ∈ piece p b (differenceRing L m) i j k := by
  rw [mem_piece_iff]
  refine fun ε I => ⟨fun h => ?_, fun h => if_neg h⟩
  rw [gradedPart, if_pos h]
  exact ⟨weightedHomogeneousComponent_mem_differenceRing hm (hu ε I) _,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩

/-- An element of a piece is its part in the tridegree of the piece. -/
theorem gradedPart_of_mem {S : Subalgebra ℚ (MarkRing L m)} {u : Cube L m (MarkRing L m)}
    (hu : u ∈ piece p b S i j k) : gradedPart p b i j k u = u := by
  rw [mem_piece_iff] at hu
  funext ε I
  by_cases h : resolutionDegree b ε = k
  · rw [gradedPart, if_pos h, weightedHomogeneousComponent_eq_self ((hu ε I).1 h).2]
  · rw [gradedPart, if_neg h, (hu ε I).2 h]

/-- A Koszul sign has the degree zero. -/
theorem isWeightedHomogeneous_koszulSign {ι : Type*} [LinearOrder ι] (r : ι) (I : Finset ι) :
    IsWeightedHomogeneous bidegree (koszulSign r I : MarkRing L m) 0 := by
  have h := ((isWeightedHomogeneous_one ℚ (bidegree (L := L) (m := m))).neg).pow
    (I.filter (· < r)).card
  rwa [smul_zero] at h

/-- The differential of the factorizations carries the part in a tridegree to the part of the
image. -/
theorem dFactorization_gradedPart (u : Cube L m (MarkRing L m)) :
    dFactorization p (gradedPart p b i j k u) =
      gradedPart p b (i + 1) (j + 1) k (dFactorization p u) := by
  funext ε I
  rw [gradedPart, dFactorization_apply, dFactorization_apply]
  by_cases hk : resolutionDegree b ε = k
  · rw [if_pos hk, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [gradedPart, if_pos hk]
      rcases koszulPair_fst_spec p ε r with h0 | ⟨h0, h1⟩
      · rw [h0, mul_zero, zero_mul, zero_mul, map_zero]
      · have h2 := degreeShift_insert p b ε (Finset.notMem_erase r I)
        rw [Finset.insert_erase hr, h1, add_zero] at h2
        rw [h0, ← weightedHomogeneousComponent_mul ((isWeightedHomogeneous_koszulSign r I).mul
          isWeightedHomogeneous_a), h2, ← Finset.card_erase_add_one hr]
        congr 1
        congr 1
        ext
        · simp; ring
        · simp
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r ∉ I := Finset.mem_compl.1 hr
      rw [gradedPart, if_pos hk, ← weightedHomogeneousComponent_mul
        ((isWeightedHomogeneous_koszulSign r I).mul (koszulPair_snd_spec p ε r).2),
        degreeShift_insert p b ε hr', Finset.card_insert_of_notMem hr']
      congr 1
      congr 1
      ext
      · simp; ring
      · simp; ring
  · rw [if_neg hk]
    refine (congrArg₂ _ (Finset.sum_eq_zero fun r _ => ?_) (Finset.sum_eq_zero fun r _ => ?_)).trans
      (add_zero 0)
    · rw [gradedPart, if_neg hk, mul_zero]
    · rw [gradedPart, if_neg hk, mul_zero]

end Projection

/-- The value at `a = 0` of a homogeneous component is zero or a homogeneous component of the
value. -/
theorem evalMarks_weightedHomogeneousComponent {L m : ℕ} (d : ℤ × ℤ) (q : MarkRing L m) :
    evalMarks L m (weightedHomogeneousComponent bidegree d q) =
      if d.1 = 0 then weightedHomogeneousComponent (fun _ => (2 : ℤ)) d.2 (evalMarks L m q)
      else 0 := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial s r =>
    have hs := isWeightedHomogeneous_monomial bidegree s r (m := Finsupp.weight bidegree s) rfl
    rw [weightedHomogeneousComponent_of_mem hs]
    by_cases h0 : s none = 0
    · have h1 : (Finsupp.weight bidegree s).1 = 0 := by
        rw [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum]
        refine Finset.sum_eq_zero fun v _ => ?_
        rcases v with _ | r
        · rw [h0, zero_smul, Prod.fst_zero]
        · exact smul_zero (s (some r))
      have h2 : IsWeightedHomogeneous (fun _ => (2 : ℤ)) (evalMarks L m (monomial s r))
          (Finsupp.weight bidegree s).2 :=
        isWeightedHomogeneous_aeval (AddMonoidHom.snd ℤ ℤ) (fun v => by
          rcases v with _ | r
          · exact isWeightedHomogeneous_zero _ _ _
          · exact isWeightedHomogeneous_X ℚ _ r) hs
      rw [weightedHomogeneousComponent_of_mem h2, apply_ite (evalMarks L m), map_zero, ← ite_and]
      exact if_congr (by rw [Prod.ext_iff, h1]) rfl rfl
    · have h1 : evalMarks L m (monomial s r) = 0 := by
        rw [evalMarks, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero (i := none), mul_zero]
        · exact Finsupp.mem_support_iff.2 h0
        · exact zero_pow h0
      rw [h1, map_zero, ite_self, apply_ite (evalMarks L m), h1, map_zero, ite_self]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    split_ifs
    · rw [← map_add, ← map_add]
    · exact add_zero 0

/-- The value at `a = 0` of a homogeneous polynomial is homogeneous, and it is zero when `a` occurs
in the polynomial. -/
theorem evalMarks_of_isWeightedHomogeneous {L m : ℕ} {d : ℤ × ℤ} {q : MarkRing L m}
    (hq : IsWeightedHomogeneous bidegree q d) :
    (d.1 ≠ 0 → evalMarks L m q = 0) ∧
      IsWeightedHomogeneous (fun _ => (2 : ℤ)) (evalMarks L m q) d.2 := by
  have h := evalMarks_weightedHomogeneousComponent d q
  rw [weightedHomogeneousComponent_eq_self hq] at h
  refine ⟨fun h0 => by rw [h, if_neg h0], ?_⟩
  rw [h]
  split_ifs
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · exact isWeightedHomogeneous_zero _ _ _

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The differential of the factorizations of the closed braid of a word, on one resolution. -/
theorem dFactorization_eq (z : Cube w.length m (MarkRing w.length m)) (ε : Fin w.length → Bool) :
    dFactorization (fun j => (w.get j).1) z ε =
      contract (fun r => (rowPair 0 w (fun r => X (some r)) ε r).2) (z ε) +
        (X none : MarkRing w.length m) •
          wedge (fun r => (rowPair 0 w (fun r => X (some r)) ε r).1) (z ε) :=
  congrFun (LinearMap.congr_fun (factorizationDiff_eq w (X none) fun r => X (some r)) z) ε

/-- The degree of the generator of a resolution is the same at all sets of marks of level `0`. -/
theorem degreeShift_outer (p : Fin w.length → Fin (m - 1)) (b ε : Fin w.length → Bool)
    (J : Finset (Fin m)) :
    degreeShift p b ε (outer w J) = ∑ j, if b j then if ε j then 0 else 2 else -2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : toLex (j.succ, rightPos (p j)) ∉ outer w J := fun h =>
    Fin.succ_ne_zero j ((mem_outer w).1 h).1
  simp [h]

/-- The part in a tridegree of an element of the cube that is mapped to zero is mapped to zero. -/
theorem evalMarks_contract_gradedPart_mem (b : Fin w.length → Bool) (i j k : ℤ)
    {u : Cube w.length m (MarkRing w.length m)} {ε : Fin w.length → Bool}
    (hu : ∀ J, evalMarks w.length m (contract (outerCovector w (MarkRing w.length m)) (u ε)
      (outer w J)) ∈ innerIdeal 0 w ε) (J : Finset (Fin m)) :
    evalMarks w.length m (contract (outerCovector w (MarkRing w.length m))
      (gradedPart (fun j => (w.get j).1) b i j k u ε) (outer w J)) ∈ innerIdeal 0 w ε := by
  by_cases hk : resolutionDegree b ε = k
  · have h : contract (outerCovector w (MarkRing w.length m))
        (gradedPart (fun j => (w.get j).1) b i j k u ε) (outer w J) =
        weightedHomogeneousComponent bidegree (i + (J.card + 1), j - (J.card + 1) -
          degreeShift (fun j => (w.get j).1) b ε (outer w J))
          (contract (outerCovector w (MarkRing w.length m)) (u ε) (outer w J)) := by
      rw [contract_outerCovector_outer, contract_outerCovector_outer, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [gradedPart, if_pos hk, ← weightedHomogeneousComponent_mul
        (isWeightedHomogeneous_koszulSign s J), zero_add, card_outer, degreeShift_outer,
        degreeShift_outer, Finset.card_insert_of_notMem (Finset.mem_compl.1 hs), Nat.cast_succ]
    rw [h, evalMarks_weightedHomogeneousComponent]
    split_ifs
    · exact weightedHomogeneousComponent_mem_innerIdeal 0 w ε (hu J) _
    · exact zero_mem _
  · have h : gradedPart (fun j => (w.get j).1) b i j k u ε = 0 := funext fun I => if_neg hk
    rw [h, map_zero, Pi.zero_apply, map_zero]
    exact zero_mem _

/-- **The kernel of the map from the reduced cube to the Koszul chains over the differences is
acyclic in every tridegree.** -/
theorem exists_mem_piece_dFactorization_eq (hm : m ≠ 0) (b : Fin w.length → Bool) {i j k : ℤ}
    {z : Cube w.length m (MarkRing w.length m)}
    (hz : z ∈ piece (fun j => (w.get j).1) b (differenceRing w.length m) (i + 1) (j + 1) k)
    (hd : dFactorization (fun j => (w.get j).1) z = 0)
    (h0 : ∀ ε J, evalMarks w.length m (contract (outerCovector w (MarkRing w.length m)) (z ε)
      (outer w J)) ∈ innerIdeal 0 w ε ⊔ Ideal.span {∑ s, X (outerMark w s)}) :
    ∃ u ∈ piece (fun j => (w.get j).1) b (differenceRing w.length m) i j k,
      (∀ ε J, evalMarks w.length m (contract (outerCovector w (MarkRing w.length m)) (u ε)
        (outer w J)) ∈ innerIdeal 0 w ε) ∧ dFactorization (fun j => (w.get j).1) u = z := by
  have hS : ∀ ε I, z ε I ∈ differenceRing w.length m := fun ε I => by
    have h := (mem_piece_iff _ b).1 hz ε I
    by_cases hk : resolutionDegree b ε = k
    · exact (h.1 hk).1
    · rw [h.2 hk]
      exact zero_mem _
  have h : ∀ ε, _ := fun ε => exists_factorization_eq w hm ε (hS ε)
    (by rw [← dFactorization_eq, hd]; rfl) (h0 ε)
  choose u huS hu huz using h
  refine ⟨gradedPart (fun j => (w.get j).1) b i j k u, gradedPart_mem _ b hm huS,
    fun ε => evalMarks_contract_gradedPart_mem w b i j k (hu ε), ?_⟩
  rw [dFactorization_gradedPart]
  have h1 : dFactorization (fun j => (w.get j).1) u = z :=
    funext fun ε => (dFactorization_eq w u ε).trans (huz ε)
  rw [h1, gradedPart_of_mem _ b hz]

end FurtherTheorems.TriplyGraded
