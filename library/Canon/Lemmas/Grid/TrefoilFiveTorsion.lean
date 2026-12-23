/-
A torsion class of the minus grid homology of the trefoil diagram of grid number five.
-/
import Canon.Lemmas.Grid.HomologyCertificate
import Canon.Lemmas.Grid.HopfFourVariables
import Canon.Lemmas.Grid.TrefoilFive
import Canon.Lemmas.Grid.VariableHomotopy

/-!
# Torsion in the minus homology of the trefoil

Over the field with two elements the minus grid homology of `Grid.Diagram.trefoilFive` has a
non-zero class killed by the variable of column `0`.  The class is the sum `z` of five grid
states.  It is a cycle, `U₀ z` is the boundary of a sum of eight states, and it is no boundary:
every rectangle without `X` that ends at its third state contains an `O`, so the constant
coefficient of that state vanishes on boundaries.

* `Grid.Diagram.trefoilFive_exists_ne_zero_X_smul_eq_zero`: the class exists.
-/

namespace Grid

namespace Diagram

/-- The five grid states whose sum is a torsion class of the minus homology of the trefoil
diagram. -/
def trefoilFiveTorsionState : Fin 5 → Equiv.Perm (Fin 5) :=
  ![⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩,
  ⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩,
  ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩,
  ⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩,
  ⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩]

/-- The eight grid states whose sum bounds the torsion class times the variable of column `0`. -/
def trefoilFiveBoundingState : Fin 8 → Equiv.Perm (Fin 5) :=
  ![⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩,
  ⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩,
  ⟨![2, 3, 1, 4, 0], ![4, 2, 0, 1, 3], by decide, by decide⟩,
  ⟨![2, 4, 0, 3, 1], ![2, 4, 0, 3, 1], by decide, by decide⟩,
  ⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩,
  ⟨![3, 2, 4, 1, 0], ![4, 3, 1, 0, 2], by decide, by decide⟩,
  ⟨![3, 4, 2, 0, 1], ![3, 4, 2, 0, 1], by decide, by decide⟩,
  ⟨![4, 2, 3, 0, 1], ![3, 4, 1, 2, 0], by decide, by decide⟩]

/-- The generators that occur in the boundaries of the five states of the torsion class. -/
def trefoilFiveCycleTarget : Fin 5 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
  (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
  (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
  (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
  (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![1, 0, 0, 0, 0])]

/-- The generators that occur in the boundaries of the eight bounding states; the first five are
the states of the torsion class times the variable of column `0`. -/
def trefoilFiveBoundTarget : Fin 15 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩, ![1, 0, 0, 0, 0]),
  (⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ![1, 0, 0, 0, 0]),
  (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![1, 0, 0, 0, 0]),
  (⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ![1, 0, 0, 0, 0]),
  (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![1, 0, 0, 0, 0]),
  (⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
  (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
  (⟨![2, 3, 1, 0, 4], ![3, 2, 0, 1, 4], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
  (⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
  (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
  (⟨![2, 0, 4, 3, 1], ![1, 4, 0, 3, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
  (⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
  (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
  (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
  (⟨![4, 3, 2, 0, 1], ![3, 4, 2, 1, 0], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

/-- The rectangles leaving the states of the torsion class. -/
def trefoilFiveCycleHint : Fin 5 → List ((Fin 5 × Fin 5) × Fin 5) :=
  ![
    [((0, 4), 0), ((4, 0), 1)],
    [((2, 3), 2), ((3, 2), 1)],
    [((3, 4), 3), ((4, 3), 4)],
    [((1, 2), 0), ((2, 1), 3)],
    [((0, 1), 4), ((1, 0), 2)]]

/-- The rectangles leaving the bounding states. -/
def trefoilFiveBoundHint : Fin 8 → List ((Fin 5 × Fin 5) × Fin 15) :=
  ![
    [((0, 3), 0), ((3, 4), 5), ((4, 0), 6)],
    [((2, 3), 7), ((3, 4), 8), ((4, 2), 6)],
    [((2, 3), 9), ((3, 4), 7), ((4, 2), 1)],
    [((1, 2), 10), ((2, 3), 11), ((3, 1), 8)],
    [((0, 1), 5), ((1, 3), 12), ((3, 0), 10)],
    [((0, 1), 2), ((1, 0), 9), ((3, 4), 13), ((4, 3), 4)],
    [((0, 1), 14), ((1, 2), 12), ((2, 0), 11)],
    [((0, 1), 3), ((1, 2), 14), ((2, 0), 13)]]

/-- The blocked differential of a sum of states whose rectangles are accounted for by lists of
hints: each listed generator appears as often as it is listed. -/
theorem blockedBoundary_sum_of_hintOK {n p q : ℕ} (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (x : Fin p → Equiv.Perm (Fin n))
    (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (L : Fin p → List ((Fin n × Fin n) × Fin q)) (h : ∀ i, G.HintOK Z b (x i, 0) (L i)) :
    G.blockedBoundary (ZMod 2) S Z (∑ i, Finsupp.single (x i, 0) 1) =
      ∑ j, Finsupp.single (b j) ((∑ i, ((L i).map Prod.snd).count j : ℕ) : ZMod 2) := by
  rw [map_sum]
  simp only [fun i => G.blockedBoundary_single_of_hintOK S Z b _ (L i) (h i)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finsupp.single_finsetSum, Nat.cast_sum]

set_option maxRecDepth 100000 in
/-- The sum of the five states is a cycle. -/
theorem trefoilFive_blockedBoundary_torsion (S : EmptyRectB 5 → ℤˣ) :
    trefoilFive.blockedBoundary (ZMod 2) S ∅
      (∑ i, Finsupp.single (trefoilFiveTorsionState i, 0) 1) = 0 := by
  rw [trefoilFive.blockedBoundary_sum_of_hintOK S ∅ trefoilFiveTorsionState trefoilFiveCycleTarget
    trefoilFiveCycleHint (by decide +kernel)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show ((∑ i, ((trefoilFiveCycleHint i).map Prod.snd).count j : ℕ) : ZMod 2) = 0 by
    revert j
    decide +kernel, Finsupp.single_zero]

set_option maxRecDepth 100000 in
/-- The sum of the eight bounding states has as boundary the sum of the five states times the
variable of column `0`. -/
theorem trefoilFive_blockedBoundary_bounding (S : EmptyRectB 5 → ℤˣ) :
    trefoilFive.blockedBoundary (ZMod 2) S ∅
        (∑ i, Finsupp.single (trefoilFiveBoundingState i, 0) 1) =
      ∑ i, Finsupp.single (trefoilFiveTorsionState i, Pi.single 0 1) 1 := by
  rw [trefoilFive.blockedBoundary_sum_of_hintOK S ∅ trefoilFiveBoundingState trefoilFiveBoundTarget
    trefoilFiveBoundHint (by decide +kernel)]
  have hcount : ∀ j : Fin 15,
      ((∑ i, ((trefoilFiveBoundHint i).map Prod.snd).count j : ℕ) : ZMod 2) =
        if (j : ℕ) < 5 then 1 else 0 := by
    decide +kernel
  have htgt : ∀ i : Fin 5, trefoilFiveBoundTarget (Fin.castLE (by omega) i) =
      (trefoilFiveTorsionState i, Pi.single 0 1) := by
    decide +kernel
  simp only [hcount]
  rw [Fin.sum_univ_add (a := 5) (b := 10), Finset.sum_eq_zero (s := Finset.univ)
    (f := fun i : Fin 10 => Finsupp.single (trefoilFiveBoundTarget (Fin.natAdd 5 i))
      (if ((Fin.natAdd 5 i : Fin 15) : ℕ) < 5 then (1 : ZMod 2) else 0)), add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (by simp [i.isLt])]
    exact congrArg (fun g => Finsupp.single g (1 : ZMod 2)) (htgt i)
  · intro i _
    rw [if_neg (by simp), Finsupp.single_zero]

set_option maxRecDepth 100000 in
/-- For every grid state, the rectangles without `X` and without `O` that join it to the third
state of the torsion class are even in number; there are none. -/
theorem trefoilFive_sum_eval_torsion (y : Equiv.Perm (Fin 5)) :
    (∑ a : Fin 5, ∑ b : Fin 5,
      if (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          ∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (trefoilFive.X i))) ∧
          y * Equiv.swap a b = trefoilFiveTorsionState 2 then
        ∏ i : Fin 5, (0 : ZMod 2) ^
          (if InArc a b i ∧ InArc (y a) (y b) (trefoilFive.O i) then 1 else 0)
      else 0) = 0 := by
  revert y
  decide +kernel

/-- The constant coefficient of the third state of the torsion class vanishes on boundaries. -/
theorem trefoilFive_eval_gradedDifferential (S : EmptyRectB 5 → ℤˣ)
    (c : Equiv.Perm (Fin 5) →₀ MvPolynomial (Fin 5) (ZMod 2)) :
    MvPolynomial.eval (fun _ => (0 : ZMod 2))
      (trefoilFive.gradedDifferential (ZMod 2) S c (trefoilFiveTorsionState 2)) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, Finsupp.add_apply, map_add, hc, hc', add_zero]
  | single y p =>
    have hp : Finsupp.single y p = p • Finsupp.single y (1 : MvPolynomial (Fin 5) (ZMod 2)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hp, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
    have key : MvPolynomial.eval (fun _ => (0 : ZMod 2))
        (trefoilFive.gradedDifferential (ZMod 2) S (Finsupp.single y 1)
          (trefoilFiveTorsionState 2)) = 0 := by
      unfold gradedDifferential
      rw [linearCombination_sum_emptyRect_poly_single, Finsupp.finsetSum_apply, map_sum]
      refine Eq.trans ?_ (trefoilFive_sum_eval_torsion y)
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.finsetSum_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          ∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (trefoilFive.X i))
      · rw [if_pos h, colSign_mvPolynomial_zmod_two S y a b h.1 h.2.1, one_mul]
        by_cases ht : y * Equiv.swap a b = trefoilFiveTorsionState 2
        · rw [if_pos ⟨h, ht⟩, ht, Finsupp.single_eq_same, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, MvPolynomial.eval_X]
        · rw [if_neg fun h' => ht h'.2, Finsupp.single_eq_of_ne (Ne.symm ht), map_zero]
      · rw [if_neg h, if_neg fun h' => h h'.1, Finsupp.zero_apply, map_zero]
    rw [key, mul_zero]

/-- **Torsion of the trefoil.**  Over the field with two elements the minus homology of the
trefoil diagram of grid number five has a non-zero class killed by the variable of column `0`. -/
theorem trefoilFive_exists_ne_zero_X_smul_eq_zero (S : EmptyRectB 5 → ℤˣ) :
    ∃ ξ : trefoilFive.minusHomology (ZMod 2) S,
      ξ ≠ 0 ∧ (MvPolynomial.X 0 : MvPolynomial (Fin 5) (ZMod 2)) • ξ = 0 := by
  unfold minusHomology
  rw [trefoilFive.minusDifferential_eq (ZMod 2) S (isSignFunction_of_two_eq_zero (by decide) S)]
  set v : (Equiv.Perm (Fin 5) × (Fin 5 → ℕ)) →₀ ZMod 2 :=
    ∑ i, Finsupp.single (trefoilFiveTorsionState i, 0) 1 with hv
  have hz : trefoilFive.gradedDifferential (ZMod 2) S (monomialEquiv 5 (ZMod 2) v) = 0 := by
    rw [← trefoilFive.monomialEquiv_blockedBoundary (ZMod 2) S, hv,
      trefoilFive_blockedBoundary_torsion, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨monomialEquiv 5 (ZMod 2) v, hz⟩, fun h => ?_, ?_⟩
  · rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at h
    obtain ⟨c, hc⟩ := h
    have h1 := trefoilFive_eval_gradedDifferential S c
    rw [hc] at h1
    have h2 : ∀ i : Fin 5, i ≠ 2 → trefoilFiveTorsionState i ≠ trefoilFiveTorsionState 2 := by
      decide +kernel
    simp only [Submodule.coe_subtype, hv, map_sum, monomialEquiv_single] at h1
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (2 : Fin 5)
      (fun i _ hi => Finsupp.single_eq_of_ne (Ne.symm (h2 i hi)))
      (fun h' => absurd (Finset.mem_univ _) h'), Finsupp.single_eq_same] at h1
    have h0 : (Finsupp.equivFunOnFinite.symm (0 : Fin 5 → ℕ) : Fin 5 →₀ ℕ) = 0 :=
      Finsupp.ext fun i => rfl
    rw [h0, MvPolynomial.monomial_zero', MvPolynomial.eval_C] at h1
    exact one_ne_zero h1
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      LinearMap.mem_range]
    refine ⟨monomialEquiv 5 (ZMod 2) (∑ i, Finsupp.single (trefoilFiveBoundingState i, 0) 1), ?_⟩
    rw [← trefoilFive.monomialEquiv_blockedBoundary (ZMod 2) S,
      trefoilFive_blockedBoundary_bounding]
    simp only [Submodule.coe_subtype, SetLike.val_smul, hv]
    rw [← monomialEquiv_mulVar, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MonomialGenerators.mulVar, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, zero_add]

end Diagram

end Grid
