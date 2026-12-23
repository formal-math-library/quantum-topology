import Canon.Lemmas.KhovanovRozansky.Rasmussen.Differentials
import Canon.FurtherTheorems.TriplyGraded

/-!
# The Koszul pairs of a wide edge

The factorization of a wide edge is usually given by the pairs `(a; x₁ + x₂ - x₃ - x₄)` and `(0; x₁
x₂ - x₃ x₄)`. A change of basis of the exterior algebra adds a multiple of the first entry to the
second, so that it becomes a product.
-/

namespace FurtherTheorems.TriplyGraded

open KhovanovRozansky.Rasmussen

/-- The algebra of a change of basis. -/
theorem mul_one_add_smul_mul {A E : Type*} [CommRing A] [Ring E] [Algebra A E] {W K D : E}
    {c β : A} (hK : K * K = 0) (hW : W * W = 0) (hKW : K * W + W * K = 0)
    (hDW : D * W + W * D = β • 1) (hDK : D * K + K * D = 0) :
    (c • (W * K)) * (c • (W * K)) = 0 ∧
      D * (1 + c • (W * K)) = (1 + c • (W * K)) * (D + (c * β) • K) := by
  have h1 : K * W = -(W * K) := eq_neg_of_add_eq_zero_left hKW
  have h2 : D * K = -(K * D) := eq_neg_of_add_eq_zero_left hDK
  have h3 : D * W = β • 1 - W * D := eq_sub_of_add_eq hDW
  have h4 : W * K * (W * K) = 0 := by
    rw [mul_assoc, ← mul_assoc K, h1, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, hW, zero_mul,
      zero_mul, neg_zero]
  have h5 : D * (W * K) = W * K * D + β • K := by
    rw [← mul_assoc, h3, sub_mul, smul_mul_assoc, one_mul, mul_assoc, h2, mul_neg, sub_neg_eq_add,
      ← mul_assoc, add_comm]
  have h6 : W * K * K = 0 := by rw [mul_assoc, hK, mul_zero]
  constructor
  · rw [smul_mul_smul_comm, h4, smul_zero]
  · rw [mul_add, mul_one, mul_smul_comm, h5, add_mul, one_mul, mul_add, smul_mul_assoc,
      smul_mul_smul_comm, h6, smul_zero, add_zero, smul_add, smul_smul]
    abel

section RowOperation

variable {ι A : Type*} [LinearOrder ι] [Fintype ι] [CommRing A]

omit [Fintype ι] in
/-- The exterior multiplication is additive in the vector. -/
theorem wedge_add (a a' : ι → A) : wedge (a + a') = wedge a + wedge a' :=
  LinearMap.ext fun z => funext fun I => by
    simp [wedge_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- The contraction is additive in the covector. -/
theorem contract_add (b b' : ι → A) : contract (b + b') = contract b + contract b' :=
  LinearMap.ext fun z => funext fun I => by
    simp [contract_coeff, mul_add, add_mul, Finset.sum_add_distrib]

/-- The contraction is linear in the covector. -/
theorem contract_smul (c : A) (b : ι → A) : contract (c • b) = c • contract b :=
  LinearMap.ext fun z => funext fun I => by
    simp [contract_coeff, Finset.mul_sum, mul_assoc, mul_left_comm]

omit [Fintype ι] in
/-- Two exterior multiplications anticommute. -/
theorem wedge_comp_wedge_add (a a' : ι → A) :
    wedge a ∘ₗ wedge a' + wedge a' ∘ₗ wedge a = 0 := by
  have h := wedge_comp_wedge (a + a')
  rwa [wedge_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, wedge_comp_wedge,
    wedge_comp_wedge, zero_add, add_zero] at h

/-- Two contractions anticommute. -/
theorem contract_comp_contract_add (b b' : ι → A) :
    contract b ∘ₗ contract b' + contract b' ∘ₗ contract b = 0 := by
  have h := contract_comp_contract (b + b')
  rwa [contract_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    contract_comp_contract, contract_comp_contract, zero_add, add_zero] at h

/-- If the first entry of the pair of `s` is zero, a multiple of the second entry of the pair of `r`
can be added to the second entry of the pair of `s`. -/
theorem exists_equiv_add_single (a b : ι → A) {r s : ι} (hrs : r ≠ s) (hs : a s = 0) (c : A) :
    ∃ T : (Finset ι → A) ≃ₗ[A] (Finset ι → A), ∀ u, wedge a (T u) + contract b (T u) =
      T (wedge a u + contract (b + Pi.single s (c * b r)) u) := by
  let W : Module.End A (Finset ι → A) := wedge (Pi.single r 1)
  let K : Module.End A (Finset ι → A) := contract (Pi.single s 1)
  let D : Module.End A (Finset ι → A) := wedge a + contract b
  have hKW : K * W + W * K = 0 := by
    refine (contract_comp_wedge_add (Pi.single r 1) (Pi.single s 1)).trans ?_
    rw [Finset.sum_eq_zero, zero_smul]
    intro t _
    by_cases h : t = r
    · subst h
      rw [Pi.single_eq_of_ne hrs, mul_zero]
    · rw [Pi.single_eq_of_ne h, zero_mul]
  have hDW : D * W + W * D = b r • 1 := by
    have h1 := contract_comp_wedge_add (Pi.single r 1) b
    have h2 := wedge_comp_wedge_add a (Pi.single r 1)
    change (wedge a + contract b) ∘ₗ wedge (Pi.single r 1) +
      wedge (Pi.single r 1) ∘ₗ (wedge a + contract b) = b r • LinearMap.id
    rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, h1, h2, zero_add]
    simp [Pi.single_apply]
  have hDK : D * K + K * D = 0 := by
    have h1 := contract_comp_wedge_add a (Pi.single s 1)
    have h2 := contract_comp_contract_add b (Pi.single s 1)
    change (wedge a + contract b) ∘ₗ contract (Pi.single s 1) +
      contract (Pi.single s 1) ∘ₗ (wedge a + contract b) = 0
    rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, h2, add_zero, add_comm, h1]
    simp [Pi.single_apply, hs]
  obtain ⟨h1, h2⟩ := mul_one_add_smul_mul (c := c) (contract_comp_contract _) (wedge_comp_wedge _)
    hKW hDW hDK
  let N : Module.End A (Finset ι → A) := c • (W * K)
  refine ⟨LinearEquiv.ofLinearMap (1 + N) (1 - N) ?_ ?_, fun u => ?_⟩
  · change (1 + N) * (1 - N) = 1
    rw [add_mul, one_mul, mul_sub, mul_one, h1]
    abel
  · change (1 - N) * (1 + N) = 1
    rw [sub_mul, one_mul, mul_add, mul_one, h1]
    abel
  · refine (LinearMap.congr_fun h2 u).trans (congrArg (DFunLike.coe (1 + N)) ?_)
    rw [contract_add, show Pi.single s (c * b r) = (c * b r) • Pi.single s (1 : A) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], contract_smul]
    exact add_assoc _ _ _

/-- Multiples of the second entries of the pairs of some `r j` can be added to the second entries of
the pairs of the `s j`, whose first entries are zero. -/
theorem exists_equiv_add_sum_single (a b : ι → A) {κ : Type*} (J : Finset κ) {r s : κ → ι}
    (hrs : ∀ j l, r j ≠ s l) (hs : ∀ j, a (s j) = 0) (c : κ → A) :
    ∃ T : (Finset ι → A) ≃ₗ[A] (Finset ι → A), ∀ u, wedge a (T u) + contract b (T u) =
      T (wedge a u + contract (b + ∑ j ∈ J, Pi.single (s j) (c j * b (r j))) u) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨LinearEquiv.refl A _, fun u => by simp⟩
  | insert j J hj ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := exists_equiv_add_single a
      (b + ∑ j ∈ J, Pi.single (s j) (c j * b (r j))) (hrs j j) (hs j) (c j)
    refine ⟨T'.trans T, fun u => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hT, hT', Finset.sum_insert hj,
      add_comm (Pi.single _ _), ← add_assoc]
    congr 6
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
    exact fun l _ => Pi.single_eq_of_ne (hrs j l) _

end RowOperation

section WideEdge

variable {L m : ℕ} (p : Fin L → Fin (m - 1)) {A : Type*} [CommRing A] (a : A) (x : Mark L m → A)
  (ε : Fin L → Bool)

/-- The second entries of the Koszul pairs of the resolution `ε`, with `x₁ x₂ - x₃ x₄` for a wide
edge. -/
def productEntry (r : Mark L m) : A :=
  Fin.cases (motive := fun _ => A) (koszulPair p a x ε r).2
    (fun j => if ε j ∧ (ofLex r).2 = rightPos (p j) then
        x (toLex (j.succ, leftPos (p j))) * x (toLex (j.succ, rightPos (p j))) -
          x (toLex (j.castSucc, rightPos (p j))) * x (toLex (j.castSucc, leftPos (p j)))
      else (koszulPair p a x ε r).2)
    (ofLex r).1

/-- The factorization of a resolution is isomorphic to the one with the entry `x₁ x₂ - x₃ x₄` for
every wide edge. -/
theorem exists_equiv_productEntry :
    ∃ T : (Finset (Mark L m) → A) ≃ₗ[A] (Finset (Mark L m) → A), ∀ u,
      wedge (fun r => (koszulPair p a x ε r).1) (T u) +
          contract (fun r => (koszulPair p a x ε r).2) (T u) =
        T (wedge (fun r => (koszulPair p a x ε r).1) u + contract (productEntry p a x ε) u) := by
  have hlr (j : Fin L) : leftPos (p j) ≠ rightPos (p j) := leftPos_ne_rightPos (p j)
  obtain ⟨T, hT⟩ := exists_equiv_add_sum_single (fun r => (koszulPair p a x ε r).1)
    (fun r => (koszulPair p a x ε r).2) (Finset.univ.filter fun j => ε j)
    (r := fun j => toLex (j.succ, leftPos (p j))) (s := fun j => toLex (j.succ, rightPos (p j)))
    (fun j l h => by
      have h1 : j = l := Fin.succ_injective _ (congrArg (fun r => (ofLex r).1) h)
      subst h1
      exact hlr j (congrArg (fun r => (ofLex r).2) h))
    (fun j => congrArg Prod.fst ((if_neg (hlr j).symm).trans (if_pos rfl)))
    fun j => x (toLex (j.succ, rightPos (p j)))
  refine ⟨T, fun u => (hT u).trans ?_⟩
  congr 4
  funext r
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_filter]
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  induction l using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_zero, add_zero]
    · rfl
    · intro j _
      split_ifs
      · exact Pi.single_eq_of_ne (fun h => (Fin.succ_ne_zero j)
          (congrArg (fun r => (ofLex r).1) h).symm) _
      · rfl
  | succ j =>
    have h1 : productEntry p a x ε (toLex (j.succ, s)) = if ε j ∧ s = rightPos (p j) then
        x (toLex (j.succ, leftPos (p j))) * x (toLex (j.succ, rightPos (p j))) -
          x (toLex (j.castSucc, rightPos (p j))) * x (toLex (j.castSucc, leftPos (p j)))
      else (koszulPair p a x ε (toLex (j.succ, s))).2 := rfl
    rw [h1, Finset.sum_eq_single j]
    · by_cases hs : s = rightPos (p j)
      · subst hs
        cases hj : ε j with
        | false => simp
        | true =>
          have h2 : (koszulPair p a x ε (toLex (j.succ, leftPos (p j)))).2 =
              x (toLex (j.succ, leftPos (p j))) + x (toLex (j.succ, rightPos (p j))) -
                x (toLex (j.castSucc, rightPos (p j))) - x (toLex (j.castSucc, leftPos (p j))) :=
            congrArg Prod.snd (if_pos rfl)
          have h3 : (koszulPair p a x ε (toLex (j.succ, rightPos (p j)))).2 =
              (x (toLex (j.castSucc, leftPos (p j))) - x (toLex (j.succ, rightPos (p j)))) *
                (x (toLex (j.succ, rightPos (p j))) - x (toLex (j.castSucc, rightPos (p j)))) :=
            (congrArg Prod.snd ((if_neg (hlr j).symm).trans (if_pos rfl))).trans (if_pos hj)
          rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, Pi.single_eq_same, h2, h3]
          ring
      · have h4 : ¬ (ε j = true ∧ s = rightPos (p j)) := fun h => hs h.2
        rw [if_neg h4]
        split_ifs
        · rw [Pi.single_eq_of_ne, add_zero]
          exact fun h => hs (congrArg (fun r => (ofLex r).2) h)
        · exact add_zero _
    · intro l _ hl
      split_ifs
      · exact Pi.single_eq_of_ne (fun h => hl
          (Fin.succ_injective _ (congrArg (fun r => (ofLex r).1) h)).symm) _
      · rfl
    · simp

end WideEdge

end FurtherTheorems.TriplyGraded
