import Canon.Lemmas.FurtherTheorems.TriplyGraded.CubeIdentities

/-!
# The degrees of the two differentials of the cube of resolutions
-/

namespace FurtherTheorems.TriplyGraded

open MvPolynomial
open KhovanovRozansky.Rasmussen (contract leftPos rightPos wedge leftPos_ne_rightPos koszulSign
  wedge_apply contract_coeff)

noncomputable section

variable {L m : ℕ} (p : Fin L → Fin (m - 1)) (b : Fin L → Bool) {S : Subalgebra ℚ (MarkRing L m)}

/-- The bidegrees of the variables. -/
abbrev bidegree (v : Option (Mark L m)) : ℤ × ℤ :=
  v.elim (2, 0) fun _ => (0, 2)

/-- An element has tridegree `(i, j, k)` if its coefficients at the resolutions of degree `k` lie in
the ring and have the right bidegree, and the others vanish. -/
theorem mem_piece_iff {i j k : ℤ} {u : Cube L m (MarkRing L m)} :
    u ∈ piece p b S i j k ↔ ∀ ε I,
      (resolutionDegree b ε = k → u ε I ∈ S ∧ IsWeightedHomogeneous bidegree (u ε I)
        (i + I.card, j - I.card - degreeShift p b ε I)) ∧
      (resolutionDegree b ε ≠ k → u ε I = 0) := by
  simp only [piece, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun ε => forall_congr' fun I => ?_
  split_ifs with h
  · simp [h, mem_weightedHomogeneousSubmodule]
  · simp [h]

/-- The variable of a mark. -/
abbrev markVar (r : Mark L m) : MarkRing L m := X (some r)

/-- The variable `a` has bidegree `(2, 0)`. -/
theorem isWeightedHomogeneous_a :
    IsWeightedHomogeneous bidegree (X none : MarkRing L m) (2, 0) :=
  isWeightedHomogeneous_X ℚ bidegree none

/-- A difference of two marks has bidegree `(0, 2)`. -/
theorem isWeightedHomogeneous_sub (r s : Mark L m) :
    IsWeightedHomogeneous bidegree (markVar r - markVar s) (0, 2) :=
  (isWeightedHomogeneous_X ℚ bidegree (some r)).sub (isWeightedHomogeneous_X ℚ bidegree (some s))

/-- The variable `a` lies in the ring of the differences. -/
theorem a_mem_differenceRing : (X none : MarkRing L m) ∈ differenceRing L m :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- A difference of two marks lies in the ring of the differences. -/
theorem sub_mem_differenceRing (r s : Mark L m) :
    markVar r - markVar s ∈ differenceRing L m :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨(r, s), rfl⟩)

/-- The degree that a generator adds beyond its exterior degree: two for the second row of a wide
edge. -/
def extraDegree (ε : Fin L → Bool) (r : Mark L m) : ℤ :=
  ∑ j, if ε j ∧ r = toLex (j.succ, rightPos (p j)) then 2 else 0

/-- The generators of the closing arcs have no extra degree. -/
theorem extraDegree_zero (ε : Fin L → Bool) (s : Fin m) :
    extraDegree p ε (toLex (0, s)) = 0 := by
  refine Finset.sum_eq_zero fun j _ => if_neg ?_
  rintro ⟨-, h⟩
  exact (Fin.succ_ne_zero j) (congrArg (fun r => (ofLex r).1) h).symm

/-- Below a crossing only the generator of the second pair of a wide edge has an extra degree. -/
theorem extraDegree_succ (ε : Fin L → Bool) (j : Fin L) (s : Fin m) :
    extraDegree p ε (toLex (j.succ, s)) = if ε j ∧ s = rightPos (p j) then 2 else 0 := by
  rw [extraDegree, Finset.sum_eq_single j]
  · congr 1
    simp
  · intro l _ hl
    refine if_neg ?_
    rintro ⟨-, h⟩
    exact hl (Fin.succ_injective _ (congrArg (fun r => (ofLex r).1) h)).symm
  · simp

/-- A new generator adds its extra degree to the second degree. -/
theorem degreeShift_insert (ε : Fin L → Bool) {r : Mark L m} {I : Finset (Mark L m)} (hr : r ∉ I) :
    degreeShift p b ε (insert r I) = degreeShift p b ε I + extraDegree p ε r := by
  rw [degreeShift, degreeShift, extraDegree, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_assoc]
  congr 1
  by_cases hj : ε j
  · by_cases h : r = toLex (j.succ, rightPos (p j))
    · subst h
      simp [hj, hr]
    · simp [hj, h, Ne.symm h]
  · simp [hj]

variable (ε : Fin L → Bool)

/-- The second entry of a Koszul pair. -/
theorem koszulPair_snd_spec (r : Mark L m) :
    (koszulPair p (X none) markVar ε r).2 ∈ differenceRing L m ∧
      IsWeightedHomogeneous bidegree (koszulPair p (X none) markVar ε r).2
        (0, 2 + extraDegree p ε r) := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  induction l using Fin.cases with
  | zero =>
    rw [extraDegree_zero, add_zero]
    exact ⟨sub_mem_differenceRing _ _, isWeightedHomogeneous_sub _ _⟩
  | succ j =>
    rw [extraDegree_succ]
    have h : koszulPair p (X none) markVar ε (toLex (j.succ, s)) =
        if s = leftPos (p j) then
          (X none, markVar (toLex (j.succ, leftPos (p j))) +
            markVar (toLex (j.succ, rightPos (p j))) -
            markVar (toLex (j.castSucc, rightPos (p j))) -
            markVar (toLex (j.castSucc, leftPos (p j))))
        else if s = rightPos (p j) then
          (0, if ε j then
            (markVar (toLex (j.castSucc, leftPos (p j))) -
              markVar (toLex (j.succ, rightPos (p j)))) *
            (markVar (toLex (j.succ, rightPos (p j))) -
              markVar (toLex (j.castSucc, rightPos (p j))))
            else markVar (toLex (j.succ, rightPos (p j))) -
              markVar (toLex (j.castSucc, rightPos (p j))))
        else (X none, markVar (toLex (j.succ, s)) - markVar (toLex (j.castSucc, s))) := rfl
    rw [h]
    by_cases hl : s = leftPos (p j)
    · rw [if_pos hl, if_neg fun h => leftPos_ne_rightPos (p j) (hl.symm.trans h.2), add_zero]
      rw [add_sub_assoc, add_sub_right_comm]
      exact ⟨add_mem (sub_mem_differenceRing _ _) (sub_mem_differenceRing _ _),
        (isWeightedHomogeneous_sub _ _).add (isWeightedHomogeneous_sub _ _)⟩
    · by_cases hs : s = rightPos (p j)
      · rw [if_neg hl, if_pos hs]
        by_cases hj : ε j
        · rw [if_pos hj, if_pos ⟨hj, hs⟩]
          exact ⟨mul_mem (sub_mem_differenceRing _ _) (sub_mem_differenceRing _ _),
            (isWeightedHomogeneous_sub _ _).mul (isWeightedHomogeneous_sub _ _)⟩
        · rw [if_neg hj, if_neg fun h => hj h.1, add_zero]
          exact ⟨sub_mem_differenceRing _ _, isWeightedHomogeneous_sub _ _⟩
      · rw [if_neg hl, if_neg hs, if_neg fun h => hs h.2, add_zero]
        exact ⟨sub_mem_differenceRing _ _, isWeightedHomogeneous_sub _ _⟩

/-- The first entry of a Koszul pair is `a`, or zero at the second row of a crossing. -/
theorem koszulPair_fst_spec (r : Mark L m) :
    (koszulPair p (X none) markVar ε r).1 = 0 ∨
      (koszulPair p (X none) markVar ε r).1 = X none ∧ extraDegree p ε r = 0 := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  induction l using Fin.cases with
  | zero => exact Or.inr ⟨rfl, extraDegree_zero p ε s⟩
  | succ j =>
    rw [extraDegree_succ]
    by_cases hl : s = leftPos (p j)
    · refine Or.inr ⟨?_, if_neg fun h => leftPos_ne_rightPos (p j) (hl.symm.trans h.2)⟩
      subst hl
      exact congrArg Prod.fst (if_pos rfl)
    · by_cases hs : s = rightPos (p j)
      · exact Or.inl (congrArg Prod.fst ((if_neg hl).trans (if_pos hs)))
      · exact Or.inr ⟨congrArg Prod.fst ((if_neg hl).trans (if_neg hs)), if_neg fun h => hs h.2⟩

variable (S) in
/-- The elements of `S` of a bidegree. -/
def degreePart (d : ℤ × ℤ) : Submodule ℚ (MarkRing L m) :=
  Subalgebra.toSubmodule S ⊓ weightedHomogeneousSubmodule ℚ bidegree d

/-- Membership in the part of a bidegree. -/
theorem mem_degreePart {d : ℤ × ℤ} {f : MarkRing L m} :
    f ∈ degreePart S d ↔ f ∈ S ∧ IsWeightedHomogeneous bidegree f d :=
  Iff.rfl

/-- A submodule is closed under signs. -/
theorem neg_one_pow_mul_mem (c : ℕ) {T : Submodule ℚ (MarkRing L m)} {f : MarkRing L m}
    (hf : f ∈ T) : (-1) ^ c * f ∈ T := by
  rcases neg_one_pow_eq_or (MarkRing L m) c with h | h
  · rwa [h, one_mul]
  · rw [h, neg_one_mul]
    exact T.neg_mem hf

variable {ε} in
/-- The coefficients of the differential of the factorizations. -/
theorem dFactorization_apply (u : Cube L m (MarkRing L m)) (I : Finset (Mark L m)) :
    dFactorization p u ε I =
      ∑ r ∈ I, koszulSign r I * (koszulPair p (X none) markVar ε r).1 * u ε (I.erase r) +
      ∑ r ∈ Iᶜ, koszulSign r I * (koszulPair p (X none) markVar ε r).2 * u ε (insert r I) := by
  rw [← wedge_apply, ← contract_coeff]
  rfl

/-- The differential of the factorizations raises the first two degrees by one. -/
theorem dFactorization_mem_piece (hS : differenceRing L m ≤ S) {i j k : ℤ}
    {u : Cube L m (MarkRing L m)} (hu : u ∈ piece p b S i j k) :
    dFactorization p u ∈ piece p b S (i + 1) (j + 1) k := by
  rw [mem_piece_iff] at hu ⊢
  intro ε I
  rw [dFactorization_apply]
  constructor
  · intro hk
    rw [← mem_degreePart]
    refine add_mem (Submodule.sum_mem _ fun r hr => ?_) (Submodule.sum_mem _ fun r hr => ?_)
    · rw [mul_assoc]
      refine neg_one_pow_mul_mem _ ?_
      rcases koszulPair_fst_spec p ε r with h0 | ⟨h0, h1⟩
      · rw [h0, zero_mul]
        exact zero_mem _
      · obtain ⟨hu1, hu2⟩ := (hu ε (I.erase r)).1 hk
        rw [h0]
        have h3 := degreeShift_insert p b ε (Finset.notMem_erase r I)
        rw [Finset.insert_erase hr, h1, add_zero] at h3
        refine mem_degreePart.2 ⟨S.mul_mem (hS a_mem_differenceRing) hu1, ?_⟩
        have h2 := isWeightedHomogeneous_a.mul hu2
        rw [h3, ← Finset.card_erase_add_one hr]
        convert h2 using 1
        ext
        · simp; ring
        · simp
    · rw [mul_assoc]
      refine neg_one_pow_mul_mem _ ?_
      have hr' : r ∉ I := Finset.mem_compl.1 hr
      obtain ⟨hb1, hb2⟩ := koszulPair_snd_spec p ε r
      obtain ⟨hu1, hu2⟩ := (hu ε (insert r I)).1 hk
      refine mem_degreePart.2 ⟨S.mul_mem (hS hb1) hu1, ?_⟩
      have h2 := hb2.mul hu2
      rw [degreeShift_insert p b ε hr', Finset.card_insert_of_notMem hr'] at h2
      convert h2 using 1
      ext <;> simp <;> ring
  · intro hk
    refine (congrArg₂ _ (Finset.sum_eq_zero fun r _ => ?_) (Finset.sum_eq_zero fun r _ => ?_)).trans
      (add_zero 0)
    · rw [(hu ε _).2 hk, mul_zero]
    · rw [(hu ε _).2 hk, mul_zero]

variable {b ε} in
/-- The map at a crossing raises the degree of the resolution by one. -/
theorem resolutionDegree_update {j : Fin L} (hj : ε j = b j) :
    resolutionDegree b (Function.update ε j (!b j)) + 1 = resolutionDegree b ε := by
  have h : ∀ l, (if ε l then 0 else if b l then -1 else 1 : ℤ) =
      (if Function.update ε j (!b j) l then 0 else if b l then -1 else 1) +
        if l = j then 1 else 0 := by
    intro l
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self, hj]
      cases b l <;> simp
    · rw [Function.update_of_ne hl, if_neg hl, add_zero]
  rw [resolutionDegree, resolutionDegree, Finset.sum_congr rfl fun l _ => h l,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

variable {b ε} in
/-- The map at a crossing moves the second degree by the degree of its coefficient. -/
theorem degreeShift_update {j : Fin L} (hj : ε j = b j) (I : Finset (Mark L m)) :
    degreeShift p b (Function.update ε j (!b j)) I = degreeShift p b ε I +
      if decide (toLex (j.succ, rightPos (p j)) ∈ I) = b j then 0 else 2 := by
  have h : ∀ l, ((if b l then if Function.update ε j (!b j) l then 0 else 2 else -2) +
        if Function.update ε j (!b j) l ∧ toLex (l.succ, rightPos (p l)) ∈ I then 2 else 0 : ℤ) =
      ((if b l then if ε l then 0 else 2 else -2) +
        if ε l ∧ toLex (l.succ, rightPos (p l)) ∈ I then 2 else 0) +
      if l = j then (if decide (toLex (j.succ, rightPos (p j)) ∈ I) = b j then 0 else 2)
        else 0 := by
    intro l
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self, hj]
      by_cases h2 : toLex (l.succ, rightPos (p l)) ∈ I <;> cases b l <;> simp [h2]
    · rw [Function.update_of_ne hl, if_neg hl, add_zero]
  rw [degreeShift, degreeShift, Finset.sum_congr rfl fun l _ => h l,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- The differential of the cube raises the third degree by one. -/
theorem dCube_mem_piece (hS : differenceRing L m ≤ S) {i j k : ℤ}
    {u : Cube L m (MarkRing L m)} (hu : u ∈ piece p b S i j k) :
    dCube p b u ∈ piece p b S i j (k + 1) := by
  rw [mem_piece_iff] at hu ⊢
  intro ε I
  have h : dCube p b u ε I = cubeDiff p b markVar u ε I := rfl
  rw [h, cubeDiff_apply]
  constructor
  · intro hk
    rw [← mem_degreePart]
    refine Submodule.sum_mem _ fun l _ => ?_
    split_ifs with h1 h2
    · rw [mul_assoc]
      refine neg_one_pow_mul_mem _ ?_
      have h3 := (hu (Function.update ε l (!b l)) I).1
        (by linarith [resolutionDegree_update h1])
      rw [degreeShift_update p h1, if_pos h2, add_zero] at h3
      rw [one_mul]
      exact h3
    · rw [mul_assoc]
      refine neg_one_pow_mul_mem _ ?_
      obtain ⟨h3, h4⟩ := (hu (Function.update ε l (!b l)) I).1
        (by linarith [resolutionDegree_update h1])
      rw [degreeShift_update p h1, if_neg h2] at h4
      refine mem_degreePart.2 ⟨S.mul_mem (hS (sub_mem_differenceRing _ _)) h3, ?_⟩
      convert (isWeightedHomogeneous_sub _ _).mul h4 using 1
      ext
      · simp
      · simp; ring
    · exact zero_mem _
  · intro hk
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h1
    · rw [(hu _ I).2 fun h2 => hk (by linarith [resolutionDegree_update h1]), mul_zero]
    · rw [(hu _ I).2 fun h2 => hk (by linarith [resolutionDegree_update h1]), mul_zero]
    · rfl

/-- The boundaries are cycles. -/
theorem boundaries_le_cycles (hS : differenceRing L m ≤ S) (i j k : ℤ) :
    boundaries p b S i j k ≤ cycles p b S i j k := by
  have hd : ∀ u, dFactorization p (dFactorization p u) = 0 := fun u =>
    LinearMap.congr_fun (factorizationDiff_comp_self p (X none) markVar) u
  have hc : ∀ u, dCube p b (dFactorization p u) = dFactorization p (dCube p b u) := fun u =>
    LinearMap.congr_fun (cubeDiff_comp_factorizationDiff p b (X none) markVar) u
  have hD : ∀ u, dCube p b (dCube p b u) = 0 := fun u =>
    LinearMap.congr_fun (cubeDiff_comp_self p b markVar) u
  refine sup_le ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨?_, hd v⟩, dCube p b v, ?_, (hc v).symm⟩
    · simpa using dFactorization_mem_piece p b hS hv
    · exact dCube_mem_piece p b hS hv
  · rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, 0, zero_mem _, ?_⟩
    · simpa using dCube_mem_piece p b hS hv
    · have h0 : dFactorization p v = 0 := hv0
      change dFactorization p (dCube p b v) = 0
      rw [← hc, h0, map_zero]
    · rw [map_zero, hD]

end

end FurtherTheorems.TriplyGraded
