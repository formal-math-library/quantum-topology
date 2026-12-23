/-
A strand that passes under the box of a cap: the induction along the extremal sequence.
-/
import Canon.Lemmas.FloerLinks.Webster.CapCoherenceBlock
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.KLR.ParameterPolynomials

/-!
# The passage under a box

The box of a cap with label `μ` holds the blocks of the sequence `i^μ` of a reduced word at `μ`.
A strand with label `i` meets them one after the other; at each the weight changes by a simple
reflection, and its value at `i` is the degree of the polynomial map of the passage. At the end
this degree is the value of the image of `μ` and the leading coefficient is the scalar of the
cap.

## Main results

* `FloerLinks.Webster.IsPassSetting.exists_passes`: the passage under the whole box.
* `FloerLinks.Webster.extremalSequence_reverse`: the sequence read from the right.
-/

namespace FloerLinks.Webster

open KLRAlgebra Polynomial KLR KLR.CupCap QuantumGroup FoamCat.Webster

/-- The labels of a divided-power sequence, strand by strand. -/
def blockLabels {I : Type*} : List (I × ℕ) → List I
  | [] => []
  | p :: s => List.replicate p.2 p.1 ++ blockLabels s

/-- The number of strands of a divided-power sequence with one more entry. -/
theorem length_blockLabels_cons {I : Type*} (p : I × ℕ) (s : List (I × ℕ)) :
    (blockLabels (p :: s)).length = p.2 + (blockLabels s).length := by
  simp [blockLabels]

/-- The longest crossings of the blocks with label `i` of a sequence, whose first strand is in
the place `q + 1`. -/
noncomputable def blocksLong {I A : Type*} [DecidableEq I] [Ring A] (T : ℕ → A) (i : I) :
    List (I × ℕ) → ℕ → A
  | [], _ => 1
  | p :: s, q =>
    (if p.1 = i then nilLong (fun r => T (q + 1 + r)) p.2 else 1) * blocksLong T i s (q + p.2)

variable {I : Type*} (C : CartanDatum I)

/-- The sequence of a word at a weight, read from the right, is that of the reversed word at
minus the image of the weight. -/
theorem extremalSequence_reverse :
    ∀ (w : List I) (x : I → ℤ),
      extremalSequence C w.reverse (-C.weightWord w.reverse x) = (extremalSequence C w x).reverse
  | [], x => rfl
  | i :: w, x => by
    have happ : ∀ (u : List I) (m : I) (y : I → ℤ), extremalSequence C (u ++ [m]) y =
        extremalSequence C u y ++ [(m, (C.weightWord u.reverse y m).toNat)] := by
      intro u
      induction u with
      | nil => intro m y; rfl
      | cons a u ih =>
        intro m y
        simp only [List.cons_append, extremalSequence, ih, List.reverse_cons,
          CartanDatum.weightWord_append, CartanDatum.weightWord_cons, CartanDatum.weightWord_nil]
    have hneg : ∀ (u : List I) (y : I → ℤ), C.weightWord u (-y) = -C.weightWord u y :=
      fun u y => map_neg (AddMonoidHom.mk' (C.weightWord u) (C.weightWord_add u)) y
    rw [List.reverse_cons, happ, List.reverse_reverse, hneg, CartanDatum.weightWord_append,
      CartanDatum.weightWord_weightWord_reverse, CartanDatum.weightWord_cons,
      CartanDatum.weightWord_nil, extremalSequence_reverse w, extremalSequence, List.reverse_cons]
    congr 4
    simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, C.cartan_diag]
    ring_nf

variable {k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- The degree and the top coefficient of `Q_ij(u, x_b)` in `u`. -/
theorem natDegree_passPoly_le (hQ : IsParameterPolynomials C Q) (i j : I) (b : ℕ) :
    (passPoly (Q i j) b).natDegree ≤ (-C.cartan i j).toNat ∧
      (passPoly (Q i j) b).coeff (-C.cartan i j).toNat =
        MvPolynomial.C ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)) := by
  have hterm : ∀ (e : Fin 2 →₀ ℕ) (m : ℕ),
      ((Q i j).coeff e • (1 * (X : (MvPolynomial ℕ k)[X]) ^ e 0 * Polynomial.C (MvPolynomial.X b) ^ e 1)).coeff m =
        if m = e 0 then (Q i j).coeff e • (MvPolynomial.X b : MvPolynomial ℕ k) ^ e 1 else 0 := by
    intro e m
    rw [coeff_smul, one_mul, ← Polynomial.C_pow, coeff_mul_C, coeff_X_pow]
    split_ifs <;> simp
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_, ?_⟩
  · rw [passPoly, evalTwo, finsetSum_coeff]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [hterm, if_neg]
    have := hQ.le_of_coeff_ne_zero (MvPolynomial.mem_support_iff.1 he)
    omega
  · rw [passPoly, evalTwo, finsetSum_coeff, Finset.sum_eq_single
      (Finsupp.single 0 (-C.cartan i j).toNat)]
    · rw [hterm, if_pos (by simp)]
      simp [MvPolynomial.smul_eq_C_mul]
    · intro e he hne
      rw [hterm, if_neg]
      intro h0
      have hne0 := MvPolynomial.mem_support_iff.1 he
      have := hQ.le_of_coeff_ne_zero hne0
      exact hne (hQ.eq_single_of_coeff_ne_zero hne0
        (hQ.eq_zero_of_coeff_ne_zero hne0 (by omega)))
    · intro h
      rw [hterm, if_pos (by simp), MvPolynomial.notMem_support_iff.1 h, zero_smul]

variable {N₀ N₁ : Type*} [AddCommGroup N₀] [Module k N₀] [AddCommGroup N₁] [Module k N₁]
  {O₀ : StrandOps I k N₀} {O₁ : StrandOps I k N₁} {U : N₀ →ₗ[k] N₁} {D : N₁ →ₗ[k] N₀}
  {μ : I → ℕ} {n : ℕ}

namespace IsPassSetting

variable (h : IsPassSetting Q O₀ O₁ U D μ n) (hQ : IsParameterPolynomials C Q)

include h hQ

/-- A run of strands with another label. -/
theorem passes_run {pre : ℕ → I} {q : ℕ} {W : Module.End k N₀}
    {P : (MvPolynomial ℕ k)[X] →ₗ[MvPolynomial ℕ k] (MvPolynomial ℕ k)[X]} {e : ℤ} {c : k}
    (hP : Passes O₀ O₁ U D n pre q W P) (hpm : IsPassMap e (MvPolynomial.C c) P) {m : I}
    (hm : pre 0 ≠ m) (a : ℕ) (ha : q + a ≤ n) (hlab : ∀ r < a, pre (q + 1 + r) = m) :
    ∃ P', Passes O₀ O₁ U D n pre (q + a) W P' ∧
      IsPassMap (e + a * ((-C.cartan (pre 0) m).toNat : ℤ))
        (MvPolynomial.C
          ((Q (pre 0) m).coeff (Finsupp.single 0 (-C.cartan (pre 0) m).toNat) ^ a * c)) P' := by
  induction a with
  | zero => exact ⟨P, hP, by simpa using hpm⟩
  | succ a ih =>
    obtain ⟨P', hP', hpm'⟩ := ih (by omega) fun r hr => hlab r (by omega)
    have hl : pre (q + a + 1) = m := by rw [← hlab a (by omega)]; congr 1; omega
    have h1 := hP'.other h hQ.symm hpm' (by omega) (by rw [hl]; exact hm)
    have h2 := hpm'.mulRight (natDegree_passPoly_le C hQ (pre 0) (pre (q + a + 1)) (q + a + 1)).1
    rw [(natDegree_passPoly_le C hQ (pre 0) (pre (q + a + 1)) (q + a + 1)).2] at h2
    rw [hl] at h1 h2
    refine ⟨_, h1, ?_⟩
    convert h2 using 1
    · push_cast; ring
    · rw [← map_mul, pow_succ]; congr 1; ring

variable [Fintype I] [DecidableEq I]

/-- The passage of the blocks of a part of the extremal sequence. -/
theorem exists_passes_aux (hC : C.IsFiniteType) {pre : ℕ → I} :
    ∀ (v u : List I) (q : ℕ) (W : Module.End k N₀)
      (P : (MvPolynomial ℕ k)[X] →ₗ[MvPolynomial ℕ k] (MvPolynomial ℕ k)[X]) (c : k),
      C.IsReducedWord (u ++ v) → Passes O₀ O₁ U D n pre q W P →
      IsPassMap (C.weightWord u.reverse (fun j => (μ j : ℤ)) (pre 0)) (MvPolynomial.C c) P →
      (∀ r (hr : r < (blockLabels (extremalSequence C v
          (C.weightWord u.reverse fun j => (μ j : ℤ)))).length),
        pre (q + 1 + r) = (blockLabels (extremalSequence C v
          (C.weightWord u.reverse fun j => (μ j : ℤ))))[r]) →
      q + (blockLabels (extremalSequence C v
          (C.weightWord u.reverse fun j => (μ j : ℤ)))).length = n →
      ∃ P', Passes O₀ O₁ U D n pre n (W * blocksLong O₀.T (pre 0)
          (extremalSequence C v (C.weightWord u.reverse fun j => (μ j : ℤ))) q) P' ∧
        IsPassMap (C.weightWord (u ++ v).reverse (fun j => (μ j : ℤ)) (pre 0))
          (MvPolynomial.C (((blockLabels (extremalSequence C v
            (C.weightWord u.reverse fun j => (μ j : ℤ)))).map fun m =>
              if m = pre 0 then (-1 : k) else
                (Q (pre 0) m).coeff (Finsupp.single 0 (-C.cartan (pre 0) m).toNat)).prod * c)) P'
  | [], u, q, W, P, c, _, hP, hpm, _, hqn => by
    obtain rfl : q = n := by simpa [extremalSequence, blockLabels] using hqn
    exact ⟨P, by simpa [extremalSequence, blocksLong] using hP,
      by simpa [extremalSequence, blockLabels] using hpm⟩
  | m :: v, u, q, W, P, c, hr, hP, hpm, hlab, hqn => by
    set ν : I → ℤ := C.weightWord u.reverse fun j => (μ j : ℤ) with hν
    have hr' : C.IsReducedWord ((u ++ [m]) ++ v) := by simpa using hr
    have hred := CartanDatum.IsReducedWord.reverse C
      (CartanDatum.IsReducedWord.of_append_left C hr')
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hred
    have hpos : 0 ≤ ν m := by
      have := (IntegrableModule.RootForm.extremalVector_cons C μ hC hred).2.1
      rwa [IntegrableModule.RootForm.extremalWeight_eq_foldr] at this
    have hν' : C.weightWord (u ++ [m]).reverse (fun j => (μ j : ℤ)) =
        C.simpleReflection m ν := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        CartanDatum.weightWord_cons]
    set a := (ν m).toNat with ha
    set s := extremalSequence C v (C.simpleReflection m ν) with hs
    have hE : extremalSequence C (m :: v) ν = (m, a) :: s := rfl
    rw [hE] at hlab hqn ⊢
    rw [length_blockLabels_cons] at hqn
    have hget : ∀ r (hr : r < a + (blockLabels s).length),
        pre (q + 1 + r) = (List.replicate a m ++ blockLabels s)[r]'(by simpa using hr) :=
      fun r hr => hlab r (by rwa [length_blockLabels_cons])
    have hlabm : ∀ r < a, pre (q + 1 + r) = m := fun r hr => by
      rw [hget r (by omega), List.getElem_append_left (by simpa using hr), List.getElem_replicate]
    have hlabs : ∀ r (hr : r < (blockLabels s).length),
        pre (q + a + 1 + r) = (blockLabels s)[r] := fun r hr => by
      rw [show q + a + 1 + r = q + 1 + (a + r) by omega, hget (a + r) (by omega),
        List.getElem_append_right (by simp)]
      simp
    have hstep : ∃ W' P' c', W' = W * (if m = pre 0 then nilLong (fun r => O₀.T (q + 1 + r)) a
          else 1) ∧ c' = (if m = pre 0 then (-1 : k) else
            (Q (pre 0) m).coeff (Finsupp.single 0 (-C.cartan (pre 0) m).toNat)) ^ a * c ∧
        Passes O₀ O₁ U D n pre (q + a) W' P' ∧
        IsPassMap (C.simpleReflection m ν (pre 0)) (MvPolynomial.C c') P' := by
      by_cases hm : m = pre 0
      · rcases Nat.eq_zero_or_pos a with ha0 | ha0
        · refine ⟨W, P, c, by simp [hm, ha0], by simp [ha0], by simpa [ha0] using hP, ?_⟩
          have hz : ν m = 0 := by omega
          simpa [CartanDatum.simpleReflection, hz] using hpm
        · obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have hab : (a : ℤ) = ν (pre 0) := by rw [ha, ← hm, Int.toNat_of_nonneg hpos]
          refine ⟨_, (-1 : MvPolynomial ℕ k) ^ (b + 1) •
            (divMonicHom (monic_blockPoly (Finset.Icc (q + 1) (q + (b + 1)))) ∘ₗ P ∘ₗ
              divMonicHom (monic_blockPoly (Finset.Icc (q + 1) (q + (b + 1))))), _, rfl, rfl,
            ?_, ?_⟩
          · rw [if_pos hm, hb]
            exact hP.block h hpm (b := b) (by rw [← hab, hb]) (by omega)
              fun r hr => (hlabm r (by omega)).trans hm
          · have hdeg : (blockPoly (Finset.Icc (q + 1) (q + (b + 1))) :
                (MvPolynomial ℕ k)[X]).natDegree = b + 1 := by
              rw [natDegree_blockPoly, Nat.card_Icc]; omega
            convert hpm.divBlock
              (monic_blockPoly (Finset.Icc (q + 1) (q + (b + 1)))) (by rw [hdeg, ← hab, hb])
              ((-1) ^ (b + 1)) using 1
            · rw [hdeg, ← hb, hab]
              simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, hm, C.cartan_diag]
              ring
            · rw [if_pos hm, hb]
              simp
      · obtain ⟨P', hP', hpm'⟩ := passes_run C h hQ hP hpm (Ne.symm hm) a (by omega) hlabm
        refine ⟨_, P', _, rfl, rfl, by simpa [hm] using hP', ?_⟩
        convert hpm' using 1
        · have hnn : (0 : ℤ) ≤ -C.cartan (pre 0) m := by
            have := C.cartan_nonpos _ _ (Ne.symm hm : pre 0 ≠ m)
            omega
          rw [Int.toNat_of_nonneg hnn, ha, Int.toNat_of_nonneg hpos]
          simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, sub_eq_add_neg]
        · rw [if_neg hm]
    obtain ⟨W', P', c', rfl, rfl, hP', hpm'⟩ := hstep
    rw [← hν'] at hpm'
    have hrest := exists_passes_aux hC v (u ++ [m]) (q + a) _ P' _ hr' hP' hpm'
    rw [hν'] at hrest
    obtain ⟨P'', hP'', hpm''⟩ := hrest hlabs (by rw [← hs]; omega)
    refine ⟨P'', ?_, ?_⟩
    · simpa [blocksLong, mul_assoc] using hP''
    · convert hpm'' using 2
      · simp
      · rw [show blockLabels ((m, a) :: s) = List.replicate a m ++ blockLabels s from rfl,
          List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
        ring

/-- The passage of a strand under the whole box. -/
theorem exists_passes (hC : C.IsFiniteType) {w : List I} (hw : C.IsReducedWord w)
    {pre : ℕ → I}
    (hlab : ∀ r (hr : r < (blockLabels (extremalSequence C w fun j => (μ j : ℤ))).length),
      pre (r + 1) = (blockLabels (extremalSequence C w fun j => (μ j : ℤ)))[r])
    (hn : (blockLabels (extremalSequence C w fun j => (μ j : ℤ))).length = n) :
    ∃ P, Passes O₀ O₁ U D n pre n
        (blocksLong O₀.T (pre 0) (extremalSequence C w fun j => (μ j : ℤ)) 0) P ∧
      IsPassMap (C.weightWord w.reverse (fun j => (μ j : ℤ)) (pre 0))
        (MvPolynomial.C ((blockLabels (extremalSequence C w fun j => (μ j : ℤ))).map fun m =>
          if m = pre 0 then (-1 : k) else
            (Q (pre 0) m).coeff (Finsupp.single 0 (-C.cartan (pre 0) m).toNat)).prod) P := by
  have h0 : IsPassMap (C.weightWord [] (fun j => (μ j : ℤ)) (pre 0)) (MvPolynomial.C (1 : k))
      (LinearMap.mulLeft (MvPolynomial ℕ k) (X ^ μ (pre 0))) := by
    rw [map_one, CartanDatum.weightWord_nil]
    exact IsPassMap.mulLeft_X_pow _
  obtain ⟨P, hP, hpm⟩ := exists_passes_aux C h hQ hC w [] 0 1 _ 1 (by simpa using hw)
    (h.passes_zero pre) h0
    (fun r hr => by
      simp only [List.reverse_nil, CartanDatum.weightWord_nil] at hr ⊢
      rw [Nat.zero_add, Nat.add_comm]
      exact hlab r hr)
    (by simpa [CartanDatum.weightWord_nil] using hn)
  exact ⟨P, by simpa [CartanDatum.weightWord_nil] using hP,
    by simpa [CartanDatum.weightWord_nil] using hpm⟩

end IsPassSetting

end FloerLinks.Webster
