/-
The quantum trace of a coloured braid word in the two parts of the library.
-/
import Canon.Bridge.Proofs.KnotPolynomial.ColouredTrace
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.ModuleSide

/-!
# The quantum trace of a coloured braid word

The proofs write the invariant of quantum `sl₂` of a closed coloured braid as the trace
`Canon.RankOneBridge.wordTrace` of the matrices of its letters, in labels that count divided
lowerings, against the pivotal weights.  The official quantum trace of a coloured braid word is
`ColoredJones.quantumTraceB`, a Laurent polynomial in `T`.  The first is the value of the second at
`T = A⁻¹`, a colour of highest weight `g` having the dimension `g + 1`, for all colours that come
back to their places; it is zero for all others.

## Main statements

* `Published2.Links.WordTrace.wordTrace_eq`: the two traces agree.
-/

noncomputable section

open LaurentPolynomial ColoredJones
open Canon.QHolonomicity (bracketUnit quantumUnit)
open Canon.RankOneBridge (Label colouredEntry wordTrace pivotWeight)

namespace Published2.Links.WordTrace

variable {J : Type*} (g : J → ℕ) {m : ℕ}

/-- The label counted from the other end of its colour. -/
def revLabel : Label g ≃ Label g :=
  Equiv.sigmaCongrRight fun _ => Fin.revPerm

/-- The label counted from the other end of a colour. -/
theorem revLabel_mk (j : J) (a : Fin (g j + 1)) : revLabel g ⟨j, a⟩ = ⟨j, a.rev⟩ :=
  rfl

/-- The factorial by which the two bases of a colour differ at a label. -/
def factorialGauge (x : Label g) : RatFunc ℚ :=
  Canon.qFactorial (quantumUnit bracketUnit) x.2

/-- The factorials do not vanish. -/
theorem factorialGauge_ne_zero (x : Label g) : factorialGauge g x ≠ 0 :=
  qFactorial_bracketUnit_ne_zero _

variable [Fintype J] [DecidableEq J]

/-- The entries of a crossing in the two bases. -/
theorem colouredEntry_mul (pos : Bool) (u l u' l' : Label g) :
    colouredEntry g bracketUnit pos u l u' l' * (factorialGauge g u' * factorialGauge g l') =
      factorialGauge g u * factorialGauge g l *
        Canon.BraidWord.colourWeight bracketUnit (fun j => g j + 1) pos (revLabel g u)
          (revLabel g l) (revLabel g u') (revLabel g l') := by
  obtain ⟨j, a⟩ := u
  obtain ⟨i, b⟩ := l
  obtain ⟨j', a'⟩ := u'
  obtain ⟨i', b'⟩ := l'
  simp only [colourWeight_eq_transitionEntry, colouredEntry, revLabel_mk]
  by_cases h : j = j' ∧ i = i'
  · obtain ⟨rfl, rfl⟩ := h
    have := Canon.RankOneBridge.crossingEntry_mul_gauge Canon.QHolonomicity.bracketUnit_zpow_inj
      pos a a' b b'
    simpa [factorialGauge] using this
  · rw [if_neg h, if_neg fun e => h ⟨e.1.symm, e.2.symm⟩, zero_mul, mul_zero]

/-- The matrices of a letter in the two bases. -/
theorem letterMatrix_mul (a : Fin (m - 1) × Bool) (s t : Fin m → Label g) :
    Canon.MelvinMorton.letterMatrix (colouredEntry g bracketUnit) a s t *
        ∏ p, factorialGauge g (t p) =
      (∏ p, factorialGauge g (s p)) * Canon.MelvinMorton.letterMatrix
        (Canon.BraidWord.colourWeight bracketUnit fun j => g j + 1) a
        (fun p => revLabel g (s p)) fun p => revLabel g (t p) := by
  obtain ⟨i, pos⟩ := a
  set l := Canon.BraidGroup.left i with hl
  set r := Canon.BraidGroup.right i with hr
  have hne : l ≠ r := Canon.BraidWord.left_ne_right i
  by_cases h : ∀ p, p ≠ l → p ≠ r → t p = s p
  swap
  · rw [Canon.MelvinMorton.letterMatrix, Canon.MelvinMorton.letterMatrix, Matrix.of_apply,
      Matrix.of_apply, if_neg h, if_neg, zero_mul, mul_zero]
    exact fun h' => h fun p h₁ h₂ => (revLabel g).injective (h' p h₁ h₂)
  have hsplit : ∀ f : Fin m → RatFunc ℚ,
      ∏ p, f p = f l * (f r * ∏ p ∈ (Finset.univ.erase l).erase r, f p) := fun f => by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  have hrest : ∏ p ∈ (Finset.univ.erase l).erase r, factorialGauge g (t p) =
      ∏ p ∈ (Finset.univ.erase l).erase r, factorialGauge g (s p) :=
    Finset.prod_congr rfl fun p hp => by
      simp only [Finset.mem_erase] at hp
      rw [h p hp.2.1 hp.1]
  rw [Canon.MelvinMorton.letterMatrix, Canon.MelvinMorton.letterMatrix, Matrix.of_apply,
    Matrix.of_apply, if_pos h, if_pos fun p h₁ h₂ => congrArg (revLabel g) (h p h₁ h₂),
    hsplit fun p => factorialGauge g (t p), hsplit fun p => factorialGauge g (s p), hrest]
  set P := ∏ p ∈ (Finset.univ.erase l).erase r, factorialGauge g (s p)
  cases pos
  · simp only [Bool.false_eq_true, if_false, ← hl, ← hr]
    linear_combination P * colouredEntry_mul g false (s l) (s r) (t r) (t l)
  · simp only [if_true, ← hl, ← hr]
    linear_combination P * colouredEntry_mul g true (s r) (s l) (t l) (t r)

/-- The matrices of a word in the two bases. -/
theorem wordMatrix_mul (w : List (Fin (m - 1) × Bool)) (s t : Fin m → Label g) :
    Canon.MelvinMorton.wordMatrix w (colouredEntry g bracketUnit) s t *
        ∏ p, factorialGauge g (t p) =
      (∏ p, factorialGauge g (s p)) * Canon.MelvinMorton.wordMatrix w
        (Canon.BraidWord.colourWeight bracketUnit fun j => g j + 1)
        (fun p => revLabel g (s p)) fun p => revLabel g (t p) := by
  induction w generalizing s with
  | nil =>
    simp only [Canon.MelvinMorton.wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : s = t
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (funext fun p => (revLabel g).injective (congrFun h' p))]
      simp
  | cons a w ih =>
    simp only [Canon.MelvinMorton.wordMatrix, List.map_cons, List.prod_cons,
      Matrix.mul_apply] at ih ⊢
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => revLabel g) _ _ fun q => ?_
    rw [show (Equiv.piCongrRight fun _ : Fin m => revLabel g) q = fun p => revLabel g (q p) from
      rfl, mul_assoc, ih, ← mul_assoc, letterMatrix_mul, mul_assoc]

/-- The diagonal entries of the matrix of a word are those of the official operator. -/
theorem wordMatrix_diag (w : List (Fin (m - 1) × Bool)) (t : Fin m → Label g) :
    Canon.MelvinMorton.wordMatrix w (colouredEntry g bracketUnit) t t =
      if colourAfter w (fun p => (t p).1) = fun p => (t p).1 then
        toA (tau w (fun p => g (t p).1 + 1) (fun p => (t p).2) fun p => (t p).2) else 0 := by
  have h1 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun p _ => factorialGauge_ne_zero g _)
    ((wordMatrix_mul g w t t).trans (mul_comm _ _))
  have h2 := wordMatrix_colourWeight_mul_colourGauge (fun j => g j + 1) w
    (fun p => revLabel g (t p)) fun p => revLabel g (t p)
  have hrev : revLabels (fun j => g j + 1) (fun p => revLabel g (t p)) = fun p => ((t p).2 : ℕ) :=
    funext fun p => congrArg Fin.val (Fin.rev_rev (t p).2)
  rw [h1]
  refine mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun p _ => colourGauge_ne_zero _ _)
    (h2.trans ?_)
  rw [hrev, mul_ite, mul_zero]
  exact if_congr eq_comm (mul_comm _ _) rfl

omit [Fintype J] in
/-- The pivotal weight of a labelling of other colours is zero. -/
theorem pivotWeight_of_ne {R : Type*} [CommRing R] (A : Rˣ) {colour : Fin m → J}
    {t : Fin m → Label g} (h : (fun p => (t p).1) ≠ colour) : pivotWeight g A colour t = 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

/-- The trace as a rational function of the bracket variable. -/
theorem wordTrace_bracketUnit (w : List (Fin (m - 1) × Bool)) (colour : Fin m → J) :
    wordTrace g bracketUnit w colour = if colourAfter w colour = colour then
      toA (quantumTraceB w fun p => g (colour p) + 1) else 0 := by
  have hsum : wordTrace g bracketUnit w colour =
      ∑ t with (fun p => (t p).1) = colour, pivotWeight g bracketUnit colour t *
        Canon.MelvinMorton.wordMatrix w (colouredEntry g bracketUnit) t t :=
    (Finset.sum_filter_of_ne fun t _ ht => of_not_not fun h =>
      ht (by rw [pivotWeight_of_ne g _ h, zero_mul])).symm
  rw [hsum]
  split_ifs with hc
  swap
  · refine Finset.sum_eq_zero fun t ht => ?_
    rw [wordMatrix_diag, if_neg, mul_zero]
    rwa [(Finset.mem_filter.1 ht).2]
  rw [quantumTraceB_eq_sum_tau w (fun p => g (colour p) + 1)
    ((colourAfter_comp (fun j => g j + 1) w colour).trans (by rw [hc]; rfl)), map_sum]
  refine Finset.sum_bij (fun t _ p => ((t p).2 : ℕ)) (fun t ht => ?_) ?_ ?_ ?_
  · obtain rfl := (Finset.mem_filter.1 ht).2
    exact Fintype.mem_piFinset.2 fun p => Finset.mem_range.2 (t p).2.isLt
  · intro t ht t' ht' h
    have e := (Finset.mem_filter.1 ht).2.trans (Finset.mem_filter.1 ht').2.symm
    exact funext fun p => Sigma.ext (congrFun e p)
      ((Fin.heq_ext_iff (congrArg (fun j => g j + 1) (congrFun e p))).2 (congrFun h p))
  · intro x hx
    have hx' : ∀ p, x p < g (colour p) + 1 := fun p =>
      Finset.mem_range.1 (Fintype.mem_piFinset.1 hx p)
    exact ⟨fun p => ⟨colour p, x p, hx' p⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro t ht
    obtain rfl := (Finset.mem_filter.1 ht).2
    rw [wordMatrix_diag, if_pos hc, map_mul, toA_T, mul_comm]
    congr 1
    simp only [pivotWeight, if_true]
    rw [Canon.MelvinMorton.prod_val_zpow, neg_neg, Finset.mul_sum]
    simp

/-- **The quantum traces of a coloured braid word agree**: the trace of the letters at a unit `A`
is the value at `T = A⁻¹` of the official quantum trace, for the dimensions `g + 1`, if the colours
come back to their places, and zero if they do not. -/
theorem wordTrace_eq {R : Type*} [CommRing R] (A : Rˣ) (w : List (Fin (m - 1) × Bool))
    (colour : Fin m → J) :
    wordTrace g A w colour = if colourAfter w colour = colour then
      eval₂ (Int.castRingHom R) A⁻¹ (quantumTraceB w fun p => g (colour p) + 1) else 0 := by
  have h1 : wordTrace g Canon.laurentVariable w colour = if colourAfter w colour = colour then
      invert (quantumTraceB w fun p => g (colour p) + 1) else 0 := by
    refine Canon.QHolonomicity.intLaurentToRatFunc_injective ?_
    rw [Canon.RankOneBridge.map_wordTrace, apply_ite Canon.intLaurentToRatFunc, map_zero,
      ← toA_apply, ← wordTrace_bracketUnit]
    exact congrArg (wordTrace g · w colour) Canon.QHolonomicity.map_laurentVariable
  have h2 : Units.map (eval₂ (Int.castRingHom R) A : ℤ[T;T⁻¹] →* R) Canon.laurentVariable = A :=
    Units.ext (by simp [Canon.laurentVariable])
  have h3 := congrArg (eval₂ (Int.castRingHom R) A) h1
  rw [Canon.RankOneBridge.map_wordTrace, apply_ite (eval₂ (Int.castRingHom R) A), map_zero,
    eval₂_invert] at h3
  rw [← h3]
  exact congrArg (wordTrace g · w colour) h2.symm

end Published2.Links.WordTrace

end
