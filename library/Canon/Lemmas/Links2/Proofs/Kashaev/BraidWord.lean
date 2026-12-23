import Canon.Bridge.Proofs.KnotPolynomial.Kashaev

/-!
# Kashaev's invariant of a braid word in two versions

Both `Kashaev.invariant N m w` and `Canon.BraidWord.kashaevInvariant w N` close up all strands of a
braid word but the first, with the same matrices, and read a number off the operator that is left
on `ℂ ^ N`: one of them the trace divided by `N`, the other one an entry on the diagonal. The
operator is a multiple of the identity for every word, whatever the number of components of its
closure, so the two numbers agree.

## Main results

* `Published2.Links.Kashaev.exists_oneTangle_eq_smul_one`: the operator is a scalar.
* `Published2.Links.Kashaev.invariant_eq_kashaevInvariant`: the two invariants agree.
-/

noncomputable section

open Finset Matrix LaurentPolynomial

namespace Published2.Links.Kashaev

open Canon.MelvinMorton Canon.QHolonomicity

variable {n : ℕ}

section Trace

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism carries the matrix of a word to that of the images of its weights. -/
private theorem map_wordMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : R →+* S)
    (w : Canon.BraidWord n) (W : Bool → ι → ι → ι → ι → R) :
    (wordMatrix w W).map φ = wordMatrix w fun b u l u' l' => φ (W b u l u' l') := by
  induction w with
  | nil => simp [wordMatrix]
  | cons a w ih =>
    have h : (letterMatrix W a).map φ = letterMatrix (fun b u l u' l' => φ (W b u l u' l')) a := by
      ext s t
      simp only [letterMatrix, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp
    rw [wordMatrix, List.map_cons, List.prod_cons, Matrix.map_mul, h]
    exact congrArg _ ih

/-- The state sum of a braid word in the weights of colour `N`, with the first strand cut open at
the label `a`. -/
private def cutTrace (A : Rˣ) (N : ℕ) (w : Canon.BraidWord (n + 1)) (a : Fin N) : R :=
  ∑ h : Fin n → Fin N,
    wordMatrix w (fun pos (u l u' l' : Fin N) => colourWeight A (A ^ (N : ℤ)) pos u l u' l')
      (Fin.cons a h) (Fin.cons a h) * ∏ p, edgeWeight A (A ^ (N : ℤ)) (-1) (h p : ℕ)

/-- A ring homomorphism carries the cut state sum to that at the image of the variable. -/
private theorem map_cutTrace (φ : R →+* S) (A : Rˣ) (N : ℕ) (w : Canon.BraidWord (n + 1))
    (a : Fin N) : φ (cutTrace A N w a) = cutTrace (Units.map φ.toMonoidHom A) N w a := by
  simp only [cutTrace, map_sum, map_mul, map_prod, map_edgeWeight, map_zpow]
  refine sum_congr rfl fun h _ => congrArg (· * _) ?_
  have := congrFun₂ (map_wordMatrix φ w
    fun pos (u l u' l' : Fin N) => colourWeight A (A ^ (N : ℤ)) pos u l u' l')
    (Fin.cons a h) (Fin.cons a h)
  simpa only [Matrix.map_apply, map_colourWeight, map_zpow] using this

end Trace

section Generic

variable {K : Type*} [Field K] {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)

/-- The labels counted from the other end. -/
private def revLabels (N k : ℕ) : (Fin k → Fin N) ≃ (Fin k → Fin N) :=
  Equiv.arrowCongr (Equiv.refl _) Fin.revPerm

private theorem revLabels_apply {N k : ℕ} (s : Fin k → Fin N) (p : Fin k) :
    revLabels N k s p = (s p).rev := rfl

include hA

/-- In labels from the lowest weight the matrix of a letter in the braiding is that in the weights
of the colour, up to a scalar and the gauge. -/
private theorem letterMatrix_rev (N : ℕ) (a : Fin n × Bool) :
    ∃ c : Kˣ, ∀ s t : Fin (n + 1) → Fin N,
      (∏ p, gauge A N (s p)) * letterMatrix (n := n + 1) (irreducibleWeight A N) a
          (revLabels N _ s) (revLabels N _ t) =
        c * letterMatrix (n := n + 1)
          (fun pos (u l u' l' : Fin N) => colourWeight A (A ^ (N : ℤ)) pos u l u' l') a s t *
          ∏ p, gauge A N (t p) := by
  obtain ⟨i, pos⟩ := a
  refine ⟨A ^ ((if pos then 1 else -1 : ℤ) * ((N : ℤ) ^ 2 - 1)), fun s t => ?_⟩
  set x := Canon.BraidGroup.left (n := n + 1) i
  set y := Canon.BraidGroup.right (n := n + 1) i
  have hxy : x ≠ y := fun h => Nat.succ_ne_self (i : ℕ) (congrArg Fin.val h).symm
  have hsplit : ∀ r : Fin (n + 1) → Fin N, ∏ p, gauge A N (r p) =
      (∏ p ∈ univ \ {x, y}, gauge A N (r p)) * (gauge A N (r x) * gauge A N (r y)) := fun r => by
    rw [← prod_sdiff (subset_univ {x, y}), prod_pair hxy]
  simp only [letterMatrix, Matrix.of_apply, revLabels_apply, Fin.rev_inj]
  by_cases hst : ∀ p, p ≠ x → p ≠ y → t p = s p
  · rw [if_pos hst, if_pos hst, hsplit s, hsplit t]
    have hrest : ∏ p ∈ univ \ {x, y}, gauge A N (t p) = ∏ p ∈ univ \ {x, y}, gauge A N (s p) :=
      prod_congr rfl fun p hp => by
        simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hp
        rw [hst p hp.1 hp.2]
    rw [hrest]
    cases pos
    · have h := irreducibleWeight_rev hA N false (s x) (s y) (t y) (t x)
      simp only [Bool.false_eq_true, if_false] at h ⊢
      linear_combination (∏ p ∈ univ \ {x, y}, gauge A N (s p)) * h
    · have h := irreducibleWeight_rev hA N true (s y) (s x) (t x) (t y)
      simp only [if_true] at h ⊢
      linear_combination (∏ p ∈ univ \ {x, y}, gauge A N (s p)) * h
  · rw [if_neg hst, if_neg hst, mul_zero, mul_zero, zero_mul]

/-- In labels from the lowest weight the matrix of a word in the braiding is that in the weights of
the colour, up to a scalar and the gauge. -/
private theorem wordMatrix_rev (N : ℕ) (w : Canon.BraidWord (n + 1)) :
    ∃ c : Kˣ, ∀ s t : Fin (n + 1) → Fin N,
      (∏ p, gauge A N (s p)) * wordMatrix w (irreducibleWeight A N)
          (revLabels N _ s) (revLabels N _ t) =
        c * wordMatrix w
          (fun pos (u l u' l' : Fin N) => colourWeight A (A ^ (N : ℤ)) pos u l u' l') s t *
          ∏ p, gauge A N (t p) := by
  induction w with
  | nil =>
    refine ⟨1, fun s t => ?_⟩
    simp only [wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply,
      (revLabels N _).injective.eq_iff]
    split_ifs with h
    · rw [h]; simp
    · simp
  | cons a w ih =>
    obtain ⟨c, hc⟩ := letterMatrix_rev (n := n) hA N a
    obtain ⟨d, hd⟩ := ih
    refine ⟨c * d, fun s t => ?_⟩
    have hcons : ∀ W : Bool → Fin N → Fin N → Fin N → Fin N → K,
        wordMatrix (a :: w : Canon.BraidWord (n + 1)) W = letterMatrix (n := n + 1) W a *
          wordMatrix w W := fun W => by simp [wordMatrix]
    rw [hcons, hcons, Matrix.mul_apply, Matrix.mul_apply, ← (revLabels N (n + 1)).sum_comp,
      mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, hc, mul_assoc, hd, Units.val_mul]
    ring

/-- In a generic variable the cut state sum does not depend on the label. -/
private theorem cutTrace_eq (N : ℕ) (w : Canon.BraidWord (n + 1)) (a b : Fin N) :
    cutTrace A N w a = cutTrace A N w b := by
  obtain ⟨c, hc⟩ := wordMatrix_rev hA N w
  set M := WeightModule.irreducible A N
  set X := (wordMatrix w (irreducibleWeight A N)).transpose
  set ε : K := (((-1 : Kˣ) ^ (((N : ℤ) - 1) * -1) : Kˣ) : K)
  have hcut : ∀ a : Fin N, M.cutEntry A X a.rev = ε ^ n * c * cutTrace A N w a := fun a => by
    have hdiag : ∀ s : Fin (n + 1) → Fin N, X (revLabels N _ s) (revLabels N _ s) =
        c * wordMatrix w
          (fun pos (u l u' l' : Fin N) => colourWeight A (A ^ (N : ℤ)) pos u l u' l') s s :=
      fun s => by
      have h := hc s s
      rw [mul_comm] at h
      exact mul_right_cancel₀ (prod_ne_zero_iff.2 fun p _ => gauge_ne_zero hA _ _) h
    rw [WeightModule.cutEntry, cutTrace, mul_sum, ← (revLabels N n).sum_comp]
    refine sum_congr rfl fun h _ => ?_
    have hrev : (Fin.cons a.rev (revLabels N n h) : Fin (n + 1) → Fin N) =
        revLabels N (n + 1) (Fin.cons a h) := by
      funext p
      refine Fin.cases rfl (fun p => rfl) p
    have hwt : (((-A ^ 2) ^ (-(M.power A n).wt (revLabels N n h)) : Kˣ) : K) =
        ε ^ n * ∏ p, edgeWeight A (A ^ (N : ℤ)) (-1) (h p : ℕ) := by
      have hε : ε ^ n = ∏ _p : Fin n, ε := by simp
      rw [WeightModule.wt_power, ← sum_neg_distrib, ← prod_val_zpow, hε, ← prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      have hp := zpow_wt_rev (A := A) N (-1) (h p)
      rwa [neg_one_mul] at hp
    rw [hrev, hdiag, hwt]
    ring
  have h := WeightModule.cutEntry_irreducible (preservesWeight_transpose_wordMatrix A M w)
    (commute_transpose_wordMatrix (forall_pow_ne_one hA)
      (WeightModule.hasCommutatorRelation_irreducible A N) w) a.rev b.rev
  rw [hcut a, hcut b] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) c.ne_zero) h

end Generic

/-- The cut state sum at the root of unity does not depend on the label. -/
private theorem cutTrace_quarterRoot_eq (N : ℕ) (w : Canon.BraidWord (n + 1)) (a b : Fin N) :
    cutTrace (Canon.Kashaev.quarterRoot N) N w a =
      cutTrace (Canon.Kashaev.quarterRoot N) N w b := by
  have h : cutTrace Canon.laurentVariable N w a = cutTrace Canon.laurentVariable N w b := by
    refine intLaurentToRatFunc_injective ?_
    rw [map_cutTrace, map_cutTrace]
    exact (congrArg (cutTrace · N w a) map_laurentVariable).trans
      ((cutTrace_eq bracketUnit_zpow_inj N w a b).trans
        (congrArg (cutTrace · N w b) map_laurentVariable).symm)
  have e : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Canon.Kashaev.quarterRoot N)).toMonoidHom Canon.laurentVariable =
        Canon.Kashaev.quarterRoot N := Units.ext (by simp [Canon.laurentVariable])
  have h' := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Canon.Kashaev.quarterRoot N)) h
  rwa [map_cutTrace, map_cutTrace, e] at h'

/-- **A braid word closed up except for its first strand is a scalar.** For every `N ≥ 1` and every
word on at least one strand, the operator on `ℂ ^ N` from which both versions of Kashaev's
invariant are read is a multiple of the identity. -/
theorem exists_oneTangle_eq_smul_one {N : ℕ} (hN : 0 < N) (w : Canon.BraidWord (n + 1)) :
    ∃ c : ℂ, YangBaxter.oneTangle (_root_.Kashaev.rMatrix N) (_root_.Kashaev.rMatrix N)⁻¹
      (_root_.Kashaev.mu N) (n + 1) w = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [_root_.Kashaev.oneTangle_eq_openTrace]
  exact ⟨_, Canon.Kashaev.openTrace_eq_of_colourTrace w
    (cutTrace (Canon.Kashaev.quarterRoot N) N w ⟨0, hN⟩) fun a => cutTrace_quarterRoot_eq N w a _⟩

/-- **Kashaev's invariant agrees.** For every braid word on at least one strand and every `N`, the
invariants `Kashaev.invariant` and `Canon.BraidWord.kashaevInvariant` are the same number. -/
theorem invariant_eq_kashaevInvariant (w : Canon.BraidWord (n + 1)) (N : ℕ) :
    _root_.Kashaev.invariant N (n + 1) w = w.kashaevInvariant N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [_root_.Kashaev.invariant, Canon.BraidWord.kashaevInvariant]
  obtain ⟨c, hc⟩ := exists_oneTangle_eq_smul_one hN w
  rw [_root_.Kashaev.invariant, hc, Canon.BraidWord.kashaevInvariant, dif_pos hN,
    _root_.Kashaev.wordExponent_eq_exponentSum, mul_assoc, ← _root_.Kashaev.oneTangle_eq_openTrace,
    hc]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, mul_comm c,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne')]

end Published2.Links.Kashaev
