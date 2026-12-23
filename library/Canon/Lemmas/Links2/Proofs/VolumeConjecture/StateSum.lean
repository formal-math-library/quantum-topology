/-
The cut state sum of a braid word of the proofs, and the official Kashaev invariant.
-/
import Canon.Bridge.Proofs.KnotPolynomial.BraidWeights
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.StateSum

/-!
# The cut state sum at a root of unity and Kashaev's invariant

`VolumeConjecture.Expansion.stateSum N w` is the state sum, with the first strand cut open, of a
braid word `w` in the braiding operators of quantum `sl₂` at a root of unity. The official
`Kashaev.invariant N m w` is built from Kashaev's R-matrix. The two are complex conjugates of each
other for all braid words on at least one strand, whether their closures are knots or not, and all
`N ≥ 1`.

The operators of the two sums are conjugate: Kashaev's R-matrix is carried to the crossing weights
in a variable colour by a discrete Fourier transform (`Canon.Kashaev.openTrace_eq_of_colourTrace`),
and these weights are carried to the braiding operators by a gauge.

## Main statement

* `Published2.Links.VolumeConjecture.stateSum_eq_conj_invariant`
-/

noncomputable section

open scoped ComplexConjugate
open Finset LaurentPolynomial VolumeConjecture.Expansion
open Canon.MelvinMorton (colourWeight edgeWeight irreducibleWeight gauge gauge_ne_zero)
open Canon.Kashaev (rootWeight rootEdge quarterRoot)
open Canon.QHolonomicity (bracketUnit bracketUnit_zpow_inj)

namespace Published2.Links.VolumeConjecture

/-- The crossing weights in a variable colour, for strands of the colour `N`. -/
private abbrev crossing {R : Type*} [CommRing R] (A : Rˣ) (N : ℕ) (pos : Bool)
    (u l u' l' : Fin N) : R :=
  colourWeight A (A ^ (N : ℤ)) pos u l u' l'

section Gauge

variable {K : Type*} [Field K] {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) {N m : ℕ}

include hA

/-- The matrix of a letter in the braiding of an irreducible module, with the labels counted from
the other end, is that in a variable colour up to the framing factor and a gauge. -/
private theorem letterMatrix_irreducibleWeight_rev (x : Fin (m - 1) × Bool) (s t : Fin m → Fin N) :
    Canon.MelvinMorton.letterMatrix (irreducibleWeight A N) x
        (fun p => (s p).rev) (fun p => (t p).rev) * ∏ p, gauge A N (s p) =
      ((A ^ (letterSign x * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        Canon.MelvinMorton.letterMatrix (crossing A N) x s t *
        ∏ p, gauge A N (t p) := by
  obtain ⟨i, pos⟩ := x
  set l := Canon.BraidGroup.left i with hl
  set r := Canon.BraidGroup.right i with hr
  have hne : l ≠ r := Canon.BraidWord.left_ne_right i
  have hsplit : ∀ f : Fin m → K,
      ∏ p, f p = f l * (f r * ∏ p ∈ (univ.erase l).erase r, f p) := fun f => by
    rw [mul_prod_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ _⟩), mul_prod_erase _ _ (mem_univ _)]
  by_cases h : ∀ p, p ≠ l → p ≠ r → t p = s p
  swap
  · rw [Canon.MelvinMorton.letterMatrix, Matrix.of_apply, if_neg fun h' => h fun p h₁ h₂ =>
      Fin.rev_injective (h' p h₁ h₂), Canon.MelvinMorton.letterMatrix, Matrix.of_apply, if_neg h]
    ring
  have hrest : ∏ p ∈ (univ.erase l).erase r, gauge A N (s p) =
      ∏ p ∈ (univ.erase l).erase r, gauge A N (t p) :=
    prod_congr rfl fun p hp => by
      simp only [mem_erase] at hp
      rw [h p hp.2.1 hp.1]
  rw [Canon.MelvinMorton.letterMatrix, Matrix.of_apply, if_pos fun p h₁ h₂ =>
    congrArg Fin.rev (h p h₁ h₂), Canon.MelvinMorton.letterMatrix, Matrix.of_apply, if_pos h,
    hsplit fun p => gauge A N (s p), hsplit fun p => gauge A N (t p), hrest]
  set P := ∏ p ∈ (univ.erase l).erase r, gauge A N (t p)
  have key := fun u l u' l' => Canon.MelvinMorton.irreducibleWeight_rev hA N pos u l u' l'
  cases pos
  · have := key (s l) (s r) (t r) (t l)
    simp only [letterSign, cond_false, Bool.false_eq_true, if_false, ← hl, ← hr] at this ⊢
    linear_combination P * this
  · have := key (s r) (s l) (t l) (t r)
    simp only [letterSign, cond_true, if_true, ← hl, ← hr] at this ⊢
    linear_combination P * this

/-- The matrix of a word in the braiding of an irreducible module, with the labels counted from the
other end, is that in a variable colour up to the framing factor and a gauge. -/
private theorem wordMatrix_irreducibleWeight_rev (w : List (Fin (m - 1) × Bool)) (s t : Fin m → Fin N) :
    Canon.MelvinMorton.wordMatrix w (irreducibleWeight A N)
        (fun p => (s p).rev) (fun p => (t p).rev) * ∏ p, gauge A N (s p) =
      ((A ^ (ColoredJones.wordExponent w * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        Canon.MelvinMorton.wordMatrix w (crossing A N) s t *
        ∏ p, gauge A N (t p) := by
  induction w generalizing s with
  | nil =>
    simp only [Canon.MelvinMorton.wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply,
      ColoredJones.wordExponent, List.sum_nil, zero_mul, zpow_zero, Units.val_one, one_mul]
    by_cases h : s = t
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (funext fun p => Fin.rev_injective (congrFun h' p))]
      simp
  | cons x w ih =>
    have hexp : ColoredJones.wordExponent (x :: w) =
        letterSign x + ColoredJones.wordExponent w := by
      simp [ColoredJones.wordExponent, letterSign]
    simp only [Canon.MelvinMorton.wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply,
      hexp] at ih ⊢
    rw [sum_mul, mul_sum, sum_mul]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Fin.revPerm) _ _ fun q => ?_
    have h1 := letterMatrix_irreducibleWeight_rev hA x s fun p => (q p).rev
    have h2 := ih fun p => (q p).rev
    simp only [Fin.rev_rev] at h1 h2
    rw [show (Equiv.piCongrRight fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin N))) q =
      fun p => (q p).rev from rfl, add_mul, zpow_add, Units.val_mul, mul_right_comm, h1]
    linear_combination ((A ^ (letterSign x * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
      Canon.MelvinMorton.letterMatrix (crossing A N) x s (fun p => (q p).rev) * h2

/-- The diagonal entries of the two matrices agree up to the framing factor. -/
private theorem wordMatrix_irreducibleWeight_diag (w : List (Fin (m - 1) × Bool)) (s : Fin m → Fin N) :
    Canon.MelvinMorton.wordMatrix w (irreducibleWeight A N)
        (fun p => (s p).rev) (fun p => (s p).rev) =
      ((A ^ (ColoredJones.wordExponent w * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        Canon.MelvinMorton.wordMatrix w (crossing A N) s s :=
  mul_right_cancel₀ (prod_ne_zero_iff.2 fun _ _ => gauge_ne_zero hA _ _)
    (wordMatrix_irreducibleWeight_rev hA w s s)

end Gauge

variable {N m : ℕ}

/-- A ring map takes the matrix of a word to that at the image of the variable. -/
private theorem map_wordMatrix_crossing {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Rˣ)
    (w : List (Fin (m - 1) × Bool)) (s t : Fin m → Fin N) :
    φ (Canon.MelvinMorton.wordMatrix w (crossing A N) s t) =
      Canon.MelvinMorton.wordMatrix w (crossing (Units.map φ.toMonoidHom A) N) s t := by
  have h : ∀ x : Fin (m - 1) × Bool,
      φ.mapMatrix (Canon.MelvinMorton.letterMatrix (crossing A N) x) =
        Canon.MelvinMorton.letterMatrix (crossing (Units.map φ.toMonoidHom A) N) x := fun x => by
    ext s t
    simp only [Canon.MelvinMorton.letterMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, crossing, apply_ite φ, map_zero, Canon.MelvinMorton.map_colourWeight,
      map_zpow]
  have hw := map_list_prod φ.mapMatrix (w.map (Canon.MelvinMorton.letterMatrix (crossing A N)))
  rw [List.map_map, show φ.mapMatrix ∘ _ = _ from funext h] at hw
  exact congrFun (congrFun hw s) t

/-- The diagonal entries of the operator of a braid word, read in `A = T⁻¹`, are those of the matrix
of the word in a variable colour, up to the framing factor. -/
private theorem invert_braidMatrix_diag (w : List (Fin (m - 1) × Bool)) (a : Fin m → Fin N) :
    invert (ColoredJones.braidMatrix N m w a a) =
      T (ColoredJones.wordExponent w * ((N : ℤ) ^ 2 - 1)) *
        Canon.MelvinMorton.wordMatrix w (crossing Canon.laurentVariable N) a a := by
  refine Canon.QHolonomicity.intLaurentToRatFunc_injective ?_
  rw [← ColoredJones.toA_apply, ColoredJones.toA_braidMatrix_diag,
    wordMatrix_irreducibleWeight_diag bracketUnit_zpow_inj, map_mul, map_wordMatrix_crossing,
    Canon.QHolonomicity.intLaurentToRatFunc_T]
  exact congrArg (fun A => _ * Canon.MelvinMorton.wordMatrix w (crossing A N) a a)
    Canon.QHolonomicity.map_laurentVariable.symm

/-- Closing all strands but the first through a diagonal matrix is summing diagonal entries. -/
private theorem oneTangle_diagonal_apply {R : Type*} [CommRing R] {n : ℕ}
    (R₁ R₂ : Matrix (Fin N × Fin N) (Fin N × Fin N) R) (d : Fin N → R)
    (w : List (Fin (n + 1 - 1) × Bool)) (a : Fin N) :
    YangBaxter.oneTangle R₁ R₂ (Matrix.diagonal d) (n + 1) w a a =
      ∑ h : Fin n → Fin N, YangBaxter.wordMatrix R₁ R₂ (n + 1) w (Fin.cons a h) (Fin.cons a h) *
        ∏ p, d (h p) := by
  rw [YangBaxter.oneTangle, ← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type,
    sum_eq_single a]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_eq_single (Fin.cons a h : Fin (n + 1) → Fin N)]
    · rw [if_pos fun j hj => by
        obtain rfl : j = 0 := Fin.ext hj
        exact ⟨rfl, rfl⟩, Fin.prod_univ_succ]
      simp [Fin.consEquiv]
    · intro k _ hk
      split_ifs with hc
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
        have hj0 : j ≠ 0 := by
          rintro rfl
          exact hj (hc 0 rfl).2
        refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) ?_)
        exact (if_neg fun h0 => hj0 (Fin.ext h0)).trans (Matrix.diagonal_apply_ne _ hj)
      · rfl
    · simp
  · intro z _ hz
    refine sum_eq_zero fun h _ => sum_eq_zero fun k _ => if_neg fun hc => hz ?_
    simpa [Fin.consEquiv] using (hc 0 rfl).1
  · simp

/-- The state sum of a word in the root weights, cut at the first strand, is at every label the
value at `T = exp (-2π i / (4N))` of the normalised polynomial of the word. -/
theorem sum_wordMatrix_rootWeight [NeZero N] {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    (a : Fin N) :
    ∑ h : Fin n → Fin N, Canon.MelvinMorton.wordMatrix w (rootWeight N) (Fin.cons a h)
        (Fin.cons a h) * ∏ p, rootEdge N (h p) =
      eval₂ (Int.castRingHom ℂ) (quarterRoot N) (invert (ColoredJones.normalized N (n + 1) w)) := by
  have h := congrFun (congrFun
    (ColoredJones.oneTangle_eq_smul_one N (n + 1) NeZero.one_le n.succ_pos w) a) a
  rw [oneTangle_diagonal_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  have hvar : Units.map (eval₂ (Int.castRingHom ℂ) (quarterRoot N)).toMonoidHom
      Canon.laurentVariable = quarterRoot N :=
    Units.ext ((eval₂_T _ _ 1).trans (by rw [zpow_one]))
  have hT : ∀ z : ℤ, eval₂ (Int.castRingHom ℂ) (quarterRoot N) (T z) =
      ((quarterRoot N ^ z : ℂˣ) : ℂ) := fun z => eval₂_T _ _ z
  have hedge : ∀ y : Fin N, rootEdge N y =
      ((quarterRoot N ^ (2 * ((N : ℤ) - 1 - 2 * ((y : ℕ) : ℤ))) : ℂˣ) : ℂ) := fun y => by
    rw [rootEdge, edgeWeight, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  replace h := congrArg (fun P => eval₂ (Int.castRingHom ℂ) (quarterRoot N) (invert P)) h
  simp only [map_sum, map_mul, map_prod, invert_T, neg_neg, hT, ← hedge] at h
  simp only [show YangBaxter.wordMatrix (ColoredJones.rPlus N) (ColoredJones.rMinus N) (n + 1) w =
    ColoredJones.braidMatrix N (n + 1) w from rfl, invert_braidMatrix_diag, map_mul, hT,
    map_wordMatrix_crossing] at h
  rw [hvar, mul_comm ((N : ℤ) ^ 2 - 1)] at h
  simp only [mul_assoc, ← mul_sum] at h
  exact mul_left_cancel₀ (Units.ne_zero _) h

/-- **The state sum is Kashaev's invariant.** For every braid word on at least one strand and every
`N ≥ 1` the cut state sum of the proofs is the complex conjugate of the official Kashaev invariant
of the word. -/
theorem stateSum_eq_conj_invariant (hN : N ≠ 0) {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool)) :
    stateSum N w = conj (Kashaev.invariant N (n + 1) w) := by
  have : NeZero N := ⟨hN⟩
  have hs : -Canon.Kashaev.root N ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hinv : Kashaev.invariant N (n + 1) w =
      eval₂ (Int.castRingHom ℂ) (quarterRoot N) (invert (ColoredJones.normalized N (n + 1) w)) := by
    rw [Kashaev.invariant, Kashaev.oneTangle_eq_openTrace,
      Canon.Kashaev.openTrace_eq_of_colourTrace w _ (sum_wordMatrix_rootWeight w),
      Kashaev.wordExponent_eq_exponentSum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, zpow_neg, show Kashaev.s N = Canon.Kashaev.root N from rfl]
    field_simp
  rw [hinv, ← eval₂_normalized_eq_stateSum, ← ColoredJones.eval₂_conj, eval₂_invert]
  congr 2
  refine Units.ext ?_
  rw [Units.val_inv_eq_inv_val, Units.coe_map, quarterUnit, quarterRoot, Units.val_mk0,
    Units.val_mk0, MonoidHom.coe_coe, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  field_simp
  norm_num

end Published2.Links.VolumeConjecture
