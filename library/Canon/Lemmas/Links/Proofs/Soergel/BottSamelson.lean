import Canon.Lemmas.SharedLemmasB.Proofs.RouquierCartan
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylBimodule

/-!
# The Bott–Samelson bimodules of the symmetric group, as pairs of elements

The Bott–Samelson bimodule `Soergel.cartanBottSamelson` of a word in the simple reflections of a
Coxeter group is a tensor product of graded bimodules, one for each letter. If the simple
reflections exchange neighbouring variables, the bimodule of a letter is free with two generators
on the right, so its tensor product with another bimodule consists of pairs of elements of the
latter. This is how `GlFoam.Vinyl.bottSamelson` makes the bimodule of a word, over the rational
numbers and without a grading.

## Main results

* `Published.Links.BottSamelson.isomorphic_bottSamelson`: the two bimodules of a word are
  isomorphic.
* `Published.Links.BottSamelson.isomorphic_bottSamelson_zero`: the same without any variables.
-/

noncomputable section

open GlFoam.Vinyl MvPolynomial Soergel Soergel.BimoduleComplex SoergelDC1A2

namespace Published.Links.BottSamelson

/-- A graded bimodule `X` and a bimodule `M` over the rational polynomials in `n` variables are
isomorphic, apart from the grading, when there is a linear bijection under which the left and the
right multiplications by the variables correspond. -/
def Isomorphic {n : ℕ} (X : BimoduleComplex ℚ n) (M : Bimodule n) : Prop :=
  ∃ e : X.carrier ≃ₗ[ℚ] M,
    (∀ p x, e (X.xl p x) = (MvPolynomial.X (.inl p) : Sides n) • e x) ∧
      ∀ p x, e (X.xr p x) = (MvPolynomial.X (.inr p) : Sides n) • e x

/-- The polynomials as a graded bimodule and as a bimodule. -/
theorem isomorphic_regular (n : ℕ) : Isomorphic (Soergel.regular ℚ n) (GlFoam.Vinyl.regular n) := by
  refine ⟨(toPolynomial (k := n)).symm.toLinearEquiv fun c f => map_rat_smul _ c f,
    fun p f => toPolynomial.injective ?_, fun p f => toPolynomial.injective ?_⟩ <;>
  · rw [toPolynomial_smul, fold, rename_X]
    rfl

/-- The tensor product with the bimodule of a letter consists of pairs of elements. -/
theorem isomorphic_thick {n : ℕ} (i : Fin (n - 1)) {X : BimoduleComplex ℚ n} {M : Bimodule n}
    (h : Isomorphic X M) :
    Isomorphic ((soergel ℚ n i).tensor X) (thick (lo n i) (hi n i) M) := by
  obtain ⟨e, hl, hr⟩ := h
  have hne := SharedLemmasB.RouquierCartan.lo_ne_hi i
  let f : (Bfun (lo n i) (hi n i) X).carrier ≃+ thick (lo n i) (hi n i) M :=
    (e.prodCongr e).toAddEquiv
  have h0 (u) : thick.fst (f u) = e (Bfun.fst u) := rfl
  have h1 (u) : thick.snd (f u) = e (Bfun.snd u) := rfl
  have hfl (p : Fin n) (u) : f ((Bfun (lo n i) (hi n i) X).xl p u) =
      (MvPolynomial.X (.inl p) : Sides n) • f u := by
    by_cases hi : p = lo n i
    · subst hi
      rw [thick.variable_left_self]
      apply thick.ext
      · simp [h0, h1, Bfun.fst_xl, eps_left hne, hl, prodLeft, mul_smul]
        abel
      · simp [h0, h1, Bfun.snd_xl, eps_left hne, hl, sumLeft, add_smul]
        abel
    by_cases hj : p = Soergel.hi n i
    · subst hj
      rw [thick.variable_left_other hne]
      apply thick.ext
      · simp [h0, h1, Bfun.fst_xl, eps_right hne, hl, prodLeft, mul_smul, sumLeft, add_smul]
        abel
      · simp [h0, h1, Bfun.snd_xl, eps_right hne]
    · rw [thick.variable_left_of_ne hi hj]
      apply thick.ext
      · simp [h0, h1, Bfun.fst_xl, eps_of_ne hi hj, hl]
      · simp [h0, h1, Bfun.snd_xl, eps_of_ne hi hj, hl]
  have hfr (p : Fin n) (u) : f ((Bfun (lo n i) (hi n i) X).xr p u) =
      (MvPolynomial.X (.inr p) : Sides n) • f u := by
    rw [thick.variable_right]
    exact thick.ext (hr p _) (hr p _)
  have hs (p : Fin n) (x) : (soergelTensorEquiv i X).symm (((soergel ℚ n i).tensor X).xr p x) =
      (Bfun (lo n i) (hi n i) X).xr p ((soergelTensorEquiv i X).symm x) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (congrArg _ ((soergelTensorEquiv i X).apply_symm_apply x).symm).trans
      ((soergelTensorEquiv_isBimodHom i X).xr p _).symm
  exact ⟨(soergelTensorEquiv i X).symm.trans (f.toLinearEquiv fun c x => map_rat_smul _ c x),
    fun p x => (congrArg f (soergelTensorEquiv_symm_xl i X p x)).trans (hfl p _),
    fun p x => (congrArg f (hs p x)).trans (hfr p _)⟩

/-- For the permutation representation of the symmetric group the bimodule of a simple reflection is
the one of the exchange of two neighbouring variables. -/
theorem reflectionBimodule_eq {n : ℕ} (i : Fin n) :
    reflectionBimodule ℚ (dcRealization ℚ n) i = soergel ℚ (n + 1) i := by
  have h := SharedLemmasB.RouquierCartan.rootReflection_eq (n := n + 1) (P := dcRealization ℚ n)
    (fun _ => rfl) (fun _ _ => rfl) i
  unfold reflectionBimodule
  congr 1

/-- The word of simple reflections in a list of numbers: a number `a` stands for the exchange of the
letters `a` and `a + 1` out of `0, …, n`, and numbers beyond these are left out. -/
def word (n : ℕ) (w : List ℕ) : List (Fin n) :=
  w.filterMap fun a => if h : a < n then some ⟨a, h⟩ else none

/-- **`GlFoam.Vinyl.bottSamelson` agrees with `Soergel.cartanBottSamelson`.** For every list of
numbers, the first bimodule is isomorphic to the Bott–Samelson bimodule of the simple reflections in
the list, for the permutation representation of the symmetric group over the rational numbers. -/
theorem isomorphic_bottSamelson (n : ℕ) (w : List ℕ) :
    Isomorphic (cartanBottSamelson ℚ (dcRealization ℚ n) (word n w)) (bottSamelson (n + 1) w) := by
  induction w with
  | nil => exact isomorphic_regular _
  | cons a w ih =>
    by_cases h : a < n
    · have hw : word n (a :: w) = ⟨a, h⟩ :: word n w := by simp [word, h]
      rw [hw, bottSamelson_cons (by omega)]
      change Isomorphic ((reflectionBimodule ℚ (dcRealization ℚ n) ⟨a, h⟩).tensor _) _
      rw [reflectionBimodule_eq]
      exact isomorphic_thick (n := n + 1) ⟨a, h⟩ ih
    · have hw : word n (a :: w) = word n w := by simp [word, h]
      rwa [hw, bottSamelson_cons_of_le (by omega)]

/-- Without any variables there are no letters, and both bimodules are the rational numbers. -/
theorem isomorphic_bottSamelson_zero {B : Type*} {W : CoxeterMatrix B}
    (P : W.Realization ℚ (Fin 0 → ℚ)) (w : List ℕ) :
    Isomorphic (cartanBottSamelson ℚ P []) (bottSamelson 0 w) := by
  induction w with
  | nil => exact isomorphic_regular _
  | cons a w ih => rwa [bottSamelson_cons_of_le (by omega)]

end Published.Links.BottSamelson
