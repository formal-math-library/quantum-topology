/-
The trefoil tells the two ways to read the quantum degree of foam homology apart.
-/
import Canon.Lemmas.FurtherTheory.ColouredUnknot.Values
import Canon.Lemmas.FurtherTheory.FoamComparison.ReidemeisterOne
import Canon.Lemmas.FurtherTheory.FoamComparison.SkeinRelation

/-!
# Foam homology and the trefoil

The dual foam homology of a diagram in the degrees `i`, `j` is its coloured homology for the foams
to `q^{-j}` times the identity web.  With `q^j` instead, the Euler characteristic of every diagram
would be symmetric up to a sign and a shift.  By the skein relation that of the trefoil is
`q^{2n} (q^2 + q^{-2} - q^{2n})` times that of the unknot, which is not symmetric.

* `FurtherTheory.FoamComparison.exists_trefoilPolynomial`: **the trefoil**.
* `FurtherTheory.FoamComparison.not_forall_dualFoamHomology_neg_equiv`: **the degrees cannot be read
  the other way**.
-/

open CategoryTheory CategoryTheory.Bicategory KacMoody FoamCat LaurentPolynomial Diagram.Layered

noncomputable section

namespace FurtherTheory.FoamComparison

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- The unknot of colour `1`. -/
def thinUnknot (hn : 2 ≤ n) : LinkDiagram n :=
  ⟨[([], Piece.cup (thinStrand hn), []), ([], Piece.cap (thinStrand hn).reverse, [])],
    rfl, rfl, rfl⟩

/-- The closure of one crossing is the unknot with a curl. -/
theorem colouredEulerChar_braidClosure_singleton (hn : 2 ≤ n) (b : Bool) (j : ℤ) :
    colouredEulerChar k (braidClosure hn [b]) j = colouredEulerChar k (thinUnknot hn) j := by
  have h : (braidClosure hn [b]).1 = [([], Piece.cup (thinStrand hn), [])] ++
      (curl (thinStrand hn) b).map (Layer.whisker [] [(thinStrand hn).reverse]) ++
        [([], Piece.cap (thinStrand hn).reverse, [])] := rfl
  refine colouredEulerChar_congr (fun i j => nonempty_colouredKRHomology_curl hn
    (D := thinUnknot hn) (fun l hl => ?_) rfl rfl h i j) j
  replace hl : l ∈ [([], Piece.cup (thinStrand hn), []),
    (([], Piece.cap (thinStrand hn).reverse, []) : LinkLayer n)] := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> trivial

open ColouredUnknot ColouredKR in
/-- The lowest class of the unknot. -/
theorem colouredEulerChar_thinUnknot (k : Type) [Field k] [CharZero k] (hn : 2 ≤ n) :
    colouredEulerChar k (thinUnknot hn) (1 - n) = 1 := by
  let p : Fin 2 → Point (thinUnknot hn) :=
    fun b => ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, b⟩
  have hP : ∀ x, x = p 0 ∨ x = p 1 := by
    rintro ⟨i, l⟩
    fin_cases i
    · exact l.elim0
    · obtain rfl | rfl := (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) l
      · exact .inl rfl
      · exact .inr rfl
    · exact l.elim0
  have hcol : ∀ x, pointColour (thinUnknot hn) x = 1 := fun x => by
    rcases hP x with rfl | rfl <;> rfl
  have hne : p 0 ≠ p 1 := fun e =>
    absurd (congrArg (fun x : Point (thinUnknot hn) => (x.2 : ℕ)) e) (by simp [p])
  obtain ⟨h₀, h₁⟩ := homology_circle (p 0) (p 1) hne hP hcol
    (fun f : Fin 2 => (factors k (thinUnknot hn) (crossingDifferential k n))[(f : ℕ)])
    rfl rfl (isTotalComplex_factors (thinUnknot hn) _ fun a b positive t t' h =>
      ((isCrossingDifferential_crossingDifferential k n a b positive).1 t t' h).1)
  have H₀ : ∀ i j, Subsingleton (colouredKRHomology k (thinUnknot hn) 0 i j) := fun i j =>
    h₀ 0 i j (.inl (by decide))
  have H₁ : ∀ i j, i ≠ 0 → Subsingleton (colouredKRHomology k (thinUnknot hn) 1 i j) :=
    fun i j hi => h₀ 1 i j (.inr hi)
  have e : Nonempty (colouredKRHomology k (thinUnknot hn) 1 0 (1 - n) ≃ₗ[k]
    ↥(criticalPiece k 1 n (1 - n + ((1 : ℕ) : ℤ) * (n - (1 : ℕ))))) := h₁ (1 - n)
  refine (finsum_eq_single _ 0 fun i hi => ?_).trans ?_
  · have := H₀ i (1 - n)
    have := H₁ i (1 - n) hi
    have h : Module.finrank k (colouredKRHomology k (thinUnknot hn) 0 i (1 - n) ×
      colouredKRHomology k (thinUnknot hn) 1 i (1 - n)) = 0 := Module.finrank_zero_of_subsingleton
    exact mul_eq_zero_of_right _ (congrArg Nat.cast h)
  · have := H₀ 0 (1 - n)
    have : Unique (colouredKRHomology k (thinUnknot hn) 0 0 (1 - n)) := uniqueOfSubsingleton 0
    have h : Module.finrank k (colouredKRHomology k (thinUnknot hn) 0 0 (1 - n) ×
        colouredKRHomology k (thinUnknot hn) 1 0 (1 - n)) = 1 := by
      rw [LinearEquiv.uniqueProd.finrank_eq, e.some.finrank_eq,
        show (1 - n + ((1 : ℕ) : ℤ) * (n - (1 : ℕ)) : ℤ) = 0 by push_cast; ring,
        finrank_criticalPiece_zero (by omega)]
    exact (one_mul _).trans (congrArg Nat.cast h)

/-- **The Euler characteristic of the trefoil** in terms of that of the unknot. -/
theorem exists_trefoilPolynomial (k : Type) [Field k] [CharZero k] (hn : 2 ≤ n) :
    ∃ U : LaurentPolynomial ℤ, U ≠ 0 ∧
      (∀ j, colouredEulerChar k (braidClosure hn [false]) j = U.coeff j) ∧
      ∀ j, colouredEulerChar k (braidClosure hn [false, false, false]) j =
        (T (2 * n) * (T 2 + T (-2) - T (2 * n)) * U).coeff j := by
  obtain ⟨E, hE, hs, hr⟩ := exists_closurePolynomial k hn
  have h1 : E [true] = E [false] := LaurentPolynomial.ext fun j => by
    rw [← hE, ← hE, colouredEulerChar_braidClosure_singleton,
      colouredEulerChar_braidClosure_singleton]
  refine ⟨E [false], fun h => ?_, hE _, fun j =>
    (hE _ j).trans (congrArg (fun P : LaurentPolynomial ℤ => P.coeff j) ?_)⟩
  · have h0 := colouredEulerChar_thinUnknot k hn
    rw [← colouredEulerChar_braidClosure_singleton hn false, hE, h] at h0
    exact zero_ne_one h0
  · have s1 := hs [] []
    have s2 := hs [false] []
    have s3 := hs [false, false] []
    have r2 := hr [] false []
    have r3 := hr [false] false []
    simp only [List.nil_append, List.cons_append, Bool.not_false] at s1 s2 s3 r2 r3
    rw [h1] at s1
    rw [r2] at s2
    rw [r3] at s3
    have hT : T (-(n : ℤ)) * T n = (1 : LaurentPolynomial ℤ) := by
      rw [← T_add, neg_add_cancel, T_zero]
    have hT1 : T (-1) * T 1 = (1 : LaurentPolynomial ℤ) := by
      rw [← T_add, neg_add_cancel, T_zero]
    rw [two_mul, T_add, show (2 : ℤ) = 1 + 1 from rfl, neg_add, T_add, T_add]
    generalize E [false, false, false] = X at *
    generalize E [false, false] = Y at *
    generalize E [false] = U at *
    generalize E [] = O at *
    generalize (T (n : ℤ) : LaurentPolynomial ℤ) = b at *
    generalize (T (-(n : ℤ)) : LaurentPolynomial ℤ) = b' at *
    generalize (T (1 : ℤ) : LaurentPolynomial ℤ) = a at *
    generalize (T (-1 : ℤ) : LaurentPolynomial ℤ) = a' at *
    have hX : X = b * (b * U + (a' - a) * Y) := by linear_combination b * s3 - X * hT
    have hY : (a' - a) * Y = b * (b * (b' - b) * U + (a' - a) ^ 2 * U) := by
      linear_combination (a' - a) * b * s2 - b ^ 2 * s1 - (a' - a) * Y * hT
    rw [hX, hY]
    linear_combination (b ^ 2 * U) * hT - 2 * b ^ 2 * U * hT1

/-- If the dual foam homology were the coloured homology in the opposite quantum degree, the Euler
characteristic would be symmetric. -/
theorem exists_colouredEulerChar_reflect (hn : 2 ≤ n) {D : LinkDiagram n}
    (hD : ∀ l ∈ D.1, IsForwardLayer l) {s₀ : ℕ} {a b : ℤ}
    (h : ∀ s, s₀ ≤ s → ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n))
      (hΦ : IsFoamation n Φ) (i j : ℤ), Nonempty (dualFoamHomology (foamComplex hΦ D) i (-j) ≃ₗ[k]
        colouredKRHomology k D 0 (i - a) (j - b) × colouredKRHomology k D 1 (i - a) (j - b))) :
    ∃ (e : ℤˣ) (r : ℤ), ∀ j, colouredEulerChar k D j = e * colouredEulerChar k D (r - j) := by
  obtain ⟨s₁, h₁⟩ := exists_dualFoamHomology_equiv_of_forward (k := k) hn D hD
  have hΦ := (respectsRelations : RespectsRelations k n (2 * max s₀ s₁)).isFoamation
  refine ⟨(-a).negOnePow * (diagramConstants n D.1).1.negOnePow, (diagramConstants n D.1).2.1 - b,
    fun j => ?_⟩
  have e₀ := eulerChar_shift (-a)
    (X := fun i => dualFoamHomology (foamComplex hΦ D) i (-(j + b)))
    (Y := fun i => ModuleCat.of k (colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j))
    fun i => by
      have g := h _ (le_max_left _ _) _ hΦ i (j + b)
      rwa [add_sub_cancel_right, sub_eq_add_neg] at g
  have e₁ := eulerChar_shift (diagramConstants n D.1).1
    (X := fun i => dualFoamHomology (foamComplex hΦ D) i (-(j + b)))
    (Y := fun i => ModuleCat.of k
      (colouredKRHomology k D 0 i ((diagramConstants n D.1).2.1 - b - j) ×
        colouredKRHomology k D 1 i ((diagramConstants n D.1).2.1 - b - j)))
    fun i => by
      have g := h₁ _ (le_max_right _ _) _ hΦ i (-(j + b))
      rwa [show -(j + b) + (diagramConstants n D.1).2.1 = (diagramConstants n D.1).2.1 - b - j by
        ring] at g
  have hu : ((diagramConstants n D.1).1.negOnePow : ℤ) * (diagramConstants n D.1).1.negOnePow =
      1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine e₀.trans ?_
  refine (congrArg (((-a).negOnePow : ℤ) * ·) ?_).trans (mul_assoc _ _ _).symm
  exact (one_mul _).symm.trans ((congrArg (· * _) hu.symm).trans ((mul_assoc _ _ _).trans
    (congrArg _ e₁.symm)))

/-- **The trefoil is chiral for foam homology.**  If the quantum degree `j` is read as the shift
`q^j` of the identity web, and not as `q^{-j}` as in
`FoamCat.dualFoamHomology_equiv_colouredKRHomology`, then for some diagram no shifts of the two
gradings make its dual foam homology its coloured homology. -/
theorem not_forall_dualFoamHomology_neg_equiv (hn : 2 ≤ n) :
    ¬ ∀ D : LinkDiagram n, ∃ (s₀ : ℕ) (a b : ℤ), ∀ s, s₀ ≤ s →
      ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ)
        (i j : ℤ), Nonempty (dualFoamHomology (foamComplex hΦ D) i (-j) ≃ₗ[k]
          colouredKRHomology k D 0 (i - a) (j - b) × colouredKRHomology k D 1 (i - a) (j - b)) := by
  intro h
  obtain ⟨U, hU, h₁, h₂⟩ := exists_trefoilPolynomial k hn
  have hrefl : ∀ (o : List Bool) (P : LaurentPolynomial ℤ),
      (∀ j, colouredEulerChar k (braidClosure hn o) j = P.coeff j) →
      ∃ (e : ℤˣ) (r : ℤ), P = C (e : ℤ) * T r * invert P := fun o P hP => by
    obtain ⟨s₀, a, b, h⟩ := h (braidClosure hn o)
    obtain ⟨e, r, he⟩ := exists_colouredEulerChar_reflect hn (isForwardLayer_braidClosure hn o) h
    refine ⟨e, r, LaurentPolynomial.ext fun j => ?_⟩
    rw [coeff_C_mul_T_mul, invert_apply, ← hP, ← hP, he, neg_add, neg_neg, sub_eq_add_neg]
  obtain ⟨e₁, r₁, hr₁⟩ := hrefl _ _ h₁
  obtain ⟨e₂, r₂, hr₂⟩ := hrefl _ _ h₂
  have hU' : invert U ≠ 0 := by simpa using hU
  let K : LaurentPolynomial ℤ := T 2 + T (-2) - T (2 * n)
  have hK : K = C ((e₁ * e₂ : ℤˣ) : ℤ) * T (r₂ - r₁ - 4 * n) * invert K := by
    refine mul_right_cancel₀ hU' ?_
    have ha : T (-r₁) * T r₁ = (1 : LaurentPolynomial ℤ) := by
      rw [← T_add, neg_add_cancel, T_zero]
    have hb : T (-(2 * n : ℤ)) * T (2 * n) = (1 : LaurentPolynomial ℤ) := by
      rw [← T_add, neg_add_cancel, T_zero]
    have he : C (e₁ : ℤ) * C (e₁ : ℤ) = (1 : LaurentPolynomial ℤ) := by
      rw [← map_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, map_one]
    rw [map_mul, map_mul, invert_T] at hr₂
    rw [show r₂ - r₁ - 4 * n = r₂ + -r₁ + -(2 * n : ℤ) + -(2 * n : ℤ) by ring, T_add, T_add, T_add,
      Units.val_mul, map_mul]
    linear_combination (C (e₁ : ℤ) * T (-r₁) * T (-(2 * n : ℤ))) * hr₂ -
      (C (e₁ : ℤ) * T (-r₁) * K * U) * hb - (C (e₁ : ℤ) * T (-r₁) * K) * hr₁ -
      (K * invert U * T (-r₁) * T r₁) * he - K * invert U * ha
  have hc : ∀ j, K.coeff j = (e₁ * e₂ : ℤˣ) * K.coeff (r₂ - r₁ - 4 * n - j) := fun j => by
    have h := congrArg (fun P : LaurentPolynomial ℤ => P.coeff j) hK
    rwa [coeff_C_mul_T_mul, invert_apply, neg_add, neg_neg, ← sub_eq_add_neg] at h
  have hco : ∀ j, K.coeff j = (if 2 = j then 1 else 0) + (if -2 = j then 1 else 0) -
      if 2 * (n : ℤ) = j then 1 else 0 := fun j => by simp [K]
  have hm : ∀ x, K.coeff x = -1 → x = 2 * n := fun x hx => by
    rw [hco] at hx
    split_ifs at hx <;> omega
  have k₁ : K.coeff 2 = 1 := by
    rw [hco, if_pos rfl, if_neg (by omega), if_neg (by omega), add_zero, sub_zero]
  have k₂ : K.coeff (-2) = 1 := by
    rw [hco, if_neg (by omega), if_pos rfl, if_neg (by omega), zero_add, sub_zero]
  have k₃ : K.coeff (2 * n) = -1 := by
    rw [hco, if_neg (by omega), if_neg (by omega), if_pos rfl, zero_add, zero_sub]
  rcases Int.units_eq_one_or (e₁ * e₂) with he | he <;>
    simp only [he, Units.val_neg, Units.val_one, one_mul, neg_mul] at hc
  · have h₃ := hm _ ((hc (2 * n)).symm.trans k₃)
    have h₄ := (hc 2).symm.trans k₁
    rw [hco, if_neg (by omega), if_neg (by omega)] at h₄
    split_ifs at h₄ <;> omega
  · have h₃ := hm _ (neg_eq_iff_eq_neg.1 ((hc 2).symm.trans k₁))
    have h₄ := hm _ (neg_eq_iff_eq_neg.1 ((hc (-2)).symm.trans k₂))
    omega

end FurtherTheory.FoamComparison
