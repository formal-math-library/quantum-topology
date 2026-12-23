/-
Composites of labelled moves and their coefficients at one label.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.HookCoefficients

/-!
# Composites of labelled moves

A move of the last family gives, with labels in any cyclic group, an identity
`F T + u • F' = D H + H E'` for the counts `F`, `F'` into the two families, the map `T` of the move
and the label `u` of the product of the corners.  Such identities compose, with the labels
multiplied.  When the maps of the moves have label zero, the coefficients at one label of a product
with them are convolutions below `N`, and such identities of convolutions compose as well.

## Main results

* `KnotFloer.SurgeryFormula.moveNull_comp`: composites of moves.
* `KnotFloer.SurgeryFormula.convolve_null_comp`: composites of identities of convolutions.
-/

noncomputable section

open FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

variable {N m : ℕ} {X Y Y' Y'' : Type*} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Y'']

/-- **Moves compose.**  The homotopy of the composite is the first followed by the second map and
the second moved by the label of the first product. -/
theorem moveNull_comp {D : Matrix X X (TwistedRing N m)} {E' : Matrix Y' Y' (TwistedRing N m)}
    {E'' : Matrix Y'' Y'' (TwistedRing N m)} {F : Matrix X Y (TwistedRing N m)}
    {F' : Matrix X Y' (TwistedRing N m)} {F'' : Matrix X Y'' (TwistedRing N m)}
    {T : Matrix Y Y' (TwistedRing N m)} {T' : Matrix Y' Y'' (TwistedRing N m)}
    {H : Matrix X Y' (TwistedRing N m)} {H' : Matrix X Y'' (TwistedRing N m)}
    {u u' : TwistedRing N m} (h : F * T + u • F' = D * H + H * E')
    (h' : F' * T' + u' • F'' = D * H' + H' * E'') (hT' : E' * T' = T' * E'') :
    F * (T * T') + (u * u') • F'' = D * (H * T' + u • H') + (H * T' + u • H') * E'' := by
  have e : F * (T * T') + u • (F' * T') = D * (H * T') + H * T' * E'' := by
    rw [← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.add_mul, h, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc H, hT', ← Matrix.mul_assoc H]
  have e' : u • (F' * T') + (u * u') • F'' = u • (D * H') + u • (H' * E'') := by
    rw [← smul_smul, ← smul_add, h', smul_add]
  refine Matrix.ext fun x y => ?_
  have a := congrFun (congrFun e x) y
  have a' := congrFun (congrFun e' x) y
  have h2 : (2 : TwistedRing N m) = 0 := by rw [← one_add_one_eq_two, ZModModule.add_self]
  simp only [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul] at a a' ⊢
  linear_combination (norm := (ring_nf; simp [h2])) a + a'

omit [Fintype X] [Fintype Y'] in
/-- A product with counts of label zero at one label. -/
theorem convolve_twistedCoeff_right (M : Matrix X Y (TwistedRing N m))
    {M' : Matrix Y Y' (TwistedRing N m)} (hM' : IsUntwisted M') (ℓ : ZMod m) (x : X) (z : Y')
    {n : ℤ} (hn : n < N) :
    convolve (fun x y n => twistedCoeff N n ℓ (M x y)) (coefficientsAt M') x z n =
      twistedCoeff N n ℓ ((M * M') x z) := by
  simp only [convolve, finsum_eq_sum_of_fintype, coefficientsAt, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [twistedCoeff_mul_homogeneous _ (hM' y z) hn, sub_zero]

omit [Fintype X] [Fintype Y'] in
/-- A product of counts of label zero at one label. -/
theorem convolve_twistedCoeff_left {M : Matrix X Y (TwistedRing N m)} (hM : IsUntwisted M)
    (M' : Matrix Y Y' (TwistedRing N m)) (ℓ : ZMod m) (x : X) (z : Y')
    {n : ℤ} (hn : n < N) :
    convolve (coefficientsAt M) (fun y z n => twistedCoeff N n ℓ (M' y z)) x z n =
      twistedCoeff N n ℓ ((M * M') x z) := by
  simp only [convolve, finsum_eq_sum_of_fintype, coefficientsAt, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm (M x y), twistedCoeff_mul_homogeneous _ (hM x y) hn, sub_zero]
  refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k _
    omega
  · intro k _
    omega
  · intro k _
    rw [sub_sub_cancel, mul_comm]

/-- The coefficients of counts moved by a label. -/
theorem twistedCoeff_single_mul (r : TwistedRing N m) (a ℓ : ZMod m) (n : ℤ) :
    twistedCoeff N n ℓ (AddMonoidAlgebra.single a 1 * r) = twistedCoeff N n (ℓ - a) r := by
  rw [mul_comm, twistedCoeff_apply, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (ℓ - a)
    fun l _ => (eq_sub_iff_add_eq).symm, mul_one, twistedCoeff_apply]

omit [Fintype X] [Fintype Y'] in
/-- Composites of counts of label zero have label zero. -/
theorem isUntwisted_mul {M : Matrix X Y (TwistedRing N m)} {M' : Matrix Y Y' (TwistedRing N m)}
    (hM : IsUntwisted M) (hM' : IsUntwisted M') : IsUntwisted (M * M') := by
  intro x z ℓ hℓ
  rw [Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  have key : ∀ r : TwistedRing N m, (∀ l, l ≠ 0 → r.coeff l = 0) →
      r = AddMonoidAlgebra.single 0 (r.coeff 0) := fun r hr =>
    AddMonoidAlgebra.coeff_injective (Finsupp.ext fun l => by
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · rw [hr l hl, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hl])
  rw [key _ (hM x y), key _ (hM' y z), AddMonoidAlgebra.single_mul_single, add_zero,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hℓ]

section Convolve

variable {R A B C E : Type*} [CommRing R]

/-- Convolutions read the coefficients from zero on, so they are associative. -/
theorem convolve_assoc_of_fintype [Finite B] [Finite C] [Finite E] (a : A → B → ℤ → R)
    (b : B → C → ℤ → R) (e : C → E → ℤ → R) (x : A) (z : E) (n : ℤ) :
    convolve (convolve a b) e x z n = convolve a (convolve b e) x z n := by
  set a' : A → B → ℤ → R := fun x y n => if n < 0 then 0 else a x y n with ha'
  set b' : B → C → ℤ → R := fun x y n => if n < 0 then 0 else b x y n with hb'
  set e' : C → E → ℤ → R := fun x y n => if n < 0 then 0 else e x y n with he'
  have h0 : ∀ x y k, 0 ≤ k → a x y k = a' x y k := fun x y k hk => (if_neg hk.not_gt).symm
  have h1 : ∀ x y k, 0 ≤ k → b x y k = b' x y k := fun x y k hk => (if_neg hk.not_gt).symm
  have h2 : ∀ x y k, 0 ≤ k → e x y k = e' x y k := fun x y k hk => (if_neg hk.not_gt).symm
  have hab : convolve a b = convolve a' b' := funext₃ fun x y k =>
    convolve_congr_of_nonneg (fun x y i hi _ => h0 x y i hi) (fun x y i hi _ => h1 x y i hi) x y
  have hbe : convolve b e = convolve b' e' := funext₃ fun x y k =>
    convolve_congr_of_nonneg (fun x y i hi _ => h1 x y i hi) (fun x y i hi _ => h2 x y i hi) x y
  rw [hab, hbe, convolve_congr_of_nonneg (fun x y i _ _ => rfl) (fun x y i hi _ => h2 x y i hi) x z,
    convolve_congr_of_nonneg (fun x y i hi _ => h0 x y i hi) (fun x y i _ _ => rfl) x z,
    convolve_assoc (fun _ _ _ h => if_pos h) (fun _ _ _ h => if_pos h) fun _ _ _ h => if_pos h]

/-- **Identities of convolutions compose.**  If `f` after `k` is homotopic to `f'` and `f'` after
`k'` to `f''` below `N₀`, and `k'` commutes there with the differentials, then `f` after the
composite of `k` and `k'` is homotopic to `f''`. -/
theorem convolve_null_comp {X Y₀ Y₁ Y₂ : Type*} [Finite X] [Finite Y₀] [Finite Y₁] [Finite Y₂]
    {f : X → Y₀ → ℤ → ZMod 2} {f' : X → Y₁ → ℤ → ZMod 2} {f'' : X → Y₂ → ℤ → ZMod 2}
    {k : Y₀ → Y₁ → ℤ → ZMod 2} {k' : Y₁ → Y₂ → ℤ → ZMod 2} {c : X → X → ℤ → ZMod 2}
    {c₁ : Y₁ → Y₁ → ℤ → ZMod 2} {c₂ : Y₂ → Y₂ → ℤ → ZMod 2} {H : X → Y₁ → ℤ → ZMod 2}
    {H' : X → Y₂ → ℤ → ZMod 2} {N₀ : ℤ}
    (h : ∀ x y, ∀ n < N₀,
      convolve f k x y n + f' x y n = convolve c H x y n + convolve H c₁ x y n)
    (h' : ∀ x y, ∀ n < N₀,
      convolve f' k' x y n + f'' x y n = convolve c H' x y n + convolve H' c₂ x y n)
    (hk : ∀ x y, ∀ n < N₀, convolve c₁ k' x y n = convolve k' c₂ x y n) (x : X) (z : Y₂) {n : ℤ}
    (hn : n < N₀) :
    convolve f (convolve k k') x z n + f'' x z n =
      convolve c (convolve H k' + H') x z n + convolve (convolve H k' + H') c₂ x z n := by
  have e₁ : convolve f (convolve k k') x z n = convolve f' k' x z n +
      (convolve c (convolve H k') x z n + convolve (convolve H k') c₂ x z n) := by
    rw [← convolve_assoc_of_fintype f k k', convolve_congr_of_nonneg
      (a' := f' + (convolve c H + convolve H c₁)) (fun x y i _ hi => ?_) (fun _ _ _ _ _ => rfl) x z,
      convolve_add_left, convolve_add_left, convolve_assoc_of_fintype c H k',
      convolve_assoc_of_fintype H c₁ k', convolve_congr_of_nonneg (b := convolve c₁ k')
        (b' := convolve k' c₂) (fun _ _ _ _ _ => rfl)
        (fun y w i _ hi => hk y w i (hi.trans_lt hn)) x z, ← convolve_assoc_of_fintype H k' c₂]
    simp only [Pi.add_apply]
    rw [← h x y i (hi.trans_lt hn), add_comm (convolve f k x y i), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  rw [convolve_add_left, convolve_add_right, e₁]
  linear_combination h' x z n hn

end Convolve

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
