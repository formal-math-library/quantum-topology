/-
Classes of the divided-power 1-morphisms of the 2-category of Khovanov and Lauda: products,
sequences without divided powers, and the relations of the idempotented quantum group.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.NilHecke
import Canon.Lemmas.KacMoody.DividedPowerFactorial
import Canon.Lemmas.KacMoody.SameColour
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.Idempotented

/-!
# Relations of `U̇` among the classes of divided-power 1-morphisms of `U`

The classes `KacMoody.U.divClass` of the divided-power 1-morphisms of the 2-category `U` of
Khovanov and Lauda, in the split Grothendieck category of its shifted 1-morphisms, multiply as
the sequences concatenate and satisfy the relations of the idempotented quantum group other
than the Serre relations, the Laurent polynomials acting by grading shifts.

* `KacMoody.divHom_append`, `KacMoody.divIdem_append`: the 1-morphism and the idempotent of a
  concatenation, in every 2-category presented with the generators `KacMoody.Gen`.
* `KacMoody.U.divClass_append`: `[E_{w w'} 1_λ] = [E_w 1_μ] [E_{w'} 1_λ]`.
* `KacMoody.U.divClass_E_F_eq_F_E_of_ne`: `[E_i F_j 1_λ] = [F_j E_i 1_λ]` for `i ≠ j`.
* `KacMoody.U.divClass_E_F_sub_F_E`: `[E_i F_i 1_λ] - [F_i E_i 1_λ] = [⟨h_i, λ⟩]_i [1_λ]`.
* `KacMoody.U.divClass_replicate`: `[E_{±i}^n 1_λ] = [n]_i ! [E_{±i}^{(n)} 1_λ]`.

The quantum integers and factorials are those of the ring of Laurent polynomials at the powers
`T ^ d_i` of the variable (`KacMoody.qInt_T_pow_natCast`, `KacMoody.qFactorial_T_pow`).
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory QuantumGroup

namespace CategoryTheory.Bicategory.SplitGrothendieck

/-- If a 1-morphism `fg` is equal to a composite `f ≫ g`, the shift `st` is the sum `s + t`, and
an idempotent `ee` of `fg` is the horizontal composite of idempotents `e` of `f` and `e'` of
`g`, carried along the equality, then the class of `(fg{st}, ee)` is the composite of the
classes of `(f{s}, e)` and `(g{t}, e')`. -/
theorem classOfShiftedIdem_eq_comp_of_eqToHom {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {fg : a ⟶ c} (hfg : fg = f ≫ g) {s t st : ℤ} (hst : st = s + t) {e : f ⟶ f} {e' : g ⟶ g}
    {ee : fg ⟶ fg} (hee : ee = eqToHom hfg ≫ (e ▷ g ≫ f ◁ e') ≫ eqToHom hfg.symm)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ Grading.deg g g 0) (hee2 : ee ≫ ee = ee) (hdeg2 : ee ∈ Grading.deg fg fg 0) :
    classOfShiftedIdem fg st ee hee2 hdeg2 =
      classOfShiftedIdem f s e he hdeg ≫ classOfShiftedIdem g t e' he' hdeg' := by
  subst hfg hst
  obtain rfl : ee = e ▷ g ≫ f ◁ e' := by simpa using hee
  symm
  exact classOfIdem_comp _ _ _ _ _ _

end CategoryTheory.Bicategory.SplitGrothendieck

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Sequences

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

omit [AddCommGroup X] in
/-- The plain signed sequence of a concatenation is the concatenation. -/
theorem plainWord_append (w w' : List (ℤˣ × I × ℕ)) :
    plainWord (w ++ w') = plainWord w ++ plainWord w' := by
  simp [plainWord]

/-- The diagram of the idempotent of a sequence all of whose exponents are at most `1` is
empty. -/
theorem seqIdem_eq_one_of_le_one (lam : X) (w : List (ℤˣ × I × ℕ)) (hw : ∀ s ∈ w, s.2.2 ≤ 1)
    (u : List (Letter I)) :
    seqIdem k α lam w u = (1 : PreCell k (Letter I) (Gen I X Ex)) := by
  induction w generalizing u with
  | nil => rfl
  | cons s w ih =>
    have hs : s.2.2 = 0 ∨ s.2.2 = 1 := by
      have := hw s (by simp)
      omega
    rw [seqIdem, ih (fun t ht => hw t (by simp [ht])), mul_one]
    rcases hs with hs | hs <;>
      simp [blockIdem, longCross, stairDots, hs, List.range_succ]

/-- The 2-morphism `e_w` of a signed sequence all of whose exponents are at most `1` is the
identity, in every 2-category presented with the generators `KacMoody.Gen`. -/
theorem divIdem_eq_id_of_le_one (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (KacMoody.divIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶ divHom w lam
          mu hw) = 𝟙 _ :=
  cell_congr (seqIdem_eq_one_of_le_one lam w hw1 [])

/-- The diagram of the idempotent of a concatenation: the diagram of the first sequence, with
the plain word of the second sequence written after it, times the diagram of the second
sequence standing after the plain word of the first. -/
theorem seqIdem_append (lam : X) (w w' : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    (seqIdem k α lam (w ++ w') u : PreCell k (Letter I) (Gen I X Ex)) =
      whisk k [] (plainWord w') (seqIdem k α (wordAct (act α) (plainWord w') lam) w u) *
        seqIdem k α lam w' (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => simp [seqIdem, plainWord]
  | cons s w ih =>
    have hpw : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    rw [List.cons_append, seqIdem, seqIdem, ih, map_mul,
      whisk_blockIdem (lam := lam) s.1 s.2.1 s.2.2 [] (plainWord w') u (plainWord w) rfl,
      plainWord_append, hpw, List.nil_append, List.append_assoc, mul_assoc]

/-- The 1-morphism of a concatenation is the composite, in every 2-category presented with the
generators `KacMoody.Gen`: the sequence on the right acts first. -/
theorem divHom_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    (divHom (w ++ w') lam nu hww' : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk nu) =
      divHom w' lam mu hw' ≫ divHom w mu nu hw := by
  apply Subtype.ext
  change plainWord (w ++ w') = plainWord w ++ plainWord w'
  simp [plainWord]

/-- The 2-morphism `e_w` of a concatenation is the horizontal product of the 2-morphisms of the
two sequences, in every 2-category presented with the generators `KacMoody.Gen`. -/
theorem divIdem_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    (KacMoody.divIdem (w ++ w') lam nu hww' : (divHom (w ++ w') lam nu hww' :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R) ⟶ PresentedBicategory.mk nu) ⟶ divHom (w ++ w') lam nu hww') =
      eqToHom (divHom_append w w' lam mu nu hw' hw hww') ≫
        (KacMoody.divIdem w' lam mu hw' ▷ divHom w mu nu hw ≫
          divHom w' lam mu hw' ◁ KacMoody.divIdem w mu nu hw) ≫
        eqToHom (divHom_append w w' lam mu nu hw' hw hww').symm := by
  rw [← whisker_exchange]
  unfold KacMoody.divIdem
  rw [whiskerLeft_cell, cell_whiskerRight, eqToHom_eq_cell, eqToHom_eq_cell]
  erw [cell_comp_cell]
  refine cell_congr ?_
  have hmu : wordAct (act α) (plainWord w') lam = mu := (wordAct_plainWord α w' lam).trans hw'
  subst hmu
  change seqIdem k α lam (w ++ w') [] =
    1 * (whisk k [] (plainWord w') (seqIdem k α (wordAct (act α) (plainWord w') lam) w []) *
      whisk k (plainWord w) [] (seqIdem k α lam w' []) * 1)
  rw [seqIdem_append, one_mul, mul_one, whisk_seqIdem, List.nil_append, List.append_nil]

end Sequences

section Shift

variable (C : QuantumGroup.CartanDatum I)

omit [AddCommGroup X] in
/-- A sequence all of whose exponents are at most `1` has no grading shift. -/
theorem divShift_eq_zero_of_le_one (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) :
    divShift C w = 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs : s.2.2 = 0 ∨ s.2.2 = 1 := by
      have := hw1 s (by simp)
      omega
    have ih' := ih fun t ht => hw1 t (by simp [ht])
    simp only [divShift, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    rcases hs with hs | hs <;> simp [hs]

omit [AddCommGroup X] in
/-- The grading shift of a concatenation is the sum of the shifts. -/
theorem divShift_append (w w' : List (ℤˣ × I × ℕ)) :
    divShift C (w ++ w') = divShift C w + divShift C w' := by
  simp [divShift]

omit [AddCommGroup X] in
/-- The opposite of the grading shift of a sequence and the grading shift differ by the sum of
the `a (a - 1) d_i` over the letters `(ε, i, a)`. -/
theorem neg_divShift_sub_divShift (w : List (ℤˣ × I × ℕ)) :
    -divShift C w - divShift C w =
      (w.map fun s => (s.2.2.choose 2 : ℤ) * (2 * (C.d s.2.1 : ℤ))).sum := by
  induction w with
  | nil => simp [divShift]
  | cons s w ih =>
    simp only [divShift, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    ring

omit [AddCommGroup X] in
/-- The shift of Rouquier's divided powers is the opposite of that of Khovanov and Lauda. -/
theorem A.divPowShift_eq_neg (w : List (ℤˣ × I × ℕ)) : A.divPowShift C w = -divShift C w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [A.divPowShift, divShift, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, neg_add, neg_neg]

end Shift

section Laurent

open LaurentPolynomial

/-- The powers of the variable `T` of the Laurent polynomials, taken as a unit, are the
monomials. -/
theorem val_unit_T_zpow (n : ℤ) :
    (((isUnit_T 1).unit ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T n := by
  have h : ∀ m : ℕ, (((isUnit_T 1).unit ^ m : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      T (m : ℤ) := fun m => by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← T_add, add_neg_cancel, T_zero]

/-- The integer powers of the unit `T ^ m` are the monomials `T ^ (m n)`. -/
theorem val_unit_T_pow_zpow (m : ℕ) (n : ℤ) :
    ((((isUnit_T 1).unit ^ m) ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      T ((m : ℤ) * n) := by
  rw [← zpow_natCast, ← zpow_mul, val_unit_T_zpow]

/-- The quantum integer `[d]` at `T ^ m`, for a natural number `d`, is the sum of the monomials
`T ^ (m (d - 1 - 2 t))` over `t < d`. -/
theorem qInt_T_pow_natCast (m d : ℕ) :
    qInt ((isUnit_T 1).unit ^ m : (LaurentPolynomial ℤ)ˣ) (d : ℤ) =
      ∑ t ∈ Finset.range d, (T ((m : ℤ) * ((d : ℤ) - 1 - 2 * (t : ℤ))) : LaurentPolynomial ℤ) := by
  rw [qInt_natCast]
  exact Finset.sum_congr rfl fun t _ => val_unit_T_pow_zpow m _

/-- The quantum factorial `[n]!` at `T ^ m` is the product over `j < n` of the sums of the
monomials `T ^ ((2 s - j) m)` over `s ≤ j`. -/
theorem qFactorial_T_pow (m n : ℕ) :
    qFactorial ((isUnit_T 1).unit ^ m : (LaurentPolynomial ℤ)ˣ) n =
      ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (T ((2 * (s : ℤ) - (j : ℤ)) * (m : ℤ)) : LaurentPolynomial ℤ) := by
  unfold qFactorial
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := qInt_T_pow_natCast m (j + 1)
  rw [Nat.cast_add, Nat.cast_one] at h
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  congr 1
  rw [Nat.add_sub_cancel, Nat.cast_sub hs']
  ring

end Laurent

namespace U

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the class of a signed sequence all of whose exponents are at most `1` is the class
of its 1-morphism `E_w 1_λ`, with no shift and no idempotent. -/
theorem divClass_eq_classOf (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ w lam mu hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (U.word k α h Q c w lam mu hw) 0 :
        Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have h1 : U.divIdem k α h Q c w lam mu hw = 𝟙 _ := divIdem_eq_id_of_le_one w hw1 lam mu hw
  exact SplitGrothendieck.classOfShiftedIdem_congr _
    (divShift_eq_zero_of_le_one C w hw1) h1 _ _ (Category.id_comp _) (Grading.id_mem _)

/-- In `U`, the class of the empty sequence is the identity of `λ` in the split Grothendieck
category: `[1_λ]`. -/
theorem divClass_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [] lam lam hw = 𝟙 _ := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (divClass_eq_classOf k α h Q c C hα hQ0 hQ [] (by simp) lam lam hw).trans
    (SplitGrothendieck.classOf_id (Shifted.mk (U.obj k α h Q c lam)))

/-- In `U`, the classes of divided-power 1-morphisms multiply and the grading shifts add:
`[E_{w w'} 1_λ] = [E_w 1_μ] [E_{w'} 1_λ]`, the composite in which the sequence on the right
acts first. -/
theorem divClass_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ (w ++ w') lam nu hww' =
      U.divClass k α h Q c C hα hQ0 hQ w' lam mu hw' ≫
        U.divClass k α h Q c C hα hQ0 hQ w mu nu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact SplitGrothendieck.classOfShiftedIdem_eq_comp_of_eqToHom (B := U k α h Q c)
    (divHom_append w w' lam mu nu hw' hw hww') (by rw [divShift_append, add_comm])
    (divIdem_append w w' lam mu nu hw' hw hww') _ _ _ _ _ _

/-- The sideways crossing `σ_ij` is a span of diagrams from the plain sequence of
`[(1, i, 1), (-1, j, 1)]` to that of `[(-1, j, 1), (1, i, 1)]`. -/
theorem sigma_mem_cells_plainWord (i j : I) (lam : X) :
    sigma (Ex := LeftGen I X) k α lam i j ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord [(1, i, 1), (-1, j, 1)]) (plainWord [(-1, j, 1), (1, i, 1)]) := by
  have h := sigma_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam i j
  simpa [plainWord] using h

/-- The sideways crossing `σ'_ij` is a span of diagrams from the plain sequence of
`[(-1, j, 1), (1, i, 1)]` to that of `[(1, i, 1), (-1, j, 1)]`. -/
theorem sigma'_mem_cells_plainWord (i j : I) (lam : X) :
    sigma' k α lam i j ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord [(-1, j, 1), (1, i, 1)]) (plainWord [(1, i, 1), (-1, j, 1)]) := by
  have h1 := sigma'_mem_cells (k := k) (α := α) lam i j
  simpa [plainWord] using h1

/-- In `U`, for `i ≠ j` the sideways crossings `σ_ij` from `E_i F_j 1_λ` to `F_j E_i 1_λ` and
`σ'_ij` back are inverse to each other. -/
theorem sigma_comp_sigma' (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    let f := U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1
    let g := U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2
    let σ : f ⟶ g := cell f g (sigma k α lam i j) (sigma_mem_cells_plainWord k α i j lam)
    let σ' : g ⟶ f := cell g f (sigma' k α lam i j) (sigma'_mem_cells_plainWord k α i j lam)
    σ ≫ σ' = 𝟙 f ∧ σ' ≫ σ = 𝟙 g := by
  intro f g σ σ'
  have hR : ∀ lam x y, extendedRel k α h c lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_right
  constructor
  · have e1 : σ ≫ σ' = cell f f (sigma k α lam i j * sigma' k α lam i j)
        (mul_mem_cells (sigma_mem_cells_plainWord k α i j lam)
          (sigma'_mem_cells_plainWord k α i j lam)) :=
      rfl
    have e2 : 𝟙 f = cell f f 1 (one_mem_cells _ _) := rfl
    rw [e1, e2]
    have hmem : sigma k α lam i j * sigma' k α lam i j - 1 ∈
        extendedRel k α h c lam [(1, i), (-1, j)] [(1, i), (-1, j)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))
  · have e1 : σ' ≫ σ = cell g g (sigma' k α lam i j * sigma k α lam i j)
        (mul_mem_cells (sigma'_mem_cells_plainWord k α i j lam)
          (sigma_mem_cells_plainWord k α i j lam)) :=
      rfl
    have e2 : 𝟙 g = cell g g 1 (one_mem_cells _ _) := rfl
    rw [e1, e2]
    have hmem : sigma' k α lam i j * sigma k α lam i j - 1 ∈
        extendedRel k α h c lam [(-1, j), (1, i)] [(-1, j), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))

/-- In `U`, the classes of `E_i F_j 1_λ` and `F_j E_i 1_λ` are equal for `i ≠ j`, with no
grading shift: the sideways crossings are inverse isomorphisms of degree zero. -/
theorem divClass_E_F_eq_F_E_of_ne (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, j, 1)] lam nu h1 =
      U.divClass k α h Q c C hα hQ0 hQ [(-1, j, 1), (1, i, 1)] lam nu h2 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨e1, e2⟩ := sigma_comp_sigma' k α h Q c i j hij lam nu h1 h2
  rw [divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam nu h1,
    divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam nu h2]
  have hσ : cell (U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1)
      (U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2) (sigma k α lam i j)
      (sigma_mem_cells_plainWord k α i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam i j)
  have hσ' : cell (U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2)
      (U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1) (sigma' k α lam i j)
      (sigma'_mem_cells_plainWord k α i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (sigma'_mem_homogeneousPart hα lam i j)
  exact SplitGrothendieck.classOf_eq_of_iso (B := Shifted (U k α h Q c))
    ⟨(⟨_, Grading.mem_of_eq (sub_self _).symm hσ⟩ :
        (Shifted.Hom.mk (U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1) 0 :
          Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c nu))) ⟶
        Shifted.Hom.mk (U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2) 0),
      ⟨_, Grading.mem_of_eq (sub_self _).symm hσ'⟩, Subtype.ext e1, Subtype.ext e2⟩

/-- In `U`, the class of the identity 1-morphism `1_λ` shifted by `s` is `T ^ s` times the class
`[1_λ]` of `U.divClass`. -/
theorem classOf_unit_shift (lam : X) (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    SplitGrothendieck.classOf (Shifted.Hom.mk (U.word k α h Q c [] lam lam h0) s :
        Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c lam))) =
      (LaurentPolynomial.T s : LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h0]
  exact ((SplitGrothendieck.T_smul_classOfShiftedIdem (U.word k α h Q c [] lam lam h0) 0 s
    (𝟙 _) (Category.id_comp _) (Grading.id_mem _)).trans
    (SplitGrothendieck.classOfShiftedIdem_congr _ (zero_add s) rfl _ _ (Category.id_comp _)
      (Grading.id_mem _))).symm

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0` the 1-morphism `E_i F_i 1_λ` is the sum of
`F_i E_i 1_λ` and of the `d` shifts of `1_λ` by `d_i (d - 1 - 2 t)`, `t < d`:
`[E_i F_i 1_λ] = [F_i E_i 1_λ] + ∑_{t < d} T ^ (d_i (d - 1 - 2 t)) [1_λ]`. -/
theorem divClass_E_F_eq_add_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 =
      U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 +
        ∑ t ∈ Finset.range d,
          (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
            U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1,
    divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2]
  obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
    U.exists_retracts_E_F k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
  rw [SplitGrothendieck.classOf_eq_add_sum_of_retracts (B := U k α h Q c) _ _ _
    (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3,
    ← Fin.sum_univ_eq_sum_range (fun t =>
      (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0) d]
  exact congrArg _ (Finset.sum_congr rfl fun t _ =>
    classOf_unit_shift k α h Q c C hα hQ0 hQ lam h0 _)

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0` the 1-morphism `F_i E_i 1_λ` is the sum of
`E_i F_i 1_λ` and of the `d` shifts of `1_λ` by `d_i (d - 1 - 2 t)`, `t < d`:
`[F_i E_i 1_λ] = [E_i F_i 1_λ] + ∑_{t < d} T ^ (d_i (d - 1 - 2 t)) [1_λ]`. -/
theorem divClass_F_E_eq_add_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 =
      U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 +
        ∑ t ∈ Finset.range d,
          (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
            U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1,
    divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2]
  obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
    U.exists_retracts_F_E k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
  rw [SplitGrothendieck.classOf_eq_add_sum_of_retracts (B := U k α h Q c) _ _ _
    (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3,
    ← Fin.sum_univ_eq_sum_range (fun t =>
      (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0) d]
  exact congrArg _ (Finset.sum_congr rfl fun t _ =>
    classOf_unit_shift k α h Q c C hα hQ0 hQ lam h0 _)

/-- In the split Grothendieck category of the shifted 1-morphisms of `U`, at every weight `λ`,
`[E_i F_i 1_λ] - [F_i E_i 1_λ] = [⟨h_i, λ⟩]_i [1_λ]`: the commutator relation of the
idempotented quantum group, with the quantum integer at `T ^ d_i` acting by grading shifts. -/
theorem divClass_E_F_sub_F_E (i : I) (lam : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 -
        U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 =
      qInt ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i : (LaurentPolynomial ℤ)ˣ) (h i lam) •
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨d, hd | hd⟩ := (h i lam).eq_nat_or_neg
  · rw [divClass_E_F_eq_add_sum k α h Q c C hα hQ0 hQ i lam d hd h1 h2 h0, hd,
      qInt_T_pow_natCast, Finset.sum_smul, add_sub_cancel_left]
  · rw [divClass_F_E_eq_add_sum k α h Q c C hα hQ0 hQ i lam d hd h1 h2 h0, hd, qInt_neg,
      qInt_T_pow_natCast, neg_smul, Finset.sum_smul]
    abel

/-- In `U`, the `n`-th power of `E_i` is the `n`-th divided power taken `[n]_i !` times: the
class of the sequence of `n` letters `E_i` is the product over `j < n` of the sums of the
`T ^ ((2 s - j) d_i)`, `s ≤ j`, times `[E_i^{(n)} 1_λ]`. -/
theorem divClass_replicate_E (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ (List.replicate n (1, i, 1)) lam mu hw' =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y))
  have hT : ∀ m t : ℤ, -((C.d i : ℤ) * ((n.choose 2 : ℕ) : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          U.divClass k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem (U.word k α h Q c [(1, i, n)] lam mu hw) t
          (U.divIdem k α h Q c [(1, i, n)] lam mu hw)
          (U.divIdem_comp_self k α h Q c hQ0 [(1, i, n)] lam mu hw)
          (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw) :=
    fun m t hm => (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(1, i, n)]) m _
      _ _).trans (SplitGrothendieck.classOfShiftedIdem_congr _
        (by rw [← hm]; simp [divShift]) rfl _ _ _ _)
  have hword : U.word k α h Q c (List.replicate n (1, i, 1)) lam mu hw' =
      U.word k α h Q c [(1, i, n)] lam mu hw := divHom_replicate_eq 1 i n lam mu hw' hw
  rw [divClass_eq_classOf k α h Q c C hα hQ0 hQ (List.replicate n (1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    ← sum_T_eq_prod_quantum (C.d i : ℤ) n e (hc _ _), Finset.sum_smul]
  refine Eq.trans ?_ ((hcl 0).trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun j _ => (hT _ _ ?_).symm
    ring

/-- In `U`, the `n`-th power of `F_i` is the `n`-th divided power taken `[n]_i !` times: the
class of the sequence of `n` letters `F_i` is the product over `j < n` of the sums of the
`T ^ ((2 s - j) d_i)`, `s ≤ j`, times `[F_i^{(n)} 1_λ]`. -/
theorem divClass_replicate_F (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ (List.replicate n (-1, i, 1)) lam mu hw' =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        U.divClass k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single_down
    (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C
    (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y))
  have hT : ∀ m t : ℤ, -((C.d i : ℤ) * ((n.choose 2 : ℕ) : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          U.divClass k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem (U.word k α h Q c [(-1, i, n)] lam mu hw) t
          (U.divIdem k α h Q c [(-1, i, n)] lam mu hw)
          (U.divIdem_comp_self k α h Q c hQ0 [(-1, i, n)] lam mu hw)
          (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw) :=
    fun m t hm => (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(-1, i, n)]) m _
      _ _).trans (SplitGrothendieck.classOfShiftedIdem_congr _
        (by rw [← hm]; simp [divShift]) rfl _ _ _ _)
  have hword : U.word k α h Q c (List.replicate n (-1, i, 1)) lam mu hw' =
      U.word k α h Q c [(-1, i, n)] lam mu hw := divHom_replicate_eq (-1) i n lam mu hw' hw
  rw [divClass_eq_classOf k α h Q c C hα hQ0 hQ (List.replicate n (-1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    ← sum_T_eq_prod_quantum (C.d i : ℤ) n e (hc _ _), Finset.sum_smul]
  refine Eq.trans ?_ ((hcl 0).trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun j _ => (hT _ _ ?_).symm
    ring

/-- In the split Grothendieck category of the shifted 1-morphisms of `U`, the class of the
`n`-th power of `E_i` (sign `1`) or of `F_i` (sign `-1`) is the quantum factorial `[n]_i !` at
`T ^ d_i` times the class of the `n`-th divided power. -/
theorem divClass_replicate (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (e, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu) :
    U.divClass k α h Q c C hα hQ0 hQ (List.replicate n (e, i, 1)) lam mu hw' =
      ((@SplitGrothendieck.laurentLinear (U k α h Q c) _ _
          (U.grading k α h Q c C hα hQ0 hQ)).homModule _ _).smul
        (qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i : (LaurentPolynomial ℤ)ˣ) n)
        (U.divClass k α h Q c C hα hQ0 hQ [(e, i, n)] lam mu hw) := by
  rw [qFactorial_T_pow]
  obtain rfl | rfl := Int.units_eq_one_or e
  · exact divClass_replicate_E k α h Q c C hα hQ0 hQ i n lam mu hw' hw
  · exact divClass_replicate_F k α h Q c C hα hQ0 hQ i n lam mu hw' hw

end U

namespace A

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- In Rouquier's 2-category `A`, the class of a product of divided powers is the class of the
image of the idempotent `e_w` of Khovanov and Lauda. -/
theorem divClass_eq_classOfIdem (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    divClass k α h Q hQ0 w lam mu hw =
      SplitGrothendieck.classOfIdem (word k α h Q w lam mu hw) (KacMoody.divIdem w lam mu hw)
        (KacMoody.divIdem_comp_self Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw) :=
  classOfIdem_divPowIdem Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw _

/-- In Rouquier's 2-category `A` with its grading, the class of a product of graded divided
powers is the class of the image of the idempotent `e_w` of Khovanov and Lauda with the grading
shift `divShift C w`. -/
theorem gradedDivClass_eq_classOfShiftedIdem (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := grading k α h Q C hα hQ0 hQ
    gradedDivClass k α h Q C hα hQ0 hQ w lam mu hw =
      SplitGrothendieck.classOfShiftedIdem (word k α h Q w lam mu hw) (divShift C w)
        (KacMoody.divIdem w lam mu hw)
        (KacMoody.divIdem_comp_self Q (fun _ _ _ => Set.subset_union_left) hQ0 w lam mu hw)
        (by exact divIdem_mem_grading_deg C (invDeg C h) hα _ w lam mu hw) := by
  let _ := grading k α h Q C hα hQ0 hQ
  exact classOfShiftedIdem_divPowIdem Q (fun _ _ _ => Set.subset_union_left) hQ0 C (invDeg C h)
    hα _ w lam mu hw (divShift C w) (divPowShift C w)
    (by rw [divPowShift_eq_neg]; exact neg_divShift_sub_divShift C w) _ _

end A

end KacMoody
