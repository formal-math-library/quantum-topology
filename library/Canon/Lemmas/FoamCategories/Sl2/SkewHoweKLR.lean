/-
The relations of quiver Hecke algebras and of duality hold in foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweImages
import Canon.Lemmas.KLR.BraidCorrection

/-!
# The quiver Hecke relations and duality in foams

With minus the dot as image of the dot and the move of two rungs past each other as image of the
crossing, the relations common to Rouquier's and to Khovanov and Lauda's 2-category hold in
foams.

* `FoamCat.Sl2.rungDot_sq`: two dots on a rung are the parameter.
* `FoamCat.Sl2.foamImage_coreRel_mem`: the common relations.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {x : Option (Labels m)}

/-- The parameter of the region above a word passes foams on it. -/
theorem param_interchange {s t : List (Rung m)} {c : Cell m} (hc : c ∈ foamCells x s t) :
    foamCell x [] .param s * c - c * foamCell x [] .param t ∈ foamIdeal x s t := by
  have h : _ ∈ foamIdeal x _ _ := foamCell_interchange hc .param
  simpa [Piece.dom, Piece.cod] using h

/-- Two dots on an upright labelled `1` are the parameter. -/
theorem dot_sq {y : Option (Labels m)} {ℓ : Labels m} (j : Fin m) (hy : y = some ℓ)
    (h : ℓ j = 1) :
    foamCell y [] (.dot j) [] * foamCell y [] (.dot j) [] - foamCell y [] .param [] ∈
      foamIdeal y [] [] :=
  mem_of_listed (Or.inr (Or.inl (.two_dots j ℓ hy h)))
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (foamCell_mem_of_eq rfl rfl))

/-- Congruent combinations have congruent squares. -/
theorem sq_congr {s : List (Rung m)} {c d : Cell m} (hc : c ∈ foamCells x s s)
    (hd : d ∈ foamCells x s s) (h : c - d ∈ foamIdeal x s s) :
    c * c - d * d ∈ foamIdeal x s s := by
  rw [show c * c - d * d = (c - d) * c + d * (c - d) by noncomm_ring]
  exact add_mem (mul_mem_ideal_of_mem_cells h hc) (mul_mem_ideal_of_mem_cells' hd h)

/-- **Two dots on a rung are the parameter.** -/
theorem rungDot_sq (a : Step m) :
    foamCell x [] (.rungDot a) [] * foamCell x [] (.rungDot a) [] -
      foamCell x [] .param [.single a] ∈ foamIdeal x [.single a] [.single a] := by
  set w : List (Rung m) := [.single a]
  have hf : foamCell x [] (.rungDot a) [] ∈ foamCells x w w := foamCell_mem_of_eq rfl rfl
  have hp : foamCell x [] .param w ∈ foamCells x w w := foamCell_mem_of_eq rfl rfl
  rcases hw : PresentedBicategory.wordAct Rung.act w x with _ | μ
  · exact mem_foamIdeal_of_none (Or.inl hw) (sub_mem (mul_mem_cells hf hf) hp)
  rcases hx : x with _ | ℓ
  · rw [hx] at hw
    simp [w] at hw
  subst hx
  have hle : 1 ≤ (ℓ a.source : ℕ) := by
    by_contra h
    simp [w, Rung.act, Rung.label, Rung.step, h] at hw
  by_cases h1 : ℓ a.source = 1
  · have hd : foamCell (some ℓ) w (.dot a.source) [] ∈ foamCells (some ℓ) w w :=
      foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])
    have e := mem_of_isotopy (IsotopyRelation.dot_source (x := some ℓ) a ℓ rfl h1 ·)
      (sub_mem hf hd)
    have e2 := whisk_mem_ideal (R := FoamRelations.rel) (a := some ℓ) w []
      (dot_sq (y := PresentedBicategory.wordAct Rung.act [] (some ℓ)) a.source rfl h1)
    rw [map_sub, map_mul, whisk_foamCell, whisk_foamCell] at e2
    simp only [List.append_nil] at e2
    have e3 := mem_of_isotopy (IsotopyRelation.param_past (x := some ℓ) (.single a) ·)
      (sub_mem (foamCell_mem_of_eq (s := w) (t := w) (p := .param)
        (by simp [Piece.dom, w]) (by simp [Piece.cod, w])) hp)
    have hsum := add_mem (add_mem (sq_congr hf hd e) e2) e3
    convert hsum using 1
    abel
  · have h2 : ℓ a.source = 2 := by
      apply Fin.ext
      have := (ℓ a.source).isLt
      have h1' : (ℓ a.source : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
      show (ℓ a.source : ℕ) = 2
      omega
    have hd : foamCell (some ℓ) [] (.dot a.source) w ∈ foamCells (some ℓ) w w :=
      foamCell_mem_of_eq rfl rfl
    have e := FoamRelations.dot_slide_source a rfl h2
    have hμ : μ a.source = 1 := by
      change (Rung.single a).act (some ℓ) = some μ at hw
      simp only [Rung.act] at hw
      split_ifs at hw
      obtain rfl := Option.some.inj hw
      simp [Rung.label, Rung.step, a.source_ne_target, h2]
    have e2 := whisk_mem_ideal (R := FoamRelations.rel) (a := some ℓ) [] w
      (dot_sq (y := PresentedBicategory.wordAct Rung.act w (some ℓ)) a.source hw hμ)
    rw [map_sub, map_mul, whisk_foamCell, whisk_foamCell] at e2
    simp only [List.nil_append, List.append_nil] at e2
    have e' := sq_congr hf (neg_mem hd) (by rwa [sub_neg_eq_add])
    rw [neg_mul_neg] at e'
    have hsum := add_mem e' e2
    convert hsum using 1
    abel

/-- The value of `a u + b v`. -/
theorem evalTwo_linear {A : Type*} [Semiring A] [Algebra ℤ A] (a b : ℤ) (y z : A) :
    KLRAlgebra.evalTwo (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1)
      1 y z = a • y + b • z := by
  rw [KLRAlgebra.evalTwo_add, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
    KLRAlgebra.evalTwo_monomial, KLRAlgebra.evalTwo_monomial]
  simp

/-- The value of a constant. -/
theorem evalTwo_const {A : Type*} [Semiring A] [Algebra ℤ A] (a : ℤ) (y z : A) :
    KLRAlgebra.evalTwo (MvPolynomial.C a : MvPolynomial (Fin 2) ℤ) 1 y z = a • 1 := by
  rw [MvPolynomial.C_apply, KLRAlgebra.evalTwo_monomial]
  simp

omit [FoamRelations m] in
/-- The divided difference of `Q i j` is the correction of three rungs passing each other. -/
theorem divDiff_slQ {A : Type*} [Semiring A] [Algebra ℤ A] (i j : Fin (m - 1)) (y₁ y₂ y₃ : A) :
    KLRAlgebra.divDiff (slQ ℤ m i j) 1 y₁ y₂ y₃ =
      passingCorrection (upStep i) (upStep j) (upStep i) • 1 := by
  unfold slQ
  have hp : passingCorrection (upStep i) (upStep j) (upStep i) =
      if (j : ℕ) = i + 1 then 1 else if (i : ℕ) = j + 1 then -1 else 0 := by
    simp [passingCorrection]
  rw [hp]
  by_cases hij : i = j
  · subst hij
    simp [KLRAlgebra.divDiff]
  rw [if_neg hij]
  by_cases hadj : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · rw [if_pos hadj, KLRAlgebra.divDiff_add, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.divDiff_monomial, KLRAlgebra.divDiff_monomial]
    rcases hadj with h | h
    · simp [slScalar, h, show ¬(i : ℕ) = i + 1 + 1 by omega]
    · simp [slScalar, h, show ¬(j : ℕ) = j + 1 + 1 by omega]
  · rw [if_neg hadj, MvPolynomial.C_apply, KLRAlgebra.divDiff_monomial]
    rw [not_or] at hadj
    simp [hadj.1, hadj.2]

omit [FoamRelations m] in
/-- The steps of two letters `E` at different nodes are different. -/
theorem upStep_ne {i j : Fin (m - 1)} (h : i ≠ j) : upStep i ≠ upStep j :=
  fun e => h (congrArg Prod.snd e)

open KacMoody in
/-- **The relations common to the two presentations hold in foams.** -/
theorem foamImage_coreRel_mem {lam : Fin (m - 1) → ℤ} {s t : List (Step m)} {ρ : ACell m}
    (hρ : ρ ∈ coreRel ℤ (slRoot m) (slQ ℤ m) lam s t) (hc : ρ ∈ aCells lam s t) :
    foamImage x ρ ∈ foamIdeal x (singles s) (singles t) := by
  have hc' := foamImage_mem_cells (x := x) hc
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
    simp only [map_sub, map_add, map_mul, map_one, foamImage_cross, foamImage_dot,
      foamImage_unit, foamImage_counit, KLRAlgebra.map_evalTwo, KLRAlgebra.map_divDiff,
      List.map_cons, List.map_nil] at hc' ⊢
  · by_cases hij : i = j
    · subst hij
      simp only [slQ, ↓reduceIte, KLRAlgebra.evalTwo_zero, sub_zero, pass, mergeSplit] at hc' ⊢
      rw [show ∀ A B : Cell m, A * B * (A * B) = A * (B * A) * B from fun A B => by
        simp only [mul_assoc]]
      exact mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells'
        (foamCell_mem_of_eq (t := [.double (upStep i)]) rfl rfl)
          (FoamRelations.split_merge (upStep i)))
        (foamCell_mem_of_eq (s := [.double (upStep i)]) rfl rfl)
    simp only [pass, if_neg (upStep_ne hij), if_neg (upStep_ne (Ne.symm hij))] at hc' ⊢
    unfold slQ at hc' ⊢
    rw [if_neg (Ne.symm hij)] at hc' ⊢
    by_cases hadj : (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1
    · rw [if_pos hadj, evalTwo_linear] at hc' ⊢
      rcases hadj with h | h
      · simp [slScalar, h, show ¬(j : ℕ) = j + 1 + 1 by omega] at hc' ⊢
        convert FoamRelations.saddle_rungs' (upStep i) (upStep j) rfl h using 1
        abel
      · simp [slScalar, h, show ¬(i : ℕ) = i + 1 + 1 by omega] at hc' ⊢
        convert FoamRelations.saddle_rungs (upStep i) (upStep j) rfl h using 1
        abel
    · rw [if_neg hadj, evalTwo_const] at hc' ⊢
      rw [not_or] at hadj
      simp [slScalar, hadj.2, Algebra.smul_def] at hc' ⊢
      exact mem_of_isotopy (.exchange_inverse (upStep i) (upStep j) hij
        (fun e => e.2.elim hadj.1 hadj.2) ·) hc'
  · simp only [pass, if_neg (upStep_ne hij)] at hc' ⊢
    have h := mem_of_listed (Or.inl (IsotopyRelation.dot_exchange_left (x := x) (upStep i)
      (upStep j) hij)) (by
        convert neg_mem hc' using 1
        noncomm_ring)
    convert neg_mem h using 1
    noncomm_ring
  · simp only [pass, if_neg (upStep_ne hij)] at hc' ⊢
    have h := mem_of_listed (Or.inl (IsotopyRelation.dot_exchange_right (x := x) (upStep i)
      (upStep j) hij)) (by
        convert neg_mem hc' using 1
        noncomm_ring)
    convert neg_mem h using 1
    noncomm_ring
  · simp only [pass, ↓reduceIte]
    have h := neg_mem (FoamRelations.neck_rungs_left (x := x) (upStep i))
    convert h using 1
    simp
    noncomm_ring
  · simp only [pass, ↓reduceIte]
    convert neg_mem (FoamRelations.neck_rungs (x := x) (upStep i)) using 1
    simp
    noncomm_ring
  · have hcor : passingCorrection (upStep i) (upStep j) (upStep l) = 0 :=
      if_neg fun e => upStep_ne hil e.1
    have hcp : ∀ p q : Fin (m - 1), CanPass (upStep p) (upStep q) := fun p q => by
      by_cases e : p = q
      exacts [.inl (by rw [e]), .inr e]
    convert FoamRelations.triple (upStep i) (upStep j) (upStep l) (hcp i j) (hcp j l) (hcp i l)
      using 1
    rw [hcor, zero_smul, sub_zero]
  · rw [divDiff_slQ]
    have hcp : ∀ p q : Fin (m - 1), CanPass (upStep p) (upStep q) := fun p q => by
      by_cases e : p = q
      exacts [.inl (by rw [e]), .inr e]
    exact FoamRelations.triple (upStep i) (upStep j) (upStep i) (hcp i j) (hcp j i) (hcp i i)
  · have hr : (downStep i : Step m) = (upStep i).reverse := rfl
    rw [hr] at hc' ⊢
    exact mem_of_isotopy (.zigzag_right (upStep i) ·) hc'
  · have hr : (upStep i : Step m) = (downStep i).reverse := by simp [Step.reverse]
    rw [hr] at hc' ⊢
    exact mem_of_isotopy (.zigzag_left (downStep i) ·) hc'

end FoamCat.Sl2
