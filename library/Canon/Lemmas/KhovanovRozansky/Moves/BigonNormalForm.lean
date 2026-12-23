import Canon.Lemmas.KhovanovRozansky.Moves.BigonCoprime
import Canon.Lemmas.KhovanovRozansky.Moves.BigonRows
import Canon.Lemmas.KhovanovRozansky.Moves.Contract
import Canon.Lemmas.MatrixFactorization.KoszulRowOperation
import Canon.Lemmas.MatrixFactorization.RestrictAutomorphism

/-!
# The wiring of two strands of opposite directions that cross twice, in its normal form

The wiring of the second Reidemeister move for two strands of opposite directions consists of a
negative crossing with the variables `(x₄, x₃, x₀, x₅)` and a positive crossing with the
variables `(x₅, x₂, x₁, x₄)`; its boundary variables are `x₀, …, x₃`.  The complex of each
crossing is the tensor product of a complex of two Koszul factorizations of rank one with a
Koszul factorization whose second entry is linear.  The linear entry of the first crossing
excludes `x₅ = x₄ + x₃ - x₀`; after the change of variables `x₄ = y + x₂` a row operation with
the linear entry `e` of the second crossing brings the complex of the wiring, over the polynomial
ring in `x₀, …, x₃`, to the restriction of `KhovanovRozansky.bigonNormalPiece`.

* `KhovanovRozansky.complexEquiv_restrict_of_equiv_baseChange`: restriction after an automorphism
  that fixes the boundary variables, for complexes with their potentials.
* `KhovanovRozansky.complexEquiv_wiringComplex_of_exclusion`: the complex of a wiring after the
  exclusion of one variable and a change of the others.
* `KhovanovRozansky.bigonShift`, `KhovanovRozansky.bigonSubst`: the change of variables.
* `KhovanovRozansky.complexEquiv_wiringComplex_bigon_normal`: the normal form of the wiring.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

open complex Bigon

section General

variable {ι κ : Type} {n : ℕ}

/-- **Restriction after an automorphism, for complexes with their potentials.**  Let `ψ` be an
automorphism of the polynomial algebra in the variables `ι` that takes every variable to a
homogeneous polynomial of degree `2` and fixes the variables `x_{g j}`.  If the base change along
`ψ` of a complex `P` whose potential is a polynomial `w` in the variables `x_{g j}` is equivalent
to a complex `Q`, then `P` and `Q` have equivalent restrictions to the variables `κ`. -/
theorem complexEquiv_restrict_of_equiv_baseChange (g : κ → ι) (hg : Function.Injective g)
    (ψ : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ) (hψ : ∀ i, HasDegree (ψ.toAlgHom (X i)) 2)
    (hfix : ∀ j, ψ (X (g j)) = X (g j)) (w : MvPolynomial κ ℚ) {P Q : Piece ι n}
    (hP : P.1 = rename g w) (hQ : Q.1 = rename g w)
    (h : (P.baseChange ψ.toAlgHom hψ).Equiv Q) :
    ComplexEquiv
      (((ofEqFunctor hP ⋙ restrictFunctor g hg n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P.2)
      (((ofEqFunctor hQ ⋙ restrictFunctor g hg n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q.2) := by
  obtain ⟨w₁, Y⟩ := P
  dsimp only at hP
  subst hP
  obtain ⟨hw, he⟩ := h
  have key := complexEquiv_restrict_ofEq hw he g hg w
    (algHom_rename_eq_of_forall_X (ψ := ψ.toAlgHom) hfix w) hQ
  exact (ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex
    (restrictBaseChangeNatIso g hg ψ hψ hfix n w) (ComplexShape.up ℤ)).app Y).symm).trans key

/-- Two successive base changes of a tensor product of complexes are the tensor product of the
base changes. -/
theorem complex.Piece.equiv_baseChange_baseChange_tensor {μ : Type}
    (σ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) (hσ : ∀ i, HasDegree (σ (X i)) 2)
    (ψ : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial μ ℚ) (hψ : ∀ i, HasDegree (ψ (X i)) 2)
    (P Q : Piece ι n) :
    (((P.tensor Q).baseChange σ hσ).baseChange ψ hψ).Equiv
      (((P.baseChange σ hσ).baseChange ψ hψ).tensor ((Q.baseChange σ hσ).baseChange ψ hψ)) :=
  ((Piece.baseChange_tensor σ hσ P Q).baseChange ψ hψ).trans (Piece.baseChange_tensor ψ hψ _ _)

/-- **The complex of a wiring after the exclusion of one variable and a change of the others.**
Let the tensor product of the factors of a wiring over the variables `ι` be equivalent to
`Y ⊗ {a, x_{i₀} - c}`, where `x_{i₀}` is the only variable outside the image of `f : κ → ι` and
`c` is a polynomial in the variables `κ`, and let `ψ` be an automorphism of the polynomial
algebra in the variables `κ` that fixes the boundary variables `g : μ → κ`.  If the complex
obtained from `Y` by the substitution `x_{i₀} ↦ c` followed by `ψ` is equivalent to a complex
`Q`, then the complex of the wiring over the boundary `f ∘ g` is equivalent to `Q` seen over the
boundary `g`. -/
theorem complexEquiv_wiringComplex_of_exclusion {μ : Type} (l : List (PieceCode ι))
    (f : κ → ι) (hf : Function.Injective f) {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
    {c : MvPolynomial κ ℚ} (hc : HasDegree c 2) {a : MvPolynomial ι ℚ} {k : ℤ}
    (ha : HasDegree a k)
    (hb : HasDegree (X i₀ - rename f c : MvPolynomial ι ℚ) (2 * (n + 1) - k))
    (g : μ → κ) (hg : Function.Injective g) (w : MvPolynomial μ ℚ)
    (hw : (wiringPiece n l).1 = rename (f ∘ g) w) (Y : Piece ι n)
    (E : (wiringPiece n l).Equiv
      (Y.tensor (Piece.ofFactorization (koszul n a (X i₀ - rename f c) k ha hb))))
    (ψ : MvPolynomial κ ℚ ≃ₐ[ℚ] MvPolynomial κ ℚ) (hψ : ∀ i, HasDegree (ψ.toAlgHom (X i)) 2)
    (hfix : ∀ j, ψ (X (g j)) = X (g j)) {Q : Piece κ n} (hQ : Q.1 = rename g w)
    (T : ((Y.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)).baseChange
      ψ.toAlgHom hψ).Equiv Q) :
    ComplexEquiv (wiringComplex n l (f ∘ g) w)
      (((ofEqFunctor hQ ⋙ restrictFunctor g hg n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q.2) := by
  rw [wiringComplex_of l (f ∘ g) w (hf.comp hg) hw]
  have h₁ : Y.1 + a * (X i₀ - rename f c) = rename (f ∘ g) w := E.elim fun h _ => h.symm.trans hw
  have h' : substOutside f c Y.1 = rename g w := by
    have h₂ := congrArg (substOutside f c) h₁
    rwa [map_add, map_mul, substOutside_X_sub_rename c hf ((hi₀ i₀).2 rfl), mul_zero, add_zero,
      ← rename_rename, substOutside_rename c hf] at h₂
  exact ((complexEquiv_restrict_of_equiv (X := (wiringPiece n l).2)
    (Y := tensorComplex Y.2 (singleComplex (koszul n a (X i₀ - rename f c) k ha hb))) E
    (hf.comp hg) hw h₁).trans (complexEquiv_restrict_tensor_koszul f hf hi₀ g hg w hc ha hb Y.2 h₁ _
      (hasDegree_substOutside_X hf hc) rfl h')).trans
    (complexEquiv_restrict_of_equiv_baseChange g hg ψ hψ hfix w
      (P := Y.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)) h' hQ T)

end General

/-! ### The polynomials of the wiring -/

namespace Bigon

/-- The product `(y + e) (-A)` is relatively prime to `e`. -/
theorem isRelPrime_mul_e : IsRelPrime ((X 4 + e) * -A) e := by
  refine isRelPrime_e_of_solveE_ne_zero ?_
  rw [map_mul, map_add, map_neg, solveE_X_four, solveE_e, add_zero, solveE_A]
  exact mul_ne_zero (X_ne_zero 4) (neg_ne_zero.2 A_ne_zero)

theorem X_sub_d_ne_zero : (X 4 - d : MvPolynomial (Fin 5) ℚ) ≠ 0 := fun h => by
  have := congrArg (eval ![0, 0, 0, 0, 1]) h
  simp [d] at this

end Bigon

/-! ### The change of variables -/

/-- The automorphism of the polynomial ring in five variables that takes `x₄` to `x₄ + x₂` and
fixes the other variables. -/
noncomputable def bigonShift : MvPolynomial (Fin 5) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 5) ℚ :=
  AlgEquiv.ofAlgHom (aeval fun i => if i = 4 then X 4 + X 2 else X i)
    (aeval fun i => if i = 4 then X 4 - X 2 else X i)
    (by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp)
    (by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp)

theorem bigonShift_X (i : Fin 5) :
    bigonShift.toAlgHom (X i) = if i = 4 then X 4 + X 2 else X i :=
  aeval_X _ i

theorem hasDegree_bigonShift_X (i : Fin 5) : HasDegree (bigonShift.toAlgHom (X i)) 2 := by
  rw [bigonShift_X]
  split_ifs
  · exact (HasDegree.X 4).add (HasDegree.X 2)
  · exact HasDegree.X i

/-- The automorphism fixes the variables of the four ends. -/
theorem bigonShift_X_castSucc (j : Fin 4) :
    bigonShift (X (Fin.castSucc j)) = X (Fin.castSucc j) := by
  refine (bigonShift_X _).trans (if_neg ?_)
  exact (Fin.castSucc_lt_last j).ne

/-- The substitution `x₅ = x₄ + x₃ - x₀` followed by the shift `x₄ ↦ x₄ + x₂`: the variables of
the wiring in terms of the four ends and `y`. -/
noncomputable def bigonSubst : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ :=
  bigonShift.toAlgHom.comp (substOutside (Fin.castSucc : Fin 5 → Fin 6) (X 4 + X 3 - X 0))

theorem bigonSubst_X_castSucc (j : Fin 5) :
    bigonSubst (X (Fin.castSucc j)) = if j = 4 then X 4 + X 2 else X j := by
  rw [bigonSubst, AlgHom.comp_apply, substOutside_X_apply _ (Fin.castSucc_injective 5),
    bigonShift_X]

theorem bigonSubst_X_zero : bigonSubst (X 0) = X 0 := bigonSubst_X_castSucc 0

theorem bigonSubst_X_one : bigonSubst (X 1) = X 1 := bigonSubst_X_castSucc 1

theorem bigonSubst_X_two : bigonSubst (X 2) = X 2 := bigonSubst_X_castSucc 2

theorem bigonSubst_X_three : bigonSubst (X 3) = X 3 := bigonSubst_X_castSucc 3

theorem bigonSubst_X_four : bigonSubst (X 4) = X 4 + X 2 := bigonSubst_X_castSucc 4

theorem bigonSubst_X_five : bigonSubst (X 5) = X 4 + X 2 + A := by
  have h : (5 : Fin 6) ∉ Set.range (Fin.castSucc : Fin 5 → Fin 6) := by
    rw [Set.mem_range, Fin.exists_castSucc_eq, not_not]
    rfl
  rw [bigonSubst, AlgHom.comp_apply, substOutside_X_of_notMem _ h, map_sub, map_add,
    bigonShift_X, bigonShift_X, bigonShift_X, A]
  simp
  ring

/-! ### The normal form -/

/-- **The normal form of the wiring of two strands of opposite directions that cross twice.**
The complex of the wiring with a negative crossing at the variables `(x₄, x₃, x₀, x₅)` and a
positive crossing at the variables `(x₅, x₂, x₁, x₄)`, over its four ends `x₀, …, x₃`, is
equivalent to the normal form `KhovanovRozansky.bigonNormalPiece`, a tensor product of two
complexes of Koszul factorizations of rank one and one Koszul factorization over the polynomial
ring in `x₀, …, x₃` and `y`, seen over the four ends. -/
theorem complexEquiv_wiringComplex_bigon_normal (n : ℕ) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing false (4 : Fin 6) 3 0 5, .crossing true 5 2 1 4]
        (Fin.castLE (by norm_num) : Fin 4 → Fin 6) (strandPotential n 2))
      (((ofEqFunctor (bigonNormalPiece_fst n) ⋙
          restrictFunctor (Fin.castSucc : Fin 4 → Fin 5) (Fin.castSucc_injective 4) n
            (strandPotential n 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (bigonNormalPiece n).2) := by
  -- the two inclusions of the variables and the polynomial `c`
  have hf : Function.Injective (Fin.castSucc : Fin 5 → Fin 6) := Fin.castSucc_injective 5
  have hi₀ : ∀ i : Fin 6, i ∉ Set.range (Fin.castSucc : Fin 5 → Fin 6) ↔ i = 5 := by
    intro i
    rw [Set.mem_range, Fin.exists_castSucc_eq, not_not]
    rfl
  have hc : HasDegree (X 4 + X 3 - X 0 : MvPolynomial (Fin 5) ℚ) 2 :=
    ((HasDegree.X 4).add (HasDegree.X 3)).sub (HasDegree.X 0)
  have hσ := hasDegree_substOutside_X hf hc
  have h4 : (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 := rfl
  have h3 : (Fin.castSucc (3 : Fin 5) : Fin 6) = 3 := rfl
  have h2 : (Fin.castSucc (2 : Fin 5) : Fin 6) = 2 := rfl
  have h1 : (Fin.castSucc (1 : Fin 5) : Fin 6) = 1 := rfl
  have h0 : (Fin.castSucc (0 : Fin 5) : Fin 6) = 0 := rfl
  -- the normal forms of the two crossings
  have ha₁ : HasDegree (-(wideEdgeU₁ n (X 4) (X 3) (X 0) (X 5)
      + X 4 * wideEdgeU₂ n (X 4) (X 3) (X 0) (X 5)) : MvPolynomial (Fin 6) ℚ) (2 * n) :=
    ((hasDegree_wideEdgeU₁ n _ _ _ _).add (((HasDegree.X _).mul
      (hasDegree_wideEdgeU₂ n _ _ _ _)).congr (by ring))).neg
  have hb₁ : HasDegree (X 5 - rename (Fin.castSucc : Fin 5 → Fin 6) (X 4 + X 3 - X 0)
      : MvPolynomial (Fin 6) ℚ) (2 * (n + 1) - 2 * n) :=
    ((HasDegree.X 5).sub (hc.rename _)).congr (by ring)
  have eb₁ : (X 5 - rename (Fin.castSucc : Fin 5 → Fin 6) (X 4 + X 3 - X 0)
      : MvPolynomial (Fin 6) ℚ) = -1 * (X 4 + X 3 - X 0 - X 5) := by
    simp only [map_add, map_sub, rename_X]
    rw [h4, h3, h0]
    ring
  have E₁ := PieceCode.equiv_piece_crossing (n := n) (i₁ := (4 : Fin 6)) (i₂ := 3) (i₃ := 0)
    (i₄ := 5) (ε := -1) false ha₁ hb₁ (Or.inr rfl) (neg_one_mul _).symm eb₁
  have ha₂ : HasDegree (wideEdgeU₁ n (X 5) (X 2) (X 1) (X 4)
      + X 5 * wideEdgeU₂ n (X 5) (X 2) (X 1) (X 4) : MvPolynomial (Fin 6) ℚ) (2 * n) :=
    (hasDegree_wideEdgeU₁ n _ _ _ _).add (((HasDegree.X _).mul
      (hasDegree_wideEdgeU₂ n _ _ _ _)).congr (by ring))
  have hb₂ : HasDegree (X 5 + X 2 - X 1 - X 4 : MvPolynomial (Fin 6) ℚ)
      (2 * (n + 1) - 2 * n) :=
    ((((HasDegree.X 5).add (HasDegree.X 2)).sub (HasDegree.X 1)).sub (HasDegree.X 4)).congr
      (by ring)
  have E₂ := PieceCode.equiv_piece_crossing (n := n) (i₁ := (5 : Fin 6)) (i₂ := 2) (i₃ := 1)
    (i₄ := 4) (ε := 1) true ha₂ hb₂ (Or.inl rfl) (one_mul _).symm (one_mul _).symm
  -- the potential of the wiring
  have hw : (wiringPiece n [PieceCode.crossing false (4 : Fin 6) 3 0 5,
      .crossing true 5 2 1 4]).1 = rename ((Fin.castSucc : Fin 5 → Fin 6)
        ∘ (Fin.castSucc : Fin 4 → Fin 5)) (strandPotential n 2) := by
    rw [← rename_rename, rename_castSucc_strandPotential]
    show crossingPotential n (4 : Fin 6) 3 0 5 + crossingPotential n (5 : Fin 6) 2 1 4 = _
    unfold crossingPotential Bigon.w
    simp only [map_add, map_sub, map_pow, rename_X]
    rw [h3, h2, h1, h0]
    ring
  -- the images of the entries of the rows
  have eβ₁ : (X 4 - d : MvPolynomial (Fin 5) ℚ) = bigonSubst (X 4 - X 0) := by
    rw [map_sub, bigonSubst_X_four, bigonSubst_X_zero, d]
    ring
  have eγ₁ : A = bigonSubst (X 5 - X 4) := by
    rw [map_sub, bigonSubst_X_four, bigonSubst_X_five]
    ring
  have eβ₂ : (X 4 + e : MvPolynomial (Fin 5) ℚ) = bigonSubst (X 5 - X 1) := by
    rw [map_sub, bigonSubst_X_five, bigonSubst_X_one, e]
    ring
  have eγ₂ : -A = bigonSubst (X 4 - X 5) := by
    rw [map_sub, bigonSubst_X_four, bigonSubst_X_five]
    ring
  have ee : e = bigonSubst (X 5 + X 2 - X 1 - X 4) := by
    rw [map_sub, map_sub, map_add, bigonSubst_X_four, bigonSubst_X_five, bigonSubst_X_one,
      bigonSubst_X_two, e]
    ring
  have eα₁ : -f0 n = bigonSubst (wideEdgeU₂ n (X 4) (X 3) (X 0) (X 5)) := by
    have H := congrArg bigonSubst (crossingRowPotential_add (n := n) (i₁ := (4 : Fin 6))
      (i₂ := 3) (i₃ := 0) (i₄ := 5) (Or.inr rfl) (neg_one_mul _).symm eb₁)
    have hb : bigonSubst (X 5 - rename (Fin.castSucc : Fin 5 → Fin 6) (X 4 + X 3 - X 0)) = 0 := by
      rw [bigonSubst, AlgHom.comp_apply, substOutside_X_sub_rename _ hf ((hi₀ 5).2 rfl),
        map_zero]
    unfold crossingRowPotential crossingPotential at H
    rw [map_add, map_mul (f := bigonSubst) (-_) _, hb, mul_zero, add_zero, map_mul, map_mul,
      ← eβ₁, ← eγ₁] at H
    simp only [map_sub, map_add, map_pow, bigonSubst_X_four, bigonSubst_X_five,
      bigonSubst_X_three, bigonSubst_X_zero] at H
    rw [potential_crossing_one, ← sub_mul_f0] at H
    refine mul_right_cancel₀ (mul_ne_zero X_sub_d_ne_zero A_ne_zero) ?_
    linear_combination -H
  -- the rows after the two base changes
  have hψ := hasDegree_bigonShift_X
  have hα₁ := hasDegree_wideEdgeU₂ n (4 : Fin 6) 3 0 5
  have hβ₁ : HasDegree (X 4 - X 0 : MvPolynomial (Fin 6) ℚ) 2 :=
    (HasDegree.X 4).sub (HasDegree.X 0)
  have hγ₁ : HasDegree (X 5 - X 4 : MvPolynomial (Fin 6) ℚ) 2 :=
    (HasDegree.X 5).sub (HasDegree.X 4)
  have hα₂ := hasDegree_wideEdgeU₂ n (5 : Fin 6) 2 1 4
  have hβ₂ : HasDegree (X 5 - X 1 : MvPolynomial (Fin 6) ℚ) 2 :=
    (HasDegree.X 5).sub (HasDegree.X 1)
  have hγ₂ : HasDegree (X 4 - X 5 : MvPolynomial (Fin 6) ℚ) 2 :=
    (HasDegree.X 4).sub (HasDegree.X 5)
  have T₁ : (((koszulRowPiece hα₁ hβ₁ hγ₁ false).baseChange _ hσ).baseChange
      bigonShift.toAlgHom hψ).Equiv (bigonRowP n) :=
    ((Piece.equiv_baseChange_koszulRowPiece _ hσ hα₁ hβ₁ hγ₁ (hα₁.map_algHom _ hσ)
      (hβ₁.map_algHom _ hσ) (hγ₁.map_algHom _ hσ) rfl rfl rfl false).baseChange _ hψ).trans
      (Piece.equiv_baseChange_koszulRowPiece _ hψ _ _ _ (hasDegree_f0 n).neg
        ((HasDegree.X 4).sub hasDegree_d) hasDegree_A eα₁ eβ₁ eγ₁ false)
  have hα₂' := (hα₂.map_algHom _ hσ).map_algHom _ hψ
  have T₂ : (((koszulRowPiece hα₂ hβ₂ hγ₂ true).baseChange _ hσ).baseChange
      bigonShift.toAlgHom hψ).Equiv
      (koszulRowPiece hα₂' ((HasDegree.X 4).add hasDegree_e) hasDegree_A.neg true) :=
    ((Piece.equiv_baseChange_koszulRowPiece _ hσ hα₂ hβ₂ hγ₂ (hα₂.map_algHom _ hσ)
      (hβ₂.map_algHom _ hσ) (hγ₂.map_algHom _ hσ) rfl rfl rfl true).baseChange _ hψ).trans
      (Piece.equiv_baseChange_koszulRowPiece _ hψ _ _ _ hα₂'
        ((HasDegree.X 4).add hasDegree_e) hasDegree_A.neg rfl eβ₂ eγ₂ true)
  have ha₂' := (ha₂.map_algHom _ hσ).map_algHom _ hψ
  have he' : HasDegree e (2 * (n + 1) - 2 * n) := hasDegree_e.congr (by ring)
  have T₃ : (((Piece.ofFactorization (koszul n _ _ (2 * n) ha₂ hb₂)).baseChange _ hσ).baseChange
      bigonShift.toAlgHom hψ).Equiv (Piece.ofFactorization (koszul n _ e (2 * n) ha₂' he')) :=
    ((Piece.equiv_baseChange_ofFactorization_koszul _ hσ ha₂ hb₂ (ha₂.map_algHom _ hσ)
      (hb₂.map_algHom _ hσ) rfl rfl).baseChange _ hψ).trans
      (Piece.equiv_baseChange_ofFactorization_koszul _ hψ _ _ ha₂' he' rfl ee)
  -- the row operation on the second crossing
  have hwQ : -f2 n * (X 4 * -A) + p n * e
      = bigonSubst (wideEdgeU₂ n (X 5) (X 2) (X 1) (X 4)) * ((X 4 + e) * -A)
        + bigonSubst (wideEdgeU₁ n (X 5) (X 2) (X 1) (X 4)
          + X 5 * wideEdgeU₂ n (X 5) (X 2) (X 1) (X 4)) * e := by
    have H := congrArg bigonSubst (crossingRowPotential_add (n := n) (i₁ := (5 : Fin 6))
      (i₂ := 2) (i₃ := 1) (i₄ := 4) (Or.inl rfl) (one_mul _).symm (one_mul _).symm)
    unfold crossingRowPotential crossingPotential at H
    rw [map_add, map_mul, map_mul, map_mul, ← eβ₂, ← eγ₂, ← ee] at H
    simp only [map_sub, map_add, map_pow, bigonSubst_X_four, bigonSubst_X_five,
      bigonSubst_X_two, bigonSubst_X_one] at H
    rw [potential_crossing_two, ← mul_f2] at H
    rw [map_add]
    linear_combination -H
  have TQ : ((bigonRowQ n).tensor (Piece.ofFactorization (bigonRowK n))).Equiv
      ((koszulRowPiece hα₂' ((HasDegree.X 4).add hasDegree_e) hasDegree_A.neg true).tensor
        (Piece.ofFactorization (koszul n _ e (2 * n) ha₂' he'))) :=
    (Piece.Equiv.of_ofEq hwQ (complexEquiv_koszulRowComplex_tensor (hasDegree_f2 n).neg
      (HasDegree.X 4) hasDegree_A.neg hasDegree_e hα₂' (hasDegree_p n) he' ha₂' he' hwQ
      isRelPrime_mul_e true) :)
  -- the tensor product of the wiring, with the factor that excludes `x₅` on the right
  have E : (wiringPiece n [PieceCode.crossing false (4 : Fin 6) 3 0 5,
      .crossing true 5 2 1 4]).Equiv
      (((koszulRowPiece hα₁ hβ₁ hγ₁ false).tensor ((koszulRowPiece hα₂ hβ₂ hγ₂ true).tensor
        (Piece.ofFactorization (koszul n _ _ (2 * n) ha₂ hb₂)))).tensor
        (Piece.ofFactorization (koszul n _ _ (2 * n) ha₁ hb₁))) :=
    ((E₁.tensor E₂).trans (Piece.tensor_assoc _ _ _).equiv).trans
      (((Piece.Equiv.refl _).tensor (Piece.tensor_comm _ _).equiv).trans
        (Piece.tensor_assoc _ _ _).equiv.symm)
  exact complexEquiv_wiringComplex_of_exclusion _ _ hf hi₀ hc ha₁ hb₁ _
    (Fin.castSucc_injective 4) _ hw _ E bigonShift hψ bigonShift_X_castSucc
    (bigonNormalPiece_fst n)
    ((Piece.equiv_baseChange_baseChange_tensor _ hσ _ hψ _ _).trans
      (T₁.tensor ((Piece.equiv_baseChange_baseChange_tensor _ hσ _ hψ _ _).trans
        ((T₂.tensor T₃).trans TQ.symm))))

end KhovanovRozansky
