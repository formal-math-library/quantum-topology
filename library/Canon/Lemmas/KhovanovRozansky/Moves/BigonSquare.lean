import Canon.Lemmas.KhovanovRozansky.Moves.BigonRows
import Canon.Lemmas.KhovanovRozansky.Moves.BigonCompanion
import Canon.Lemmas.MatrixFactorization.RowExclusionSquare
import Canon.Lemmas.MatrixFactorization.KoszulRowMatrix
import Canon.Lemmas.MatrixFactorization.OfMatrixSign

/-!
# The square of the antiparallel bigon over the four ends

The normal form of the wiring of move IIb is a tensor product `P ⊗ Q ⊗ {p, e}` over the
polynomial ring in the four ends `x₀, …, x₃` and an inner variable `y = x₄`
(`Canon/Lemmas/KhovanovRozansky/Moves/BigonRows.lean`).  The two complexes `P` and `Q` have two
terms each, all Koszul factorizations of rank one, and the first entries `-f0` and `-f0 (y - d)`
of the two rows of `P` are, up to the constant `-(k + 2)`, monic in `y`.  Excluding `y` through
these entries (`Canon/Lemmas/MatrixFactorization/RowExclusionSquare.lean`) turns `P ⊗ Q`,
regarded over the polynomial ring in the four ends, into a square of shifted base changes of
the two terms of `Q` to the quotients by `f0` and by `F0 = (y - d) f0`.

This file identifies that square with the finite model of
`Canon/Lemmas/KhovanovRozansky/Moves/BigonModel.lean`: its four vertices are the factorizations
`L`, `N` of the model over the two quotients, in the bases `1, y, …`, and its edges are the
maps `(y, -1)` and `-(y - δ)` of the model.

## Main definitions and results

* `KhovanovRozansky.bigonRow_potential`: the potential of `P ⊗ Q` is the potential of the model.
* `KhovanovRozansky.bigonRep₀`, `bigonRep₁`, `bigonDivision₀`, `bigonDivision₁`: the quotients
  by the monic forms of `f0` and of `F0`, with division by the first entries of the rows of `P`.
* `KhovanovRozansky.bigonSquare`: the splitting of `P ⊗ Q` over the four ends into a square.
* `KhovanovRozansky.bigonSquareIso`: its vertices are the vertices of the finite model.
* `KhovanovRozansky.bigonSquare_mat_snd`, `bigonSquare_mat_fst`: its edges are the edges of the
  finite model.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {A A' B B' : C}

/-- A functor takes a morphism that corresponds to `g` under two isomorphisms to the conjugate
of the image of `g` by the images of the isomorphisms. -/
theorem map_eq_mapIso_hom_comp_of_comp_eq (e : A ≅ A') (e' : B ≅ B') {f : A ⟶ B} {g : A' ⟶ B'}
    (h : f ≫ e'.hom = e.hom ≫ g) :
    Φ.map f = (Φ.mapIso e).hom ≫ Φ.map g ≫ (Φ.mapIso e').inv := by
  have hf : f = e.hom ≫ g ≫ e'.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hf, Functor.map_comp, Functor.map_comp]
  rfl

end CategoryTheory.Functor

namespace KhovanovRozansky

open complex Bigon

variable (k : ℕ)

/-- The sum of the potentials of the first two factors of the normal form is the potential of
the finite model, in the five variables. -/
theorem bigonRow_potential :
    -f0 (k + 1) * ((X 4 - d) * A) + -f2 (k + 1) * (X 4 * -A)
      = rename Fin.castSucc (Bigon.data k).w := by
  rw [Bigon.rename_data_w, ← Bigon.F2_sub_F0, ← Bigon.sub_mul_f0, ← Bigon.mul_f2]
  ring

/-- The potential of the second factor of the normal form and a multiple of the monic form of
`f0` add up to the potential of the finite model. -/
theorem bigonRow_potential₀ :
    -f2 (k + 1) * (X 4 * -A)
        + -C ((k : ℚ) + 2) * ((X 4 - d) * A) * monicOutside Fin.castSucc 4 (f0Coeff k)
      = rename Fin.castSucc (Bigon.data k).w := by
  rw [← bigonRow_potential, f0_eq_monicOutside]
  ring

/-- The potential of the second factor of the normal form and a multiple of the monic form of
`F0` add up to the potential of the finite model. -/
theorem bigonRow_potential₁ :
    -f2 (k + 1) * (X 4 * -A) + -C ((k : ℚ) + 2) * A * monicOutside Fin.castSucc 4 (F0Coeff k)
      = rename Fin.castSucc (Bigon.data k).w := by
  rw [← bigonRow_potential, f0_eq_monicOutside, monicOutside_F0Coeff]
  ring

/-- The regular representation of the polynomial ring in the five variables on its quotient by
the monic form of `f0`, a free module of rank `k` over the polynomial ring in the four ends, as
a representation that takes the potential of the second factor of the normal form to the
potential of the finite model. -/
noncomputable def bigonRep₀ :
    MatRep (Fin 5) (Fin 4) (-f2 (k + 1) * (X 4 * -A)) (Bigon.data k).w :=
  companionRep (Fin.castSucc_injective 4) notMem_range_castSucc_iff (f0Coeff k)
    (hasDegree_f0Coeff k) (bigonRow_potential₀ k)

/-- The regular representation of the polynomial ring in the five variables on its quotient by
the monic form of `F0 = (y - d) f0`, a free module of rank `k + 1` over the polynomial ring in
the four ends. -/
noncomputable def bigonRep₁ :
    MatRep (Fin 5) (Fin 4) (-f2 (k + 1) * (X 4 * -A)) (Bigon.data k).w :=
  companionRep (Fin.castSucc_injective 4) notMem_range_castSucc_iff (F0Coeff k)
    (hasDegree_F0Coeff k) (bigonRow_potential₁ k)

/-- Division with remainder by `-f0`, the first entry of the first row of `P`. -/
noncomputable def bigonDivision₀ : (bigonRep₀ k).Division Fin.castSucc (-f0 (k + 1)) :=
  ((companionDivision (Fin.castSucc_injective 4) notMem_range_castSucc_iff (f0Coeff k)
      (hasDegree_f0Coeff k) (bigonRow_potential₀ k)).constMul (q := -((k : ℚ) + 2))
      (neg_ne_zero.2 (natCast_add_two_ne_zero k))).ofEq (by
    rw [f0_eq_monicOutside, C_neg, neg_mul])

/-- Division with remainder by `-f0 (y - d)`, the first entry of the second row of `P`. -/
noncomputable def bigonDivision₁ :
    (bigonRep₁ k).Division Fin.castSucc (-f0 (k + 1) * (X 4 - d)) :=
  ((companionDivision (Fin.castSucc_injective 4) notMem_range_castSucc_iff (F0Coeff k)
      (hasDegree_F0Coeff k) (bigonRow_potential₁ k)).constMul (q := -((k : ℚ) + 2))
      (neg_ne_zero.2 (natCast_add_two_ne_zero k))).ofEq (by
    rw [f0_eq_monicOutside, monicOutside_F0Coeff, C_neg]
    ring)

/-- The matrix of the multiplication by `y - d` from the quotient by the monic form of `f0` to
the quotient by the monic form of `F0`, in the bases `1, y, …`. -/
theorem bigonDivision_mulMatrix :
    (bigonDivision₀ k).mulMatrix (bigonDivision₁ k) (X 4 - d)
      = quotMat ((Bigon.data k).poly true) k (k + 1)
        (Polynomial.C (C 1) * (Polynomial.X - Polynomial.C (Bigon.data k).δ)) := by
  have h := companionDivision_mulMatrix_eval₂ (Fin.castSucc_injective 4)
    notMem_range_castSucc_iff (f0Coeff k) (hasDegree_f0Coeff k) (F0Coeff k)
    (hasDegree_F0Coeff k) (bigonRow_potential₀ k) (bigonRow_potential₁ k)
    (Polynomial.C (C 1) * (Polynomial.X - Polynomial.C (Bigon.data k).δ))
  rw [← X_sub_d_eq_eval₂, companionPolynomial_F0Coeff] at h
  exact h

/-- The splitting of the tensor product of the first two factors of the normal form, regarded
over the polynomial ring in the four ends, over the four vertices of a square: the shifts of the
base changes of the two terms of `Q` to the quotients by the monic forms of `f0` and of `F0`. -/
noncomputable def bigonSquare :
    Splitting (restrictHmfComplex (Fin.castSucc_injective 4) (bigonRow_potential k)
      (tensorComplex (bigonRowP (k + 1)).2 (bigonRowQ (k + 1)).2)) (Bool × Bool) :=
  (bigonDivision₀ k).exclusionSquare (bigonDivision₁ k) (Fin.castSucc_injective 4)
    (hasDegree_f0 (k + 1)).neg
    ((((HasDegree.X 4).sub hasDegree_d).mul hasDegree_A).congr (by ring))
    (((hasDegree_f0 (k + 1)).neg.mul ((HasDegree.X 4).sub hasDegree_d)).congr (by ring))
    (hasDegree_A.congr (by ring)) rfl (mul_assoc _ _ _) (bigonRow_potential k)
    (-1 + ((k + 1 : ℕ) : ℤ)) (((k + 1 : ℕ) : ℤ) - 1) 1 (X 4 - d)
    (HasDegree.one.congr (by ring)) (((HasDegree.X 4).sub hasDegree_d).congr (by ring))
    (by ring) (by ring)
    (koszulRowChiZero (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4) hasDegree_A.neg)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (show (ComplexShape.up ℤ).Rel 0 1 by simp)

/-- The first term `{-f2 y, -A}{1 - n}` of `Q` on the quotient by the monic form of `f0` is the
vertex `L` of the finite model: the even part is multiplied by `-1`. -/
noncomputable def bigonVertexIso₀₀ :
    ((koszulRowZero (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4)
        hasDegree_A.neg).gradingShift (1 - ((k + 1 : ℕ) : ℤ))).matBaseChange
      ((bigonRep₀ k).degShift (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
        + (-1 + ((k + 1 : ℕ) : ℤ))))
      ≅ (Bigon.data k).L false :=
  matBaseChangeKoszulRowIso _ _ _ (mul_assoc _ _ _) (1 - ((k + 1 : ℕ) : ℤ))
    ≪≫ GradedFactorization.isoOfMatrixSMul (-1) 1 (by norm_num) (by norm_num)
      (fun (i : Fin k) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
            + (-1 + ((k + 1 : ℕ) : ℤ))) + (1 - ((k + 1 : ℕ) : ℤ))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ) + 2)
        ring)
      (fun (i : Fin k) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
            + (-1 + ((k + 1 : ℕ) : ℤ))) + (1 - ((k + 1 : ℕ) : ℤ))
            + (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ) + 2) + 1 - ((k + 1 : ℕ) : ℤ)
        ring)
      (C_one_smul_eq_C_neg_one_smul (Bigon.companionAlgHom_f0Coeff_neg_f2_mul_X k))
      (C_neg_one_smul_eq_C_one_smul (Bigon.companionAlgHom_f0Coeff_neg_A k))

/-- The second term `{-f2, -y A}{-1 - n}` of `Q` on the quotient by the monic form of `f0` is
the vertex `N` of the finite model. -/
noncomputable def bigonVertexIso₀₁ :
    ((koszulRowOne (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4)
        hasDegree_A.neg).gradingShift (-1 + -((k + 1 : ℕ) : ℤ))).matBaseChange
      ((bigonRep₀ k).degShift (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
        + (-1 + ((k + 1 : ℕ) : ℤ))))
      ≅ (Bigon.data k).N false :=
  matBaseChangeKoszulRowIso _ _ _ rfl (-1 + -((k + 1 : ℕ) : ℤ))
    ≪≫ GradedFactorization.isoOfMatrixSMul 1 1 (by norm_num) (by norm_num)
      (fun (i : Fin k) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
            + (-1 + ((k + 1 : ℕ) : ℤ))) + (-1 + -((k + 1 : ℕ) : ℤ))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ) + 2) - 2
        ring)
      (fun (i : Fin k) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
            + (-1 + ((k + 1 : ℕ) : ℤ))) + (-1 + -((k + 1 : ℕ) : ℤ))
            + (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ) + 2) + 1 - ((k + 1 : ℕ) : ℤ)
        ring)
      (congrArg _ (Bigon.companionAlgHom_f0Coeff_neg_f2 k))
      (congrArg _ (Bigon.companionAlgHom_f0Coeff_X_mul_neg_A k))

/-- The first term `{-f2 y, -A}{1 - n}` of `Q` on the quotient by the monic form of `F0` is the
vertex `L` of the finite model: the odd part is multiplied by `-1`. -/
noncomputable def bigonVertexIso₁₀ :
    ((koszulRowZero (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4)
        hasDegree_A.neg).gradingShift (1 - ((k + 1 : ℕ) : ℤ))).matBaseChange
      ((bigonRep₁ k).degShift (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)
        + (((k + 1 : ℕ) : ℤ) - 1)))
      ≅ (Bigon.data k).L true :=
  matBaseChangeKoszulRowIso _ _ _ (mul_assoc _ _ _) (1 - ((k + 1 : ℕ) : ℤ))
    ≪≫ GradedFactorization.isoOfMatrixSMul 1 (-1) (by norm_num) (by norm_num)
      (fun (i : Fin (k + 1)) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)
            + (((k + 1 : ℕ) : ℤ) - 1)) + (1 - ((k + 1 : ℕ) : ℤ))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ))
        ring)
      (fun (i : Fin (k + 1)) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)
            + (((k + 1 : ℕ) : ℤ) - 1)) + (1 - ((k + 1 : ℕ) : ℤ))
            + (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ)) + 1 - ((k + 1 : ℕ) : ℤ)
        ring)
      (C_neg_one_smul_eq_C_one_smul (Bigon.companionAlgHom_F0Coeff_neg_f2_mul_X k))
      (C_one_smul_eq_C_neg_one_smul (Bigon.companionAlgHom_F0Coeff_neg_A k))

/-- The second term `{-f2, -y A}{-1 - n}` of `Q` on the quotient by the monic form of `F0` is
the vertex `N` of the finite model. -/
noncomputable def bigonVertexIso₁₁ :
    ((koszulRowOne (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4)
        hasDegree_A.neg).gradingShift (-1 + -((k + 1 : ℕ) : ℤ))).matBaseChange
      ((bigonRep₁ k).degShift (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)
        + (((k + 1 : ℕ) : ℤ) - 1)))
      ≅ (Bigon.data k).N true :=
  matBaseChangeKoszulRowIso _ _ _ rfl (-1 + -((k + 1 : ℕ) : ℤ))
    ≪≫ GradedFactorization.isoOfMatrixSMul 1 1 (by norm_num) (by norm_num)
      (fun (i : Fin (k + 1)) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)
            + (((k + 1 : ℕ) : ℤ) - 1)) + (-1 + -((k + 1 : ℕ) : ℤ))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ)) - 2
        ring)
      (fun (i : Fin (k + 1)) => by
        show 2 * ((i : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)
            + (((k + 1 : ℕ) : ℤ) - 1)) + (-1 + -((k + 1 : ℕ) : ℤ))
            + (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2))
          = 2 * ((i : ℕ) : ℤ) + (1 - ((k + 1 : ℕ) : ℤ)) + 1 - ((k + 1 : ℕ) : ℤ)
        ring)
      (congrArg _ (Bigon.companionAlgHom_F0Coeff_neg_f2 k))
      (congrArg _ (Bigon.companionAlgHom_F0Coeff_X_mul_neg_A k))

/-- Under the isomorphisms with the vertices of the finite model, the map `(y, 1)` of `Q` on the
quotient by the monic form of `F0` is the map `(y, -1) : L → N` of the model. -/
theorem bigonVertexIso₁_naturality :
    GradedFactorization.matBaseChangeMap
        ((bigonRep₁ k).degShift (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)
          + (((k + 1 : ℕ) : ℤ) - 1)))
        (koszulRowChiZero (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4) hasDegree_A.neg)
        ≫ (bigonVertexIso₁₁ k).hom
      = (bigonVertexIso₁₀ k).hom ≫ (Bigon.data k).q true 1 := by
  have k₀ : ((C 1 : MvPolynomial (Fin 4) ℚ)
        • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ)))
        * companionAlgHom Fin.castSucc (F0Coeff k) (X 4)
      = quotMat ((Bigon.data k).poly true) (k + 1) (k + 1) (Polynomial.C (C 1) * Polynomial.X)
        * ((C 1 : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ))) := by
    rw [C_one_smul_one, Matrix.one_mul, Matrix.mul_one, Bigon.companionAlgHom_F0Coeff_X]
  have k₁ : ((C 1 : MvPolynomial (Fin 4) ℚ)
        • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ)))
        * companionAlgHom Fin.castSucc (F0Coeff k) 1
      = ((-C 1 : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ)))
        * ((C (-1) : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ))) := by
    rw [map_one (companionAlgHom Fin.castSucc (F0Coeff k)), neg_smul, C_one_smul_one,
      C_neg_one_smul_one, neg_mul_neg, Matrix.one_mul]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (matBaseChangeMap_koszulHom_comp_matBaseChangeKoszulRowIso_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (GradedFactorization.comp_eq_comp_of_fromBlocks k₀ k₁ rfl rfl rfl rfl)

/-- Under the isomorphisms with the vertices of the finite model, the map `(y, 1)` of `Q` on the
quotient by the monic form of `f0` is the negative of the map `(y, -1) : L → N` of the model. -/
theorem bigonVertexIso₀_naturality :
    GradedFactorization.matBaseChangeMap
        ((bigonRep₀ k).degShift (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
          + (-1 + ((k + 1 : ℕ) : ℤ))))
        (koszulRowChiZero (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4) hasDegree_A.neg)
        ≫ (bigonVertexIso₀₁ k).hom
      = -((bigonVertexIso₀₀ k).hom ≫ (Bigon.data k).q false 1) := by
  have k₀ : ((C 1 : MvPolynomial (Fin 4) ℚ)
        • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ)))
        * companionAlgHom Fin.castSucc (f0Coeff k) (X 4)
      = -(quotMat ((Bigon.data k).poly false) k k (Polynomial.C (C 1) * Polynomial.X)
        * ((C (-1) : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ)))) := by
    rw [C_one_smul_one, Matrix.one_mul, C_neg_one_smul_one, Matrix.mul_neg, Matrix.mul_one,
      neg_neg, Bigon.companionAlgHom_f0Coeff_X]
  have k₁ : ((C 1 : MvPolynomial (Fin 4) ℚ)
        • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ)))
        * companionAlgHom Fin.castSucc (f0Coeff k) 1
      = -(((-C 1 : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ)))
        * ((C 1 : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ)))) := by
    rw [map_one (companionAlgHom Fin.castSucc (f0Coeff k)), neg_smul, C_one_smul_one,
      Matrix.one_mul, Matrix.mul_one, neg_neg]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (matBaseChangeMap_koszulHom_comp_matBaseChangeKoszulRowIso_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Preadditive.comp_neg _ _)
  exact congrArg (_ ≫ ·)
    (GradedFactorization.comp_eq_neg_comp_of_fromBlocks k₀ k₁ rfl rfl rfl rfl)

/-- Under the isomorphisms with the vertices of the finite model, the multiplication by `y - d`
from the quotient by the monic form of `f0` to the quotient by the monic form of `F0`, on the
first term of `Q`, is the map `-(y - δ) : L → L` of the model. -/
theorem bigonVertexIso_mulHom
    (hdvd : -f0 (k + 1) * (X 4 - d) ∣ (X 4 - d) * -f0 (k + 1))
    (hdeg : HasDegree (X 4 - d : MvPolynomial (Fin 5) ℚ)
      ((((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2) + (-1 + ((k + 1 : ℕ) : ℤ)))
        - (((k + 1 : ℕ) : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ) + (((k + 1 : ℕ) : ℤ) - 1)))) :
    matBaseChangeHom ((bigonDivision₀ k).mulHom (bigonDivision₁ k) hdvd hdeg)
        ((koszulRowZero (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4)
          hasDegree_A.neg).gradingShift (1 - ((k + 1 : ℕ) : ℤ)))
        ≫ (bigonVertexIso₁₀ k).hom
      = (bigonVertexIso₀₀ k).hom ≫ (Bigon.data k).pL (-1) := by
  have key : ∀ Θ : Matrix (Fin (k + 1)) (Fin k) (MvPolynomial (Fin 4) ℚ),
      Θ = quotMat ((Bigon.data k).poly true) k (k + 1)
        (Polynomial.C (C 1) * (Polynomial.X - Polynomial.C (Bigon.data k).δ)) →
      ((C 1 : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ))) * Θ
        = quotMat ((Bigon.data k).poly true) k (k + 1)
            (Polynomial.C (C (-1)) * (Polynomial.X - Polynomial.C (Bigon.data k).δ))
          * ((C (-1) : MvPolynomial (Fin 4) ℚ)
            • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ))) ∧
      ((C (-1) : MvPolynomial (Fin 4) ℚ)
          • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin 4) ℚ))) * Θ
        = quotMat ((Bigon.data k).poly true) k (k + 1)
            (Polynomial.C (C (-1)) * (Polynomial.X - Polynomial.C (Bigon.data k).δ))
          * ((C 1 : MvPolynomial (Fin 4) ℚ)
            • (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 4) ℚ))) := by
    rintro Θ rfl
    rw [quotMat_C_mul, quotMat_C_mul, C_one_smul_one, C_one_smul_one, C_neg_one_smul_one,
      C_neg_one_smul_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, Matrix.one_mul, C_neg, neg_smul, neg_neg]
    exact ⟨rfl, rfl⟩
  obtain ⟨k₀, k₁⟩ := key _ (bigonDivision_mulMatrix k)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (matBaseChangeHom_comp_matBaseChangeKoszulRowIso_hom _ _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (GradedFactorization.comp_eq_comp_of_fromBlocks k₀ k₁ rfl rfl rfl rfl)

/-- The vertices of the square of the first two factors of the normal form are the images of
the vertices of the finite model, by the shift followed by the passage to the homotopy
category. -/
noncomputable def bigonSquareIso : ∀ t : Bool × Bool,
    (bigonSquare k).obj t ≅ (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
      ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).obj ((Bigon.data k).vertex t)
  | (false, false) => (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
      ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).mapIso (bigonVertexIso₀₀ k)
  | (false, true) => (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
      ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).mapIso (bigonVertexIso₀₁ k)
  | (true, false) => (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
      ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).mapIso (bigonVertexIso₁₀ k)
  | (true, true) => (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
      ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).mapIso (bigonVertexIso₁₁ k)

/-- The edges of the square in the direction of `Q` are the maps `(y, -1) : L → N` of the finite
model. -/
theorem bigonSquare_mat_snd (b : Bool) :
    (bigonSquare k).mat (b, false) (b, true)
      = (bigonSquareIso k (b, false)).hom
        ≫ (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
          ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).map ((Bigon.data k).q b 1)
        ≫ (bigonSquareIso k (b, true)).inv := by
  cases b
  · refine (MatRep.Division.exclusionSquare_mat_snd_false ..).trans ?_
    have h : GradedFactorization.matBaseChangeMap
          ((bigonRep₀ k).degShift (((k + 1 : ℕ) : ℤ) + 1 - (2 * ((k + 1 : ℕ) : ℤ) - 2)
            + (-1 + ((k + 1 : ℕ) : ℤ))))
          (koszulRowChiZero (k + 1) (hasDegree_f2 (k + 1)).neg (HasDegree.X 4)
            hasDegree_A.neg)
          ≫ (bigonVertexIso₀₁ k).hom
        = (bigonVertexIso₀₀ k).hom ≫ (-(Bigon.data k).q false 1) :=
      (bigonVertexIso₀_naturality k).trans (Preadditive.comp_neg _ _).symm
    have h' := (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
      ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).map_eq_mapIso_hom_comp_of_comp_eq _ _ h
    rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg] at h'
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact (congrArg Neg.neg h').trans (neg_neg _)
  · refine (MatRep.Division.exclusionSquare_mat_snd_true ..).trans ?_
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
    exact (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
      ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).map_eq_mapIso_hom_comp_of_comp_eq _ _
        (bigonVertexIso₁_naturality k)

/-- The edge of the square in the direction of `P` at the first term of `Q` is the map
`-(y - δ) : L → L` of the finite model. -/
theorem bigonSquare_mat_fst :
    (bigonSquare k).mat (false, false) (true, false)
      = (bigonSquareIso k (false, false)).hom
        ≫ (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
          ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).map ((Bigon.data k).pL (-1))
        ≫ (bigonSquareIso k (true, false)).inv := by
  refine (MatRep.Division.exclusionSquare_mat_fst (b' := false) ..).trans ?_
  exact (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
    ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).map_eq_mapIso_hom_comp_of_comp_eq _ _
      (bigonVertexIso_mulHom k _ _)

end KhovanovRozansky
