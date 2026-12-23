/-
Contraction of an arc of a wiring.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.RenameWiring
import Canon.Lemmas.MatrixFactorization.ExclusionComplex
import Canon.Lemmas.MatrixFactorization.RankOneRestrict
import Canon.Lemmas.MatrixFactorization.RestrictComp

/-!
# Contraction of an arc of a wiring

An arc of a wiring between a variable `i` that is not on the boundary and another variable `j`
may be removed, `j` being substituted for `i` in the other factors: the factor of the arc is the
Koszul factorization `{π, xᵢ - xⱼ}` or `{π, xⱼ - xᵢ}`, and the exclusion of the variable `xᵢ`
(Khovanov–Rozansky, Proposition 9) replaces the tensor product with it by the base change along
`xᵢ ↦ xⱼ`.

## Main results

* `MatrixFactorization.complexEquiv_restrict_comp`: restriction of a complex in stages.
* `MatrixFactorization.GradedFactorization.koszulNegIso`: `{a, b} ≅ {-a, -b}`.
* `KhovanovRozansky.complexEquiv_restrict_tensor_koszul`: exclusion of a variable from the
  tensor product of a complex with a Koszul factorization, over a boundary.
* `KhovanovRozansky.complexEquiv_wiringComplex_contract`,
  `KhovanovRozansky.complexEquiv_wiringComplex_contract'`: contraction of an arc from `j` to `i`,
  or from `i` to `j`, where `i` is not on the boundary.
-/

open CategoryTheory MatrixFactorization

namespace MatrixFactorization

variable {ι κ lam : Type} {n : ℕ}

/-- **Restriction in stages.**  The restriction of a complex of graded factorizations along a
composite `g ∘ f₀` of two injections is equivalent (indeed isomorphic) to its restriction along
`g` followed by the restriction along `f₀`. -/
theorem complexEquiv_restrict_comp (g : lam → ι) (hg : Function.Injective g) (f₀ : κ → lam)
    (hf₀ : Function.Injective f₀) (w : MvPolynomial κ ℚ) {W : MvPolynomial ι ℚ}
    (X : CochainComplex (GradedFactorization ι n W) ℤ) (hW : W = MvPolynomial.rename (g ∘ f₀) w)
    (hW' : W = MvPolynomial.rename g (MvPolynomial.rename f₀ w)) :
    ComplexEquiv
      (((ofEqFunctor hW ⋙ restrictFunctor (g ∘ f₀) (hg.comp hf₀) n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X)
      (((restrictFunctor f₀ hf₀ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ofEqFunctor hW' ⋙
            restrictFunctor g hg n (MvPolynomial.rename f₀ w)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X)) := by
  subst hW'
  obtain ⟨α⟩ := nonempty_iso_restrictFunctor_comp (n := n) g hg f₀ hf₀ w
  exact ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).app X)

namespace GradedFactorization

/-- An isomorphism of graded factorizations of two equal potentials from a linear equivalence of
the underlying modules that preserves parity and degree in both directions and commutes with the
differentials. -/
noncomputable def isoOfEqOfLinearEquiv {w w' : MvPolynomial ι ℚ} (h : w' = w)
    {M : GradedFactorization ι n w} {N : GradedFactorization ι n w'}
    (e : M.carrier ≃ₗ[MvPolynomial ι ℚ] N.carrier)
    (he : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg e.toLinearMap 0 0)
    (he' : IsGradedMap N.basis N.parity N.deg M.basis M.parity M.deg e.symm.toLinearMap 0 0)
    (hd : ∀ x, e (M.d x) = N.d (e x)) : M ≅ N.ofEq h :=
  isoOfLinearEquiv (N := N.ofEq h) e he he' hd

/-- The linear automorphism `(x, y) ↦ (x, -y)` of the module of a Koszul factorization. -/
noncomputable def koszulNegEquiv (ι : Type) :
    (Fin 2 → MvPolynomial ι ℚ) ≃ₗ[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  Matrix.toLin'OfInv (M := !![1, 0; 0, -1]) (M' := !![1, 0; 0, -1])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])

/-- The automorphism `(x, y) ↦ (x, -y)` takes every basis element to a rational multiple of
itself. -/
theorem koszulNegEquiv_basisFun (g : Fin 2) :
    koszulNegEquiv ι (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g) =
      (MvPolynomial.C (if g = 0 then 1 else -1) : MvPolynomial ι ℚ) •
        Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g := by
  ext i
  fin_cases g <;> fin_cases i <;> simp [koszulNegEquiv, Matrix.toLin'_apply, Matrix.mulVec]

/-- The inverse of the automorphism `(x, y) ↦ (x, -y)` takes every basis element to a rational
multiple of itself. -/
theorem koszulNegEquiv_symm_basisFun (g : Fin 2) :
    (koszulNegEquiv ι).symm (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g) =
      (MvPolynomial.C (if g = 0 then 1 else -1) : MvPolynomial ι ℚ) •
        Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g := by
  ext i
  fin_cases g <;> fin_cases i <;> simp [koszulNegEquiv, Matrix.toLin'_apply, Matrix.mulVec]

/-- The automorphism `(x, y) ↦ (x, -y)` carries the differential of the Koszul factorization
`{a, b}` to that of `{-a, -b}`. -/
theorem koszulNegEquiv_d (a b : MvPolynomial ι ℚ) (x : Fin 2 → MvPolynomial ι ℚ) :
    koszulNegEquiv ι (Matrix.toLin' !![0, b; a, 0] x) =
      Matrix.toLin' !![0, -b; -a, 0] (koszulNegEquiv ι x) := by
  have h : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) * !![0, b; a, 0] =
      !![0, -b; -a, 0] * !![1, 0; 0, -1] := by
    simp
  show Matrix.toLin' !![1, 0; 0, -1] (Matrix.toLin' !![0, b; a, 0] x) =
    Matrix.toLin' !![0, -b; -a, 0] (Matrix.toLin' !![1, 0; 0, -1] x)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
    ← Matrix.toLin'_mul, h]

/-- **The signs of a Koszul factorization.**  The Koszul factorizations `{a, b}` and `{-a, -b}`
of the potential `a b` are isomorphic, by the map that changes the sign of the odd generator. -/
noncomputable def koszulNegIso (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    koszul n a b k ha hb ≅ (koszul n (-a) (-b) k ha.neg hb.neg).ofEq (neg_mul_neg a b) :=
  isoOfEqOfLinearEquiv (M := koszul n a b k ha hb) (N := koszul n (-a) (-b) k ha.neg hb.neg)
    (neg_mul_neg a b) (koszulNegEquiv ι)
    (isGradedMap_of_apply_basis_eq_smul fun (g : Fin 2) =>
      Or.inr ⟨_, g, koszulNegEquiv_basisFun g, (add_zero _).symm, (add_zero _).symm⟩)
    (isGradedMap_of_apply_basis_eq_smul fun (g : Fin 2) =>
      Or.inr ⟨_, g, koszulNegEquiv_symm_basisFun g, (add_zero _).symm, (add_zero _).symm⟩)
    (koszulNegEquiv_d a b)

end GradedFactorization

/-- The substitution of a variable `x_y` for the only variable `xᵢ` outside the image of `e` is
the renaming of the variables along a retraction `σ` of `e` that takes `i` to `y`. -/
theorem substOutside_X_eq_rename {ι' : Type} {e : ι' → ι} (he : Function.Injective e) {i : ι}
    (hi : ∀ x, x ∉ Set.range e ↔ x = i) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x) :
    substOutside e (MvPolynomial.X (σ i) : MvPolynomial ι' ℚ) = MvPolynomial.rename σ := by
  refine MvPolynomial.algHom_ext fun x => ?_
  by_cases hx : x ∈ Set.range e
  · obtain ⟨z, rfl⟩ := hx
    rw [substOutside_X_apply _ he, MvPolynomial.rename_X, hσe]
  · rw [substOutside_X_of_notMem _ hx, MvPolynomial.rename_X, (hi x).1 hx]

end MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

namespace complex.Piece

/-- A graded factorization placed in degree `0` does not depend, up to isomorphism, on the way
its potential is written. -/
theorem iso_ofFactorization_ofEq {w w' : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (h : w = w') : Iso (ofFactorization (M.ofEq h)) (ofFactorization M) := by
  subst h
  exact Iso.refl _

/-- Isomorphic graded factorizations, placed in degree `0`, are isomorphic complexes. -/
theorem Iso.ofFactorization {w : MvPolynomial ι ℚ} {M N : GradedFactorization ι n w}
    (e : M ≅ N) : Iso (ofFactorization M) (ofFactorization N) :=
  Iso.of_iso ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e)

end complex.Piece

/-- The factor of an arc from `j` to `i` is the Koszul factorization `{π, xᵢ - xⱼ}`. -/
theorem PieceCode.equiv_piece_arc (i j : ι) {b : MvPolynomial ι ℚ}
    (hb : b = MvPolynomial.X i - MvPolynomial.X j) (hbd : HasDegree b (2 * (n + 1) - 2 * n)) :
    ((PieceCode.arc j i).piece n).Equiv
      (complex.Piece.ofFactorization
        (koszul n (arcPoly n (MvPolynomial.X i) (MvPolynomial.X j)) b (2 * n)
          (hasDegree_arcPoly n (HasDegree.X i) (HasDegree.X j)) hbd)) := by
  subst hb
  exact (complex.Piece.iso_ofFactorization_ofEq _ _).equiv

/-- The factor of an arc from `i` to `j` is the Koszul factorization `{-π, xᵢ - xⱼ}`. -/
theorem PieceCode.equiv_piece_arc' (i j : ι) {b : MvPolynomial ι ℚ}
    (hb : b = MvPolynomial.X i - MvPolynomial.X j) (hbd : HasDegree b (2 * (n + 1) - 2 * n)) :
    ((PieceCode.arc i j).piece n).Equiv
      (complex.Piece.ofFactorization
        (koszul n (-arcPoly n (MvPolynomial.X j) (MvPolynomial.X i)) b (2 * n)
          (hasDegree_arcPoly n (HasDegree.X j) (HasDegree.X i)).neg hbd)) := by
  obtain rfl : b = -(MvPolynomial.X j - MvPolynomial.X i) := by rw [hb, neg_sub]
  exact ((complex.Piece.iso_ofFactorization_ofEq _ _).trans
    ((complex.Piece.Iso.ofFactorization (GradedFactorization.koszulNegIso _ _ _ _ _)).trans
      (complex.Piece.iso_ofFactorization_ofEq _ _))).equiv

/-- **Exclusion of a variable over a boundary.**  Let `xᵢ` be the only variable outside the
image of `e`, and let the potential of the tensor product of a complex `Y` with the Koszul
factorization `{a, xᵢ - c}` be a polynomial in the boundary variables.  Then this tensor
product, seen over the boundary, is equivalent to the base change of `Y` along the substitution
`xᵢ ↦ c`, seen over the boundary. -/
theorem complexEquiv_restrict_tensor_koszul (e : ι' → ι) (he : Function.Injective e) {i : ι}
    (hi : ∀ x, x ∉ Set.range e ↔ x = i) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) {c : MvPolynomial ι' ℚ} (hc : HasDegree c 2) {a : MvPolynomial ι ℚ}
    {k : ℤ} (ha : HasDegree a k)
    (hb : HasDegree (MvPolynomial.X i - MvPolynomial.rename e c : MvPolynomial ι ℚ)
      (2 * (n + 1) - k))
    {W : MvPolynomial ι ℚ} (Y : CochainComplex (GradedFactorization ι n W) ℤ)
    (hw : W + a * (MvPolynomial.X i - MvPolynomial.rename e c) = MvPolynomial.rename (e ∘ f') w)
    (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι' ℚ) (hψ : ∀ x, HasDegree (ψ (MvPolynomial.X x)) 2)
    (hψe : ψ = substOutside e c) (hw' : ψ W = MvPolynomial.rename f' w) :
    ComplexEquiv
      (((ofEqFunctor hw ⋙ restrictFunctor (e ∘ f') (he.comp hf') n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (tensorComplex Y (singleComplex (koszul n a (MvPolynomial.X i - MvPolynomial.rename e c)
          k ha hb))))
      (((ofEqFunctor hw' ⋙ restrictFunctor f' hf' n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((baseChangeFunctor ψ hψ n W).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) := by
  subst hψe
  have hW' : W + a * (MvPolynomial.X i - MvPolynomial.rename e c) =
      MvPolynomial.rename e (MvPolynomial.rename f' w) :=
    hw.trans (MvPolynomial.rename_rename f' e w).symm
  exact (complexEquiv_restrict_comp e he f' hf' w _ hw hW').trans
    ((complexEquiv_exclusion he hi hc ha hb hW' Y).restrict f' hf')

/-- For the only variable `xᵢ` outside the image of `e`, another variable `xⱼ` and a retraction
`σ` of `e` with `σ i = σ j`, the polynomial `xᵢ - x_{σ i}`, in the variables `ι`, is
`xᵢ - xⱼ`. -/
theorem X_sub_rename_X_eq {e : ι' → ι} {i j : ι}
    (hi : ∀ x, x ∉ Set.range e ↔ x = i) (hij : j ≠ i) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x)
    (hσ : σ i = σ j) :
    (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i)) : MvPolynomial ι ℚ) =
      MvPolynomial.X i - MvPolynomial.X j := by
  obtain ⟨y, rfl⟩ : j ∈ Set.range e := not_not.1 fun h => hij ((hi j).1 h)
  rw [MvPolynomial.rename_X, hσ, hσe]

/-- The polynomial `xᵢ - x_{σ i}` has degree `2`. -/
theorem hasDegree_X_sub_rename_X {e : ι' → ι} {i j : ι}
    (hi : ∀ x, x ∉ Set.range e ↔ x = i) (hij : j ≠ i) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x)
    (hσ : σ i = σ j) :
    HasDegree
      (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i)) : MvPolynomial ι ℚ)
      (2 * (n + 1) - 2 * n) := by
  rw [X_sub_rename_X_eq hi hij σ hσe hσ]
  exact ((HasDegree.X i).sub (HasDegree.X j)).congr (by ring)

/-- Contraction of a factor of a wiring that is a Koszul factorization `{a, xᵢ - x_{σ i}}`, where
`xᵢ` is the only variable outside the image of `e` and `σ` is a retraction of `e`: the factor is
removed and the variables are renamed along `σ`. -/
theorem complexEquiv_wiringComplex_contract_aux (e : ι' → ι) (he : Function.Injective e)
    {i : ι} (hi : ∀ x, x ∉ Set.range e ↔ x = i) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x)
    (f' : κ → ι') (hf' : Function.Injective f') (w : MvPolynomial κ ℚ)
    (l : List (PieceCode ι)) (p : PieceCode ι) {a : MvPolynomial ι ℚ} {k : ℤ}
    (ha : HasDegree a k)
    (hb : HasDegree
      (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i)) : MvPolynomial ι ℚ)
      (2 * (n + 1) - k))
    (hp : (p.piece n).Equiv (complex.Piece.ofFactorization
      (koszul n a (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i))) k ha hb)))
    (hw : (wiringPiece n (p :: l)).1 = MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (wiringComplex n (p :: l) (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w) := by
  -- the tensor product of the factors with the Koszul factorization as the last factor
  have h1 : (wiringPiece n (p :: l)).Equiv ((wiringPiece n l).tensor
      (complex.Piece.ofFactorization (koszul n a
        (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i))) k ha hb))) :=
    ((complex.Piece.tensorList_append' [p.piece n] (l.map (PieceCode.piece n))).trans
      (complex.Piece.tensor_comm _ _)).equiv.trans
      (complex.Piece.Equiv.tensor (complex.Piece.Equiv.refl _) hp)
  have hw₂ : (wiringPiece n l).1 +
      a * (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i))) =
      MvPolynomial.rename (e ∘ f') w := h1.elim fun h _ => h.symm.trans hw
  have hw₄ : MvPolynomial.rename σ (wiringPiece n l).1 = MvPolynomial.rename f' w := by
    rw [← substOutside_X_eq_rename he hi σ hσe]
    exact substOutside_eq_of_add_mul_eq he hi
      (hw₂.trans (MvPolynomial.rename_rename f' e w).symm)
  obtain ⟨hmw, hme⟩ := equiv_wiringPiece_map (n := n) σ l
  have hw₃ : (wiringPiece n (l.map (PieceCode.map σ))).1 = MvPolynomial.rename f' w :=
    hmw.trans hw₄
  rw [wiringComplex_of _ _ w (he.comp hf') hw, wiringComplex_of _ _ w hf' hw₃]
  refine (complexEquiv_restrict_of_equiv (X := (wiringPiece n (p :: l)).2)
    (Y := tensorComplex (wiringPiece n l).2 (singleComplex (koszul n a
      (MvPolynomial.X i - MvPolynomial.rename e (MvPolynomial.X (σ i))) k ha hb))) h1
    (he.comp hf') hw hw₂).trans ?_
  refine (complexEquiv_restrict_tensor_koszul e he hi f' hf' w (HasDegree.X _) ha hb
    (wiringPiece n l).2 hw₂ (MvPolynomial.rename σ) (hasDegree_rename_X σ)
    (substOutside_X_eq_rename he hi σ hσe).symm hw₄).trans ?_
  exact (complexEquiv_restrict_ofEq hmw hme f' hf' w hw₃ hw₄).symm

/-- **Contraction of an arc** (Khovanov–Rozansky, Proposition 9 on a wiring).  Let `i` be the
only variable outside the image of `e : ι' → ι`, not on the boundary, and let the wiring have an
arc from `j ≠ i` to `i`.  Then its complex is equivalent to the complex of the wiring without
the arc, at the variables renamed along a retraction `σ` of `e` with `σ i = σ j`. -/
theorem complexEquiv_wiringComplex_contract (e : ι' → ι) (he : Function.Injective e) {i j : ι}
    (hi : ∀ x, x ∉ Set.range e ↔ x = i) (hij : j ≠ i) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x)
    (hσ : σ i = σ j) (f' : κ → ι') (hf' : Function.Injective f') (w : MvPolynomial κ ℚ)
    (l : List (PieceCode ι))
    (hw : (wiringPiece n (PieceCode.arc j i :: l)).1 = MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (wiringComplex n (PieceCode.arc j i :: l) (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w) := by
  have hb := X_sub_rename_X_eq hi hij σ hσe hσ
  have hbd := hasDegree_X_sub_rename_X (n := n) hi hij σ hσe hσ
  exact complexEquiv_wiringComplex_contract_aux e he hi σ hσe f' hf' w l (PieceCode.arc j i) _
    hbd (PieceCode.equiv_piece_arc i j hb hbd) hw

/-- **Contraction of an arc in the other direction**: the same for an arc from `i` to `j`, where
`i` is the only variable outside the image of `e`. -/
theorem complexEquiv_wiringComplex_contract' (e : ι' → ι) (he : Function.Injective e) {i j : ι}
    (hi : ∀ x, x ∉ Set.range e ↔ x = i) (hij : j ≠ i) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x)
    (hσ : σ i = σ j) (f' : κ → ι') (hf' : Function.Injective f') (w : MvPolynomial κ ℚ)
    (l : List (PieceCode ι))
    (hw : (wiringPiece n (PieceCode.arc i j :: l)).1 = MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (wiringComplex n (PieceCode.arc i j :: l) (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w) := by
  have hb := X_sub_rename_X_eq hi hij σ hσe hσ
  have hbd := hasDegree_X_sub_rename_X (n := n) hi hij σ hσe hσ
  exact complexEquiv_wiringComplex_contract_aux e he hi σ hσe f' hf' w l (PieceCode.arc i j) _
    hbd (PieceCode.equiv_piece_arc' i j hb hbd) hw

end KhovanovRozansky
