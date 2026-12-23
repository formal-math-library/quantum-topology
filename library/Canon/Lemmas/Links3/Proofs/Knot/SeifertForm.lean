import Canon.Lemmas.SEquivalence.BlanchfieldForm

/-!
# The form of a Seifert matrix

The proofs on S-equivalence use the form `(x, y) ↦ (1 - T) xᵀ (V - T Vᵀ)⁻¹ ȳ` of a Seifert matrix
`V`, with values in a field of fractions `K` of `Λ = ℤ[T;T⁻¹]`, and isometries given by matrices.
The official form `Matrix.blanchfieldValue` has the factor `T - 1` and takes its values in
`ℚ(T) / Λ`, and the official isometries are isomorphisms of modules.

## Main results

* `Published3.Links.mk_seifertFormValue`: the class of the value is minus the official value.
* `Published3.Links.mk_seifertFormPairing`: the same for the entries of the matrix that pairs the
  columns of two matrices.
* `Published3.Links.hasSeifertIsometry_iff_blanchfieldIsometric`: the two kinds of isometry exist
  for the same Seifert matrices.
-/

open LaurentPolynomial Matrix

noncomputable section

namespace Published3.Links

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  {K L : Type} [Field K] [Algebra ℤ[T;T⁻¹] K] [Field L] [Algebra ℤ[T;T⁻¹] L]

omit [Fintype κ] [DecidableEq κ] [Fintype μ] in
/-- An isomorphism of the fields carries the matrix of values of the form to the same matrix. -/
theorem map_seifertFormPairing (e : K ≃ₐ[ℤ[T;T⁻¹]] L) (V : Matrix ι ι ℤ)
    (X : Matrix ι κ ℤ[T;T⁻¹]) (Y : Matrix ι μ ℤ[T;T⁻¹]) :
    (seifertFormPairing K V X Y).map e = seifertFormPairing L V X Y := by
  have hinv (M : Matrix ι ι K) : M⁻¹.map e = (M.map e)⁻¹ := by
    have hdet : (M.map e).det = e M.det := ((e : K →+* L).map_det M).symm
    have hadj : (M.map e).adjugate = M.adjugate.map e := ((e : K →+* L).map_adjugate M).symm
    ext i j
    simp [inv_def, hdet, hadj]
  have hform : (seifertForm K V).map e = seifertForm L V := by
    ext i j
    simp [seifertForm]
  have halg {α β : Type} (M : Matrix α β ℤ[T;T⁻¹]) :
      (M.map (algebraMap ℤ[T;T⁻¹] K)).map e = M.map (algebraMap ℤ[T;T⁻¹] L) := by
    ext i j
    simp
  rw [seifertFormPairing, seifertFormPairing, map_smul_of_mul (map_mul e), e.commutes,
    Matrix.map_mul, Matrix.map_mul, hinv, hform, transpose_map, halg, halg]

/-- Whether two Seifert matrices have an isometry does not depend on the field of fractions. -/
theorem hasSeifertIsometry_of_algEquiv (e : K ≃ₐ[ℤ[T;T⁻¹]] L) {V : Matrix ι ι ℤ}
    {W : Matrix κ κ ℤ} (h : HasSeifertIsometry K V W) : HasSeifertIsometry L V W := by
  obtain ⟨X, X', h1, h2, h3, h4, Y, hY⟩ := h
  refine ⟨X, X', h1, h2, h3, h4, Y, ?_⟩
  rw [← map_seifertFormPairing e, ← map_seifertFormPairing e, ← Matrix.map_sub _ (map_sub e), hY]
  ext i j
  simp

variable [IsFractionRing ℤ[T;T⁻¹] K]

variable (K) in
/-- The class of the value of the form, brought to `ℚ(T)`, is minus the official value of the
Blanchfield form: one form has the factor `1 - T` and the other `T - 1`. -/
theorem mk_seifertFormValue {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ[T;T⁻¹]) :
    Submodule.Quotient.mk ((FractionRing.algEquiv ℤ[T;T⁻¹] K).symm (seifertFormValue K V x y)) =
      -V.blanchfieldValue x y := by
  have h (F : Type) [Field F] [Algebra ℤ[T;T⁻¹] F] : seifertFormValue F V x y =
      seifertFormPairing F V (of fun i (_ : Unit) => x i) (of fun i (_ : Unit) => y i) () () := by
    rw [seifertFormPairing_apply]
    rfl
  rw [neg_blanchfieldValue_eq, h, h, ← map_seifertFormPairing (FractionRing.algEquiv _ K).symm]
  rfl

variable (K) in
omit [DecidableEq κ] in
/-- The entries of the matrix that pairs the columns of `X` with those of `Y` are, brought to
`ℚ(T)`, in the classes of minus the official values on these columns. -/
theorem mk_seifertFormPairing {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (X : Matrix (Fin n) κ ℤ[T;T⁻¹]) (Y : Matrix (Fin n) μ ℤ[T;T⁻¹]) (i : κ) (j : μ) :
    Submodule.Quotient.mk
        ((FractionRing.algEquiv ℤ[T;T⁻¹] K).symm (seifertFormPairing K V X Y i j)) =
      -V.blanchfieldValue (fun a => X a i) fun a => Y a j := by
  rw [seifertFormPairing_apply, mk_seifertFormValue]

variable (K) in
/-- Two integer matrices, the second with `det (W - Wᵀ) = ±1`, have an isometry given by matrices
exactly when their Blanchfield forms are isometric. -/
theorem hasSeifertIsometry_iff_blanchfieldIsometric {n m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    {W : Matrix (Fin m) (Fin m) ℤ} (hW : IsUnit (W - W.transpose).det) :
    HasSeifertIsometry K V W ↔ V.BlanchfieldIsometric W := by
  let e := FractionRing.algEquiv ℤ[T;T⁻¹] K
  let p := Submodule.mkQ (LinearMap.range (seifertRel V).mulVecLin)
  let q := Submodule.mkQ (LinearMap.range (seifertRel W).mulVecLin)
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_linearEquiv_of_hasSeifertIsometry (K := FractionRing ℤ[T;T⁻¹])
      (p := p) (q := q) (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)
      (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _) hW (hasSeifertIsometry_of_algEquiv e.symm h)
    exact ⟨φ, fun x y x' y' hx hy =>
      ((blanchfieldValue_eq_iff_sub_mem V W x y x' y').2 (hφ x y x' y' hx hy)).symm⟩
  · rintro ⟨φ, hφ⟩
    refine hasSeifertIsometry_of_algEquiv e (hasSeifertIsometry_of_linearEquiv (p := p) (q := q)
      (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _) (Submodule.mkQ_surjective _)
      (Submodule.ker_mkQ _) (φ := φ) fun a b x y hx hy => ?_)
    exact (blanchfieldValue_eq_iff_sub_mem V W a b x y).1 (hφ a b x y hx hy).symm

end Published3.Links
