import Canon.Lemmas.SEquivalence.BlanchfieldForm
import Canon.Published.Alexander.BlanchfieldIsometry

/-!
# Isometries of presented modules and of Blanchfield forms

The Blanchfield form of a Seifert matrix is described twice. `Matrix.IsSeifertIsometry` is about
modules with a given presentation by the relations of the matrices, over any field of fractions of
`ℤ[T;T⁻¹]` and for any finite index sets; its form has the factor `1 - T`.
`Published.Alexander.IsBlanchfieldIsometry` is about the quotients of `ℤ[T;T⁻¹]ⁿ` by the relations,
and its form has the factor `T - 1`. The sign does not matter for isometries, so the two notions
agree when every presented module is identified with the quotient.

## Main results

* `Published.Links.BlanchfieldIsometry.presentedEquiv`: the identification of the modules.
* `Published.Links.BlanchfieldIsometry.isSeifertIsometry_iff`: the two notions of isometry agree.
-/

open LaurentPolynomial Matrix

namespace Published.Links.BlanchfieldIsometry

open Published.Alexander

/-- The inverse of a matrix over a field is carried to the inverse by an embedding of fields. -/
theorem map_inv_matrix {K L : Type*} [Field K] [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : K →+* L) (M : Matrix ι ι K) : M⁻¹.map g = (M.map g)⁻¹ := by
  have hdet : (M.map g).det = g M.det := (g.map_det M).symm
  have hadj : (M.map g).adjugate = M.adjugate.map g := (g.map_adjugate M).symm
  rw [Matrix.inv_def, Matrix.inv_def, hdet, hadj, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  ext i j
  simp

variable {ι κ : Type} {K : Type} [Field K] [Algebra ℤ[T;T⁻¹] K] {n m : ℕ}

section Value

variable {L : Type} [Field L] [Algebra ℤ[T;T⁻¹] L] (g : L →ₐ[ℤ[T;T⁻¹]] K) (e : Fin n ≃ ι)
  (V : Matrix ι ι ℤ)

/-- The matrix of the form over two fields and for two numberings of the index set. -/
theorem seifertForm_submatrix :
    (seifertForm L (V.submatrix e e)).map g = (seifertForm K V).submatrix e e := by
  ext i j
  simp [seifertForm, seifertRel]

/-- The value of the form over two fields and for two numberings of the index set. -/
theorem map_seifertFormValue [Fintype ι] [DecidableEq ι] (x y : Fin n → ℤ[T;T⁻¹]) :
    g (seifertFormValue L (V.submatrix e e) x y) =
      seifertFormValue K V (x ∘ e.symm) (y ∘ e.symm) := by
  have h : (seifertForm L (V.submatrix e e))⁻¹.map g = (seifertForm K V)⁻¹.submatrix e e := by
    rw [← Matrix.inv_submatrix_equiv, ← seifertForm_submatrix g e V]
    exact map_inv_matrix g.toRingHom _
  rw [seifertFormValue, seifertFormValue, map_mul, AlgHom.commutes]
  congr 1
  simp only [dotProduct, mulVec, map_sum, map_mul, AlgHom.commutes]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv e _ _ fun j => ?_
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact congrArg (· * _) (congrFun (congrFun h i) j)

end Value

variable [Fintype ι] [Fintype κ] {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ} {A B : Type*}
  [AddCommGroup A] [Module ℤ[T;T⁻¹] A] [AddCommGroup B] [Module ℤ[T;T⁻¹] B]
  {p : (ι → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] A} {q : (κ → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] B}

/-- The relations for two numberings of the index set. -/
theorem map_range_seifertRel (e : Fin n ≃ ι) :
    (LinearMap.range (seifertRel (V.submatrix e e)).mulVecLin).map
      (LinearEquiv.funCongrLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] e.symm).toLinearMap =
        LinearMap.range (seifertRel V).mulVecLin := by
  have h (x : Fin n → ℤ[T;T⁻¹]) : (seifertRel (V.submatrix e e) *ᵥ x) ∘ e.symm =
      seifertRel V *ᵥ (x ∘ e.symm) := by
    refine (congrArg (· ∘ e.symm) (submatrix_mulVec_equiv (seifertRel V) x e e)).trans ?_
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x ∘ e.symm, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨x ∘ e, rfl⟩, (h (x ∘ e)).trans ?_⟩
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, mulVecLin_apply]

/-- A module that is presented by the relations of the Seifert matrix `V` is the module of `V`. -/
noncomputable def presentedEquiv (e : Fin n ≃ ι) (hp : Function.Surjective p)
    (hpk : LinearMap.ker p = LinearMap.range (seifertRel V).mulVecLin) :
    (V.submatrix e e).seifertModule ≃ₗ[ℤ[T;T⁻¹]] A :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.funCongrLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] e.symm)
    ((map_range_seifertRel e).trans hpk.symm)).trans (p.quotKerEquivOfSurjective hp)

/-- The identification takes the class of a vector to its image under the presentation. -/
theorem presentedEquiv_mk (e : Fin n ≃ ι) (hp : Function.Surjective p)
    (hpk : LinearMap.ker p = LinearMap.range (seifertRel V).mulVecLin) (x : Fin n → ℤ[T;T⁻¹]) :
    presentedEquiv e hp hpk (Submodule.Quotient.mk x) = p (x ∘ e.symm) :=
  rfl

/-- `Matrix.IsSeifertIsometry` and `Published.Alexander.IsBlanchfieldIsometry` agree: an isomorphism
`φ` of two modules that are presented by the relations of the matrices `V` and `W` keeps the forms
in the first sense exactly when it is an isometry in the second sense of the modules of `V` and `W`.
This holds over every field of fractions, and for every numbering of the two bases. -/
theorem isSeifertIsometry_iff [DecidableEq ι] [DecidableEq κ] [IsFractionRing ℤ[T;T⁻¹] K]
    (e : Fin n ≃ ι) (f : Fin m ≃ κ) (hp : Function.Surjective p)
    (hpk : LinearMap.ker p = LinearMap.range (seifertRel V).mulVecLin) (hq : Function.Surjective q)
    (hqk : LinearMap.ker q = LinearMap.range (seifertRel W).mulVecLin) (φ : A ≃ₗ[ℤ[T;T⁻¹]] B) :
    IsSeifertIsometry K V W p q φ ↔ IsBlanchfieldIsometry
      ((presentedEquiv e hp hpk).trans (φ.trans (presentedEquiv f hq hqk).symm)) := by
  have hiff (x : Fin n → ℤ[T;T⁻¹]) (x' : Fin m → ℤ[T;T⁻¹]) :
      ((presentedEquiv e hp hpk).trans (φ.trans (presentedEquiv f hq hqk).symm))
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk x' ↔
          φ (p (x ∘ e.symm)) = q (x' ∘ f.symm) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
    exact Iff.rfl
  let g : FractionRing ℤ[T;T⁻¹] ≃ₐ[ℤ[T;T⁻¹]] K := FractionRing.algEquiv _ K
  have hval (x y : Fin n → ℤ[T;T⁻¹]) (x' y' : Fin m → ℤ[T;T⁻¹]) :
      (W.submatrix f f).blanchfieldValue x' y' = (V.submatrix e e).blanchfieldValue x y ↔
        seifertFormValue K V (x ∘ e.symm) (y ∘ e.symm) -
          seifertFormValue K W (x' ∘ f.symm) (y' ∘ f.symm) ∈ (algebraMap ℤ[T;T⁻¹] K).range := by
    rw [eq_comm, blanchfieldValue_eq_iff_sub_mem, ← map_seifertFormValue g.toAlgHom,
      ← map_seifertFormValue g.toAlgHom, ← map_sub]
    refine exists_congr fun r => ?_
    rw [← g.commutes]
    exact g.injective.eq_iff.symm
  have hcomp {J : Type} {k : ℕ} (c : Fin k ≃ J) (v : J → ℤ[T;T⁻¹]) : (v ∘ c) ∘ c.symm = v := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  refine ⟨fun h x y x' y' hx hy => (hval x y x' y').2
    (h _ _ _ _ ((hiff x x').1 hx) ((hiff y y').1 hy)), fun h a b x y ha hb => ?_⟩
  have := (hval (a ∘ e) (b ∘ e) (x ∘ f) (y ∘ f)).1 (h _ _ _ _
    ((hiff _ _).2 (by rwa [hcomp, hcomp])) ((hiff _ _).2 (by rwa [hcomp, hcomp])))
  rwa [hcomp, hcomp, hcomp, hcomp] at this

end Published.Links.BlanchfieldIsometry
