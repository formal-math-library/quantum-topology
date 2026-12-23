import Canon.KhovanovRozansky.Crossing
import Canon.Lemmas.KhovanovRozansky.Moves.CurlAlgebra
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.KhovanovRozansky.Degree
import Canon.Lemmas.MatrixFactorization.DoubleSplit
import Canon.Lemmas.MatrixFactorization.Exclusion

/-!
# The maps that split a crossing with a curl: the negative crossing

Let `t` be the only variable outside the image of `f : Fin 2 → ι`, and write `u = x_{f 0}`,
`v = x_{f 1}`.  The factorizations of the two resolutions of a crossing at the variables
`(t, v, u, t)` are regarded over the polynomial ring in `u` and `v` by the functor
`Curl.boundaryFunctor`.  This file instantiates the abstract algebra of
`Canon/Lemmas/KhovanovRozansky/Moves/CurlAlgebra.lean` with the division with remainder by
`x_t - c` in the polynomial ring (`Curl.loopData`), identifies the differentials and the maps
`χ₀`, `χ₁` with the abstract formulas, and turns the abstract maps of the negative curl into
homomorphisms of graded factorizations.

## Main results

* `KhovanovRozansky.Curl.complexEquiv_double_chiOneB_curl`: the complex of a negative crossing
  with a curl, over the two variables of the boundary, is equivalent to the factorization of the
  arc with the parity shifted.
* `MatrixFactorization.isGradedMap_restrict_of_isHomogeneous`,
  `MatrixFactorization.isGradedMap_of_restrict_of_isHomogeneous`: linear maps into and out of a
  restricted factorization are graded when they keep the homogeneous elements of the
  unrestricted factorization.
-/

open CategoryTheory MatrixFactorization

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ} {f : κ → ι} (hf : Function.Injective f)

/-- A linear map into a restricted factorization that takes the basis elements to homogeneous
elements of the unrestricted factorization, the parity shifted by `ε` and the degree raised by
`k`, is graded of parity shift `ε` and degree `k`. -/
theorem isGradedMap_restrict_of_isHomogeneous {Y : GradedFactorization κ n w}
    {M : GradedFactorization ι n (MvPolynomial.rename f w)}
    (φ : Y.carrier →ₗ[MvPolynomial κ ℚ] (M.restrict f hf).carrier) (ε : ZMod 2) (k : ℤ)
    (h : ∀ g, M.IsHomogeneous (Y.parity g + ε) (Y.deg g + k) (φ (Y.basis g))) :
    IsGradedMap Y.basis Y.parity Y.deg (M.restrict f hf).basis (M.restrict f hf).parity
      (M.restrict f hf).deg φ ε k :=
  fun g => (h g).restrict hf

/-- A linear map from a restricted factorization that takes the homogeneous elements of the
unrestricted factorization to homogeneous elements, the parity shifted by `ε` and the degree
raised by `k`, is graded of parity shift `ε` and degree `k`. -/
theorem isGradedMap_of_restrict_of_isHomogeneous
    {M : GradedFactorization ι n (MvPolynomial.rename f w)} {N : GradedFactorization κ n w}
    (φ : (M.restrict f hf).carrier →ₗ[MvPolynomial κ ℚ] N.carrier) (ε : ZMod 2) (k : ℤ)
    (h : ∀ (ε' : ZMod 2) (j : ℤ) (x : M.carrier), M.IsHomogeneous ε' j x →
      N.IsHomogeneous (ε' + ε) (j + k) (φ x)) :
    IsGradedMap (M.restrict f hf).basis (M.restrict f hf).parity (M.restrict f hf).deg
      N.basis N.parity N.deg φ ε k := by
  rintro ⟨g, m⟩
  have key := h _ _ _ ((GradedFactorization.isHomogeneous_basis M g).smul
    (hasDegree_splitVariables_symm_monomial f hf m))
  rw [← restrictBasis_apply hf M.basis g m] at key
  exact key

end MatrixFactorization

namespace KhovanovRozansky

namespace Curl

variable {ι : Type} (n : ℕ) {f : Fin 2 → ι} (hf : Function.Injective f) {t : ι}
  (ht : ∀ x, x ∉ Set.range f ↔ x = t) (c : MvPolynomial (Fin 2) ℚ)

/-- The division with remainder by `x_t - c` in the polynomial ring in the variables `ι`, over
the polynomial ring in the two variables of the boundary, with the entries of the matrices of a
crossing at the variables `(t, f 1, f 0, t)`. -/
noncomputable def loopData : LoopData (MvPolynomial ι ℚ) (MvPolynomial (Fin 2) ℚ) where
  incl := (MvPolynomial.rename f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
  eval := (substOutside f c).toRingHom
  quot :=
    { toFun := divOutside c hf ht
      map_zero' := divOutside_zero c hf ht
      map_add' := divOutside_add c hf ht }
  t := MvPolynomial.X t
  c := c
  v := MvPolynomial.X 1
  u := MvPolynomial.X 0
  π := arcPoly n (MvPolynomial.X 1) (MvPolynomial.X 0)
  g := arcPoly n (MvPolynomial.X t) (MvPolynomial.X t)
  u₁ := wideEdgeU₁ n (MvPolynomial.X t) (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0))
    (MvPolynomial.X t)
  u₂ := wideEdgeU₂ n (MvPolynomial.X t) (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0))
    (MvPolynomial.X t)
  cq := crossingQuot n (MvPolynomial.X t) (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0))
    (MvPolynomial.X t)
  spec p := (divOutside_spec c hf ht p).symm
  eval_incl s := substOutside_rename c hf s
  eval_t := substOutside_X_of_notMem c ((ht t).2 rfl)
  quot_lin_mul p := divOutside_mul c hf ht p
  quot_incl_mul s p := divOutside_rename_mul c hf ht s p
  rel₁ := by
    have h := crossing_key n (MvPolynomial.X (f 1) : MvPolynomial ι ℚ) (MvPolynomial.X (f 0))
      (MvPolynomial.X t)
    rw [h]
    simp [map_arcPoly]
  rel₂ := by
    have h := arcPoly_eq_add_crossingQuot n (MvPolynomial.X t : MvPolynomial ι ℚ)
      (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0)) (MvPolynomial.X t)
    rw [h]
    simp

/-! ### The differentials and the maps `χ₀`, `χ₁` in coordinates -/

/-- In `loopData`, the polynomial of the arc, as a polynomial in all variables, is `arcPoly n` at
the variables `f 1` and `f 0`. -/
theorem loopData_incl_π :
    (loopData n hf ht c).incl (loopData n hf ht c).π
      = arcPoly n (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0)) := by
  show (MvPolynomial.rename f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
    (arcPoly n (MvPolynomial.X 1) (MvPolynomial.X 0)) = _
  rw [map_arcPoly]
  simp

/-- In `loopData`, the variable at the outgoing mark is the variable `f 1`. -/
theorem loopData_incl_v : (loopData n hf ht c).incl (loopData n hf ht c).v = MvPolynomial.X (f 1) :=
  MvPolynomial.rename_X f 1

/-- In `loopData`, the variable at the incoming mark is the variable `f 0`. -/
theorem loopData_incl_u : (loopData n hf ht c).incl (loopData n hf ht c).u = MvPolynomial.X (f 0) :=
  MvPolynomial.rename_X f 0

/-- The differential of the factorization `resolutionZero` at `(t, f 1, f 0, t)` is the map `dZero`
of `loopData`. -/
theorem resolutionZero_d_apply (x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) :
    (resolutionZero n t (f 1) (f 0) t).d x = (loopData n hf ht c).dZero x := by
  show Matrix.toLin' (Matrix.fromBlocks 0
    (resolutionZeroMatrices n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).2
    (resolutionZeroMatrices n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).1 0) x = _
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [LoopData.dZero, loopData_incl_π, loopData_incl_v, loopData_incl_u, vec_inl_zero,
    vec_inl_one, vec_inr_zero, vec_inr_one] <;>
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, resolutionZeroMatrices, loopData,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- The differential of the factorization `resolutionOne` at `(t, f 1, f 0, t)` is the map `dOne` of
`loopData`. -/
theorem resolutionOne_d_apply (y : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) :
    (resolutionOne n t (f 1) (f 0) t).d y = (loopData n hf ht c).dOne y := by
  show Matrix.toLin' (Matrix.fromBlocks 0
    (resolutionOneMatrices n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).2
    (resolutionOneMatrices n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).1 0) y = _
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [LoopData.dOne, loopData_incl_v, loopData_incl_u, vec_inl_zero, vec_inl_one,
    vec_inr_zero, vec_inr_one] <;>
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, resolutionOneMatrices, loopData,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
  ring

/-- The map `chiZeroB` at `(t, f 1, f 0, t)`, with parameter `0`, is `chiZero` of `loopData`. -/
theorem chiZeroB_apply (x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) :
    (chiZeroB n 0 t (f 1) (f 0) t).1 x = (loopData n hf ht c).chiZero x := by
  show Matrix.toLin' (Matrix.fromBlocks
    (chiZeroMatrices n 0 (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).1 0 0
    (chiZeroMatrices n 0 (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).2) x = _
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [LoopData.chiZero, loopData_incl_v, vec_inl_zero, vec_inl_one, vec_inr_zero,
    vec_inr_one] <;>
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, chiZeroMatrices, loopData,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
  ring

/-- The map `chiOneB` at `(t, f 1, f 0, t)`, with parameter `0`, is `chiOne` of `loopData`. -/
theorem chiOneB_apply (y : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) :
    (chiOneB n 0 t (f 1) (f 0) t).1 y = (loopData n hf ht c).chiOne y := by
  show Matrix.toLin' (Matrix.fromBlocks
    (chiOneMatrices n 0 (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).1 0 0
    (chiOneMatrices n 0 (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)).2) y = _
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [LoopData.chiOne, loopData_incl_u, vec_inl_zero, vec_inl_one, vec_inr_zero,
    vec_inr_one] <;>
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, chiOneMatrices, loopData,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-! ### The factorizations over the two variables of the boundary -/

/-- The potential `x₁ⁿ⁺¹ - x₀ⁿ⁺¹` of an arc from the variable `0` to the variable `1`. -/
noncomputable abbrev arcPotential (n : ℕ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 1 ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)

variable (f t) in
/-- The potential of a crossing at the variables `(t, f 1, f 0, t)` is the potential of the arc
from `f 0` to `f 1`. -/
theorem crossingPotential_eq :
    crossingPotential n t (f 1) (f 0) t = MvPolynomial.rename f (arcPotential n) := by
  simp only [crossingPotential, arcPotential, map_sub, map_pow, MvPolynomial.rename_X]
  ring

/-- The potential of the arc is unchanged by renaming its variables along the identity. -/
theorem arcPotential_eq : arcPotential n = MvPolynomial.rename id (arcPotential n) :=
  (MvPolynomial.rename_id_apply _).symm

variable (t) in
/-- The functor that regards a factorization of the potential of the crossing at
`(t, f 1, f 0, t)` as a factorization over the two variables of the boundary. -/
noncomputable abbrev boundaryFunctor :
    GradedFactorization ι n (crossingPotential n t (f 1) (f 0) t)
      ⥤ GradedFactorization (Fin 2) n (arcPotential n) :=
  ofEqFunctor (crossingPotential_eq n f t) ⋙ restrictFunctor f hf n (arcPotential n)

/-- The factorization of the arc from the variable `0` to the variable `1`, over the two
variables of the boundary, with the parity shifted. -/
noncomputable abbrev shiftedArc (n : ℕ) : GradedFactorization (Fin 2) n (arcPotential n) :=
  (((arcFactorizationB n (1 : Fin 2) 0).ofEq (arcPotential_eq n)).restrict id
    Function.injective_id).shift

/-- The differential of the shifted factorization of the arc is the map `dArc` of `loopData`. -/
theorem shiftedArc_d_apply (z : Fin 2 → MvPolynomial (Fin 2) ℚ) :
    (shiftedArc n).d z = (loopData n hf ht c).dArc z := by
  show -(Matrix.toLin' !![0, (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ);
      arcPoly n (MvPolynomial.X 1) (MvPolynomial.X 0), 0] z) = _
  refine pair_ext ?_ ?_ <;>
  simp [Matrix.toLin'_apply, dotProduct, LoopData.dArc, loopData]

/-! ### Linear maps over the polynomial ring of the boundary -/

/-- An additive map from the module of the arc to the module of a resolution that commutes with
the polynomials in the variables of the boundary, as a linear map. -/
noncomputable def linOfArc
    (φ : (Fin 2 → MvPolynomial (Fin 2) ℚ) → (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (hadd : ∀ z z', φ (z + z') = φ z + φ z')
    (hsmul : ∀ (s : MvPolynomial (Fin 2) ℚ) z, φ (s • z) = MvPolynomial.rename f s • φ z) :
    RestrictVariables (id : Fin 2 → Fin 2) (Fin 2 → MvPolynomial (Fin 2) ℚ)
      →ₗ[MvPolynomial (Fin 2) ℚ] RestrictVariables f (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) where
  toFun := φ
  map_add' := hadd
  map_smul' s z := by
    have h : ∀ z : Fin 2 → MvPolynomial (Fin 2) ℚ,
        φ (MvPolynomial.rename id s • z) = MvPolynomial.rename f s • φ z := fun z => by
      rw [MvPolynomial.rename_id_apply, hsmul]
    exact h z

/-- An additive map from the module of a resolution to the module of the arc that commutes with
the polynomials in the variables of the boundary, as a linear map. -/
noncomputable def linToArc
    (φ : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) → (Fin 2 → MvPolynomial (Fin 2) ℚ))
    (hadd : ∀ x x', φ (x + x') = φ x + φ x')
    (hsmul : ∀ (s : MvPolynomial (Fin 2) ℚ) x, φ (MvPolynomial.rename f s • x) = s • φ x) :
    RestrictVariables f (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
      →ₗ[MvPolynomial (Fin 2) ℚ]
        RestrictVariables (id : Fin 2 → Fin 2) (Fin 2 → MvPolynomial (Fin 2) ℚ) where
  toFun := φ
  map_add' := hadd
  map_smul' s x := by
    have h : ∀ x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ,
        φ (MvPolynomial.rename f s • x) = MvPolynomial.rename id s • φ x := fun x => by
      rw [MvPolynomial.rename_id_apply, hsmul]
    exact h x

/-- An additive map between the modules of two resolutions that commutes with the polynomials
in the variables of the boundary, as a linear map. -/
noncomputable def linRes
    (φ : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) → (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (hadd : ∀ x x', φ (x + x') = φ x + φ x')
    (hsmul : ∀ (s : MvPolynomial (Fin 2) ℚ) x,
      φ (MvPolynomial.rename f s • x) = MvPolynomial.rename f s • φ x) :
    RestrictVariables f (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
      →ₗ[MvPolynomial (Fin 2) ℚ] RestrictVariables f (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) where
  toFun := φ
  map_add' := hadd
  map_smul' s x := hsmul s x

/-! ### Homogeneous elements in coordinates -/

/-- The vector `x` is homogeneous of parity `ε` and degree `j`, when the four coordinates have
the degrees `d`: the coordinates of the other parity vanish, and the coordinate at `g` is a
homogeneous polynomial of degree `j - d g`. -/
def VecHomogeneous (d : Fin 2 ⊕ Fin 2 → ℤ) (ε : ZMod 2) (j : ℤ)
    (x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) : Prop :=
  ∀ g, (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g ≠ ε → x g = 0) ∧
    HasDegree (x g) (j - d g)

/-- A vector `vec a b a' b'` is homogeneous of parity `ε` and degree `j` for the degrees `d` when
its coordinates of the other parity vanish and its coordinate at each index `g` has the degree `j -
d g`. -/
theorem vecHomogeneous_vec {d : Fin 2 ⊕ Fin 2 → ℤ} {ε : ZMod 2} {j : ℤ}
    {a b a' b' : MvPolynomial ι ℚ} (h0 : ε ≠ 0 → a = 0 ∧ b = 0) (h1 : ε ≠ 1 → a' = 0 ∧ b' = 0)
    (ha : HasDegree a (j - d (Sum.inl 0))) (hb : HasDegree b (j - d (Sum.inl 1)))
    (ha' : HasDegree a' (j - d (Sum.inr 0))) (hb' : HasDegree b' (j - d (Sum.inr 1))) :
    VecHomogeneous d ε j (vec a b a' b') := by
  rintro (g | g) <;> fin_cases g
  · exact ⟨fun h => (h0 fun e => h e.symm).1, ha⟩
  · exact ⟨fun h => (h0 fun e => h e.symm).2, hb⟩
  · exact ⟨fun h => (h1 fun e => h e.symm).1, ha'⟩
  · exact ⟨fun h => (h1 fun e => h e.symm).2, hb'⟩

/-- A homogeneous vector of parity other than `0` has vanishing even coordinates. -/
theorem VecHomogeneous.even {d : Fin 2 ⊕ Fin 2 → ℤ} {ε : ZMod 2} {j : ℤ}
    {x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ} (hx : VecHomogeneous d ε j x) (h : ε ≠ 0) :
    x (Sum.inl 0) = 0 ∧ x (Sum.inl 1) = 0 :=
  ⟨(hx (Sum.inl 0)).1 fun e => h e.symm, (hx (Sum.inl 1)).1 fun e => h e.symm⟩

/-- A homogeneous vector of parity other than `1` has vanishing odd coordinates. -/
theorem VecHomogeneous.odd {d : Fin 2 ⊕ Fin 2 → ℤ} {ε : ZMod 2} {j : ℤ}
    {x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ} (hx : VecHomogeneous d ε j x) (h : ε ≠ 1) :
    x (Sum.inr 0) = 0 ∧ x (Sum.inr 1) = 0 :=
  ⟨(hx (Sum.inr 0)).1 fun e => h e.symm, (hx (Sum.inr 1)).1 fun e => h e.symm⟩

/-- The degrees of the basis of the factorization of the oriented resolution, shifted by `k`. -/
def degZero (n : ℕ) (k : ℤ) (g : Fin 2 ⊕ Fin 2) : ℤ :=
  Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + k

/-- The degrees of the basis of the factorization of the resolution with a wide edge, shifted
by `k`. -/
def degOne (n : ℕ) (k : ℤ) (g : Fin 2 ⊕ Fin 2) : ℤ :=
  Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + k

variable (f t) in
/-- A vector is homogeneous for the factorization of the oriented resolution, shifted by `k`,
exactly when it is homogeneous for the degrees `degZero n k`. -/
theorem isHomogeneous_resolutionZero_iff (k : ℤ) {ε : ZMod 2} {j : ℤ}
    {x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ} :
    (((resolutionZero n t (f 1) (f 0) t).gradingShift k).ofEq
      (crossingPotential_eq n f t)).IsHomogeneous ε j x ↔ VecHomogeneous (degZero n k) ε j x :=
  Iff.rfl

variable (f t) in
/-- A vector is homogeneous for the factorization of the resolution with a wide edge, shifted by
`k`, exactly when it is homogeneous for the degrees `degOne n k`. -/
theorem isHomogeneous_resolutionOne_iff (k : ℤ) {ε : ZMod 2} {j : ℤ}
    {x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ} :
    (((resolutionOne n t (f 1) (f 0) t).gradingShift k).ofEq
      (crossingPotential_eq n f t)).IsHomogeneous ε j x ↔ VecHomogeneous (degOne n k) ε j x :=
  Iff.rfl

/-- The four coordinates of a vector that is homogeneous of degree `j` for `degZero n k` have the
degrees `j - k`, `j - (2 - 2 * n + k)`, `j - (1 - n + k)` and `j - (1 - n + k)`. -/
theorem VecHomogeneous.degZero_coords {k : ℤ} {ε : ZMod 2} {j : ℤ}
    {x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ} (hx : VecHomogeneous (degZero n k) ε j x) :
    HasDegree (x (Sum.inl 0)) (j - k) ∧ HasDegree (x (Sum.inl 1)) (j - (2 - 2 * n + k)) ∧
      HasDegree (x (Sum.inr 0)) (j - (1 - n + k)) ∧ HasDegree (x (Sum.inr 1)) (j - (1 - n + k)) :=
  ⟨(hx (Sum.inl 0)).2.congr (by simp [degZero]), (hx (Sum.inl 1)).2.congr (by simp [degZero]),
    (hx (Sum.inr 0)).2.congr (by simp [degZero]), (hx (Sum.inr 1)).2.congr (by simp [degZero])⟩

/-- The four coordinates of a vector that is homogeneous of degree `j` for `degOne n k` have the
degrees `j - (-1 + k)`, `j - (3 - 2 * n + k)`, `j - (-n + k)` and `j - (2 - n + k)`. -/
theorem VecHomogeneous.degOne_coords {k : ℤ} {ε : ZMod 2} {j : ℤ}
    {x : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ} (hx : VecHomogeneous (degOne n k) ε j x) :
    HasDegree (x (Sum.inl 0)) (j - (-1 + k)) ∧ HasDegree (x (Sum.inl 1)) (j - (3 - 2 * n + k)) ∧
      HasDegree (x (Sum.inr 0)) (j - (-n + k)) ∧ HasDegree (x (Sum.inr 1)) (j - (2 - n + k)) :=
  ⟨(hx (Sum.inl 0)).2.congr (by simp [degOne]),
    (hx (Sum.inl 1)).2.congr (by simp [degOne]; ring),
    (hx (Sum.inr 0)).2.congr (by simp [degOne]; ring),
    (hx (Sum.inr 1)).2.congr (by simp [degOne]; ring)⟩

/-- A vector `vec a b a' b'` is homogeneous of parity `ε` and degree `j` for `degZero n k` when its
coordinates of the other parity vanish and each coordinate has the degree `j` minus its degree in
`degZero n k`. -/
theorem vecHomogeneous_degZero {k : ℤ} {ε : ZMod 2} {j : ℤ} {a b a' b' : MvPolynomial ι ℚ}
    (h0 : ε ≠ 0 → a = 0 ∧ b = 0) (h1 : ε ≠ 1 → a' = 0 ∧ b' = 0) (ha : HasDegree a (j - k))
    (hb : HasDegree b (j - (2 - 2 * n + k))) (ha' : HasDegree a' (j - (1 - n + k)))
    (hb' : HasDegree b' (j - (1 - n + k))) : VecHomogeneous (degZero n k) ε j (vec a b a' b') :=
  vecHomogeneous_vec h0 h1 (ha.congr (by simp [degZero])) (hb.congr (by simp [degZero]))
    (ha'.congr (by simp [degZero])) (hb'.congr (by simp [degZero]))

/-- A vector `vec a b a' b'` is homogeneous of parity `ε` and degree `j` for `degOne n k` when its
coordinates of the other parity vanish and each coordinate has the degree `j` minus its degree in
`degOne n k`. -/
theorem vecHomogeneous_degOne {k : ℤ} {ε : ZMod 2} {j : ℤ} {a b a' b' : MvPolynomial ι ℚ}
    (h0 : ε ≠ 0 → a = 0 ∧ b = 0) (h1 : ε ≠ 1 → a' = 0 ∧ b' = 0) (ha : HasDegree a (j - (-1 + k)))
    (hb : HasDegree b (j - (3 - 2 * n + k))) (ha' : HasDegree a' (j - (-n + k)))
    (hb' : HasDegree b' (j - (2 - n + k))) : VecHomogeneous (degOne n k) ε j (vec a b a' b') :=
  vecHomogeneous_vec h0 h1 (ha.congr (by simp [degOne])) (hb.congr (by simp [degOne]; ring))
    (ha'.congr (by simp [degOne]; ring)) (hb'.congr (by simp [degOne]; ring))

/-- After splitting the variables along the identity map, the coefficient of a polynomial `p` at
every monomial in the remaining variables is `p`. -/
theorem coeff_splitVariables_id {κ : Type} (p : MvPolynomial κ ℚ)
    (m : {i // i ∉ Set.range (id : κ → κ)} →₀ ℕ) :
    MvPolynomial.coeff m (splitVariables id Function.injective_id p) = p := by
  have : IsEmpty {i // i ∉ Set.range (id : κ → κ)} := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
  have h := splitVariables_rename id Function.injective_id p
  rw [MvPolynomial.rename_id_apply] at h
  rw [h, Subsingleton.elim m 0, MvPolynomial.coeff_zero_C]

/-- A vector `z` is homogeneous of parity `ε` and degree `j` for the shifted factorization of the
arc when its coordinate of the other parity vanishes, `z 0` has the degree `j` and `z 1` the degree
`j - (1 - n)`. -/
theorem isHomogeneous_shiftedArc {ε : ZMod 2} {j : ℤ} {z : Fin 2 → MvPolynomial (Fin 2) ℚ}
    (h0 : ε ≠ 1 → z 0 = 0) (h1 : ε ≠ 0 → z 1 = 0) (d0 : HasDegree (z 0) j)
    (d1 : HasDegree (z 1) (j - (1 - n))) : (shiftedArc n).IsHomogeneous ε j z := by
  have : IsEmpty {i // i ∉ Set.range (id : Fin 2 → Fin 2)} := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
  rintro ⟨(g : Fin 2), m⟩
  have e : (shiftedArc n).basis.repr z (g, m) = z g := coeff_splitVariables_id (z g) m
  rw [e]
  obtain rfl : m = 0 := Subsingleton.elim m 0
  fin_cases g
  · refine ⟨fun h => h0 fun e => h (by rw [e]; rfl), d0.congr ?_⟩
    show j = j - ((if (0 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n)
      + 2 * ((Finsupp.degree (0 : {i // i ∉ Set.range (id : Fin 2 → Fin 2)} →₀ ℕ) : ℕ) : ℤ))
    simp
  · refine ⟨fun h => h1 fun e => h (by
      rw [e]
      show (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1) + 1 = 0
      decide), d1.congr ?_⟩
    show j - (1 - n) = j - ((if (1 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n)
      + 2 * ((Finsupp.degree (0 : {i // i ∉ Set.range (id : Fin 2 → Fin 2)} →₀ ℕ) : ℕ) : ℤ))
    simp
    ring

/-- The basis vectors of the shifted factorization of the arc are the two coordinate vectors. -/
theorem shiftedArc_basis (g : Fin 2) (m : {i // i ∉ Set.range (id : Fin 2 → Fin 2)} →₀ ℕ) :
    (shiftedArc n).basis (g, m) = (Pi.single g 1 : Fin 2 → MvPolynomial (Fin 2) ℚ) := by
  have : IsEmpty {i // i ∉ Set.range (id : Fin 2 → Fin 2)} := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
  obtain rfl : m = 0 := Subsingleton.elim m 0
  have h := restrictBasis_apply (f := (id : Fin 2 → Fin 2)) Function.injective_id
    (Pi.basisFun (MvPolynomial (Fin 2) ℚ) (Fin 2)) g 0
  have e : (MvPolynomial.monomial (0 : {i // i ∉ Set.range (id : Fin 2 → Fin 2)} →₀ ℕ)
      (1 : MvPolynomial (Fin 2) ℚ)) = 1 := rfl
  rw [e, map_one, one_smul, Pi.basisFun_apply] at h
  exact h

/-- A linear map from the shifted factorization of the arc to a restricted factorization that
takes homogeneous elements to homogeneous elements of the unrestricted factorization is
graded. -/
theorem isGradedMap_of_shiftedArc
    {M : GradedFactorization ι n (MvPolynomial.rename f (arcPotential n))}
    (φ : (shiftedArc n).carrier →ₗ[MvPolynomial (Fin 2) ℚ] (M.restrict f hf).carrier)
    (ε : ZMod 2) (k : ℤ)
    (h : ∀ (ε' : ZMod 2) (j : ℤ) (z : Fin 2 → MvPolynomial (Fin 2) ℚ), (ε' ≠ 1 → z 0 = 0) →
      (ε' ≠ 0 → z 1 = 0) → HasDegree (z 0) j → HasDegree (z 1) (j - (1 - n)) →
        M.IsHomogeneous (ε' + ε) (j + k) (φ z)) :
    IsGradedMap (shiftedArc n).basis (shiftedArc n).parity (shiftedArc n).deg
      (M.restrict f hf).basis (M.restrict f hf).parity (M.restrict f hf).deg φ ε k := by
  have : IsEmpty {i // i ∉ Set.range (id : Fin 2 → Fin 2)} := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
  refine isGradedMap_restrict_of_isHomogeneous hf φ ε k ?_
  rintro ⟨(g : Fin 2), m⟩
  rw [shiftedArc_basis]
  obtain rfl : m = 0 := Subsingleton.elim m 0
  fin_cases g
  · have key := h 1 0 (Pi.single 0 1) (fun h => absurd rfl h) (fun _ => by simp)
      (by simpa using HasDegree.one) (by simpa using HasDegree.zero _)
    refine key.congr rfl ?_
    show (0 : ℤ) + k = (if (0 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n)
      + 2 * ((Finsupp.degree (0 : {i // i ∉ Set.range (id : Fin 2 → Fin 2)} →₀ ℕ) : ℕ) : ℤ) + k
    simp
  · have key := h 0 (1 - n) (Pi.single 1 1) (fun _ => by simp) (fun h => absurd rfl h)
      (by simpa using HasDegree.zero _) (by simpa using HasDegree.one)
    refine key.congr ?_ ?_
    · show (0 : ZMod 2) + ε = (if (1 : Fin 2) = 0 then 0 else 1) + 1 + ε
      simp
      decide
    · show (1 : ℤ) - n + k = (if (1 : Fin 2) = 0 then 0 else (n : ℤ) + 1 - 2 * n)
        + 2 * ((Finsupp.degree (0 : {i // i ∉ Set.range (id : Fin 2 → Fin 2)} →₀ ℕ) : ℕ) : ℤ) + k
      simp
      ring

/-! ### Degrees -/

section Degrees

variable {c} (hc : HasDegree c 2)

include hc in
/-- If `p` has the degree `k`, then the quotient of its division has the degree `k - 2`. -/
theorem hasDegree_quot {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) :
    HasDegree ((loopData n hf ht c).quot p) (k - 2) :=
  HasDegree.divOutside hf ht hc hp

include hc in
/-- If `p` has the degree `k`, then the remainder of its division has the degree `k`. -/
theorem hasDegree_eval {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) :
    HasDegree ((loopData n hf ht c).eval p) k :=
  hp.map_algHom _ (hasDegree_substOutside_X hf hc)

/-- If a scalar `s` has the degree `k`, then its image under the inclusion of the scalars has the
degree `k`. -/
theorem hasDegree_incl {s : MvPolynomial (Fin 2) ℚ} {k : ℤ} (hs : HasDegree s k) :
    HasDegree ((loopData n hf ht c).incl s) k :=
  hs.rename f

/-- The quotient `cq` of `loopData` has the degree `2 * n - 2`. -/
theorem hasDegree_cq : HasDegree (loopData n hf ht c).cq (2 * n - 2) :=
  hasDegree_crossingQuot n t (f 1) (f 0) t

/-- The second polynomial of the wide edge of `loopData` has the degree `2 * n - 2`. -/
theorem hasDegree_u₂ : HasDegree (loopData n hf ht c).u₂ (2 * n - 2) :=
  hasDegree_wideEdgeU₂ n t (f 1) (f 0) t

/-- The variable `t` of `loopData` has the degree `2`. -/
theorem hasDegree_t : HasDegree (loopData n hf ht c).t 2 :=
  HasDegree.X t

end Degrees

/-! ### A negative crossing -/

section Negative

/-- The inclusion of the shifted factorization of the arc in the factorization of the oriented
resolution, for a negative crossing. -/
noncomputable def negInclHom :
    shiftedArc n ⟶ (boundaryFunctor n hf t).obj
      ((resolutionZero n t (f 1) (f 0) t).gradingShift (n - 1)) :=
  ⟨linOfArc (loopData n hf ht (MvPolynomial.X 0)).negIncl
      (loopData n hf ht (MvPolynomial.X 0)).negIncl_add
      (loopData n hf ht (MvPolynomial.X 0)).negIncl_smul,
    isGradedMap_of_shiftedArc n hf _ 0 0 fun ε j z p0 p1 d0 d1 => by
      rw [add_zero, add_zero]
      exact (isHomogeneous_resolutionZero_iff n f t (n - 1)).mpr
        (vecHomogeneous_degZero n (fun h => ⟨rfl, by rw [p1 h, map_zero, neg_zero]⟩)
        (fun h => ⟨by rw [p0 h, map_zero], rfl⟩) (HasDegree.zero _)
        ((hasDegree_incl n hf ht d1).neg.congr (by ring))
        ((hasDegree_incl n hf ht d0).congr (by ring)) (HasDegree.zero _)),
    LinearMap.ext fun z =>
      (congrArg _ (shiftedArc_d_apply n hf ht (MvPolynomial.X 0) z)).trans
        ((LoopData.dZero_negIncl _ z).symm.trans
          (resolutionZero_d_apply n hf ht (MvPolynomial.X 0) _).symm)⟩

/-- The projection of the factorization of the oriented resolution onto the shifted
factorization of the arc, for a negative crossing. -/
noncomputable def negProjHom :
    (boundaryFunctor n hf t).obj ((resolutionZero n t (f 1) (f 0) t).gradingShift (n - 1))
      ⟶ shiftedArc n :=
  ⟨linToArc (loopData n hf ht (MvPolynomial.X 0)).negProj
      (loopData n hf ht (MvPolynomial.X 0)).negProj_add
      (loopData n hf ht (MvPolynomial.X 0)).negProj_smul,
    isGradedMap_of_restrict_of_isHomogeneous hf _ 0 0 fun ε j x hx => by
      rw [add_zero, add_zero]
      have hx' := (isHomogeneous_resolutionZero_iff n f t (n - 1)).mp hx
      obtain ⟨d0, d1, d2, d3⟩ := hx'.degZero_coords
      have hc : HasDegree (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 2 := HasDegree.X 0
      refine isHomogeneous_shiftedArc n (fun h => ?_) (fun h => ?_)
        (((hasDegree_eval n hf ht hc d2).sub (hasDegree_eval n hf ht hc d3)).congr (by ring))
        ((((hasDegree_eval n hf ht hc (d0.mul (hasDegree_cq n hf ht))).neg.congr ?_).sub
          (hasDegree_eval n hf ht hc d1)).congr (by ring))
      · obtain ⟨e2, e3⟩ := hx'.odd h
        show (loopData n hf ht (MvPolynomial.X 0)).eval (x (Sum.inr 0))
          - (loopData n hf ht (MvPolynomial.X 0)).eval (x (Sum.inr 1)) = 0
        rw [e2, e3, map_zero, sub_zero]
      · obtain ⟨e0, e1⟩ := hx'.even h
        show -(loopData n hf ht (MvPolynomial.X 0)).eval
            (x (Sum.inl 0) * (loopData n hf ht (MvPolynomial.X 0)).cq)
          - (loopData n hf ht (MvPolynomial.X 0)).eval (x (Sum.inl 1)) = 0
        rw [e0, e1, zero_mul, map_zero, neg_zero, sub_zero]
      · ring,
    LinearMap.ext fun x =>
      (congrArg _ (resolutionZero_d_apply n hf ht (MvPolynomial.X 0) x)).trans
        ((LoopData.negProj_dZero _ rfl x).trans
          (shiftedArc_d_apply n hf ht (MvPolynomial.X 0) _).symm)⟩

/-- The retraction of `χ₁` over the polynomial ring of the boundary, for a negative crossing. -/
noncomputable def negRetrHom :
    (boundaryFunctor n hf t).obj ((resolutionZero n t (f 1) (f 0) t).gradingShift (n - 1))
      ⟶ (boundaryFunctor n hf t).obj ((resolutionOne n t (f 1) (f 0) t).gradingShift n) :=
  ⟨linRes (loopData n hf ht (MvPolynomial.X 0)).negRetr
      (loopData n hf ht (MvPolynomial.X 0)).negRetr_add
      (loopData n hf ht (MvPolynomial.X 0)).negRetr_smul,
    isGradedMap_of_restrict_of_isHomogeneous hf _ 0 0 fun ε j x hx => by
      rw [add_zero, add_zero]
      have hx' := (isHomogeneous_resolutionZero_iff n f t (n - 1)).mp hx
      obtain ⟨d0, d1, d2, d3⟩ := hx'.degZero_coords
      have hc : HasDegree (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 2 := HasDegree.X 0
      refine GradedFactorization.IsHomogeneous.restrict hf ((isHomogeneous_resolutionOne_iff n f t n).mpr
        (vecHomogeneous_degOne n (fun h => ?_) (fun h => ?_) (d0.congr (by ring))
          (((hasDegree_quot n hf ht hc (d0.mul (hasDegree_cq n hf ht))).congr ?_).add
            ((hasDegree_quot n hf ht hc d1).congr ?_))
          ((d3.congr ?_).add (((hasDegree_t n hf ht).mul
            ((hasDegree_quot n hf ht hc d2).sub (hasDegree_quot n hf ht hc d3))).congr ?_))
          (((hasDegree_quot n hf ht hc d3).sub (hasDegree_quot n hf ht hc d2)).congr ?_)))
      · obtain ⟨e0, e1⟩ := hx'.even h
        rw [e0, e1, zero_mul, map_zero, add_zero]
        exact ⟨rfl, rfl⟩
      · obtain ⟨e2, e3⟩ := hx'.odd h
        rw [e2, e3, map_zero, sub_zero, mul_zero, add_zero]
        exact ⟨rfl, rfl⟩
      all_goals ring,
    LinearMap.ext fun x =>
      (congrArg _ (resolutionZero_d_apply n hf ht (MvPolynomial.X 0) x)).trans
        ((LoopData.negRetr_dZero _ rfl x).trans
          (resolutionOne_d_apply n hf ht (MvPolynomial.X 0) _).symm)⟩

include ht in
/-- **The negative curl.**  Over the two variables of the boundary, the complex of a negative
crossing whose upper left and lower left variables are one variable `t` is equivalent to the
factorization of the arc with the parity shifted, in cohomological degree `0`: the map `χ₁` is a
split injection, and the factorization of the arc is the complement of its image. -/
theorem complexEquiv_double_chiOneB_curl :
    ComplexEquiv
      (((boundaryFunctor n hf t).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double (chiOneB n 0 t (f 1) (f 0) t)
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (shiftedArc n)) := by
  have h₁ : (boundaryFunctor n hf t).map (chiOneB n 0 t (f 1) (f 0) t) ≫ negProjHom n hf ht
      = 0 :=
    Subtype.ext (LinearMap.ext fun y =>
      (congrArg _ (chiOneB_apply n hf ht (MvPolynomial.X 0) y)).trans
        (LoopData.negProj_chiOne _ rfl y))
  have h₂ : negInclHom n hf ht ≫ negProjHom n hf ht = 𝟙 (shiftedArc n) :=
    Subtype.ext (LinearMap.ext fun z => LoopData.negProj_negIncl _ z)
  have h₃ : (boundaryFunctor n hf t).map (chiOneB n 0 t (f 1) (f 0) t) ≫ negRetrHom n hf ht
      = 𝟙 _ :=
    Subtype.ext (LinearMap.ext fun y =>
      (congrArg _ (chiOneB_apply n hf ht (MvPolynomial.X 0) y)).trans
        (LoopData.negRetr_chiOne _ rfl y))
  have h₄ : negProjHom n hf ht ≫ negInclHom n hf ht
      + negRetrHom n hf ht ≫ (boundaryFunctor n hf t).map (chiOneB n 0 t (f 1) (f 0) t)
        = 𝟙 _ :=
    Subtype.ext (LinearMap.ext fun x =>
      (congrArg (fun v => (loopData n hf ht (MvPolynomial.X 0)).negIncl
          ((loopData n hf ht (MvPolynomial.X 0)).negProj x) + v)
        (chiOneB_apply n hf ht (MvPolynomial.X 0) _)).trans
        (LoopData.negIncl_negProj_add _ rfl x))
  exact ComplexEquiv.double_of_split_snd (boundaryFunctor n hf t)
    (chiOneB n 0 t (f 1) (f 0) t) _ (negInclHom n hf ht) (negProjHom n hf ht)
    (negRetrHom n hf ht) (h₁ ▸ GradedFactorization.Homotopic.refl _)
    (h₂ ▸ GradedFactorization.Homotopic.refl _) (h₃ ▸ GradedFactorization.Homotopic.refl _)
    (h₄ ▸ GradedFactorization.Homotopic.refl _)

end Negative

end Curl

end KhovanovRozansky
