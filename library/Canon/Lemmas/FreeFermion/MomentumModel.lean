import Canon.Lemmas.FreeFermion.Table
import Canon.AltlandZirnbauer.MomentumPhases
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Hilbert-space model in matrices

An orthonormal basis turns a system of a Cartan class into a representation of symmetry data by
generators and signs, and admissible families of operators into gapped Hamiltonians; conversely a
representation on `ℂ^n` is a system of the class.

## Main definitions

* `FreeFermion.labelSymm`: the symmetry data of a Cartan label.
* `FreeFermion.spaceRep`, `FreeFermion.repSpace`: the two translations.
-/

namespace FreeFermion

open Matrix AltlandZirnbauer
open scoped InnerProductSpace

variable {L : CartanLabel}

/-- The symmetries of a Cartan label as generators: time reversal, particle-hole conjugation and
the chiral symmetry, where present. -/
abbrev labelSymm (L : CartanLabel) : Symm where
  ι := {ε // ε ∈ L.timeReversalSquare} ⊕ {ε // ε ∈ L.particleHoleSquare} ⊕ PLift (L = .AIII)
  anti := Sum.elim (fun _ => true) (Sum.elim (fun _ => true) fun _ => false)
  c := Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) fun _ => -1)
  sq := Sum.elim (fun ε => ε.1) (Sum.elim (fun ε => ε.1) fun _ => 1)
  rel := fun _ _ => 1

section Coordinates

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The coordinates of a vector. -/
noncomputable def coord (b : OrthonormalBasis n ℂ E) (v : E) : n → ℂ := fun i => ⟪b i, v⟫_ℂ

/-- The matrix of a map in orthonormal bases. -/
noncomputable def matOf (b : OrthonormalBasis n ℂ E) (b' : OrthonormalBasis m ℂ F) (A : E → F) :
    Matrix m n ℂ :=
  Matrix.of fun i j => ⟪b' i, A (b j)⟫_ℂ

omit [DecidableEq n] in
/-- The coordinates determine the vector. -/
lemma coord_injective (b : OrthonormalBasis n ℂ E) : Function.Injective (coord b) := fun v w h => by
  rw [← b.sum_repr' v, ← b.sum_repr' w]
  exact Finset.sum_congr rfl fun i _ => by rw [show ⟪b i, v⟫_ℂ = ⟪b i, w⟫_ℂ from congrFun h i]

omit [DecidableEq n] [DecidableEq m] in
/-- The matrix of a linear map in coordinates. -/
lemma matOf_mulVec (b : OrthonormalBasis n ℂ E) (b' : OrthonormalBasis m ℂ F) (A : E →ₗ[ℂ] F)
    (v : E) : matOf b b' A *ᵥ coord b v = coord b' (A v) := by
  funext i
  conv_rhs => rw [coord, ← b.sum_repr' v]
  simp [mulVec, dotProduct, matOf, coord, inner_sum, inner_smul_right, mul_comm]

omit [DecidableEq n] [DecidableEq m] in
/-- The matrix of a conjugate-linear map in coordinates. -/
lemma matOf_mulVec_anti (b : OrthonormalBasis n ℂ E) (b' : OrthonormalBasis m ℂ F)
    (A : E →ₛₗ[starRingEnd ℂ] F) (v : E) :
    matOf b b' A *ᵥ star (coord b v) = coord b' (A v) := by
  funext i
  conv_rhs => rw [coord, ← b.sum_repr' v]
  simp [mulVec, dotProduct, matOf, coord, inner_sum, inner_smul_right, mul_comm]

omit [DecidableEq m] [Fintype m] in
/-- Matrices acting alike on all coordinate vectors are equal. -/
lemma eq_of_coord (b : OrthonormalBasis n ℂ E) {A B : Matrix m n ℂ}
    (h : ∀ v, A *ᵥ coord b v = B *ᵥ coord b v) : A = B := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hb : coord b (b j) = Pi.single j 1 := by
    funext i
    simp [coord, b.inner_eq_ite, Pi.single_apply]
  rw [← hb]
  exact h _

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
/-- A composite with a conjugation in coordinates. -/
lemma mul_cj_mulVec (b : OrthonormalBasis n ℂ E) (U : Matrix m n ℂ) (A : Matrix n n ℂ) (v : E) :
    (U * cj true A) *ᵥ coord b v = U *ᵥ star (A *ᵥ star (coord b v)) := by
  rw [← mulVec_mulVec]
  congr 1
  funext i
  simp [cj, mulVec, dotProduct]

/-- A conjugate-linear isometry exchanges the arguments of the inner product. -/
lemma inner_anti (T : E →ₛₗᵢ[starRingEnd ℂ] F) (x y : E) : ⟪T x, T y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hre : ∀ x y : E, (⟪T x, T y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := fun x y => by
    have h₁ := norm_add_sq (𝕜 := ℂ) (T x) (T y)
    have h₂ := norm_add_sq (𝕜 := ℂ) x y
    rw [← map_add, T.norm_map, T.norm_map, T.norm_map] at h₁
    simpa using (h₁.symm.trans h₂)
  have hI := hre x (Complex.I • y)
  rw [LinearIsometry.map_smulₛₗ, inner_smul_right, inner_smul_right] at hI
  refine Complex.ext ((hre x y).trans ?_) ?_
  · rw [← inner_conj_symm y x, Complex.conj_re]
  · rw [← inner_conj_symm y x, Complex.conj_im]
    simp at hI
    linarith

omit [DecidableEq m] in
/-- The matrix of a conjugate-linear isometry is unitary. -/
lemma matOf_unitary_anti (b : OrthonormalBasis n ℂ E) (b' : OrthonormalBasis m ℂ F)
    (T : E ≃ₗᵢ⋆[ℂ] F) : (matOf b b' T)ᴴ * matOf b b' T = 1 := by
  ext i j
  rw [mul_apply, one_apply]
  calc ∑ k, (matOf b b' T)ᴴ i k * matOf b b' T k j = ⟪T (b i), T (b j)⟫_ℂ := by
        simp [matOf, ← b'.sum_inner_mul_inner (T (b i)) (T (b j))]
    _ = ⟪b j, b i⟫_ℂ := inner_anti T.toLinearIsometry _ _
    _ = _ := by simp [b.inner_eq_ite, eq_comm]

omit [DecidableEq m] in
/-- The matrix of a linear isometry is unitary. -/
lemma matOf_unitary (b : OrthonormalBasis n ℂ E) (b' : OrthonormalBasis m ℂ F)
    (T : E ≃ₗᵢ[ℂ] F) : (matOf b b' T)ᴴ * matOf b b' T = 1 := by
  ext i j
  rw [mul_apply, one_apply]
  calc ∑ k, (matOf b b' T)ᴴ i k * matOf b b' T k j = ⟪T (b i), T (b j)⟫_ℂ := by
        simp [matOf, ← b'.sum_inner_mul_inner (T (b i)) (T (b j))]
    _ = ⟪b i, b j⟫_ℂ := T.inner_map_map _ _
    _ = _ := by simp [b.inner_eq_ite]

end Coordinates

section Space

variable (V : ClassSpace L) {n : Type} [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℂ V.carrier)

/-- The representation of a system in an orthonormal basis. -/
noncomputable def spaceRep : Rep (labelSymm L) n where
  U := Sum.elim (fun ε => matOf b b (V.timeReversalOp ε.1 ε.2))
    (Sum.elim (fun ε => matOf b b (V.particleHoleOp ε.1 ε.2))
      fun h => matOf b b (V.chiralOp h.down))
  unitary := by
    rintro (ε | ε | h)
    exacts [matOf_unitary_anti b b _, matOf_unitary_anti b b _, matOf_unitary b b _]
  sq_mul := by
    rintro (ε | ε | h) <;> refine eq_of_coord b fun v => ?_
    · simp only [Sum.elim_inl, mul_cj_mulVec, smul_mulVec, one_mulVec]
      erw [matOf_mulVec_anti b b (V.timeReversalOp ε.1 ε.2).toLinearEquiv.toLinearMap,
        matOf_mulVec_anti b b (V.timeReversalOp ε.1 ε.2).toLinearEquiv.toLinearMap]
      funext i
      simp [coord, V.timeReversalOp_sq, inner_smul_right]
    · simp only [Sum.elim_inr, Sum.elim_inl, mul_cj_mulVec, smul_mulVec, one_mulVec]
      erw [matOf_mulVec_anti b b (V.particleHoleOp ε.1 ε.2).toLinearEquiv.toLinearMap,
        matOf_mulVec_anti b b (V.particleHoleOp ε.1 ε.2).toLinearEquiv.toLinearMap]
      funext i
      simp [coord, V.particleHoleOp_sq, inner_smul_right]
    · simp only [Sum.elim_inr, cj_false, ← mulVec_mulVec, one_mulVec, sgn_one,
        one_smul]
      erw [matOf_mulVec b b (V.chiralOp h.down).toLinearEquiv.toLinearMap,
        matOf_mulVec b b (V.chiralOp h.down).toLinearEquiv.toLinearMap]
      exact congrArg (coord b) (V.chiralOp_sq _ v)
  comm := by
    have key : ∀ (S T : V.carrier ≃ₗᵢ⋆[ℂ] V.carrier), (∀ v, S (T v) = T (S v)) →
        matOf b b S * cj true (matOf b b T) = matOf b b T * cj true (matOf b b S) := fun S T h =>
      eq_of_coord b fun v => by
        simp only [mul_cj_mulVec]
        erw [matOf_mulVec_anti b b T.toLinearEquiv.toLinearMap,
          matOf_mulVec_anti b b S.toLinearEquiv.toLinearMap,
          matOf_mulVec_anti b b S.toLinearEquiv.toLinearMap,
          matOf_mulVec_anti b b T.toLinearEquiv.toLinearMap]
        exact congrArg (coord b) (h v)
    rintro (ε | ε | h) (η | η | h') <;> simp only [Sum.elim_inl, Sum.elim_inr, sgn_one, one_smul]
    · obtain rfl : ε = η := Subtype.ext (Option.some_injective _ (ε.2.symm.trans η.2))
      rfl
    · exact key _ _ fun v => V.commute_ops _ _ _ _ v
    · obtain ⟨rfl⟩ := h'; exact absurd ε.2 (by simp [CartanLabel.timeReversalSquare])
    · exact key _ _ fun v => (V.commute_ops _ _ _ _ v).symm
    · obtain rfl : ε = η := Subtype.ext (Option.some_injective _ (ε.2.symm.trans η.2))
      rfl
    · obtain ⟨rfl⟩ := h'; exact absurd ε.2 (by simp [CartanLabel.particleHoleSquare])
    · obtain ⟨rfl⟩ := h; exact absurd η.2 (by simp [CartanLabel.timeReversalSquare])
    · obtain ⟨rfl⟩ := h; exact absurd η.2 (by simp [CartanLabel.particleHoleSquare])

/-- An admissible continuous family is a gapped Hamiltonian in coordinates. -/
lemma isHam_matOf {K : Type} [TopologicalSpace K] [Neg K] (neg : C(K, K))
    (hneg : ∀ k, neg k = -k) {H : K → (V.carrier →L[ℂ] V.carrier)} (hc : Continuous H)
    (h : V.IsAdmissible H) :
    IsHam (spaceRep V b) (momAct (labelSymm L) neg) fun k => matOf b b (H k) where
  continuous := continuous_matrix fun i j => by
    simp only [matOf, Matrix.of_apply]
    fun_prop
  herm k := by
    ext i j
    simp only [matOf, conjTranspose_apply, Matrix.of_apply, Complex.star_def, inner_conj_symm]
    exact (h.1 k).1 (b i) (b j)
  unit k := isUnit_of_injective fun v hv => by
    obtain ⟨w, rfl⟩ : ∃ w, coord b w = v := ⟨∑ i, v i • b i, funext fun i => by
      simp [coord, inner_sum, inner_smul_right, b.inner_eq_ite]⟩
    erw [matOf_mulVec b b (H k).toLinearMap] at hv
    have : H k w = H k 0 := coord_injective b (by rw [map_zero]; simpa [coord, funext_iff] using hv)
    rw [(h.1 k).2.1 this]
    funext i; simp [coord]
  equiv := by
    have key : ∀ (T : V.carrier ≃ₗᵢ⋆[ℂ] V.carrier) (c : ℤˣ) (A B : V.carrier →L[ℂ] V.carrier),
        (∀ v, T (A v) = ((c : ℤ) : ℂ) • B (T v)) →
        matOf b b T * cj true (matOf b b A) = sgn c • (matOf b b B * matOf b b T) := by
      intro T c A B hv
      have h1 : cj true (matOf b b T) * matOf b b A =
          sgn c • (cj true (matOf b b B) * cj true (matOf b b T)) := eq_of_coord b fun v => by
        apply star_injective
        rw [← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec]
        erw [matOf_mulVec b b A.toLinearMap]
        have hs : ∀ (M : Matrix n n ℂ) (u : n → ℂ), star (cj true M *ᵥ u) = M *ᵥ star u :=
          fun M u => funext fun i => by simp [cj, mulVec, dotProduct]
        have hsm : ∀ u : n → ℂ, star (sgn c • u) = sgn c • star u := fun u =>
          funext fun i => by simp
        rw [hs, hsm, hs, hs]
        erw [matOf_mulVec_anti b b T.toLinearEquiv.toLinearMap,
          matOf_mulVec_anti b b T.toLinearEquiv.toLinearMap, matOf_mulVec b b B.toLinearMap]
        funext i
        simp [coord, hv, inner_smul_right]
      simpa [cj_mul] using congrArg (cj true) h1
    rintro (ε | ε | h') k <;>
      simp only [EquivAt, momAct, spaceRep, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false,
        hneg, ContinuousMap.id_apply]
    · exact key _ 1 _ _ fun v => by simpa using h.2.1 ε.1 ε.2 k v
    · exact key _ (-1) _ _ fun v => by simpa using h.2.2.1 ε.1 ε.2 k v
    · refine eq_of_coord b fun v => ?_
      rw [cj_false, ← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec]
      erw [matOf_mulVec b b (H k).toLinearMap,
        matOf_mulVec b b (V.chiralOp h'.down).toLinearEquiv.toLinearMap,
        matOf_mulVec b b (V.chiralOp h'.down).toLinearEquiv.toLinearMap,
        matOf_mulVec b b (H k).toLinearMap]
      funext i
      have := h.2.2.2 h'.down k v
      simp [coord, this, inner_neg_right]

end Space

section Model

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A unitary matrix keeps the norm. -/
lemma nrm_mulVec_unitary {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (v : n → ℂ) :
    nrm (U *ᵥ v) = nrm v := by
  have sq : ∀ z : n → ℂ, star z ⬝ᵥ z = ((nrm z ^ 2 : ℝ) : ℂ) := fun z => by
    rw [nrm_sq]; push_cast
    exact Finset.sum_congr rfl fun i _ => by simpa [mul_comm] using Complex.conj_mul' (z i)
  refine (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (Complex.ofReal_injective ?_)
  rw [← sq, ← sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

omit [DecidableEq n] in
/-- Conjugation keeps the norm. -/
lemma nrm_star (v : n → ℂ) : nrm (star v) = nrm v :=
  le_antisymm (nrm_mono fun i => by simp) (nrm_mono fun i => by simp)

/-- The conjugate-linear isometry of `ℂ^n` with the given unitary matrix. -/
noncomputable def antiOp (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    EuclideanSpace ℂ n ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ n where
  toFun v := WithLp.toLp 2 (U *ᵥ star v.ofLp)
  map_add' v w := by simp [mulVec_add]
  map_smul' r v := by simp [mulVec_smul, star_smul]
  invFun v := WithLp.toLp 2 (star (Uᴴ *ᵥ v.ofLp))
  left_inv v := by simp [mulVec_mulVec, hU]
  right_inv v := by simp [mulVec_mulVec, mul_eq_one_comm.1 hU]
  norm_map' v := (nrm_mulVec_unitary hU _).trans (nrm_star _)

/-- The value of the isometry. -/
@[simp] lemma antiOp_apply (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (v : EuclideanSpace ℂ n) :
    antiOp U hU v = WithLp.toLp 2 (U *ᵥ star v.ofLp) := rfl

/-- The linear isometry of `ℂ^n` with the given unitary matrix. -/
noncomputable def unitOp (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n where
  toFun v := WithLp.toLp 2 (U *ᵥ v.ofLp)
  map_add' v w := by simp [mulVec_add]
  map_smul' r v := by simp [mulVec_smul]
  invFun v := WithLp.toLp 2 (Uᴴ *ᵥ v.ofLp)
  left_inv v := by simp [mulVec_mulVec, hU]
  right_inv v := by simp [mulVec_mulVec, mul_eq_one_comm.1 hU]
  norm_map' v := nrm_mulVec_unitary hU _

/-- The value of the isometry. -/
@[simp] lemma unitOp_apply (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (v : EuclideanSpace ℂ n) :
    unitOp U hU v = WithLp.toLp 2 (U *ᵥ v.ofLp) := rfl

omit [DecidableEq n] in
/-- Conjugation in coordinates. -/
lemma star_mulVec_eq {m : Type*} (U : Matrix m n ℂ) (v : n → ℂ) :
    star (U *ᵥ v) = cj true U *ᵥ star v :=
  funext fun i => by simp [cj, mulVec, dotProduct]

/-- The system of a representation. -/
noncomputable def repSpace (R : Rep (labelSymm L) n) : ClassSpace L where
  carrier := EuclideanSpace ℂ n
  finiteDimensional := inferInstance
  timeReversalOp ε h := antiOp _ (R.unitary (Sum.inl ⟨ε, h⟩))
  particleHoleOp ε h := antiOp _ (R.unitary (Sum.inr (Sum.inl ⟨ε, h⟩)))
  chiralOp h := unitOp _ (R.unitary (Sum.inr (Sum.inr ⟨h⟩)))
  timeReversalOp_sq ε h v := by
    have := R.sq_mul (Sum.inl ⟨ε, h⟩)
    simp only [Sum.elim_inl] at this
    simp [star_mulVec_eq, mulVec_mulVec, this, smul_mulVec]
  particleHoleOp_sq ε h v := by
    have := R.sq_mul (Sum.inr (Sum.inl ⟨ε, h⟩))
    simp only [Sum.elim_inl, Sum.elim_inr] at this
    simp [star_mulVec_eq, mulVec_mulVec, this, smul_mulVec]
  commute_ops ε h η h' v := by
    have := R.comm (Sum.inl ⟨ε, h⟩) (Sum.inr (Sum.inl ⟨η, h'⟩))
    simp only [Sum.elim_inl, Sum.elim_inr, sgn_one, one_smul] at this
    simp [star_mulVec_eq, mulVec_mulVec, this]
  chiralOp_sq h v := by
    have := R.sq_mul (Sum.inr (Sum.inr ⟨h⟩))
    simp only [Sum.elim_inr, cj_false, sgn_one, one_smul] at this
    simp [mulVec_mulVec, this]

/-- A gapped Hamiltonian is an admissible family of operators. -/
lemma isAdmissible_repSpace {R : Rep (labelSymm L) n} {K : Type} [TopologicalSpace K] [Neg K]
    (neg : C(K, K)) (hneg : ∀ k, neg k = -k) {H : K → Matrix n n ℂ}
    (h : IsHam R (momAct (labelSymm L) neg) H) :
    (repSpace R).IsAdmissible fun k => Matrix.toEuclideanCLM (𝕜 := ℂ) (H k) := by
  refine ⟨fun k => ⟨fun v w => ?_, ?_⟩, fun ε hε k v => ?_, fun ε hε k v => ?_, fun hε k v => ?_⟩
  · exact Matrix.isSymmetric_toEuclideanLin_iff.2 (h.herm k) v w
  · refine ⟨fun v w hvw => WithLp.ofLp_injective 2
      (mulVec_injective_iff_isUnit.2 (h.unit k) ?_), fun v => ?_⟩
    · exact congrArg WithLp.ofLp hvw
    · obtain ⟨w, hw⟩ := mulVec_surjective_iff_isUnit.2 (h.unit k) v.ofLp
      exact ⟨WithLp.toLp 2 w, WithLp.ofLp_injective 2 hw⟩
  · have := h.equiv (Sum.inl ⟨ε, hε⟩) k
    simp only [EquivAt, momAct, Sum.elim_inl, cond_true, sgn_one, one_smul, hneg] at this
    apply WithLp.ofLp_injective
    show R.U (Sum.inl ⟨ε, hε⟩) *ᵥ star (H k *ᵥ v.ofLp) =
      H (-k) *ᵥ (R.U (Sum.inl ⟨ε, hε⟩) *ᵥ star v.ofLp)
    simp [star_mulVec_eq, mulVec_mulVec, this]
  · have := h.equiv (Sum.inr (Sum.inl ⟨ε, hε⟩)) k
    simp only [EquivAt, momAct, Sum.elim_inr, Sum.elim_inl, cond_true, sgn_neg_one, neg_smul,
      one_smul, hneg] at this
    apply WithLp.ofLp_injective
    show R.U (Sum.inr (Sum.inl ⟨ε, hε⟩)) *ᵥ star (H k *ᵥ v.ofLp) =
      -(H (-k) *ᵥ (R.U (Sum.inr (Sum.inl ⟨ε, hε⟩)) *ᵥ star v.ofLp))
    simp [star_mulVec_eq, mulVec_mulVec, this, neg_mulVec]
  · have := h.equiv (Sum.inr (Sum.inr ⟨hε⟩)) k
    simp only [EquivAt, momAct, Sum.elim_inr, cond_false, cj_false, ContinuousMap.id_apply,
      sgn_neg_one, neg_smul, one_smul] at this
    apply WithLp.ofLp_injective
    show R.U (Sum.inr (Sum.inr ⟨hε⟩)) *ᵥ (H k *ᵥ v.ofLp) =
      -(H k *ᵥ (R.U (Sum.inr (Sum.inr ⟨hε⟩)) *ᵥ v.ofLp))
    simp [mulVec_mulVec, this, neg_mulVec]

end Model

end FreeFermion
