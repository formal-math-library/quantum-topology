import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Invariant

/-!
# Automorphisms that are inner modulo the surface word

If an automorphism is a conjugation modulo the normal closure of the surface word, its alternated
tensor is the alternation of `γ ⊗ Ω` for a vector `γ`, `Ω` the dual of the form.  The invariant
form of genus `g` vanishes against these tensors.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.exists_alternate_tensor_eq_outer`:
  the shape of the tensor.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.genusForm_eq_zero_of_outer`: the form
  vanishes there. -/

open Matrix

open scoped commutatorElement

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open _root_.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

/-- The square of the matrix of the form. -/
theorem omegaMatrix_mul_self : omegaMatrix g * omegaMatrix g = -1 := by
  simp [omegaMatrix, Matrix.J_squared]

/-- The transpose of the matrix of the form. -/
theorem omegaMatrix_transpose : (omegaMatrix g)ᵀ = -omegaMatrix g := by
  simp [omegaMatrix, Matrix.J_transpose]

/-- The matrix of the form preserves the form. -/
theorem omega_omegaMatrix_mulVec (u v : Vec g) :
    omega (omegaMatrix g *ᵥ u) (omegaMatrix g *ᵥ v) = omega u v := by
  simp only [omega_eq_dotProduct, Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_mulVec,
    omegaMatrix_transpose, omegaMatrix_mul_self, Matrix.mul_neg, Matrix.mul_one,
    neg_neg]

/-- The tensor `γ ⊗ Ω`. -/
def outer (γ : Vec g) : Tens g := fun r => γ r • omegaMatrix g

/-- The cyclic sum is idempotent up to the factor `3`. -/
theorem alternate_alternate (T : Tens g) : alternate (alternate T) = (3 : ℤ) • alternate T := by
  funext r
  ext p q
  simp only [alternate_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The cyclic sum is its own adjoint. -/
theorem tensDot_alternate (T T' : Tens g) :
    tensDot (alternate T) T' = tensDot T (alternate T') := by
  have h : ∀ A B : Tens g, tensDot A B = ∑ r, ∑ p, ∑ q, A r p q * B r p q := by
    intro A B
    simp only [tensDot, LinearMap.mk₂_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hc : ∀ F : (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℤ,
      ∑ r : Fin g ⊕ Fin g, ∑ p : Fin g ⊕ Fin g, ∑ q : Fin g ⊕ Fin g, F r p q =
        ∑ r : Fin g ⊕ Fin g, ∑ p : Fin g ⊕ Fin g, ∑ q : Fin g ⊕ Fin g, F p q r := by
    intro F
    rw [Finset.sum_comm_cycle]
  simp only [h, alternate_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [hc (fun r p q => T p q r * T' r p q), hc (fun r p q => T q r p * T' r p q),
    hc (fun r p q => T q r p * T' p q r)]
  abel

/-- The contraction of the form itself. -/
theorem contractForm_omegaMatrix : contractForm (omegaMatrix g) = 2 * (g : ℤ) := by
  simp [contractForm, omegaMatrix, Matrix.J, Fintype.sum_sum_type, Matrix.one_apply,
    apply_ite Neg.neg, two_mul]

/-- The contraction of the alternation of `γ ⊗ Ω`. -/
theorem contractFirst_alternate_outer (γ : Vec g) :
    contractFirst (alternate (outer γ)) = (2 * (g : ℤ) - 2) • γ := by
  funext r
  simp only [contractFirst, contractForm, LinearMap.coe_mk, AddHom.coe_mk, alternate_apply, outer,
    Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Pi.smul_apply]
  have h := contractForm_omegaMatrix (g := g)
  have h1 : ∑ p, ∑ q, omegaMatrix g p q * (γ r * omegaMatrix g p q) = 2 * (g : ℤ) * γ r := by
    rw [← h]
    simp only [contractForm, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have h2 : ∀ p, ∑ q, omegaMatrix g p q * (γ p * omegaMatrix g q r) =
      γ p * (omegaMatrix g * omegaMatrix g) p r := by
    intro p
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h3 : ∀ q, ∑ p, omegaMatrix g p q * (γ q * omegaMatrix g r p) =
      γ q * (omegaMatrix g * omegaMatrix g) r q := by
    intro q
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h1, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_comm (γ := Fin g ⊕ Fin g)
    (f := fun p q => omegaMatrix g p q * (γ q * omegaMatrix g r p)),
    Finset.sum_congr rfl fun q _ => h3 q]
  simp [omegaMatrix_mul_self, Matrix.one_apply]
  ring

/-- The form `ω³` against `γ ⊗ Ω`. -/
theorem tripleForm_outer (γ : Vec g) (T : Tens g) :
    tripleForm (outer γ) T = omega γ (contractFirst T) := by
  simp only [tripleForm, LinearMap.compl₂_apply, tensDot, LinearMap.mk₂_apply, act,
    LinearMap.coe_mk, AddHom.coe_mk, outer, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    omega_eq_dotProduct, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  have h : ((omegaMatrix g)ᵀ * (omegaMatrix g * T c * (omegaMatrix g)ᵀ)).trace =
      contractFirst T c := by
    rw [contractFirst, ← contractForm_congr omega_omegaMatrix_mulVec (T c)]
    simp only [contractForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [h]
  ring

/-- The contraction of a cyclic sum against the cyclic sum of `γ ⊗ Ω`. -/
theorem tripleForm_alternate_outer (γ : Vec g) (T : Tens g) :
    tripleForm (alternate (outer γ)) (alternate T) =
      3 * omega γ (contractFirst (alternate T)) := by
  rw [← tripleForm_outer, tripleForm, LinearMap.compl₂_apply, LinearMap.compl₂_apply,
    tensDot_alternate, alternate_act, alternate_alternate, map_smul, map_smul, smul_eq_mul]

/-- The form `ω³` is skew. -/
theorem tripleForm_swap (T T' : Tens g) : tripleForm T' T = -tripleForm T T' := by
  have h : ∀ A B : Tens g, tensDot A B = tensDot B A := fun A B => by
    simp only [tensDot, LinearMap.mk₂_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [tripleForm, LinearMap.compl₂_apply]
  rw [h T (act _ T'), tensDot_act, omegaMatrix_transpose, ← map_neg]
  congr 1
  funext r
  simp [act, Finset.sum_neg_distrib]

/-- The form of genus `g` is skew. -/
theorem genusForm_swap (T T' : Tens g) : genusForm T' T = -genusForm T T' := by
  rw [genusForm_apply, genusForm_apply, tripleForm_swap, omega_swap]
  ring

/-- The form of genus `g` vanishes against the cyclic sums of the `γ ⊗ Ω`. -/
theorem genusForm_eq_zero_of_outer {T : Tens g} {γ : Vec g}
    (hT : alternate T = alternate (outer γ)) (T' : Tens g) :
    genusForm T T' = 0 ∧ genusForm T' T = 0 := by
  have h : genusForm T T' = 0 := by
    rw [genusForm_apply, hT, tripleForm_alternate_outer, contractFirst_alternate_outer, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  exact ⟨h, by rw [genusForm_swap, h, neg_zero]⟩

/-- The second order function on the normal closure of the surface word. -/
theorem secondFun_of_mem_normalClosure {n : FreeGroup (Fin g ⊕ Fin g)}
    (hn : n ∈ Subgroup.normalClosure {Surface.surfaceRelator g}) :
    cl n = 0 ∧ ∃ c : ℤ, secondFun n = c • omegaMatrix g := by
  have hone : secondFun (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 := quadraticLift_one _ _
  have hinv : ∀ x : FreeGroup (Fin g ⊕ Fin g), secondFun x⁻¹ = -secondFun x := fun x => by
    have hw : wedgeTensor (cl x) (cl x) = 0 := by ext p q; simp
    rw [secondFun, quadraticLift_inv]
    rw [show cl x = freeClass (fun a => Pi.single a 1) x from rfl] at hw
    rw [hw, add_zero]
    rfl
  refine Subgroup.closure_induction (p := fun x _ => cl x = 0 ∧ ∃ c : ℤ,
    secondFun x = c • omegaMatrix g) ?_ ⟨cl_one, 0, by simp [hone]⟩ ?_ ?_ hn
  · intro x hx
    rw [Group.conjugatesOfSet, Set.mem_iUnion₂] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [Set.mem_singleton_iff] at hy
    obtain ⟨u, rfl⟩ := isConj_iff.1 (hy ▸ hxy)
    have h0 := cl_surfaceRelator (g := g)
    refine ⟨by simp [h0], 2, ?_⟩
    have h := secondFun_surfaceRelator (1 : Aut g)
    rw [MulAut.one_apply, classMatrix_one, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one] at h
    rw [secondFun_mul, secondFun_mul, hinv, h, h0]
    simp [-zsmul_eq_mul, h0, omegaMatrix, show wedgeTensor (cl u) (cl u) = 0 by ext p q; simp]
  · rintro x y _ _ ⟨hx, c, hc⟩ ⟨hy, d, hd⟩
    exact ⟨by simp [hx, hy], c + d, by rw [secondFun_mul, hc, hd, hx, add_smul]; simp⟩
  · rintro x _ ⟨hx, c, hc⟩
    exact ⟨by simp [hx], -c, by rw [hinv, hc, neg_smul]⟩

/-- **An automorphism that is a conjugation modulo the surface word has the alternated tensor of
some `γ ⊗ Ω`.** -/
theorem exists_alternate_tensor_eq_outer (α : Aut g) (w : FreeGroup (Fin g ⊕ Fin g))
    (h : ∀ x, (w * x * w⁻¹)⁻¹ * α⁻¹ x ∈
      Subgroup.normalClosure {Surface.surfaceRelator g}) :
    ∃ γ, alternate (tensor α) = alternate (outer γ) := by
  have hcl : ∀ x, cl (α⁻¹ x) = cl x := fun x => by
    have := (secondFun_of_mem_normalClosure (h x)).1
    simp only [cl_mul, cl_inv] at this
    linear_combination (norm := abel) this
  have hM : classMatrix α = 1 := by
    ext p a
    have := hcl (α (FreeGroup.of a))
    rw [MulAut.inv_apply_self] at this
    simp [classMatrix, ← this, Matrix.one_apply, Pi.single_apply]
  have hinv : ∀ x : FreeGroup (Fin g ⊕ Fin g), secondFun x⁻¹ = -secondFun x := fun x => by
    rw [secondFun, quadraticLift_inv]
    exact add_eq_left.2 (by ext p q; simp)
  choose c hc using fun a => (secondFun_of_mem_normalClosure (h (FreeGroup.of a))).2
  have hd : ∀ a, displacement α (FreeGroup.of a) =
      c a • omegaMatrix g + (2 : ℤ) • wedgeTensor (cl w) (Pi.single a 1) := by
    intro a
    set y := (w * FreeGroup.of a * w⁻¹)⁻¹ * α⁻¹ (FreeGroup.of a) with hy
    have hdec : α⁻¹ (FreeGroup.of a) = w * FreeGroup.of a * w⁻¹ * y := by
      rw [hy, mul_inv_cancel_left]
    rw [displacement, hM, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, hdec,
      secondFun_mul, secondFun_mul, secondFun_mul, hinv, hc a,
      (secondFun_of_mem_normalClosure (h (FreeGroup.of a))).1]
    ext p q
    simp [-zsmul_eq_mul, show secondFun (FreeGroup.of a) = 0 from quadraticLift_of _ _ a]
    ring
  refine ⟨dualVec c - (4 : ℤ) • cl w, ?_⟩
  have ht : tensor α = outer (dualVec c) - (2 : ℤ) • fun r => Matrix.of fun p q =>
      cl w p * omegaMatrix g q r + cl w q * omegaMatrix g r p := by
    funext r
    ext p q
    rcases r with i | i <;>
      simp [-zsmul_eq_mul, tensor, hd, dualVec, outer, omegaMatrix, Matrix.J] <;>
      rcases p with j | j <;> rcases q with l | l <;>
        simp [Matrix.one_apply, Pi.single_apply, eq_comm] <;> ring
  rw [ht]
  funext r
  ext p q
  simp [-zsmul_eq_mul, alternate_apply, outer]
  ring

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
