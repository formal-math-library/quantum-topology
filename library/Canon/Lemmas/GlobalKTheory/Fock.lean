import Canon.AlgebraicTopology.KTheory.Global.Connective.Fock
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Instances.Matrix

/-!
# Block matrices, permutations, degrees and continuity on the symmetric algebra

Facts about the polynomial model of `Sym(ℂⁿ)`: how block sums and permutation matrices act, that
every finite-dimensional subspace has bounded degree, that the pieces of bounded degree are finite
dimensional, and that the orthogonal action is continuous on each of them.
-/

open MvPolynomial
open scoped InnerProductSpace Matrix

noncomputable section

namespace GlobalKTheory.Fock

variable {n p k : ℕ}

/-- The entries of a block sum at the indices of the two summands. -/
theorem block_entries (h : n + p = k) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A 0 0 B)) :
    (∀ a b, C (inlIdx h a) (inlIdx h b) = A a b) ∧
      (∀ a b, C (inrIdx h a) (inrIdx h b) = B a b) ∧
      (∀ a b, C (inlIdx h a) (inrIdx h b) = 0) ∧ ∀ a b, C (inrIdx h a) (inlIdx h b) = 0 := by
  subst h hC
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
    simp [inlIdx, inrIdx, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

/-- A sum over the indices splits along the two summands. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (h : n + p = k) (f : Fin k → M) :
    ∑ j, f j = (∑ a, f (inlIdx h a)) + ∑ b, f (inrIdx h b) := by
  subst h
  simp [inlIdx, inrIdx, Fin.sum_univ_add]

/-- A block sum acts separately on the two factors of the multiplication. -/
theorem act_comp_incl (h : n + p = k) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A 0 0 B)) :
    (act C).comp (incl (inlIdx h)) = (incl (inlIdx h)).comp (act A) ∧
      (act C).comp (incl (inrIdx h)) = (incl (inrIdx h)).comp (act B) := by
  obtain ⟨h11, h22, h12, h21⟩ := block_entries h hC
  constructor
  · show (subst C).comp (rename (inlIdx h)) = (rename (inlIdx h)).comp (subst A)
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [subst, sum_split h, h11, h21]
  · show (subst C).comp (rename (inrIdx h)) = (rename (inrIdx h)).comp (subst B)
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [subst, sum_split h, h12, h22]

/-- The transpose of a block sum acts separately on the two halves of a vector. -/
theorem block_mulVec (h : n + p = k) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A 0 0 B)) (w : Fin k → ℝ) :
    (Cᵀ *ᵥ w) ∘ inlIdx h = Aᵀ *ᵥ (w ∘ inlIdx h) ∧
      (Cᵀ *ᵥ w) ∘ inrIdx h = Bᵀ *ᵥ (w ∘ inrIdx h) := by
  obtain ⟨h11, h22, h12, h21⟩ := block_entries h hC
  constructor <;> funext i <;>
    simp [Matrix.mulVec, dotProduct, sum_split h, h11, h12, h21, h22]

/-- A permutation matrix acts by renaming the variables. -/
theorem act_permMatrix (π : Equiv.Perm (Fin k)) :
    act (π.permMatrix ℝ) = incl π.symm := by
  show subst (π.permMatrix ℝ) = rename π.symm
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [subst, aeval_X, rename_X, Finset.sum_eq_single (π.symm i)]
  · simp [Equiv.Perm.permMatrix]
  · intro j _ hj
    have : π j ≠ i := fun hji => hj (by rw [← hji, Equiv.symm_apply_apply])
    simp [Equiv.Perm.permMatrix, this]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

/-- The transpose of a permutation matrix permutes coordinates. -/
theorem transpose_permMatrix_mulVec (π : Equiv.Perm (Fin k)) (w : Fin k → ℝ) :
    (π.permMatrix ℝ)ᵀ *ᵥ w = w ∘ π.symm := by
  rw [Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
  rfl

/-- Inclusions of variables compose. -/
theorem incl_comp_incl {q : ℕ} (e : Fin n → Fin p) (f : Fin p → Fin q) :
    (incl f).comp (incl e) = incl (f ∘ e) :=
  AlgHom.ext fun g => rename_rename e f (poly g)

/-- Renaming the variables by the identity. -/
theorem incl_id : incl (id : Fin n → Fin n) = AlgHom.id ℂ (Fock n) :=
  AlgHom.ext fun g => rename_id_apply (poly g)

/-- The degree does not grow under a linear substitution. -/
theorem act_mem_degreeLE (A : Matrix (Fin n) (Fin n) ℝ) {j : ℕ} {f : Fock n}
    (hf : f ∈ degreeLE n j) : act A f ∈ degreeLE n j := by
  classical
  rw [mem_degreeLE] at hf ⊢
  refine le_trans ?_ hf
  show (subst A (poly f)).totalDegree ≤ _
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun α hα => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine ((totalDegree_finsetProd _ _).trans ?_).trans (le_totalDegree hα)
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  refine (Nat.mul_le_mul_left _ ?_).trans (mul_one _).le
  refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X, zero_add]

/-- An inclusion of variables does not raise the degree. -/
theorem incl_mem_degreeLE (e : Fin n → Fin k) {j : ℕ} {f : Fock n} (hf : f ∈ degreeLE n j) :
    incl e f ∈ degreeLE k j :=
  (totalDegree_rename_le e (poly f)).trans hf

/-- Degrees add under multiplication. -/
theorem mul_mem_degreeLE {i j : ℕ} {f g : Fock n} (hf : f ∈ degreeLE n i) (hg : g ∈ degreeLE n j) :
    f * g ∈ degreeLE n (i + j) :=
  (totalDegree_mul (poly f) (poly g)).trans (Nat.add_le_add hf hg)

/-- The degree pieces increase. -/
theorem degreeLE_mono : Monotone (degreeLE n) := fun _ _ h _ hf => le_trans hf h

/-- The degree pieces are finite-dimensional. -/
instance finiteDimensional_degreeLE (j : ℕ) : FiniteDimensional ℂ (degreeLE n j) := by
  set c : degreeLE n j →ₗ[ℂ] (Fin n → Fin (j + 1)) → ℂ :=
    { toFun := fun f a => coeff (Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)) (poly f.1)
      map_add' := fun f g => funext fun a => coeff_add _ (poly f.1) (poly g.1)
      map_smul' := fun r f => funext fun a => coeff_smul _ r (poly f.1) }
  refine FiniteDimensional.of_injective c fun f g hfg => Subtype.ext ?_
  refine poly.injective (MvPolynomial.ext _ _ fun α => ?_)
  by_cases hα : ∀ i, α i ≤ j
  · have h := congrFun hfg fun i => ⟨α i, Nat.lt_succ_of_le (hα i)⟩
    have e : (Finsupp.equivFunOnFinite.symm fun i => α i) = α := Finsupp.ext fun i => rfl
    simpa [c, e] using h
  · have hz : ∀ f : degreeLE n j, coeff α (poly f.1) = 0 := fun f => by
      by_contra hne
      refine hα fun i => le_trans ?_ ((le_totalDegree (mem_support_iff.2 hne)).trans f.2)
      by_cases hi : i ∈ α.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _
    rw [hz, hz]

/-- Every finite-dimensional subspace has bounded degree. -/
theorem exists_le_degreeLE (S : Submodule ℂ (Fock n)) [FiniteDimensional ℂ S] :
    ∃ j, S ≤ degreeLE n j := by
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional S).2 ‹_›
  refine ⟨s.sup fun f => (poly f).totalDegree, hs ▸ Submodule.span_le.2 fun f hf => ?_⟩
  exact Finset.le_sup (f := fun f => (poly f).totalDegree) hf

/-- The expansion of an element of a finite-dimensional subspace in its orthonormal basis. -/
theorem sum_basis {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (W : Submodule ℂ U)
    [FiniteDimensional ℂ W] {x : U} (hx : x ∈ W) :
    ∑ b, ⟪(stdOrthonormalBasis ℂ W b : U), x⟫_ℂ • (stdOrthonormalBasis ℂ W b : U) = x := by
  have h := congrArg Subtype.val ((stdOrthonormalBasis ℂ W).sum_repr' ⟨x, hx⟩)
  simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Submodule.coe_inner] using h

/-- A multiplication by an orthogonal matrix is norm preserving. -/
theorem norm_act (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : Fock n) : ‖act A.1 f‖ = ‖f‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ f, inner_act A.2]

/-- The coefficient of a substituted monomial is continuous in the matrix. -/
theorem continuous_coeff_subst (g : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ) :
    Continuous fun A : Matrix (Fin n) (Fin n) ℝ => coeff α (subst A g) := by
  classical
  induction g using MvPolynomial.induction_on generalizing α with
  | C c => simp only [subst, aeval_C]; exact continuous_const
  | add f g hf hg => simp only [map_add, coeff_add]; exact (hf α).add (hg α)
  | mul_X f i hf =>
    simp only [map_mul, coeff_mul]
    refine continuous_finsetSum _ fun x _ => (hf x.1).mul ?_
    simp only [subst, aeval_X, coeff_sum, coeff_C_mul]
    exact continuous_finsetSum _ fun l _ =>
      ((Complex.continuous_ofReal.comp (continuous_id.matrix_elem l i)).mul continuous_const)

/-- The orthogonal action on a fixed element is continuous in the matrix. -/
theorem continuous_act (f : Fock n) :
    Continuous fun A : Matrix.orthogonalGroup (Fin n) ℝ => act A.1 f := by
  classical
  obtain ⟨j, hj⟩ := exists_le_degreeLE (ℂ ∙ f)
  have hm : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, act A.1 f ∈ degreeLE n j := fun A =>
    act_mem_degreeLE A.1 (hj (Submodule.mem_span_singleton_self f))
  set e := stdOrthonormalBasis ℂ (degreeLE n j)
  have he : (fun A : Matrix.orthogonalGroup (Fin n) ℝ => act A.1 f) =
      fun A => ∑ b, ⟪(e b : Fock n), act A.1 f⟫_ℂ • (e b : Fock n) :=
    funext fun A => (sum_basis (degreeLE n j) (hm A)).symm
  rw [he]
  refine continuous_finsetSum _ fun b _ => ?_
  have hb : Continuous fun A : Matrix.orthogonalGroup (Fin n) ℝ =>
      ⟪(e b : Fock n), act A.1 f⟫_ℂ := by
    simp only [inner_eq_pairing, pairing]
    exact continuous_finsetSum _ fun α _ => continuous_const.mul (continuous_const.mul
      ((continuous_coeff_subst (poly f) α).comp continuous_subtype_val))
  have hs : Continuous fun z : ℂ => z • (e b : Fock n) :=
    continuous_id.smul continuous_const
  exact hs.comp hb

/-- The product of two elements in disjoint variables has the product of the norms. -/
theorem norm_mulMap (h : n + p = k) (f : Fock n) (g : Fock p) :
    ‖mulMap h f g‖ = ‖f‖ * ‖g‖ := by
  have h2 : ‖mulMap h f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [mul_pow, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ _ _ _ _ f,
      @norm_sq_eq_re_inner ℂ _ _ _ _ g, inner_mulMap, RCLike.mul_re, inner_self_im, zero_mul,
      sub_zero]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The multiplication is jointly continuous. -/
theorem continuous_mulMap (h : n + p = k) :
    Continuous fun x : Fock n × Fock p => mulMap h x.1 x.2 :=
  ((mulMap h).mkContinuous₂ 1 fun f g => by rw [one_mul, norm_mulMap]).continuous₂

end GlobalKTheory.Fock
