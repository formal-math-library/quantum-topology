import Canon.Lemmas.BraidRep.Anyon
import Canon.Lemmas.JonesRep.TensorIrreducible

/-!
# Two sectors of the path model at once

The claim `JonesRep.JointDense r n` gives more than the density of the braid group in every
sector of the path model: for two different sectors, every pair of special unitary matrices is a
limit of pairs of matrices of one braid (`JointDense.prod_mem_closure`).  So the two sector
representations satisfy the tensor condition `JonesRep.ClosureContainsSUTensor`, and this
remains true when either of them is replaced by its complex conjugate
(`JointDense.closureContainsSUTensor_sectorRepCond`), when the operators of the two
representations are multiplied by roots of unity (`ClosureContainsSUTensor.of_smul`), and for
representations whose Artin generators act, in bases indexed by walks, by a root of unity times
the braid matrices or their adjoints with the order of the strands reversed
(`closureContainsSUTensor_of_generators_rev_smul`).
-/

namespace JonesRep

open Braid Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {r n : ℕ}

/-- The two components, in the sectors `ℓ₁` and `ℓ₂`, of an element of the joint closure form a
limit of pairs of matrices of one braid. -/
theorem prod_mem_closure_of_mem_jointClosure {M : JointAlg r n} (hM : M ∈ jointClosure r n)
    (ℓ₁ ℓ₂ : Fin r) :
    (M ℓ₁, M ℓ₂) ∈ closure (Set.range fun g : BraidGroup n =>
      ((sectorHom r n ℓ₁ g : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ),
        (sectorHom r n ℓ₂ g : Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ))) := by
  let F : BraidGroup n →*
      Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ × Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ :=
    ((Matrix.unitaryGroup (Path r n ℓ₁) ℂ).subtype.comp (sectorHom r n ℓ₁)).prod
      ((Matrix.unitaryGroup (Path r n ℓ₂) ℂ).subtype.comp (sectorHom r n ℓ₂))
  let E : JointAlg r n →*
      Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ × Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ :=
    (Pi.evalMonoidHom (fun ℓ : Fin r => Matrix (Path r n ℓ) (Path r n ℓ) ℂ) ℓ₁).prod
      (Pi.evalMonoidHom (fun ℓ : Fin r => Matrix (Path r n ℓ) (Path r n ℓ) ℂ) ℓ₂)
  have hE : Continuous E := (continuous_apply ℓ₁).prodMk (continuous_apply ℓ₂)
  have hle : jointClosure r n ≤ (MonoidHom.mrange F).topologicalClosure.comap E := by
    refine Submonoid.topologicalClosure_minimal _ ?_ ?_
    · rw [Submonoid.closure_le]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine Submonoid.le_topologicalClosure _ ⟨BraidGroup.σ i, ?_⟩
        exact Prod.ext (sectorHom_σ i) (sectorHom_σ i)
      · refine Submonoid.le_topologicalClosure _ ⟨(BraidGroup.σ i)⁻¹, ?_⟩
        refine Prod.ext ?_ ?_
        · show ((sectorHom r n ℓ₁ (BraidGroup.σ i)⁻¹ : Matrix.unitaryGroup (Path r n ℓ₁) ℂ) :
            Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ) = star (braidMatrix r n ℓ₁ i)
          rw [map_inv, Matrix.UnitaryGroup.inv_val, sectorHom_σ]
        · show ((sectorHom r n ℓ₂ (BraidGroup.σ i)⁻¹ : Matrix.unitaryGroup (Path r n ℓ₂) ℂ) :
            Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ) = star (braidMatrix r n ℓ₂ i)
          rw [map_inv, Matrix.UnitaryGroup.inv_val, sectorHom_σ]
    · exact (Submonoid.isClosed_topologicalClosure _).preimage hE
  have h := hle hM
  have hset : ((MonoidHom.mrange F : Submonoid _) : Set _) = Set.range fun g : BraidGroup n =>
      ((sectorHom r n ℓ₁ g : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ),
        (sectorHom r n ℓ₂ g : Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ)) := rfl
  rw [← hset]
  exact h

/-- If the claim of the induction holds on `n` strands, every pair of special unitary matrices
of two different sectors is a limit of pairs of matrices of one braid. -/
theorem JointDense.prod_mem_closure (h : JointDense r n) {ℓ₁ ℓ₂ : Fin r} (hne : ℓ₁ ≠ ℓ₂)
    {u₁ : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ}
    (hu₁ : u₁ ∈ Matrix.specialUnitaryGroup (Path r n ℓ₁) ℂ)
    {u₂ : Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ}
    (hu₂ : u₂ ∈ Matrix.specialUnitaryGroup (Path r n ℓ₂) ℂ) :
    (u₁, u₂) ∈ closure (Set.range fun g : BraidGroup n =>
      ((sectorHom r n ℓ₁ g : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ),
        (sectorHom r n ℓ₂ g : Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ))) := by
  obtain ⟨X₁, hX₁, hX₁0, rfl⟩ := exists_exp_eq_of_mem_specialUnitaryGroup hu₁
  obtain ⟨X₂, hX₂, hX₂0, rfl⟩ := exists_exp_eq_of_mem_specialUnitaryGroup hu₂
  have h1 := exp_mem_of_mem_lieSet (h ℓ₁ X₁ hX₁ hX₁0)
  have h2 := exp_mem_of_mem_lieSet (h ℓ₂ X₂ hX₂ hX₂0)
  have h3 := prod_mem_closure_of_mem_jointClosure (mul_mem h1 h2) ℓ₁ ℓ₂
  have e1 : (exp (Pi.single ℓ₁ X₁ : JointAlg r n) * exp (Pi.single ℓ₂ X₂ : JointAlg r n)) ℓ₁ =
      exp X₁ := by
    rw [Pi.mul_apply, exp_jointAlg_apply, exp_jointAlg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, exp_zero, mul_one]
  have e2 : (exp (Pi.single ℓ₁ X₁ : JointAlg r n) * exp (Pi.single ℓ₂ X₂ : JointAlg r n)) ℓ₂ =
      exp X₂ := by
    rw [Pi.mul_apply, exp_jointAlg_apply, exp_jointAlg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm, exp_zero, one_mul]
  rwa [e1, e2] at h3

/-! ### The complex conjugate of a sector -/

/-- The entrywise complex conjugate of a braid matrix is its adjoint: the braid matrices are
symmetric. -/
theorem braidMatrix_map_star {ℓ : ℕ} (i : Fin (n - 1)) :
    (braidMatrix r n ℓ i).map (starRingEnd ℂ) = star (braidMatrix r n ℓ i) := by
  rw [star_braidMatrix]
  unfold braidMatrix
  ext p q
  have hA : (starRingEnd ℂ) (kauffmanA r) = (kauffmanA r)⁻¹ := star_kauffmanA r
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
    map_inv₀, hA, inv_inv, Complex.conj_ofReal]
  congr 1
  by_cases hpq : p = q
  · rw [hpq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hpq, map_zero]

/-- The complex conjugate of a sector of the path model: a braid acts on the functions on the
walks by the entrywise complex conjugate of its unitary matrix. -/
noncomputable def conjSectorRep (r n ℓ : ℕ) :
    Representation ℂ (BraidGroup n) (Path r n ℓ → ℂ) where
  toFun b := Matrix.toLin'
    ((sectorHom r n ℓ b : Matrix (Path r n ℓ) (Path r n ℓ) ℂ).map (starRingEnd ℂ))
  map_one' := by
    rw [map_one, Matrix.UnitaryGroup.one_val, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.toLin'_one]
    rfl
  map_mul' a b := by
    rw [map_mul, Matrix.UnitaryGroup.mul_val, Matrix.map_mul, Matrix.toLin'_mul]
    rfl

/-- The operator of a braid on the conjugate sector is multiplication by the conjugate of its
unitary matrix. -/
theorem conjSectorRep_apply {ℓ : ℕ} (b : BraidGroup n) :
    conjSectorRep r n ℓ b = Matrix.toLin'
      ((sectorHom r n ℓ b : Matrix (Path r n ℓ) (Path r n ℓ) ℂ).map (starRingEnd ℂ)) :=
  rfl

/-- On the conjugate sector an Artin generator acts as its inverse does on the sector. -/
theorem conjSectorRep_σ {ℓ : ℕ} (i : Fin (n - 1)) :
    conjSectorRep r n ℓ (BraidGroup.σ i) = sectorRep r n ℓ (BraidGroup.σ i)⁻¹ := by
  rw [conjSectorRep_apply, sectorRep_apply, sectorHom_σ, braidMatrix_map_star, map_inv,
    Matrix.UnitaryGroup.inv_val, sectorHom_σ]

/-- A sector of the path model, or its complex conjugate when the flag is set. -/
noncomputable def sectorRepCond (c : Bool) (r n ℓ : ℕ) :
    Representation ℂ (BraidGroup n) (Path r n ℓ → ℂ) :=
  cond c (conjSectorRep r n ℓ) (sectorRep r n ℓ)

/-- An Artin generator acts on `sectorRepCond c r n ℓ` as the generator does on the sector, or
as its inverse does when the flag is set. -/
theorem sectorRepCond_σ (c : Bool) {ℓ : ℕ} (i : Fin (n - 1)) :
    sectorRepCond c r n ℓ (BraidGroup.σ i) =
      sectorRep r n ℓ (cond c (BraidGroup.σ i)⁻¹ (BraidGroup.σ i)) := by
  cases c
  · rfl
  · exact conjSectorRep_σ i

/-- A matrix, or its entrywise complex conjugate when the flag is set. -/
noncomputable def conjCond (c : Bool) {ι : Type*} (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cond c (M.map (starRingEnd ℂ)) M

/-- Conjugating twice, with the same flag, gives the matrix back. -/
theorem conjCond_conjCond (c : Bool) {ι : Type*} (M : Matrix ι ι ℂ) :
    conjCond c (conjCond c M) = M := by
  cases c
  · rfl
  · ext i j
    simp [conjCond]

/-- The matrix, or its entrywise conjugate, depends continuously on the matrix. -/
theorem continuous_conjCond (c : Bool) {ι : Type*} :
    Continuous (conjCond c : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  cases c
  · exact continuous_id
  · exact Continuous.matrix_map continuous_id Complex.continuous_conj

/-- The entrywise conjugate of a special unitary matrix is special unitary. -/
theorem conjCond_mem_specialUnitaryGroup (c : Bool) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ specialUnitaryGroup ι ℂ) :
    conjCond c M ∈ specialUnitaryGroup ι ℂ := by
  cases c
  · exact hM
  · obtain ⟨h1, h2⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hM
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff] at h1 ⊢
      have h3 := congrArg (fun X : Matrix ι ι ℂ => X.map (starRingEnd ℂ)) h1
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h3
      have h4 : (star M).map (starRingEnd ℂ) = star (M.map (starRingEnd ℂ)) := by
        ext i j
        simp [Matrix.star_apply]
      rw [h4] at h3
      exact h3
    · have h3 : (M.map (starRingEnd ℂ)).det = (starRingEnd ℂ) M.det :=
        ((starRingEnd ℂ).map_det M).symm
      show (M.map (starRingEnd ℂ)).det = 1
      rw [h3, h2, map_one]

/-- The entrywise conjugate of a unitary matrix is unitary. -/
theorem conjCond_mem_unitaryGroup (c : Bool) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) : conjCond c M ∈ unitaryGroup ι ℂ := by
  cases c
  · exact hM
  · rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
    have h3 := congrArg (fun X : Matrix ι ι ℂ => X.map (starRingEnd ℂ)) hM
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h3
    have h4 : (star M).map (starRingEnd ℂ) = star (M.map (starRingEnd ℂ)) := by
      ext i j
      simp [Matrix.star_apply]
    rw [h4] at h3
    exact h3

/-- The operator of a braid on `sectorRepCond c r n ℓ` is multiplication by its unitary matrix,
conjugated when the flag is set. -/
theorem sectorRepCond_apply (c : Bool) {ℓ : ℕ} (b : BraidGroup n) :
    sectorRepCond c r n ℓ b = Matrix.toLin'
      (conjCond c (sectorHom r n ℓ b : Matrix (Path r n ℓ) (Path r n ℓ) ℂ)) := by
  cases c <;> rfl

/-- **Two sectors at once.** If the claim of the induction holds on `n` strands, two different
sectors of the path model, each of them or its complex conjugate, satisfy the tensor condition:
every Kronecker product of two special unitary matrices is a limit of Kronecker products of the
matrices of one braid. -/
theorem JointDense.closureContainsSUTensor_sectorRepCond (h : JointDense r n) {ℓ₁ ℓ₂ : Fin r}
    (hne : ℓ₁ ≠ ℓ₂) (c₁ c₂ : Bool) :
    ClosureContainsSUTensor (sectorRepCond c₁ r n ℓ₁) (sectorRepCond c₂ r n ℓ₂) := by
  classical
  let e₁ : Path r n ℓ₁ ≃ Fin (Fintype.card (Path r n ℓ₁)) := Fintype.equivFin _
  let e₂ : Path r n ℓ₂ ≃ Fin (Fintype.card (Path r n ℓ₂)) := Fintype.equivFin _
  let b₁ : Module.Basis (Fin (Fintype.card (Path r n ℓ₁))) ℂ (Path r n ℓ₁ → ℂ) :=
    (Pi.basisFun ℂ (Path r n ℓ₁)).reindex e₁
  let b₂ : Module.Basis (Fin (Fintype.card (Path r n ℓ₂))) ℂ (Path r n ℓ₂ → ℂ) :=
    (Pi.basisFun ℂ (Path r n ℓ₂)).reindex e₂
  have hmat₁ : ∀ g : BraidGroup n, LinearMap.toMatrix b₁ b₁ (sectorRepCond c₁ r n ℓ₁ g) =
      (conjCond c₁ (sectorHom r n ℓ₁ g : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ)).submatrix
        e₁.symm e₁.symm := by
    intro g
    ext i j
    rw [LinearMap.toMatrix_apply, sectorRepCond_apply]
    simp [b₁, Matrix.toLin'_apply]
  have hmat₂ : ∀ g : BraidGroup n, LinearMap.toMatrix b₂ b₂ (sectorRepCond c₂ r n ℓ₂ g) =
      (conjCond c₂ (sectorHom r n ℓ₂ g : Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ)).submatrix
        e₂.symm e₂.symm := by
    intro g
    ext i j
    rw [LinearMap.toMatrix_apply, sectorRepCond_apply]
    simp [b₂, Matrix.toLin'_apply]
  refine ⟨_, _, b₁, b₂, fun g => ?_, fun g => ?_, fun u₁ hu₁ u₂ hu₂ => ?_⟩
  · rw [hmat₁]
    exact submatrix_equiv_mem_unitaryGroup _ (conjCond_mem_unitaryGroup c₁ (sectorHom r n ℓ₁ g).2)
  · rw [hmat₂]
    exact submatrix_equiv_mem_unitaryGroup _ (conjCond_mem_unitaryGroup c₂ (sectorHom r n ℓ₂ g).2)
  · have h1 := h.prod_mem_closure hne
      (conjCond_mem_specialUnitaryGroup c₁ (submatrix_equiv_mem_specialUnitaryGroup e₁ hu₁))
      (conjCond_mem_specialUnitaryGroup c₂ (submatrix_equiv_mem_specialUnitaryGroup e₂ hu₂))
    have hk : Continuous (Function.uncurry fun
        (A : Matrix (Fin (Fintype.card (Path r n ℓ₁))) (Fin (Fintype.card (Path r n ℓ₁))) ℂ)
        (B : Matrix (Fin (Fintype.card (Path r n ℓ₂))) (Fin (Fintype.card (Path r n ℓ₂))) ℂ) =>
          Matrix.kronecker A B) :=
      continuous_matrix fun i j =>
        (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
    have hΦ : Continuous fun p : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ ×
        Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ =>
        Matrix.kronecker ((conjCond c₁ p.1).submatrix e₁.symm e₁.symm)
          ((conjCond c₂ p.2).submatrix e₂.symm e₂.symm) :=
      hk.comp ((((continuous_conjCond c₁).comp continuous_fst).matrix_submatrix _ _).prodMk
        (((continuous_conjCond c₂).comp continuous_snd).matrix_submatrix _ _))
    have h2 := image_closure_subset_closure_image hΦ ⟨_, h1, rfl⟩
    simp only [conjCond_conjCond] at h2
    have e1 : (u₁.submatrix e₁ e₁).submatrix e₁.symm e₁.symm = u₁ := by
      ext i j
      simp
    have e2 : (u₂.submatrix e₂ e₂).submatrix e₂.symm e₂.symm = u₂ := by
      ext i j
      simp
    rw [e1, e2, ← Set.range_comp] at h2
    have e3 : (fun g : BraidGroup n => Matrix.kronecker
        (LinearMap.toMatrix b₁ b₁ (sectorRepCond c₁ r n ℓ₁ g))
        (LinearMap.toMatrix b₂ b₂ (sectorRepCond c₂ r n ℓ₂ g))) =
        (fun p : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ × Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ =>
          Matrix.kronecker ((conjCond c₁ p.1).submatrix e₁.symm e₁.symm)
            ((conjCond c₂ p.2).submatrix e₂.symm e₂.symm)) ∘
          fun g : BraidGroup n =>
            ((sectorHom r n ℓ₁ g : Matrix (Path r n ℓ₁) (Path r n ℓ₁) ℂ),
              (sectorHom r n ℓ₂ g : Matrix (Path r n ℓ₂) (Path r n ℓ₂) ℂ)) := by
      funext g
      simp only [Function.comp_apply, hmat₁, hmat₂]
    rw [e3]
    exact h2

/-! ### Roots of unity and the order of the strands -/

section Twist

open scoped Kronecker

variable {G : Type*} [Monoid G] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- Powers of a Kronecker product. -/
theorem kronecker_pow {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁]
    [DecidableEq m₂] (A : Matrix m₁ m₁ ℂ) (B : Matrix m₂ m₂ ℂ) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, Matrix.one_kronecker_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.mul_kronecker_mul]

/-- The tensor condition is unchanged when the operators of the two representations are
multiplied by roots of unity of a fixed order: if `ρ₁' g = χ₁ g • ρ₁ g` and `ρ₂' g = χ₂ g • ρ₂ g`
with `χ₁ g ^ k = χ₂ g ^ k = 1` for all `g`, `k ≥ 1`, and `ρ₁`, `ρ₂` satisfy the tensor
condition, then so do `ρ₁'`, `ρ₂'`. -/
theorem ClosureContainsSUTensor.of_smul {ρ₁ ρ₁' : Representation ℂ G V₁}
    {ρ₂ ρ₂' : Representation ℂ G V₂} {k : ℕ} (hk : k ≠ 0) (χ₁ χ₂ : G → ℂ)
    (hχ₁ : ∀ g, χ₁ g ^ k = 1) (hχ₂ : ∀ g, χ₂ g ^ k = 1) (h₁ : ∀ g, ρ₁' g = χ₁ g • ρ₁ g)
    (h₂ : ∀ g, ρ₂' g = χ₂ g • ρ₂ g) (h : ClosureContainsSUTensor ρ₁ ρ₂) :
    ClosureContainsSUTensor ρ₁' ρ₂' := by
  obtain ⟨m₁, m₂, b₁, b₂, hb₁, hb₂, hcl⟩ := h
  have hM₁ : ∀ g, LinearMap.toMatrix b₁ b₁ (ρ₁' g) = χ₁ g • LinearMap.toMatrix b₁ b₁ (ρ₁ g) := by
    intro g
    rw [h₁ g, map_smul]
  have hM₂ : ∀ g, LinearMap.toMatrix b₂ b₂ (ρ₂' g) = χ₂ g • LinearMap.toMatrix b₂ b₂ (ρ₂ g) := by
    intro g
    rw [h₂ g, map_smul]
  have hnorm : ∀ {χ : G → ℂ}, (∀ g, χ g ^ k = 1) → ∀ g, χ g * star (χ g) = 1 := by
    intro χ hχ g
    have h1 : ‖χ g‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hχ g) hk
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  have hK : ∀ g, (LinearMap.toMatrix b₁ b₁ (ρ₁' g)) ⊗ₖ (LinearMap.toMatrix b₂ b₂ (ρ₂' g)) =
      (χ₁ g * χ₂ g) • ((LinearMap.toMatrix b₁ b₁ (ρ₁ g)) ⊗ₖ (LinearMap.toMatrix b₂ b₂ (ρ₂ g))) := by
    intro g
    rw [hM₁, hM₂, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  refine ⟨m₁, m₂, b₁, b₂, fun g => ?_, fun g => ?_, fun u₁ hu₁ u₂ hu₂ => ?_⟩
  · rw [hM₁, Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hnorm hχ₁,
      Matrix.mem_unitaryGroup_iff.1 (hb₁ g), one_smul]
  · rw [hM₂, Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hnorm hχ₂,
      Matrix.mem_unitaryGroup_iff.1 (hb₂ g), one_smul]
  · obtain ⟨v₁, hv₁, rfl⟩ := exists_pow_eq_of_mem_specialUnitaryGroup hu₁ hk
    obtain ⟨v₂, hv₂, rfl⟩ := exists_pow_eq_of_mem_specialUnitaryGroup hu₂ hk
    let N : Submonoid (Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ) :=
      { carrier := Set.range fun g =>
          (LinearMap.toMatrix b₁ b₁ (ρ₁' g)) ⊗ₖ (LinearMap.toMatrix b₂ b₂ (ρ₂' g))
        one_mem' := ⟨1, by simp [LinearMap.toMatrix_one]⟩
        mul_mem' := by
          rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
          exact ⟨g * g', by simp [LinearMap.toMatrix_mul, Matrix.mul_kronecker_mul]⟩ }
    have hfin : {ζ : ℂ | ζ ^ k = 1}.Finite :=
      (Polynomial.nthRoots k (1 : ℂ)).toFinset.finite_toSet.subset fun ζ hζ => by
        simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hk)] using hζ
    have hT : IsClosed (⋃ ζ ∈ {ζ : ℂ | ζ ^ k = 1},
        {x : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ |
          ζ • x ∈ (N.topologicalClosure : Set _)}) :=
      hfin.isClosed_biUnion fun ζ _ =>
        (Submonoid.isClosed_topologicalClosure N).preimage (continuous_const_smul ζ)
    have hsub : (Set.range fun g =>
        (LinearMap.toMatrix b₁ b₁ (ρ₁ g)) ⊗ₖ (LinearMap.toMatrix b₂ b₂ (ρ₂ g))) ⊆
        ⋃ ζ ∈ {ζ : ℂ | ζ ^ k = 1}, {x : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ |
          ζ • x ∈ (N.topologicalClosure : Set _)} := by
      rintro _ ⟨g, rfl⟩
      refine Set.mem_biUnion (show χ₁ g * χ₂ g ∈ {ζ : ℂ | ζ ^ k = 1} from ?_)
        (Submonoid.le_topologicalClosure N ⟨g, hK g⟩)
      show (χ₁ g * χ₂ g) ^ k = 1
      rw [mul_pow, hχ₁, hχ₂, one_mul]
    obtain ⟨ζ, hζ, hζv⟩ := Set.mem_iUnion₂.1 (closure_minimal hsub hT (hcl v₁ hv₁ v₂ hv₂))
    have hζ' : ζ ^ k = 1 := hζ
    have hpow : (ζ • (v₁ ⊗ₖ v₂)) ^ k = (v₁ ^ k) ⊗ₖ (v₂ ^ k) := by
      rw [smul_pow, hζ', one_smul, kronecker_pow]
    have hmem : (ζ • (v₁ ⊗ₖ v₂)) ^ k ∈ N.topologicalClosure :=
      pow_mem (show ζ • (v₁ ⊗ₖ v₂) ∈ N.topologicalClosure from hζv) k
    rw [hpow] at hmem
    exact hmem

end Twist

section BraidTwist

variable {V₁ V₂ V₁' V₂' : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
  [Module ℂ V₂] [AddCommGroup V₁'] [Module ℂ V₁'] [AddCommGroup V₂'] [Module ℂ V₂']

/-- Two linear equivalences that carry roots of unity times the actions of each Artin generator
`σ_i` to the actions of the flipped generator `σ_{n-i}` carry the tensor condition from the first
pair of representations of the braid group to the second. -/
theorem ClosureContainsSUTensor.of_generators_rev_smul
    {ρ₁ : Representation ℂ (BraidGroup n) V₁} {ρ₂ : Representation ℂ (BraidGroup n) V₂}
    {ρ₁' : Representation ℂ (BraidGroup n) V₁'} {ρ₂' : Representation ℂ (BraidGroup n) V₂'}
    (e₁ : V₁ ≃ₗ[ℂ] V₁') (e₂ : V₂ ≃ₗ[ℂ] V₂') {ζ₁ ζ₂ : ℂ} {k : ℕ} (hk : k ≠ 0)
    (hζ₁ : ζ₁ ^ k = 1) (hζ₂ : ζ₂ ^ k = 1)
    (h₁ : ∀ (i : Fin (n - 1)) (v : V₁),
      e₁ (ζ₁ • ρ₁ (BraidGroup.σ i) v) = ρ₁' (BraidGroup.σ i.rev) (e₁ v))
    (h₂ : ∀ (i : Fin (n - 1)) (v : V₂),
      e₂ (ζ₂ • ρ₂ (BraidGroup.σ i) v) = ρ₂' (BraidGroup.σ i.rev) (e₂ v))
    (h : ClosureContainsSUTensor ρ₁ ρ₂) : ClosureContainsSUTensor ρ₁' ρ₂' := by
  have key : ∀ {ζ : ℂ}, ζ ^ k = 1 → ∃ χ : BraidGroup n →* ℂˣ,
      (∀ g, (χ g : ℂ) ^ k = 1) ∧ ∀ i, (χ (BraidGroup.σ i) : ℂ) = ζ := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun h0 => by
      rw [h0, zero_pow hk] at hζ
      exact zero_ne_one hζ
    refine ⟨BraidGroup.lift (fun _ => Units.mk0 ζ hζ0) (fun _ _ _ => mul_comm _ _)
      (fun _ _ _ => rfl), fun g => ?_, fun i => ?_⟩
    · have h1 : (powMonoidHom k).comp (BraidGroup.lift (fun _ => Units.mk0 ζ hζ0)
          (fun _ _ _ => mul_comm _ _) (fun _ _ _ => rfl) : BraidGroup n →* ℂˣ) = 1 :=
        BraidGroup.hom_ext fun i => by
          rw [MonoidHom.comp_apply, BraidGroup.lift_σ, powMonoidHom_apply, MonoidHom.one_apply]
          exact Units.ext (by simpa using hζ)
      have h2 := congrArg (fun φ : BraidGroup n →* ℂˣ => (φ g : ℂ)) h1
      simpa using h2
    · rw [BraidGroup.lift_σ]
      rfl
  obtain ⟨χ₁, hχ₁, hχ₁σ⟩ := key hζ₁
  obtain ⟨χ₂, hχ₂, hχ₂σ⟩ := key hζ₂
  let τ₁ : Representation ℂ (BraidGroup n) V₁ :=
    { toFun := fun g => (χ₁ g : ℂ) • ρ₁ g
      map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
      map_mul' := fun g g' => by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }
  let τ₂ : Representation ℂ (BraidGroup n) V₂ :=
    { toFun := fun g => (χ₂ g : ℂ) • ρ₂ g
      map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
      map_mul' := fun g g' => by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }
  have h3 : ClosureContainsSUTensor τ₁ τ₂ :=
    ClosureContainsSUTensor.of_smul hk (fun g => (χ₁ g : ℂ)) (fun g => (χ₂ g : ℂ)) hχ₁ hχ₂
      (fun g => rfl) (fun g => rfl) h
  obtain ⟨φ₁⟩ := nonempty_equiv_of_generators_rev (ρ := τ₁) (ρ' := ρ₁') e₁ fun i v => by
    have h4 : τ₁ (BraidGroup.σ i) v = ζ₁ • ρ₁ (BraidGroup.σ i) v := by
      show ((χ₁ (BraidGroup.σ i) : ℂ) • ρ₁ (BraidGroup.σ i)) v = _
      rw [hχ₁σ]
      rfl
    rw [h4]
    exact h₁ i v
  obtain ⟨φ₂⟩ := nonempty_equiv_of_generators_rev (ρ := τ₂) (ρ' := ρ₂') e₂ fun i v => by
    have h4 : τ₂ (BraidGroup.σ i) v = ζ₂ • ρ₂ (BraidGroup.σ i) v := by
      show ((χ₂ (BraidGroup.σ i) : ℂ) • ρ₂ (BraidGroup.σ i)) v = _
      rw [hχ₂σ]
      rfl
    rw [h4]
    exact h₂ i v
  exact ClosureContainsSUTensor.of_equiv φ₁ φ₂ h3

/-- **Two sectors at once, twisted.** Let the claim of the induction hold on `n` strands and let
`ℓ₁ ≠ ℓ₂` be two sectors.  Two representations of the braid group with bases indexed by the
walks to `ℓ₁` and to `ℓ₂`, in which each flipped Artin generator `σ_{n-i}` acts by a root of unity
times the braid matrix of `σ_i`, or times its inverse when the flag of the representation is
set, satisfy the tensor condition. -/
theorem closureContainsSUTensor_of_generators_rev_smul (hJ : JointDense r n) {ℓ₁ ℓ₂ : Fin r}
    (hne : ℓ₁ ≠ ℓ₂) {ρ₁ : Representation ℂ (BraidGroup n) V₁}
    {ρ₂ : Representation ℂ (BraidGroup n) V₂} (e₁ : (Path r n ℓ₁ → ℂ) ≃ₗ[ℂ] V₁)
    (e₂ : (Path r n ℓ₂ → ℂ) ≃ₗ[ℂ] V₂) {ζ₁ ζ₂ : ℂ} {k : ℕ} (hk : k ≠ 0) (hζ₁ : ζ₁ ^ k = 1)
    (hζ₂ : ζ₂ ^ k = 1) (c₁ c₂ : Bool)
    (h₁ : ∀ (i : Fin (n - 1)) (v : Path r n ℓ₁ → ℂ),
      e₁ (ζ₁ • sectorRep r n ℓ₁ (cond c₁ (BraidGroup.σ i)⁻¹ (BraidGroup.σ i)) v) =
        ρ₁ (BraidGroup.σ i.rev) (e₁ v))
    (h₂ : ∀ (i : Fin (n - 1)) (v : Path r n ℓ₂ → ℂ),
      e₂ (ζ₂ • sectorRep r n ℓ₂ (cond c₂ (BraidGroup.σ i)⁻¹ (BraidGroup.σ i)) v) =
        ρ₂ (BraidGroup.σ i.rev) (e₂ v)) :
    ClosureContainsSUTensor ρ₁ ρ₂ :=
  ClosureContainsSUTensor.of_generators_rev_smul e₁ e₂ hk hζ₁ hζ₂
    (fun i v => by rw [sectorRepCond_σ]; exact h₁ i v)
    (fun i v => by rw [sectorRepCond_σ]; exact h₂ i v)
    (hJ.closureContainsSUTensor_sectorRepCond hne c₁ c₂)

end BraidTwist

end JonesRep
