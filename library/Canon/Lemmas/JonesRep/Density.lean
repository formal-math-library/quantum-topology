import Canon.JonesRep.Universal
import Canon.Lemmas.JonesRep.UnitaryBasis
import Canon.Lemmas.JonesRep.UnitaryExp
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Closed images that contain the special unitary group

First properties of `JonesRep.ClosureContainsSU` and `JonesRep.ClosureContainsSUTensor`: the
first condition does not depend on the basis in which the representation is unitary, it passes
along equivalences of representations, it is unchanged when the operators are multiplied by
roots of unity of a fixed order, it forces a representation of dimension at least two to
be irreducible with infinite image, it holds for every representation of dimension at most one
that is unitary in some basis, and on an inner product space it is the density of the image
among the operators that preserve the inner product and have determinant one. The second
condition, with the trivial representation on `ℂ` as second factor, is the first; it does not
depend on the bases, passes along equivalences, holds for two representations with dense images
of two groups acting independently, and fails for one representation of dimension at least two
acting on both factors.
-/

namespace JonesRep

open Matrix
open scoped InnerProductSpace

variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Independence of the basis: in any basis in which `ρ` is unitary, `ClosureContainsSU ρ`
says that the closure of the set of the matrices of `ρ` contains the special unitary group. -/
theorem closureContainsSU_iff_of_unitary (ρ : Representation ℂ G V) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V)
    (hb : ∀ g, LinearMap.toMatrix b b (ρ g) ∈ unitaryGroup (Fin m) ℂ) :
    ClosureContainsSU ρ ↔ ∀ u ∈ specialUnitaryGroup (Fin m) ℂ,
      u ∈ closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)) := by
  constructor
  · rintro ⟨m', b', hb', h⟩ u hu
    have hm : m' = m := by
      have h1 := Module.finrank_eq_card_basis b
      have h2 := Module.finrank_eq_card_basis b'
      simpa using h2.symm.trans h1
    subst hm
    exact specialUnitary_subset_closure_of_unitary ρ b b' hb hb' h hu
  · intro h
    exact ⟨m, b, hb, h⟩

/-- `ClosureContainsSU` passes along an equivalence of representations. -/
theorem ClosureContainsSU.of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ)
    (h : ClosureContainsSU ρ) : ClosureContainsSU σ := by
  obtain ⟨m, b, hb, hcl⟩ := h
  refine ⟨m, b.map φ.toLinearEquiv, fun g => ?_, fun u hu => ?_⟩
  · rw [toMatrix_map_equiv]; exact hb g
  · simp only [toMatrix_map_equiv]; exact hcl u hu

/-- Equivalent representations satisfy `ClosureContainsSU` together. -/
theorem closureContainsSU_congr {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ) :
    ClosureContainsSU ρ ↔ ClosureContainsSU σ :=
  ⟨ClosureContainsSU.of_equiv φ, ClosureContainsSU.of_equiv φ.symm⟩

/-- `ClosureContainsSU` is unchanged when every operator is multiplied by a root of unity of
a fixed order: if `ρ' g = χ g • ρ g` with `χ g ^ k = 1` for all `g`, `k ≥ 1`, and the closed
image of `ρ` contains the special unitary group, then so does the closed image of `ρ'`. -/
theorem ClosureContainsSU.of_smul {ρ ρ' : Representation ℂ G V} {k : ℕ} (hk : k ≠ 0)
    (χ : G → ℂ) (hχ : ∀ g, χ g ^ k = 1) (h : ∀ g, ρ' g = χ g • ρ g)
    (hρ : ClosureContainsSU ρ) : ClosureContainsSU ρ' := by
  obtain ⟨m, b, hb, hcl⟩ := hρ
  have hM : ∀ g, LinearMap.toMatrix b b (ρ' g) = χ g • LinearMap.toMatrix b b (ρ g) := by
    intro g
    rw [h g, map_smul]
  have hnorm : ∀ g, χ g * star (χ g) = 1 := by
    intro g
    have h1 : ‖χ g‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hχ g) hk
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  refine ⟨m, b, fun g => ?_, fun u hu => ?_⟩
  · rw [hM, Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hnorm,
      Matrix.mem_unitaryGroup_iff.1 (hb g), one_smul]
  · obtain ⟨v, hv, rfl⟩ := exists_pow_eq_of_mem_specialUnitaryGroup hu hk
    let N : Submonoid (Matrix (Fin m) (Fin m) ℂ) :=
      { carrier := Set.range fun g => LinearMap.toMatrix b b (ρ' g)
        one_mem' := ⟨1, by simp [LinearMap.toMatrix_one]⟩
        mul_mem' := by
          rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
          exact ⟨g * g', by simp [LinearMap.toMatrix_mul]⟩ }
    have hfin : {ζ : ℂ | ζ ^ k = 1}.Finite :=
      (Polynomial.nthRoots k (1 : ℂ)).toFinset.finite_toSet.subset fun ζ hζ => by
        simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hk)] using hζ
    have hT : IsClosed (⋃ ζ ∈ {ζ : ℂ | ζ ^ k = 1},
        {x : Matrix (Fin m) (Fin m) ℂ | ζ • x ∈ (N.topologicalClosure : Set _)}) :=
      hfin.isClosed_biUnion fun ζ _ =>
        (Submonoid.isClosed_topologicalClosure N).preimage (continuous_const_smul ζ)
    have hsub : (Set.range fun g => LinearMap.toMatrix b b (ρ g)) ⊆ ⋃ ζ ∈ {ζ : ℂ | ζ ^ k = 1},
        {x : Matrix (Fin m) (Fin m) ℂ | ζ • x ∈ (N.topologicalClosure : Set _)} := by
      rintro _ ⟨g, rfl⟩
      exact Set.mem_biUnion (hχ g) (Submonoid.le_topologicalClosure N ⟨g, hM g⟩)
    obtain ⟨ζ, hζ, hζv⟩ := Set.mem_iUnion₂.1 (closure_minimal hsub hT (hcl v hv))
    have hpow : (ζ • v) ^ k = v ^ k := by rw [smul_pow, hζ, one_smul]
    rw [← hpow]
    exact pow_mem (show ζ • v ∈ N.topologicalClosure from hζv) k

/-- A representation on a space of dimension at most one that is unitary in some basis
satisfies `ClosureContainsSU`: the special unitary group is trivial. -/
theorem closureContainsSU_of_unitary_of_le_one (ρ : Representation ℂ G V) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V)
    (hb : ∀ g, LinearMap.toMatrix b b (ρ g) ∈ unitaryGroup (Fin m) ℂ) (hm : m ≤ 1) :
    ClosureContainsSU ρ := by
  refine ⟨m, b, hb, fun u hu => subset_closure ⟨1, ?_⟩⟩
  rw [eq_one_of_mem_specialUnitary_of_le_one hm hu]
  simp

/-- A representation on a space of dimension at least two whose closed image contains the
special unitary group is irreducible. -/
theorem ClosureContainsSU.isIrreducible {ρ : Representation ℂ G V} (h : ClosureContainsSU ρ)
    (h2 : 2 ≤ Module.finrank ℂ V) : ρ.IsIrreducible := by
  obtain ⟨m, b, -, hcl⟩ := h
  have hm : Module.finrank ℂ V = m := by simpa using Module.finrank_eq_card_basis b
  exact isIrreducible_of_specialUnitary_subset_closure ρ b hcl (hm ▸ h2)

/-- A representation whose closed image contains the special unitary group is unitary in some
basis, so that its operators have determinants of modulus one. -/
theorem ClosureContainsSU.norm_det_eq_one {ρ : Representation ℂ G V} (h : ClosureContainsSU ρ)
    (g : G) : ‖LinearMap.det (ρ g)‖ = 1 := by
  obtain ⟨m, b, hb, -⟩ := h
  rw [← LinearMap.det_toMatrix b]
  exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (hb g))

/-- A representation with finite image on a space of dimension at least two does not satisfy
`ClosureContainsSU`. -/
theorem not_closureContainsSU_of_finite_range {ρ : Representation ℂ G V}
    (hfin : (Set.range ρ).Finite) (h2 : 2 ≤ Module.finrank ℂ V) : ¬ ClosureContainsSU ρ := by
  rintro ⟨m, b, -, hcl⟩
  have hm : Module.finrank ℂ V = m := by simpa using Module.finrank_eq_card_basis b
  exact not_specialUnitary_subset_closure_of_finite_range hfin b (hm ▸ h2) hcl

/-- The trivial representation on a space of dimension at least two does not satisfy
`ClosureContainsSU`. -/
theorem not_closureContainsSU_trivial (h2 : 2 ≤ Module.finrank ℂ V) :
    ¬ ClosureContainsSU (Representation.trivial ℂ G V) := by
  refine not_closureContainsSU_of_finite_range ((Set.finite_singleton 1).subset ?_) h2
  rintro _ ⟨g, rfl⟩
  rfl

/-- The Hilbert space form: for a representation on a finite-dimensional complex inner product
space that preserves the inner product, `ClosureContainsSU` says that every operator that
preserves the inner product and has determinant one is a limit, in the norm topology of
operators, of operators of the representation. -/
theorem closureContainsSU_iff_inner {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [FiniteDimensional ℂ V'] (ρ : Representation ℂ G V')
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ClosureContainsSU ρ ↔ ∀ u : V' →L[ℂ] V', (∀ x y, ⟪u x, u y⟫_ℂ = ⟪x, y⟫_ℂ) →
      LinearMap.det (u : V' →ₗ[ℂ] V') = 1 →
        u ∈ closure (Set.range fun g : G => LinearMap.toContinuousLinearMap (ρ g)) := by
  rw [closureContainsSU_iff_of_unitary ρ (stdOrthonormalBasis ℂ V').toBasis
    fun g => (toMatrix_mem_unitaryGroup_iff (stdOrthonormalBasis ℂ V') _).2 (hρ g)]
  exact specialUnitary_subset_closure_iff_inner (stdOrthonormalBasis ℂ V') ρ

/-- Tensoring with the trivial representation on `ℂ` turns `ClosureContainsSUTensor` into
`ClosureContainsSU`. -/
theorem closureContainsSUTensor_trivial_iff (ρ : Representation ℂ G V) :
    ClosureContainsSUTensor ρ (Representation.trivial ℂ G ℂ) ↔ ClosureContainsSU ρ := by
  constructor
  · rintro ⟨m₁, m₂, b₁, b₂, h₁, -, H⟩
    have hm : m₂ = 1 := by
      have := Module.finrank_eq_card_basis b₂
      simpa using this.symm
    subst hm
    refine ⟨m₁, b₁, h₁, fun u hu => ?_⟩
    have := H u hu 1 (one_mem _)
    have htriv : ∀ g : G, LinearMap.toMatrix b₂ b₂ (Representation.trivial ℂ G ℂ g) = 1 :=
      fun g => LinearMap.toMatrix_id b₂
    simp only [htriv] at this
    exact (mem_closure_kronecker_one_iff _ u).1 this
  · rintro ⟨m, b, hb, H⟩
    refine ⟨m, 1, b, Module.Basis.singleton (Fin 1) ℂ, hb, fun g => ?_, fun u₁ hu₁ u₂ hu₂ => ?_⟩
    · rw [show Representation.trivial ℂ G ℂ g = LinearMap.id from rfl, LinearMap.toMatrix_id]
      exact one_mem _
    · rw [eq_one_of_mem_specialUnitary_of_le_one le_rfl hu₂]
      have htriv : ∀ g : G, LinearMap.toMatrix (Module.Basis.singleton (Fin 1) ℂ)
          (Module.Basis.singleton (Fin 1) ℂ) (Representation.trivial ℂ G ℂ g) = 1 :=
        fun g => LinearMap.toMatrix_id _
      simp only [htriv]
      exact (mem_closure_kronecker_one_iff _ u₁).2 (H u₁ hu₁)

/-- The tensor condition read with the diagonal action `ρ₁.tprod ρ₂` on `V₁ ⊗ V₂`: the Kronecker
products in `ClosureContainsSUTensor` are the matrices of this action in the product basis. -/
theorem closureContainsSUTensor_iff_tprod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    ClosureContainsSUTensor ρ₁ ρ₂ ↔
      ∃ (m₁ m₂ : ℕ) (b₁ : Module.Basis (Fin m₁) ℂ V₁) (b₂ : Module.Basis (Fin m₂) ℂ V₂),
        (∀ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ) ∧
        (∀ g : G, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ) ∧
          ∀ u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ, ∀ u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ,
            Matrix.kronecker u₁ u₂ ∈ closure (Set.range fun g : G =>
              LinearMap.toMatrix (b₁.tensorProduct b₂) (b₁.tensorProduct b₂)
                ((ρ₁.tprod ρ₂) g)) := by
  simp only [toMatrix_tprod]
  rfl

/-- The tensor condition does not depend on the bases: it can be tested in any bases in which
the two representations are unitary. -/
theorem closureContainsSUTensor_iff_of_unitary {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    {m₁ m₂ : ℕ} (b₁ : Module.Basis (Fin m₁) ℂ V₁) (b₂ : Module.Basis (Fin m₂) ℂ V₂)
    (hb₁ : ∀ g, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ)
    (hb₂ : ∀ g, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ) :
    ClosureContainsSUTensor ρ₁ ρ₂ ↔
      ∀ u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ, ∀ u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ,
        Matrix.kronecker u₁ u₂ ∈ closure (Set.range fun g : G =>
          Matrix.kronecker (LinearMap.toMatrix b₁ b₁ (ρ₁ g))
            (LinearMap.toMatrix b₂ b₂ (ρ₂ g))) := by
  constructor
  · rintro ⟨m₁', m₂', b₁', b₂', hb₁', hb₂', h⟩ u₁ hu₁ u₂ hu₂
    have hm₁ : m₁' = m₁ := by
      have h1 := Module.finrank_eq_card_basis b₁
      have h2 := Module.finrank_eq_card_basis b₁'
      simpa using h2.symm.trans h1
    have hm₂ : m₂' = m₂ := by
      have h1 := Module.finrank_eq_card_basis b₂
      have h2 := Module.finrank_eq_card_basis b₂'
      simpa using h2.symm.trans h1
    subst hm₁ hm₂
    exact kronecker_mem_closure_of_unitary ρ₁ ρ₂ b₁ b₁' b₂ b₂' hb₁ hb₁' hb₂ hb₂' h hu₁ hu₂
  · exact fun h => ⟨m₁, m₂, b₁, b₂, hb₁, hb₂, h⟩

/-- The tensor condition passes along equivalences of the two representations. -/
theorem ClosureContainsSUTensor.of_equiv {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    {σ₁ : Representation ℂ G W₁} {σ₂ : Representation ℂ G W₂} (φ₁ : ρ₁.Equiv σ₁)
    (φ₂ : ρ₂.Equiv σ₂) (h : ClosureContainsSUTensor ρ₁ ρ₂) : ClosureContainsSUTensor σ₁ σ₂ := by
  obtain ⟨m₁, m₂, b₁, b₂, hb₁, hb₂, hcl⟩ := h
  refine ⟨m₁, m₂, b₁.map φ₁.toLinearEquiv, b₂.map φ₂.toLinearEquiv, fun g => ?_, fun g => ?_,
    fun u₁ hu₁ u₂ hu₂ => ?_⟩
  · rw [toMatrix_map_equiv]; exact hb₁ g
  · rw [toMatrix_map_equiv]; exact hb₂ g
  · simp only [toMatrix_map_equiv]; exact hcl u₁ hu₁ u₂ hu₂

/-- Equivalent pairs of representations satisfy the tensor condition together. -/
theorem closureContainsSUTensor_congr {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    {σ₁ : Representation ℂ G W₁} {σ₂ : Representation ℂ G W₂} (φ₁ : ρ₁.Equiv σ₁)
    (φ₂ : ρ₂.Equiv σ₂) : ClosureContainsSUTensor ρ₁ ρ₂ ↔ ClosureContainsSUTensor σ₁ σ₂ :=
  ⟨ClosureContainsSUTensor.of_equiv φ₁ φ₂, ClosureContainsSUTensor.of_equiv φ₁.symm φ₂.symm⟩

/-- Independent factors: if the closed images of two representations `ρ₁` of `G₁` and `ρ₂` of
`G₂` contain the special unitary groups, then the product `G₁ × G₂`, acting on the first space
through `G₁` and on the second through `G₂`, satisfies the tensor condition. -/
theorem closureContainsSUTensor_comp_fst_snd {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G₁ V₁} {ρ₂ : Representation ℂ G₂ V₂} (h₁ : ClosureContainsSU ρ₁)
    (h₂ : ClosureContainsSU ρ₂) :
    ClosureContainsSUTensor (ρ₁.comp (MonoidHom.fst G₁ G₂)) (ρ₂.comp (MonoidHom.snd G₁ G₂)) := by
  obtain ⟨m₁, b₁, hb₁, hd₁⟩ := h₁
  obtain ⟨m₂, b₂, hb₂, hd₂⟩ := h₂
  refine ⟨m₁, m₂, b₁, b₂, fun g => hb₁ g.1, fun g => hb₂ g.2, fun u₁ hu₁ u₂ hu₂ => ?_⟩
  have hc : Continuous (Function.uncurry fun (A : Matrix (Fin m₁) (Fin m₁) ℂ)
      (B : Matrix (Fin m₂) (Fin m₂) ℂ) => Matrix.kronecker A B) :=
    continuous_matrix fun i j =>
      (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
  refine map_mem_closure₂ hc (hd₁ u₁ hu₁) (hd₂ u₂ hu₂) ?_
  rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
  exact ⟨(g₁, g₂), rfl⟩

/-- One representation acting on both factors never satisfies the tensor condition once its
dimension is at least two: the matrices `A ⊗ A` do not change when the two factors are
exchanged, and `1 ⊗ u` does for a special unitary matrix `u` that is not a scalar. -/
theorem not_closureContainsSUTensor_self (ρ : Representation ℂ G V)
    (h2 : 2 ≤ Module.finrank ℂ V) : ¬ ClosureContainsSUTensor ρ ρ := by
  intro h
  obtain ⟨m, -, b, -, hb, -, -⟩ := id h
  have H := (closureContainsSUTensor_iff_of_unitary ρ ρ b b hb hb).1 h
  have hm : 2 ≤ m := by
    rw [Module.finrank_eq_card_basis b] at h2
    simpa using h2
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin m, i ≠ j :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hS : IsClosed {M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ |
      M (i, j) (i, j) = M (j, i) (j, i)} :=
    isClosed_eq (continuous_id.matrix_elem _ _) (continuous_id.matrix_elem _ _)
  have hsub : (Set.range fun g : G => Matrix.kronecker (LinearMap.toMatrix b b (ρ g))
      (LinearMap.toMatrix b b (ρ g))) ⊆
      {M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ | M (i, j) (i, j) = M (j, i) (j, i)} := by
    rintro _ ⟨g, rfl⟩
    simp only [Set.mem_ofPred_eq, Matrix.kronecker, Matrix.kroneckerMap_apply]
    exact mul_comm _ _
  have hI : star Complex.I * Complex.I = 1 := by simp
  have hmem := closure_minimal hsub hS
    (H 1 (one_mem _) (suDiag i j Complex.I) (suDiag_mem hij hI))
  simp only [Set.mem_ofPred_eq, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    one_mul, suDiag, Matrix.diagonal_apply_eq, if_true, if_neg hij.symm] at hmem
  have := congrArg Complex.im hmem
  simp at this
  norm_num at this

end JonesRep
