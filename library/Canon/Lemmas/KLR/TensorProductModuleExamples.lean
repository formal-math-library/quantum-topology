import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.GradedModule.Shift
import Canon.Lemmas.KLR.ModuleExamples
import Canon.Lemmas.KLR.TensorProductBlocks

/-!
# Examples of graded modules over Webster's tensor product algebras

Finite-dimensional graded modules over a graded algebra over a field: the zero module and the
shifts of a finite-dimensional module. Over the block `T^λ_0 = k` of Webster's tensor product
algebra without black strands: the block itself, which is finite-dimensional and concentrated
in degree `0`, and the free module of countably infinite rank, which is not finitely generated.
Over the block `k[y]/(y²)` with one red strand of weight two and one black strand: the trivial
module `k`, on which the dot acts by zero.

## Main definitions

* `GradedModuleCatB.fdZero k 𝒜`: the zero module, as a finite-dimensional graded module.
* `GradedModuleCatB.fdShift M a`: the shift `M{a}` of a finite-dimensional graded module.
* `KLR.TensorProductAlgebra.regularZero c d Q lam`: the block `T^λ_0`, as a finite-dimensional
  graded module over itself.
* `KLR.TensorProductAlgebra.freeCountable c d Q lam`: the free module of countably infinite
  rank over `T^λ_0`, placed in degree `0`.
* `KLR.TensorProductAlgebra.trivialOne c d Q lam i hlam`: the trivial module of the block
  `k[y]/(y²)` with one red strand of weight two and one black strand, as a finite-dimensional
  graded module.
-/

universe u v w

open CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {σ : Type w} [SetLike σ A]
  [AddSubgroupClass σ A] {𝒜 : ℤ → σ} [GradedRing 𝒜]

variable (k 𝒜) in
/-- The zero module, as a finite-dimensional graded module. -/
def fdZero : (isFiniteDimensional k 𝒜).FullSubcategory :=
  ⟨zeroObj 𝒜, by
    have : Finite (RestrictScalars k A (zeroObj 𝒜)) := (inferInstance : Finite PUnit.{u + 1})
    exact Module.Finite.of_finite⟩

/-- The shift `M{a}` of a finite-dimensional graded module `M`: the module `M` with the
grading shifted up by `a`. -/
def fdShift (M : (isFiniteDimensional k 𝒜).FullSubcategory) (a : ℤ) :
    (isFiniteDimensional k 𝒜).FullSubcategory :=
  ⟨M.obj.shift a, M.property⟩

/-- The component of degree `n` of the shift `M{a}` is zero exactly when the component of
degree `n - a` of `M` is zero. -/
theorem fdShift_obj_deg_eq_bot_iff (M : (isFiniteDimensional k 𝒜).FullSubcategory) (a n : ℤ) :
    (fdShift M a).obj.deg n = ⊥ ↔ M.obj.deg (n - a) = ⊥ :=
  Iff.rfl

end GradedModuleCatB

namespace KLR

namespace TensorProductAlgebra

open GradedModuleCatB

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ)
  [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)]

/-- The block `T^λ_0 = k` of the tensor product algebra without black strands, as a
finite-dimensional graded module over itself. -/
noncomputable def regularZero :
    (isFiniteDimensional k (grading c d Q lam (0 : Multiset I))).FullSubcategory :=
  ⟨regular (grading c d Q lam (0 : Multiset I)),
    isFiniteDimensional_regular_iff_finite.2 (finite_zero Q lam)⟩

/-- The block `T^λ_0` is not zero. -/
theorem nontrivial_regularZero : Nontrivial (regularZero c d Q lam).obj :=
  (algebraMap_zero_bijective Q lam).1.nontrivial

/-- The block `T^λ_0` has no nonzero element of a degree other than `0`. -/
theorem regularZero_deg_of_ne {j : ℤ} (hj : j ≠ 0) : (regularZero c d Q lam).obj.deg j = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx =>
    eq_zero_of_mem_grading_zero c d Q lam hj (mem_regular_deg.1 hx)

/-- The component of degree `0` of the block `T^λ_0` is not zero. -/
theorem regularZero_deg_zero_ne_bot : (regularZero c d Q lam).obj.deg 0 ≠ ⊥ := fun h => by
  have h1 : (1 : TensorProductAlgebra Q lam (0 : Multiset I)) ∈
      (regular (grading c d Q lam (0 : Multiset I))).deg 0 :=
    mem_regular_deg.2 (one_mem_grading Q lam c d)
  have : Nontrivial (TensorProductAlgebra Q lam (0 : Multiset I)) :=
    (algebraMap_zero_bijective Q lam).1.nontrivial
  exact one_ne_zero (α := TensorProductAlgebra Q lam (0 : Multiset I))
    ((AddSubgroup.eq_bot_iff_forall _).1 h _ h1)

/-- The free module of countably infinite rank over the block `T^λ_0` without black strands,
placed in degree `0`. -/
noncomputable def freeCountable : GradedModuleCatB (grading c d Q lam (0 : Multiset I)) where
  carrier := ℕ →₀ TensorProductAlgebra Q lam (0 : Multiset I)
  deg := GradedModule.concentratedAt (ℕ →₀ TensorProductAlgebra Q lam (0 : Multiset I)) 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem := by
    intro i j a m ha hm
    by_cases hj : j = 0
    · by_cases hi : i = 0
      · subst hi hj
        rw [zero_add]
        exact GradedModule.mem_concentratedAt_self _ _
      · rw [eq_zero_of_mem_grading_zero c d Q lam hi ha, zero_smul]
        exact zero_mem _
    · rw [(GradedModule.mem_concentratedAt_of_ne hj).1 hm, smul_zero]
      exact zero_mem _

/-- The free module of countably infinite rank over the block without black strands is not
finite-dimensional. -/
theorem not_isFiniteDimensional_freeCountable :
    ¬ isFiniteDimensional k (grading c d Q lam (0 : Multiset I)) (freeCountable c d Q lam) := by
  intro h
  have : Nontrivial (TensorProductAlgebra Q lam (0 : Multiset I)) :=
    (algebraMap_zero_bijective Q lam).1.nontrivial
  have h' : Module.Finite (TensorProductAlgebra Q lam (0 : Multiset I))
      (ℕ →₀ TensorProductAlgebra Q lam (0 : Multiset I)) := finite_of_isFiniteDimensional h
  have : Finite ℕ := Module.Finite.finite_basis
    (Finsupp.basisSingleOne (R := TensorProductAlgebra Q lam (0 : Multiset I)) (ι := ℕ))
  exact not_finite ℕ

/-! ### The trivial module for one red strand of weight two and one black strand -/

section Trivial

variable {I k : Type u} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2)

omit [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)] in
/-- The constant term preserves degrees, for the trivial grading of `k`. -/
theorem dualTrace_mem_trivialGrading {n : ℤ} {x : TensorProductAlgebra Q lam ({i} : Multiset I)}
    (hx : x ∈ grading c d Q lam ({i} : Multiset I) n) :
    dualTrace Q lam i hlam x ∈ GradedModule.trivialGrading k n := by
  by_cases hn : n = 0
  · rw [hn]
    exact GradedModule.mem_trivialGrading_zero _
  · exact (GradedModule.mem_trivialGrading_of_ne hn).2
      (dualTrace_eq_zero_of_mem_grading c d Q lam i hlam hn hx)

/-- The trivial module of the block `k[y]/(y²)` of the tensor product algebra with one red
strand with `λ^i = 2` and one black strand with label `i`: the module `k`, placed in degree
`0`, on which the block acts through the constant term, so that the dot `y` acts by zero. -/
noncomputable def trivialModule : GradedModuleCatB (grading c d Q lam ({i} : Multiset I)) where
  carrier := k
  isModule := Module.compHom k (dualTrace Q lam i hlam)
  deg := GradedModule.concentratedAt k 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem := fun ha hm => (GradedModule.smul_mem_concentratedAt (K := k) (V := k) 0
    (dualTrace_mem_trivialGrading c d Q lam i hlam ha) hm :)

/-- The trivial module is `k` as a vector space over `k`. -/
noncomputable def trivialModuleEquiv :
    RestrictScalars k (TensorProductAlgebra Q lam ({i} : Multiset I))
      (trivialModule c d Q lam i hlam) ≃ₗ[k] k :=
  { RestrictScalars.addEquiv k (TensorProductAlgebra Q lam ({i} : Multiset I))
      (trivialModule c d Q lam i hlam) with
    map_smul' := fun r x => by
      let x' : k := x
      show TrivSqZeroExt.fst (dualRep Q lam i hlam (algebraMap k _ r)) * x' = r * x'
      rw [AlgHom.commutes]
      rfl }

/-- The trivial module of the block `k[y]/(y²)`, as a finite-dimensional graded module. -/
noncomputable def trivialOne :
    (isFiniteDimensional k (grading c d Q lam ({i} : Multiset I))).FullSubcategory :=
  ⟨trivialModule c d Q lam i hlam, Module.Finite.equiv (trivialModuleEquiv c d Q lam i hlam).symm⟩

/-- The trivial module has no nonzero element of a degree other than `0`. -/
theorem trivialOne_deg_of_ne {j : ℤ} (hj : j ≠ 0) :
    (trivialOne c d Q lam i hlam).obj.deg j = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx => (GradedModule.mem_concentratedAt_of_ne hj).1 hx

/-- The trivial module is not zero. -/
theorem nontrivial_trivialOne : Nontrivial (trivialOne c d Q lam i hlam).obj :=
  (inferInstance : Nontrivial k)

/-- The component of degree `0` of the trivial module is not zero. -/
theorem trivialOne_deg_zero_ne_bot : (trivialOne c d Q lam i hlam).obj.deg 0 ≠ ⊥ := fun h =>
  one_ne_zero (α := k) ((AddSubgroup.eq_bot_iff_forall _).1 h _
    (GradedModule.mem_concentratedAt_self (G := k) 0 1))

/-- The dot acts by zero on the trivial module. -/
theorem oneDot_smul_trivialModule (m : trivialModule c d Q lam i hlam) :
    oneDot Q lam i • m = 0 := by
  let m' : k := m
  show TrivSqZeroExt.fst (dualRep Q lam i hlam (oneDot Q lam i)) * m' = 0
  rw [oneDot, dualRep_dot Q lam i hlam _ rfl]
  exact zero_mul m'

/-- The map `a ↦ a • 1` from the block `k[y]/(y²)` onto its trivial module. -/
noncomputable def trivialModuleπ :
    TensorProductAlgebra Q lam ({i} : Multiset I) →ₗ[TensorProductAlgebra Q lam ({i} : Multiset I)]
      trivialModule c d Q lam i hlam :=
  LinearMap.toSpanSingleton (TensorProductAlgebra Q lam ({i} : Multiset I))
    (trivialModule c d Q lam i hlam) (1 : k)

/-- The map `a ↦ a • 1` sends `a` to its constant term. -/
theorem trivialModuleπ_apply (a : TensorProductAlgebra Q lam ({i} : Multiset I)) :
    (show k from trivialModuleπ c d Q lam i hlam a) = dualTrace Q lam i hlam a :=
  mul_one (dualTrace Q lam i hlam a)

/-- The map `a ↦ a • 1` from the block onto its trivial module is surjective. -/
theorem trivialModuleπ_surjective : Function.Surjective (trivialModuleπ c d Q lam i hlam) :=
  fun y => ⟨algebraMap k _ (show k from y), (trivialModuleπ_apply c d Q lam i hlam _).trans (by
    show TrivSqZeroExt.fst (dualRep Q lam i hlam (algebraMap k _ (show k from y))) = y
    rw [AlgHom.commutes]
    rfl)⟩

/-- The trivial module of the block `k[y]/(y²)` is not projective: a section of `a ↦ a • 1`
would send `1` to an element that is killed by the dot `y` and has constant term `1`. -/
theorem not_projective_trivialModule :
    ¬ Module.Projective (TensorProductAlgebra Q lam ({i} : Multiset I))
      (trivialModule c d Q lam i hlam) := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (trivialModuleπ c d Q lam i hlam)
    LinearMap.id (trivialModuleπ_surjective c d Q lam i hlam)
  let one : trivialModule c d Q lam i hlam := (1 : k)
  have h1 : oneDot Q lam i * s one = 0 := by
    have h := map_smul s (oneDot Q lam i) one
    rw [oneDot_smul_trivialModule c d Q lam i hlam one, map_zero] at h
    exact h.symm
  have h2 : dualTrace Q lam i hlam (s one) = 0 := by
    have h3 := congrArg (fun z => TrivSqZeroExt.snd (dualRep Q lam i hlam z)) h1
    simp only [map_mul, map_zero, TrivSqZeroExt.snd_zero] at h3
    rw [oneDot, dualRep_dot Q lam i hlam _ rfl, TrivSqZeroExt.snd_mul, DualNumber.fst_eps,
      DualNumber.snd_eps, zero_smul, zero_add, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, one_mul] at h3
    exact h3
  have h5 : trivialModuleπ c d Q lam i hlam (s one) = one :=
    congrArg (fun t : trivialModule c d Q lam i hlam →ₗ[TensorProductAlgebra Q lam
      ({i} : Multiset I)] trivialModule c d Q lam i hlam => t one) hs
  exact zero_ne_one (α := k)
    ((h2.symm.trans (trivialModuleπ_apply c d Q lam i hlam (s one)).symm).trans h5)

end Trivial

end TensorProductAlgebra

end KLR
