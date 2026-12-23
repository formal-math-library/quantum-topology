import Canon.GradedModule.Restriction
import Canon.KLR.Grading
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KLR.GradedDimensionPairing
import Canon.Lemmas.KLR.IndecomposableProjective
import Canon.Lemmas.KLR.JuxtHom
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Graded modules over the smallest Khovanov–Lauda–Rouquier algebras

Examples of graded modules over `R(0) = k` and over `R(i) = k[x]`, for a field `k`.

* `GradedModuleCatB.isFiniteDimensional_regular_iff_finite`: the regular module is
  finite-dimensional exactly when the algebra is.
* `GradedModuleCatB.finite_of_isFiniteDimensional`: a finite-dimensional graded module is
  finitely generated.
* `KLRAlgebra.isFiniteDimensional_of_finite_zero`: a finitely generated module over `R(0)` is
  finite-dimensional.
* `KLRAlgebra.freeCountable c Q`: the free module of countably infinite rank over `R(0)`, placed
  in degree `0`; it is not finitely generated.
* `KLRAlgebra.not_finite_singleton`: `R(i)` is not finite-dimensional.
* `KLRAlgebra.vertexSimple c Q i`: the one-dimensional module of `R(i)` on which the dot acts by
  zero, placed in degree `0`; it is finite-dimensional and finitely generated, and it is not
  projective.
-/

universe u v w

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {σ : Type w} [SetLike σ A]
  [AddSubgroupClass σ A] {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The regular module is finite-dimensional exactly when the algebra is. -/
theorem isFiniteDimensional_regular_iff_finite :
    isFiniteDimensional k 𝒜 (regular 𝒜) ↔ Module.Finite k A :=
  Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A A with
      map_smul' := fun c x => (@Algebra.smul_def k A _ _ _ c x).symm } :
      RestrictScalars k A A ≃ₗ[k] A)

/-- A finitely generated graded module over an algebra of finite dimension is
finite-dimensional. -/
theorem isFiniteDimensional_of_finite [Module.Finite k A] (M : GradedModuleCatB 𝒜)
    (hM : Module.Finite A M) : isFiniteDimensional k 𝒜 M := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  have : IsScalarTower k A M := ⟨fun c a m => by
    show (c • a) • m = algebraMap k A c • a • m
    rw [Algebra.smul_def, mul_smul]⟩
  have h : Module.Finite k M := Module.Finite.trans A M
  exact (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A M with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A M ≃ₗ[k] M)).2 h

/-- A finite-dimensional graded module is finitely generated over the algebra. -/
theorem finite_of_isFiniteDimensional {M : GradedModuleCatB 𝒜}
    (hM : isFiniteDimensional k 𝒜 M) : Module.Finite A M := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  have : IsScalarTower k A M := ⟨fun c a m => by
    show (c • a) • m = algebraMap k A c • a • m
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite k M := (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A M with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A M ≃ₗ[k] M)).1 hM
  exact Module.Finite.of_restrictScalars_finite k A M

end GradedModuleCatB

namespace KLRAlgebra

open GradedModuleCatB

section Zero

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

omit [Fact (IsHomogeneous c Q)] in
/-- The algebra `R(0) = k` is not zero. -/
theorem nontrivial_zero : Nontrivial (KLRAlgebra Q (0 : Multiset I)) :=
  (baseEquiv Q).injective.nontrivial

/-- A finitely generated graded module over `R(0) = k` has finite dimension over `k`. -/
theorem isFiniteDimensional_of_finite_zero (M : GradedModuleCatB (grading c Q (0 : Multiset I)))
    (hM : Module.Finite (KLRAlgebra Q (0 : Multiset I)) M) :
    isFiniteDimensional k (grading c Q (0 : Multiset I)) M := by
  have h1 : Module.Finite k (KLRAlgebra Q (0 : Multiset I)) := finite_zero Q
  exact isFiniteDimensional_of_finite M hM

/-- The free module of countably infinite rank over `R(0) = k`, placed in degree `0`. -/
noncomputable def freeCountable : GradedModuleCatB (grading c Q (0 : Multiset I)) where
  carrier := ℕ →₀ KLRAlgebra Q (0 : Multiset I)
  deg := GradedModule.concentratedAt (ℕ →₀ KLRAlgebra Q (0 : Multiset I)) 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem := by
    intro i j a m ha hm
    by_cases hj : j = 0
    · by_cases hi : i = 0
      · subst hi hj
        rw [zero_add]
        exact GradedModule.mem_concentratedAt_self _ _
      · rw [eq_zero_of_mem_grading_zero c Q hi ha, zero_smul]
        exact zero_mem _
    · rw [(GradedModule.mem_concentratedAt_of_ne hj).1 hm, smul_zero]
      exact zero_mem _

/-- The free module of countably infinite rank over `R(0)` is not finitely generated. -/
theorem not_finite_freeCountable :
    ¬ Module.Finite (KLRAlgebra Q (0 : Multiset I)) (freeCountable c Q) := by
  intro h
  have := nontrivial_zero Q
  have h' : Module.Finite (KLRAlgebra Q (0 : Multiset I))
      (ℕ →₀ KLRAlgebra Q (0 : Multiset I)) := h
  have : Finite ℕ := Module.Finite.finite_basis
    (Finsupp.basisSingleOne (R := KLRAlgebra Q (0 : Multiset I)) (ι := ℕ))
  exact not_finite ℕ

end Zero

section One

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- The algebra `R(i) = k[x]` has infinite dimension over `k`. -/
theorem not_finite_singleton : ¬ Module.Finite k (KLRAlgebra Q ({i} : Multiset I)) := by
  intro h
  let e : Polynomial k ≃ₗ[k] KLRAlgebra Q ({i} : Multiset I) :=
    LinearEquiv.ofBijective (Polynomial.aeval (vertexDot Q i)).toLinearMap
      (aeval_vertexDot_bijective Q i)
  exact Polynomial.not_finite (Module.Finite.equiv e.symm)

/-- The dot of `R(i) = k[x]` is not zero. -/
theorem vertexDot_ne_zero : vertexDot Q i ≠ 0 := by
  intro h
  have h1 : Polynomial.aeval (vertexDot Q i) (Polynomial.X : Polynomial k) =
      Polynomial.aeval (vertexDot Q i) (0 : Polynomial k) := by
    rw [Polynomial.aeval_X, map_zero, h]
  exact Polynomial.X_ne_zero ((aeval_vertexDot_bijective Q i).1 h1)

/-- The homomorphism `R(i) → k[x]` sends the dot to `x`. -/
theorem toPolynomial_vertexDot : toPolynomial Q i (vertexDot Q i) = Polynomial.X := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  have := Seq.subsingleton_of_forall_eq (forall_eq_singleton i)
  have h : vertexDot Q i = dot Q ⟨0, by simp⟩ s := Fintype.sum_subsingleton _ s
  rw [h]
  exact liftNil_dot Q _ _ _ _ _ _ _ _ _ _ _ s

end One

section VertexSimple

variable {I k : Type u} [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] (i : I)

/-- The homomorphism `R(i) = k[x] → k` that sends the dot to `0`. -/
noncomputable def dotZero : KLRAlgebra Q ({i} : Multiset I) →ₐ[k] k :=
  (Polynomial.aeval (0 : k)).comp (toPolynomial Q i)

/-- The homomorphism `x ↦ 0` sends the dot of `R(i)` to `0`. -/
theorem dotZero_vertexDot : dotZero Q i (vertexDot Q i) = 0 := by
  show Polynomial.aeval (0 : k) (toPolynomial Q i (vertexDot Q i)) = 0
  rw [toPolynomial_vertexDot, Polynomial.aeval_X]

omit [Fact (IsHomogeneous c Q)] in
/-- The homomorphism `x ↦ 0` vanishes on the homogeneous elements of nonzero degree. -/
theorem dotZero_of_mem_grading {d : ℤ} (hd : d ≠ 0) {x : KLRAlgebra Q ({i} : Multiset I)}
    (hx : x ∈ grading c Q ({i} : Multiset I) d) : dotZero Q i x = 0 := by
  show Polynomial.aeval (0 : k) (toPolynomial Q i x) = 0
  rw [← Polynomial.coeff_zero_eq_aeval_zero]
  exact coeff_zero_toPolynomial_of_mem_grading c Q i hd hx

omit [Fact (IsHomogeneous c Q)] in
/-- The homomorphism `x ↦ 0` preserves degrees, for the trivial grading of `k`. -/
theorem dotZero_mem_trivialGrading {d : ℤ} {x : KLRAlgebra Q ({i} : Multiset I)}
    (hx : x ∈ grading c Q ({i} : Multiset I) d) :
    dotZero Q i x ∈ GradedModule.trivialGrading k d := by
  by_cases hd : d = 0
  · rw [hd]
    exact GradedModule.mem_trivialGrading_zero _
  · exact (GradedModule.mem_trivialGrading_of_ne hd).2 (dotZero_of_mem_grading c Q i hd hx)

/-- The one-dimensional graded module of `R(i) = k[x]` on which the dot acts by zero: the
module `k`, placed in degree `0`, on which `R(i)` acts through the homomorphism `x ↦ 0`. -/
noncomputable def vertexSimple : GradedModuleCatB (grading c Q ({i} : Multiset I)) where
  carrier := k
  isModule := Module.compHom k (dotZero Q i : KLRAlgebra Q ({i} : Multiset I) →+* k)
  deg := GradedModule.concentratedAt k 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem := fun ha hm => (GradedModule.smul_mem_concentratedAt (K := k) (V := k) 0
    (dotZero_mem_trivialGrading c Q i ha) hm :)

/-- The map `a ↦ a • 1` from `R(i)` onto its one-dimensional module. -/
noncomputable def vertexSimpleπ :
    KLRAlgebra Q ({i} : Multiset I) →ₗ[KLRAlgebra Q ({i} : Multiset I)] vertexSimple c Q i :=
  LinearMap.toSpanSingleton (KLRAlgebra Q ({i} : Multiset I)) (vertexSimple c Q i) (1 : k)

/-- The map `a ↦ a • 1` sends `a` to its image under `x ↦ 0`. -/
theorem vertexSimpleπ_apply (a : KLRAlgebra Q ({i} : Multiset I)) :
    (show k from vertexSimpleπ c Q i a) = dotZero Q i a :=
  mul_one (dotZero Q i a)

/-- The map `a ↦ a • 1` from `R(i)` onto its one-dimensional module is surjective. -/
theorem vertexSimpleπ_surjective : Function.Surjective (vertexSimpleπ c Q i) := fun y =>
  ⟨algebraMap k _ (show k from y), (vertexSimpleπ_apply c Q i _).trans (AlgHom.commutes _ _)⟩

/-- The one-dimensional module of `R(i)` is finitely generated. -/
theorem finite_vertexSimple :
    Module.Finite (KLRAlgebra Q ({i} : Multiset I)) (vertexSimple c Q i) :=
  Module.Finite.of_surjective (vertexSimpleπ c Q i) (vertexSimpleπ_surjective c Q i)

/-- The one-dimensional module of `R(i)` is `k` as a vector space over `k`. -/
noncomputable def vertexSimpleEquiv :
    RestrictScalars k (KLRAlgebra Q ({i} : Multiset I)) (vertexSimple c Q i) ≃ₗ[k] k :=
  { RestrictScalars.addEquiv k (KLRAlgebra Q ({i} : Multiset I)) (vertexSimple c Q i) with
    map_smul' := fun r x => by
      let x' : k := x
      show dotZero Q i (algebraMap k _ r) * x' = r * x'
      rw [AlgHom.commutes]
      rfl }

/-- The one-dimensional module of `R(i)` is finite-dimensional. -/
theorem isFiniteDimensional_vertexSimple :
    isFiniteDimensional k (grading c Q ({i} : Multiset I)) (vertexSimple c Q i) :=
  Module.Finite.equiv (vertexSimpleEquiv c Q i).symm

/-- The dot of `R(i)` acts by zero on the one-dimensional module. -/
theorem vertexDot_smul_vertexSimple (m : vertexSimple c Q i) : vertexDot Q i • m = 0 := by
  let m' : k := m
  show dotZero Q i (vertexDot Q i) * m' = 0
  rw [dotZero_vertexDot, zero_mul]

/-- The one-dimensional module of `R(i) = k[x]` is not projective: a section of `a ↦ a • 1`
would send `1` to an element killed by the dot. -/
theorem not_projective_vertexSimple :
    ¬ Module.Projective (KLRAlgebra Q ({i} : Multiset I)) (vertexSimple c Q i) := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (vertexSimpleπ c Q i) LinearMap.id
    (vertexSimpleπ_surjective c Q i)
  have := noZeroDivisors_singleton Q i
  let one : vertexSimple c Q i := (1 : k)
  have h1 : vertexDot Q i * s one = 0 := by
    have h := map_smul s (vertexDot Q i) one
    rw [vertexDot_smul_vertexSimple, map_zero] at h
    exact h.symm
  rcases mul_eq_zero.1 h1 with h | h
  · exact vertexDot_ne_zero Q i h
  · have h2 : vertexSimpleπ c Q i (s one) = one :=
      congrArg (fun t : vertexSimple c Q i →ₗ[KLRAlgebra Q ({i} : Multiset I)]
        vertexSimple c Q i => t one) hs
    rw [h, map_zero] at h2
    exact zero_ne_one (α := k) h2

end VertexSimple

end KLRAlgebra
