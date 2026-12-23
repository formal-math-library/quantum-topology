import Canon.Lemmas.JonesRep.SpecialUnitary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Representations that are unitary in a basis

Facts about the matrices of a complex representation in a basis in which it is unitary, stated
for the matrices themselves: if the closure of the set of these matrices contains the special
unitary group in one such basis, it does so in every such basis; the representation is then
irreducible and has infinite image once the dimension is at least two; the matrices do not
change along an equivalence of representations; and in an orthonormal basis of an inner
product space the condition is the density of the image among the operators that preserve the
inner product and have determinant one. The same independence of the bases holds for the
Kronecker products of the matrices of two representations of one group.
-/

namespace JonesRep

open Matrix
open scoped InnerProductSpace

variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Conjugating by an invertible matrix commutes with closures. -/
theorem mem_closure_conj {m : Type*} [Fintype m] [DecidableEq m] {s : Set (Matrix m m ℂ)}
    {u : Matrix m m ℂ} (P Q : Matrix m m ℂ) (hu : u ∈ closure s) :
    P * u * Q ∈ closure ((fun A => P * A * Q) '' s) := by
  have hc : Continuous fun A : Matrix m m ℂ => P * A * Q := by fun_prop
  exact map_mem_closure (f := fun A : Matrix m m ℂ => P * A * Q) hc hu
    fun A hA => Set.mem_image_of_mem _ hA

/-- If `M` and its conjugate `P * M * Q` by an invertible matrix `P` are both unitary, then `M`
commutes with the Gram matrix `star P * P`. -/
theorem mul_gram_eq_gram_mul {m : Type*} [Fintype m] [DecidableEq m] {P Q M : Matrix m m ℂ}
    (hQP : Q * P = 1) (h1 : M ∈ unitaryGroup m ℂ) (h2 : P * M * Q ∈ unitaryGroup m ℂ) :
    M * (star P * P) = star P * P * M := by
  have h1' : M * star M = 1 := mem_unitaryGroup_iff.1 h1
  have h2' : star (P * M * Q) * (P * M * Q) = 1 := mem_unitaryGroup_iff'.1 h2
  have h3 : star M * (star P * P) * M = star P * P := by
    have e1 : star P * star Q = 1 := by rw [← star_mul, hQP, star_one]
    have : star M * (star P * P) * M = star P * (star Q * (star M * star P) * (P * M * Q)) * P := by
      calc star M * (star P * P) * M = 1 * star M * (star P * P) * M * 1 := by
            simp [Matrix.mul_assoc]
        _ = (star P * star Q) * star M * (star P * P) * M * (Q * P) := by rw [e1, hQP]
        _ = star P * (star Q * (star M * star P) * (P * M * Q)) * P := by
          simp only [Matrix.mul_assoc]
    rw [this]
    have e2 : star Q * (star M * star P) = star (P * M * Q) := by
      rw [star_mul, star_mul]
    rw [e2, h2', Matrix.mul_one]
  calc M * (star P * P) = M * (star M * (star P * P) * M) := by rw [h3]
    _ = (M * star M) * (star P * P) * M := by simp only [Matrix.mul_assoc]
    _ = star P * P * M := by rw [h1', Matrix.one_mul]

/-- If the Gram matrix `star P * P` of an invertible matrix `P` is scalar, conjugation by `P`
preserves the special unitary group. -/
theorem conj_mem_specialUnitaryGroup_of_gram {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {c : ℂ}
    (hc : star P * P = c • (1 : Matrix m m ℂ)) {u : Matrix m m ℂ}
    (hu : u ∈ specialUnitaryGroup m ℂ) : Q * u * P ∈ specialUnitaryGroup m ℂ := by
  obtain ⟨hU, hdet⟩ := mem_specialUnitaryGroup_iff.1 hu
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  constructor
  · have hUU : star u * u = 1 := mem_unitaryGroup_iff'.1 hU
    have hT : c • (star Q * Q) = 1 := by
      have h6 : star Q * (star P * P) * Q = 1 := by
        calc star Q * (star P * P) * Q = (star Q * star P) * (P * Q) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [← star_mul, hPQ, star_one, Matrix.one_mul]
      rw [hc] at h6
      simpa using h6
    have hX : c • (star (Q * u * P) * (Q * u * P)) = c • (1 : Matrix m m ℂ) := by
      calc c • (star (Q * u * P) * (Q * u * P))
          = star P * star u * (c • (star Q * Q)) * u * P := by
            simp only [star_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
        _ = star P * (star u * u) * P := by rw [hT]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = star P * P := by rw [hUU, Matrix.mul_one]
        _ = c • 1 := hc
    by_cases hc0 : c = 0
    · have h10 : (1 : Matrix m m ℂ) = 0 := by rw [← hT, hc0, zero_smul]
      calc star (Q * u * P) * (Q * u * P) = star (Q * u * P) * (Q * u * P) * 1 :=
            (Matrix.mul_one _).symm
        _ = 1 := by rw [h10, Matrix.mul_zero]
    · exact smul_right_injective _ hc0 hX
  · rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one, ← Matrix.det_mul, hQP, Matrix.det_one]

/-- If the closure of the image of `ρ` contains the special unitary group in one basis in which
`ρ` is unitary, it does so in every basis in which `ρ` is unitary. -/
theorem specialUnitary_subset_closure_of_unitary (ρ : Representation ℂ G V) {m : ℕ}
    (b b' : Module.Basis (Fin m) ℂ V)
    (hb : ∀ g, LinearMap.toMatrix b b (ρ g) ∈ unitaryGroup (Fin m) ℂ)
    (hb' : ∀ g, LinearMap.toMatrix b' b' (ρ g) ∈ unitaryGroup (Fin m) ℂ)
    (h : ∀ u ∈ specialUnitaryGroup (Fin m) ℂ,
      u ∈ closure (Set.range fun g => LinearMap.toMatrix b' b' (ρ g)))
    {u : Matrix (Fin m) (Fin m) ℂ} (hu : u ∈ specialUnitaryGroup (Fin m) ℂ) :
    u ∈ closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)) := by
  set P : Matrix (Fin m) (Fin m) ℂ := b.toMatrix b' with hP
  set Q : Matrix (Fin m) (Fin m) ℂ := b'.toMatrix b with hQ
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b b'
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b' b
  have hconj : ∀ g, LinearMap.toMatrix b b (ρ g) = P * LinearMap.toMatrix b' b' (ρ g) * Q := by
    intro g
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' b b' (ρ g)).symm
  -- the Gram matrix commutes with the image, hence with the special unitary group
  have hcomm : ∀ g, LinearMap.toMatrix b' b' (ρ g) * (star P * P) =
      star P * P * LinearMap.toMatrix b' b' (ρ g) := fun g =>
    mul_gram_eq_gram_mul hQP (hb' g) (hconj g ▸ hb g)
  have hclosed : IsClosed {A : Matrix (Fin m) (Fin m) ℂ | A * (star P * P) = star P * P * A} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hSU : ∀ v ∈ specialUnitaryGroup (Fin m) ℂ, v * (star P * P) = star P * P * v := by
    intro v hv
    have : closure (Set.range fun g => LinearMap.toMatrix b' b' (ρ g)) ⊆
        {A : Matrix (Fin m) (Fin m) ℂ | A * (star P * P) = star P * P * A} :=
      closure_minimal (by rintro _ ⟨g, rfl⟩; exact hcomm g) hclosed
    exact this (h v hv)
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_specialUnitary _ hSU
  -- the conjugate of `u` is special unitary
  have hu' : Q * u * P ∈ specialUnitaryGroup (Fin m) ℂ :=
    conj_mem_specialUnitaryGroup_of_gram hPQ hQP hc hu
  have h4 := mem_closure_conj P Q (h _ hu')
  have h5 : P * (Q * u * P) * Q = u := by
    calc P * (Q * u * P) * Q = (P * Q) * u * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = u := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  rw [h5] at h4
  refine closure_mono ?_ h4
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨g, hconj g⟩

/-- The matrices of equivalent representations in corresponding bases agree. -/
theorem toMatrix_map_equiv {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (φ : ρ.Equiv σ) {m : ℕ} (b : Module.Basis (Fin m) ℂ V) (g : G) :
    LinearMap.toMatrix (b.map φ.toLinearEquiv) (b.map φ.toLinearEquiv) (σ g) =
      LinearMap.toMatrix b b (ρ g) := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_repr,
    Module.Basis.map_apply]
  simp only [LinearEquiv.trans_apply]
  congr 2
  have h := Representation.IntertwiningMap.isIntertwining ρ σ φ.toIntertwiningMap g (b j)
  apply φ.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact h.symm

/-- In size at most one the only special unitary matrix is the identity. -/
theorem eq_one_of_mem_specialUnitary_of_le_one {m : ℕ} (hm : m ≤ 1)
    {u : Matrix (Fin m) (Fin m) ℂ} (hu : u ∈ specialUnitaryGroup (Fin m) ℂ) : u = 1 := by
  obtain ⟨-, hdet⟩ := mem_specialUnitaryGroup_iff.1 hu
  interval_cases m
  · exact Subsingleton.elim _ _
  · ext i j
    rw [Matrix.det_unique] at hdet
    have hi : i = default := Subsingleton.elim _ _
    have hj : j = default := Subsingleton.elim _ _
    rw [hi, hj, hdet, Matrix.one_apply_eq]

/-- Two distinct indices exist in `Fin m` when `m ≥ 2`. -/
theorem exists_ne_of_two_le {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  by_cases hi : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

/-- A representation whose matrices in a basis of size at least two have the special unitary
group in their closure is irreducible. -/
theorem isIrreducible_of_specialUnitary_subset_closure (ρ : Representation ℂ G V) {m : ℕ}
    (b : Module.Basis (Fin m) ℂ V)
    (hcl : ∀ u ∈ specialUnitaryGroup (Fin m) ℂ,
      u ∈ closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)))
    (hm2 : 2 ≤ m) : ρ.IsIrreducible := by
  have hm : Module.finrank ℂ V = m := by simpa using Module.finrank_eq_card_basis b
  have key : ∀ W : Subrepresentation ρ, W = ⊥ ∨ W = ⊤ := by
    intro W
    set W' : Submodule ℂ (Fin m → ℂ) := W.toSubmodule.map b.equivFun.toLinearMap with hW'
    have hstab : ∀ g, ∀ w ∈ W', LinearMap.toMatrix b b (ρ g) *ᵥ w ∈ W' := by
      rintro g _ ⟨v, hv, rfl⟩
      refine ⟨ρ g v, W.apply_mem_toSubmodule g hv, ?_⟩
      exact (LinearMap.toMatrix_mulVec_repr b b (ρ g) v).symm
    have hclosed : IsClosed {A : Matrix (Fin m) (Fin m) ℂ | ∀ w ∈ W', A *ᵥ w ∈ W'} := by
      have : {A : Matrix (Fin m) (Fin m) ℂ | ∀ w ∈ W', A *ᵥ w ∈ W'} =
          ⋂ w ∈ W', (fun A : Matrix (Fin m) (Fin m) ℂ => A *ᵥ w) ⁻¹' (W' : Set (Fin m → ℂ)) := by
        ext A; simp
      rw [this]
      refine isClosed_biInter fun w _ => IsClosed.preimage ?_
        (Submodule.closed_of_finiteDimensional W')
      fun_prop
    have hsu : ∀ u ∈ specialUnitaryGroup (Fin m) ℂ, ∀ w ∈ W', u *ᵥ w ∈ W' := fun u hu =>
      (closure_minimal (by rintro _ ⟨g, rfl⟩; exact hstab g) hclosed) (hcl u hu)
    rcases eq_bot_or_eq_top_of_specialUnitary_mulVec_mem (exists_ne_of_two_le hm2) W' hsu with
      h0 | h1
    · left
      apply Subrepresentation.toSubmodule_injective
      exact (Submodule.map_eq_bot_iff (e := b.equivFun)).1 h0
    · right
      apply Subrepresentation.toSubmodule_injective
      have : W.toSubmodule.map b.equivFun.toLinearMap =
          (⊤ : Submodule ℂ V).map b.equivFun.toLinearMap := by
        rw [← hW', h1, Submodule.map_top, LinearMap.range_eq_top.2 b.equivFun.surjective]
      exact Submodule.map_injective_of_injective b.equivFun.injective this
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro e
    have : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top this
  exact { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := key }

/-- The matrices of a representation with finite image, in a basis of size at least two, do
not have the special unitary group in their closure. -/
theorem not_specialUnitary_subset_closure_of_finite_range {ρ : Representation ℂ G V}
    (hfin : (Set.range ρ).Finite) {m : ℕ} (b : Module.Basis (Fin m) ℂ V) (hm2 : 2 ≤ m) :
    ¬ ∀ u ∈ specialUnitaryGroup (Fin m) ℂ,
      u ∈ closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)) := by
  intro hcl
  have hfin' : (Set.range fun g => LinearMap.toMatrix b b (ρ g)).Finite := by
    have : (Set.range fun g => LinearMap.toMatrix b b (ρ g)) =
        (LinearMap.toMatrix b b) '' Set.range ρ := by
      rw [← Set.range_comp]; rfl
    rw [this]
    exact hfin.image _
  have hsub : (specialUnitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) ⊆
      Set.range fun g => LinearMap.toMatrix b b (ρ g) := fun u hu => by
    have := hcl u hu
    rwa [hfin'.isClosed.closure_eq] at this
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun e => by simpa using congrArg Fin.val e
  exact infinite_specialUnitary hne (hfin'.subset hsub)

/-- The Kronecker product with the identity matrix of size one lies in a closure exactly when
the matrix does. -/
theorem mem_closure_kronecker_one_iff {ι : Type*} {m : ℕ} (f : ι → Matrix (Fin m) (Fin m) ℂ)
    (u : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.kronecker u (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈
        closure (Set.range fun i => Matrix.kronecker (f i) (1 : Matrix (Fin 1) (Fin 1) ℂ)) ↔
      u ∈ closure (Set.range f) := by
  constructor
  · intro h
    have hc : Continuous fun A : Matrix (Fin m × Fin 1) (Fin m × Fin 1) ℂ =>
        (Matrix.of fun i j => A (i, 0) (j, 0) : Matrix (Fin m) (Fin m) ℂ) := by
      refine continuous_matrix fun i j => ?_
      exact (continuous_apply (j, (0 : Fin 1))).comp (continuous_apply (i, (0 : Fin 1)))
    have hk : ∀ M : Matrix (Fin m) (Fin m) ℂ, (Matrix.of fun i j =>
        Matrix.kronecker M (1 : Matrix (Fin 1) (Fin 1) ℂ) (i, 0) (j, 0) :
          Matrix (Fin m) (Fin m) ℂ) = M := by
      intro M
      ext i j
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
    have := map_mem_closure (f := fun A : Matrix (Fin m × Fin 1) (Fin m × Fin 1) ℂ =>
        (Matrix.of fun i j => A (i, 0) (j, 0) : Matrix (Fin m) (Fin m) ℂ)) hc h
      (t := Set.range f) (by
        rintro _ ⟨i, rfl⟩
        exact ⟨i, (hk (f i)).symm⟩)
    rwa [hk u] at this
  · intro h
    have hc : Continuous fun M : Matrix (Fin m) (Fin m) ℂ =>
        Matrix.kronecker M (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
      exact (continuous_id.matrix_elem i.1 j.1).mul continuous_const
    exact map_mem_closure (f := fun M : Matrix (Fin m) (Fin m) ℂ =>
      Matrix.kronecker M (1 : Matrix (Fin 1) (Fin 1) ℂ)) hc h
      (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']

/-- In an orthonormal basis, the Gram matrix of the images of the basis vectors under `f` is
`Mᴴ M`, with `M` the matrix of `f`. -/
theorem star_toMatrix_mul_toMatrix_apply {m : ℕ} (e : OrthonormalBasis (Fin m) ℂ V')
    (f : V' →ₗ[ℂ] V') (i j : Fin m) :
    (star (LinearMap.toMatrix e.toBasis e.toBasis f) * LinearMap.toMatrix e.toBasis e.toBasis f) i j =
      ⟪f (e i), f (e j)⟫_ℂ := by
  rw [Matrix.mul_apply, ← e.sum_inner_mul_inner (f (e i)) (f (e j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.star_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.repr_apply_apply]
  rw [RCLike.star_def, inner_conj_symm]

/-- A linear map preserves the inner product if and only if its matrix in an orthonormal basis
is unitary. -/
theorem toMatrix_mem_unitaryGroup_iff {m : ℕ} (e : OrthonormalBasis (Fin m) ℂ V')
    (f : V' →ₗ[ℂ] V') :
    LinearMap.toMatrix e.toBasis e.toBasis f ∈ unitaryGroup (Fin m) ℂ ↔
      ∀ x y, ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [mem_unitaryGroup_iff']
  constructor
  · intro h
    have horth : Orthonormal ℂ (f ∘ e.toBasis) := by
      rw [orthonormal_iff_ite]
      intro i j
      have := congrFun (congrFun h i) j
      rw [star_toMatrix_mul_toMatrix_apply, Matrix.one_apply] at this
      simpa using this
    have horth0 : Orthonormal ℂ e.toBasis := by
      rw [e.coe_toBasis]; exact e.orthonormal
    intro x y
    have := (f.isometryOfOrthonormal (v := e.toBasis) horth0 horth).inner_map_map x y
    rwa [LinearMap.coe_isometryOfOrthonormal] at this
  · intro h
    ext i j
    rw [star_toMatrix_mul_toMatrix_apply, h, Matrix.one_apply]
    exact (orthonormal_iff_ite.1 e.orthonormal) i j

/-- The Hilbert space form of density, in an orthonormal basis: for a representation on a
finite-dimensional complex inner product space, every special unitary matrix is a limit of
matrices of the representation if and only if every operator that preserves the inner product
and has determinant one is a limit, in the norm topology, of operators of the representation. -/
theorem specialUnitary_subset_closure_iff_inner [FiniteDimensional ℂ V'] {m : ℕ}
    (e : OrthonormalBasis (Fin m) ℂ V') (ρ : Representation ℂ G V') :
    (∀ U ∈ specialUnitaryGroup (Fin m) ℂ,
        U ∈ closure (Set.range fun g => LinearMap.toMatrix e.toBasis e.toBasis (ρ g))) ↔
      ∀ u : V' →L[ℂ] V', (∀ x y, ⟪u x, u y⟫_ℂ = ⟪x, y⟫_ℂ) →
        LinearMap.det (u : V' →ₗ[ℂ] V') = 1 →
          u ∈ closure (Set.range fun g : G => LinearMap.toContinuousLinearMap (ρ g)) := by
  set b := e.toBasis with hb'
  constructor
  · intro H u hu hdet
    have hU : LinearMap.toMatrix b b (u : V' →ₗ[ℂ] V') ∈ specialUnitaryGroup (Fin m) ℂ :=
      mem_specialUnitaryGroup_iff.2 ⟨(toMatrix_mem_unitaryGroup_iff e _).2 hu, by
        rw [LinearMap.det_toMatrix]; exact hdet⟩
    have h := H _ hU
    let Θ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] (V' →L[ℂ] V') :=
      (LinearMap.toContinuousLinearMap : (V' →ₗ[ℂ] V') ≃ₗ[ℂ] (V' →L[ℂ] V')).toLinearMap ∘ₗ
        (Matrix.toLin b b).toLinearMap
    have hΘ : Continuous Θ := Θ.continuous_of_finiteDimensional
    have h2 := map_mem_closure hΘ h
      (t := Set.range fun g : G => LinearMap.toContinuousLinearMap (ρ g)) (by
        rintro _ ⟨g, rfl⟩
        exact ⟨g, by simp [Θ]⟩)
    have h3 : Θ (LinearMap.toMatrix b b (u : V' →ₗ[ℂ] V')) = u := by
      ext x
      simp [Θ]
    rwa [h3] at h2
  · intro H U hU
    obtain ⟨hUu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hU
    have hf : LinearMap.toMatrix b b (Matrix.toLin b b U) = U := LinearMap.toMatrix_toLin b b U
    have h := H (LinearMap.toContinuousLinearMap (Matrix.toLin b b U))
      (by
        have := (toMatrix_mem_unitaryGroup_iff e (Matrix.toLin b b U)).1 (by rw [hf]; exact hUu)
        simpa using this)
      (by
        simp only [LinearMap.coe_toContinuousLinearMap]
        rw [LinearMap.det_toLin]; exact hdet)
    let Ξ : (V' →L[ℂ] V') →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      (LinearMap.toMatrix b b).toLinearMap ∘ₗ (ContinuousLinearMap.coeLM ℂ)
    have hΞ : Continuous Ξ := Ξ.continuous_of_finiteDimensional
    have h2 := map_mem_closure hΞ h
      (t := Set.range fun g : G => LinearMap.toMatrix b b (ρ g)) (by
        rintro _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩)
    have h3 : Ξ (LinearMap.toContinuousLinearMap (Matrix.toLin b b U)) = U := by
      simp [Ξ]
    rwa [h3] at h2

/-- In the product basis, the matrix of the diagonal action on a tensor product is the Kronecker
product of the matrices of the two actions. -/
theorem toMatrix_tprod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) {m₁ m₂ : ℕ}
    (b₁ : Module.Basis (Fin m₁) ℂ V₁) (b₂ : Module.Basis (Fin m₂) ℂ V₂) (g : G) :
    LinearMap.toMatrix (b₁.tensorProduct b₂) (b₁.tensorProduct b₂) ((ρ₁.tprod ρ₂) g) =
      Matrix.kronecker (LinearMap.toMatrix b₁ b₁ (ρ₁ g)) (LinearMap.toMatrix b₂ b₂ (ρ₂ g)) := by
  rw [Representation.tprod_apply]
  exact TensorProduct.toMatrix_map b₁ b₂ b₁ b₂ (ρ₁ g) (ρ₂ g)

/-- A Kronecker product with an identity matrix of nonempty size determines the other factor. -/
theorem eq_of_kronecker_one_eq {m n : Type*} [DecidableEq n] [Nonempty n]
    {X Y : Matrix m m ℂ} (h : Matrix.kronecker X (1 : Matrix n n ℂ) = Matrix.kronecker Y 1) :
    X = Y := by
  obtain ⟨k⟩ := ‹Nonempty n›
  ext i j
  have := congrFun (congrFun h (i, k)) (j, k)
  simpa [Matrix.kronecker, Matrix.kroneckerMap_apply] using this

/-- A Kronecker product with an identity matrix of nonempty size, on the left. -/
theorem eq_of_one_kronecker_eq {m n : Type*} [DecidableEq n] [Nonempty n]
    {X Y : Matrix m m ℂ} (h : Matrix.kronecker (1 : Matrix n n ℂ) X = Matrix.kronecker 1 Y) :
    X = Y := by
  obtain ⟨k⟩ := ‹Nonempty n›
  ext i j
  have := congrFun (congrFun h (k, i)) (k, j)
  simpa [Matrix.kronecker, Matrix.kroneckerMap_apply] using this

section Kronecker

open scoped Kronecker

/-- If the closure of the image of the diagonal action contains the Kronecker products of special
unitary matrices in one pair of bases in which the two representations are unitary, it does so
in every such pair of bases. -/
theorem kronecker_mem_closure_of_unitary {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    {m₁ m₂ : ℕ} (b₁ b₁' : Module.Basis (Fin m₁) ℂ V₁) (b₂ b₂' : Module.Basis (Fin m₂) ℂ V₂)
    (hb₁ : ∀ g, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ)
    (hb₁' : ∀ g, LinearMap.toMatrix b₁' b₁' (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ)
    (hb₂ : ∀ g, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ)
    (hb₂' : ∀ g, LinearMap.toMatrix b₂' b₂' (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ)
    (h : ∀ u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ, ∀ u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ,
      u₁ ⊗ₖ u₂ ∈ closure (Set.range fun g =>
        LinearMap.toMatrix b₁' b₁' (ρ₁ g) ⊗ₖ LinearMap.toMatrix b₂' b₂' (ρ₂ g)))
    {u₁ : Matrix (Fin m₁) (Fin m₁) ℂ} {u₂ : Matrix (Fin m₂) (Fin m₂) ℂ}
    (hu₁ : u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ) (hu₂ : u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ) :
    u₁ ⊗ₖ u₂ ∈ closure (Set.range fun g =>
      LinearMap.toMatrix b₁ b₁ (ρ₁ g) ⊗ₖ LinearMap.toMatrix b₂ b₂ (ρ₂ g)) := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · refine subset_closure ⟨1, ?_⟩
    ext ⟨i, _⟩
    exact i.elim0
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · refine subset_closure ⟨1, ?_⟩
    ext ⟨_, j⟩
    exact j.elim0
  have : Nonempty (Fin m₁) := ⟨⟨0, hm₁⟩⟩
  have : Nonempty (Fin m₂) := ⟨⟨0, hm₂⟩⟩
  set P₁ : Matrix (Fin m₁) (Fin m₁) ℂ := b₁.toMatrix b₁' with hP₁
  set Q₁ : Matrix (Fin m₁) (Fin m₁) ℂ := b₁'.toMatrix b₁ with hQ₁
  set P₂ : Matrix (Fin m₂) (Fin m₂) ℂ := b₂.toMatrix b₂' with hP₂
  set Q₂ : Matrix (Fin m₂) (Fin m₂) ℂ := b₂'.toMatrix b₂ with hQ₂
  have hPQ₁ : P₁ * Q₁ = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₁ b₁'
  have hQP₁ : Q₁ * P₁ = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₁' b₁
  have hPQ₂ : P₂ * Q₂ = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₂ b₂'
  have hQP₂ : Q₂ * P₂ = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₂' b₂
  have hconj₁ : ∀ g, LinearMap.toMatrix b₁ b₁ (ρ₁ g) =
      P₁ * LinearMap.toMatrix b₁' b₁' (ρ₁ g) * Q₁ := fun g =>
    (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b₁ b₁' b₁ b₁' (ρ₁ g)).symm
  have hconj₂ : ∀ g, LinearMap.toMatrix b₂ b₂ (ρ₂ g) =
      P₂ * LinearMap.toMatrix b₂' b₂' (ρ₂ g) * Q₂ := fun g =>
    (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b₂ b₂' b₂ b₂' (ρ₂ g)).symm
  have hcomm₁ : ∀ g, LinearMap.toMatrix b₁' b₁' (ρ₁ g) * (star P₁ * P₁) =
      star P₁ * P₁ * LinearMap.toMatrix b₁' b₁' (ρ₁ g) := fun g =>
    mul_gram_eq_gram_mul hQP₁ (hb₁' g) (hconj₁ g ▸ hb₁ g)
  have hcomm₂ : ∀ g, LinearMap.toMatrix b₂' b₂' (ρ₂ g) * (star P₂ * P₂) =
      star P₂ * P₂ * LinearMap.toMatrix b₂' b₂' (ρ₂ g) := fun g =>
    mul_gram_eq_gram_mul hQP₂ (hb₂' g) (hconj₂ g ▸ hb₂ g)
  -- the Gram matrices are scalar
  have hS₁ : ∀ v ∈ specialUnitaryGroup (Fin m₁) ℂ, v * (star P₁ * P₁) = star P₁ * P₁ * v := by
    intro v hv
    have hclosed : IsClosed {K : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ |
        K * ((star P₁ * P₁) ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) =
          ((star P₁ * P₁) ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℂ)) * K} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub := closure_minimal (s := Set.range fun g =>
        LinearMap.toMatrix b₁' b₁' (ρ₁ g) ⊗ₖ LinearMap.toMatrix b₂' b₂' (ρ₂ g))
      (by
        rintro _ ⟨g, rfl⟩
        change _ * _ = _ * _
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, hcomm₁ g, Matrix.mul_one, Matrix.one_mul])
      hclosed
    have h1 := hsub (h v hv 1 (one_mem _))
    change _ * _ = _ * _ at h1
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one] at h1
    exact eq_of_kronecker_one_eq h1
  have hS₂ : ∀ v ∈ specialUnitaryGroup (Fin m₂) ℂ, v * (star P₂ * P₂) = star P₂ * P₂ * v := by
    intro v hv
    have hclosed : IsClosed {K : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ |
        K * ((1 : Matrix (Fin m₁) (Fin m₁) ℂ) ⊗ₖ (star P₂ * P₂)) =
          ((1 : Matrix (Fin m₁) (Fin m₁) ℂ) ⊗ₖ (star P₂ * P₂)) * K} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub := closure_minimal (s := Set.range fun g =>
        LinearMap.toMatrix b₁' b₁' (ρ₁ g) ⊗ₖ LinearMap.toMatrix b₂' b₂' (ρ₂ g))
      (by
        rintro _ ⟨g, rfl⟩
        change _ * _ = _ * _
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, hcomm₂ g, Matrix.mul_one, Matrix.one_mul])
      hclosed
    have h1 := hsub (h 1 (one_mem _) v hv)
    change _ * _ = _ * _ at h1
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one] at h1
    exact eq_of_one_kronecker_eq h1
  obtain ⟨c₁, hc₁⟩ := eq_smul_one_of_commute_specialUnitary _ hS₁
  obtain ⟨c₂, hc₂⟩ := eq_smul_one_of_commute_specialUnitary _ hS₂
  have hu₁' := conj_mem_specialUnitaryGroup_of_gram hPQ₁ hQP₁ hc₁ hu₁
  have hu₂' := conj_mem_specialUnitaryGroup_of_gram hPQ₂ hQP₂ hc₂ hu₂
  have h4 := mem_closure_conj (P₁ ⊗ₖ P₂) (Q₁ ⊗ₖ Q₂) (h _ hu₁' _ hu₂')
  have h5 : (P₁ ⊗ₖ P₂) * ((Q₁ * u₁ * P₁) ⊗ₖ (Q₂ * u₂ * P₂)) * (Q₁ ⊗ₖ Q₂) = u₁ ⊗ₖ u₂ := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    have e1 : P₁ * (Q₁ * u₁ * P₁) * Q₁ = u₁ := by
      calc P₁ * (Q₁ * u₁ * P₁) * Q₁ = (P₁ * Q₁) * u₁ * (P₁ * Q₁) := by
            simp only [Matrix.mul_assoc]
        _ = u₁ := by rw [hPQ₁, Matrix.one_mul, Matrix.mul_one]
    have e2 : P₂ * (Q₂ * u₂ * P₂) * Q₂ = u₂ := by
      calc P₂ * (Q₂ * u₂ * P₂) * Q₂ = (P₂ * Q₂) * u₂ * (P₂ * Q₂) := by
            simp only [Matrix.mul_assoc]
        _ = u₂ := by rw [hPQ₂, Matrix.one_mul, Matrix.mul_one]
    rw [e1, e2]
  rw [h5] at h4
  refine closure_mono ?_ h4
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  refine ⟨g, ?_⟩
  change _ ⊗ₖ _ = _ * (_ ⊗ₖ _) * _
  rw [hconj₁ g, hconj₂ g, mul_kronecker_mul, mul_kronecker_mul]

end Kronecker

end JonesRep
