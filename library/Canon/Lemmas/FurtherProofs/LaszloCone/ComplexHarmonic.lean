/-
Complex harmonic velocities at a tuple in SU(n) and the operator of the cup product.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.ComplexForm
import Canon.Lemmas.FurtherProofs.LaszloCone.Polarisation

/-!
# Complex harmonic velocities

## Main definitions

* `LaszloCone.Velocity`: the complex velocities as an inner product space.
* `LaszloCone.complexHarmonic`: the cocycles orthogonal to the infinitesimal conjugations.
* `LaszloCone.cupOperator`: the operator that gives the Hermitian form of the cup product.

## Main results

* `LaszloCone.isSymmetric_cupOperator`, `LaszloCone.eq_zero_of_cupOperator`: it is symmetric and
  injective.
-/

open Matrix FlatConnection FurtherTheory.Faithful
open scoped ComplexOrder InnerProductSpace ComplexConjugate

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n} {A B : Matrix (Fin n) (Fin n) ℂ}

variable (g n) in
/-- The complex velocities of tuples. -/
def Velocity : Type := Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ

instance : AddCommGroup (Velocity g n) :=
  inferInstanceAs (AddCommGroup (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ))

instance : Module ℂ (Velocity g n) :=
  inferInstanceAs (Module ℂ (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ))

instance : FiniteDimensional ℂ (Velocity g n) :=
  inferInstanceAs (FiniteDimensional ℂ (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ))

/-- The trace of the product of a matrix with its adjoint is not negative. -/
theorem trace_star_mul_self_nonneg (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ Matrix.trace (star X * X) :=
  (posSemidef_conjTranspose_mul_self X).trace_nonneg

/-- The inner product of complex velocities. -/
@[reducible] def velocityCore : InnerProductSpace.Core ℂ (Velocity g n) where
  inner u v := ∑ x, Matrix.trace (star (u x) * v x)
  conj_inner_symm u v := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := trace_conjTranspose (star (v x) * u x)
    rw [← star_eq_conjTranspose, star_mul, star_star] at h
    exact h.symm
  re_inner_nonneg u := by
    have h := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => trace_star_mul_self_nonneg (u x)
    exact (Complex.le_def.1 h).1
  add_left u v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← trace_add, ← add_mul, ← star_add]
    rfl
  smul_left u v c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show Matrix.trace (star (c • u x) * v x) = _
    rw [star_smul, smul_mul_assoc, trace_smul]
    rfl
  definite u h := funext fun x => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x (_ : x ∈ Finset.univ) =>
      trace_star_mul_self_nonneg (u x)).1 h x (Finset.mem_univ x)
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 h1

instance : NormedAddCommGroup (Velocity g n) := velocityCore.toNormedAddCommGroup

instance : InnerProductSpace ℂ (Velocity g n) := .ofCore velocityCore.toCore

/-- The inner product of complex velocities. -/
theorem inner_velocity (u v : Velocity g n) : ⟪u, v⟫_ℂ = ∑ x, Matrix.trace (star (u x) * v x) := rfl

variable (g) in
/-- The multiplication of velocities by two matrices from both sides. -/
def velocitySandwich (A B : Matrix (Fin n) (Fin n) ℂ) : Velocity g n →ₗ[ℂ] Velocity g n :=
  sandwich A B

/-- The matrices of a velocity multiplied from both sides. -/
theorem velocitySandwich_apply (A B : Matrix (Fin n) (Fin n) ℂ) (u : Velocity g n)
    (x : Fin g × Fin 2) : velocitySandwich g A B u x = A * u x * B := rfl

/-- The multiplications by matrices from both sides have adjoints. -/
theorem inner_velocitySandwich (u v : Velocity g n) :
    ⟪velocitySandwich g A B u, v⟫_ℂ = ⟪u, velocitySandwich g (star A) (star B) v⟫_ℂ := by
  rw [inner_velocity, inner_velocity]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [velocitySandwich_apply, velocitySandwich_apply, star_mul, star_mul, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

/-- The adjoint of a complex velocity. -/
def adj (u : Velocity g n) : Velocity g n := fun x => star (u x)

/-- The matrices of the adjoint of a velocity. -/
theorem adj_apply (u : Velocity g n) (x : Fin g × Fin 2) : adj u x = star (u x) := rfl

@[simp] theorem adj_adj (u : Velocity g n) : adj (adj u) = u := funext fun _ => star_star _

theorem adj_add (u v : Velocity g n) : adj (u + v) = adj u + adj v := funext fun _ => star_add _ _

theorem adj_neg (u : Velocity g n) : adj (-u) = -adj u := funext fun _ => star_neg _

theorem adj_sub (u v : Velocity g n) : adj (u - v) = adj u - adj v := funext fun _ => star_sub _ _

theorem adj_smul (c : ℂ) (u : Velocity g n) : adj (c • u) = conj c • adj u := funext fun x => by
  show star (c • u x) = conj c • star (u x)
  rw [star_smul]
  rfl

/-- The adjoint of a velocity multiplied by matrices. -/
theorem adj_velocitySandwich (u : Velocity g n) :
    adj (velocitySandwich g A B u) = velocitySandwich g (star B) (star A) (adj u) :=
  funext fun x => by
    rw [adj_apply, velocitySandwich_apply, velocitySandwich_apply, adj_apply, star_mul, star_mul,
      mul_assoc]

/-- The inner product of adjoint velocities. -/
theorem inner_adj (u v : Velocity g n) : ⟪adj u, adj v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [inner_velocity, inner_velocity]
  exact Finset.sum_congr rfl fun x _ => by rw [adj_apply, adj_apply, star_star, trace_mul_comm]

variable (a) in
/-- The complex velocity of an infinitesimal conjugation. -/
def conjugationVelocity : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Velocity g n where
  toFun Z x := Z - wordAd a (FreeGroup.of x) Z
  map_add' Y Z := funext fun x => by
    show Y + Z - _ = Y - _ + (Z - _)
    rw [map_add]
    abel
  map_smul' c Z := funext fun x => by
    show c • Z - _ = c • (Z - _)
    rw [map_smul, smul_sub]

variable (a) in
/-- The velocities that keep the relator to first order. -/
def velocityCocycles : Submodule ℂ (Velocity g n) := cocycles a

variable (a) in
/-- The cup product of velocities. -/
def velocityCup : LinearMap.BilinForm ℂ (Velocity g n) := cup a

variable (a) in
/-- The complex harmonic velocities: the cocycles orthogonal to the infinitesimal conjugations. -/
def complexHarmonic : Submodule ℂ (Velocity g n) :=
  velocityCocycles a ⊓ (LinearMap.range (conjugationVelocity a))ᗮ

/-- Membership in the space of complex harmonic velocities. -/
theorem mem_complexHarmonic {u : Velocity g n} :
    u ∈ complexHarmonic a ↔ u ∈ velocityCocycles a ∧ ∀ Z, ⟪conjugationVelocity a Z, u⟫_ℂ = 0 := by
  rw [complexHarmonic, Submodule.mem_inf, Submodule.mem_orthogonal]
  simp

/-- The infinitesimal conjugations are cocycles when the value at the relator is central. -/
theorem conjugationVelocity_mem (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X)
    (Z : Matrix (Fin n) (Fin n) ℂ) : conjugationVelocity a Z ∈ velocityCocycles a := by
  show freeCocycle a (fun x => Z - wordAd a (FreeGroup.of x) Z) _ = 0
  rw [freeCocycle_coboundary, hr, sub_self]

/-- Every cocycle is harmonic up to an infinitesimal conjugation. -/
theorem exists_sub_mem_complexHarmonic
    (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X) {u : Velocity g n}
    (hu : u ∈ velocityCocycles a) : ∃ Z, u - conjugationVelocity a Z ∈ complexHarmonic a := by
  let K : Submodule ℂ (Velocity g n) := LinearMap.range (conjugationVelocity a)
  obtain ⟨Z, hZ⟩ := (K.orthogonalProjectionOnto u).2
  refine ⟨Z, sub_mem hu (conjugationVelocity_mem hr Z), ?_⟩
  rw [hZ]
  exact K.sub_starProjection_mem_orthogonal u

/-- The adjoint of an infinitesimal conjugation. -/
theorem adj_conjugationVelocity (Z : Matrix (Fin n) (Fin n) ℂ) :
    adj (conjugationVelocity a Z) = conjugationVelocity a (star Z) := funext fun x => by
  show star (Z - wordAd a (FreeGroup.of x) Z) = star Z - wordAd a (FreeGroup.of x) (star Z)
  rw [star_sub, wordAd_star]

variable (a) in
/-- The operator that gives the Hermitian form of the cup product on the harmonic velocities. -/
def cupOperator : complexHarmonic a →ₗ[ℂ] complexHarmonic a :=
  have h : ∀ u v : complexHarmonic a, ⟪(InnerProductSpace.toDual ℂ (complexHarmonic a)).symm
      (LinearMap.toContinuousLinearMap
        ((Complex.I • velocityCup a (adj u.1)) ∘ₗ (complexHarmonic a).subtype)), v⟫_ℂ =
        Complex.I * velocityCup a (adj u.1) v.1 := fun u v =>
    InnerProductSpace.toDual_symm_apply
  { toFun := fun u => (InnerProductSpace.toDual ℂ (complexHarmonic a)).symm
      (LinearMap.toContinuousLinearMap
        ((Complex.I • velocityCup a (adj u.1)) ∘ₗ (complexHarmonic a).subtype))
    map_add' := fun u v => ext_inner_right ℂ fun w => by
      rw [inner_add_left, h, h, h, Submodule.coe_add, adj_add, map_add, LinearMap.add_apply,
        mul_add]
    map_smul' := fun c u => ext_inner_right ℂ fun w => by
      rw [inner_smul_left, h, h, Submodule.coe_smul, adj_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_left_comm, RingHom.id_apply] }

/-- The operator gives the Hermitian form of the cup product. -/
theorem inner_cupOperator (u v : complexHarmonic a) :
    ⟪cupOperator a u, v⟫_ℂ = Complex.I * velocityCup a (adj u.1) v.1 :=
  InnerProductSpace.toDual_symm_apply

/-- The adjoint of a cocycle is a cocycle. -/
theorem adj_mem_velocityCocycles {u : Velocity g n} (hu : u ∈ velocityCocycles a) :
    adj u ∈ velocityCocycles a :=
  star_mem_cocycles hu

/-- The cup product of adjoint velocities. -/
theorem velocityCup_adj (u v : Velocity g n) :
    velocityCup a (adj u) (adj v) = conj (velocityCup a u v) :=
  cup_star

/-- The cup product of cocycles is antisymmetric. -/
theorem velocityCup_swap {u : Velocity g n} (hu : u ∈ velocityCocycles a) (v : Velocity g n) :
    velocityCup a v u = -velocityCup a u v :=
  cup_swap hu

/-- The operator of the cup product is symmetric. -/
theorem isSymmetric_cupOperator : (cupOperator a).IsSymmetric := fun u v => by
  have h := velocityCup_adj (a := a) (adj v.1) u.1
  rw [adj_adj] at h
  rw [← inner_conj_symm u, inner_cupOperator, inner_cupOperator, map_mul, Complex.conj_I, ← h,
    velocityCup_swap (adj_mem_velocityCocycles (mem_complexHarmonic.1 u.2).1), neg_mul_neg]

/-- An infinitesimal conjugation pairs to zero with the cocycles. -/
theorem velocityCup_conjugationVelocity (Z : Matrix (Fin n) (Fin n) ℂ) {v : Velocity g n}
    (hv : v ∈ velocityCocycles a) : velocityCup a (conjugationVelocity a Z) v = 0 :=
  cup_coboundary Z hv

/-- The operator of the cup product is injective. -/
theorem eq_zero_of_cupOperator (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X)
    {u : complexHarmonic a} (hu : cupOperator a u = 0) : u = 0 := by
  have h1 : ∀ v ∈ velocityCocycles a, velocityCup a (adj u.1) v = 0 := fun v hv => by
    obtain ⟨Z, hZ⟩ := exists_sub_mem_complexHarmonic hr hv
    have h2 := inner_cupOperator u ⟨_, hZ⟩
    rw [hu, inner_zero_left, eq_comm, mul_eq_zero] at h2
    have h3 := h2.resolve_left Complex.I_ne_zero
    have h4 := adj_mem_velocityCocycles (mem_complexHarmonic.1 u.2).1
    rwa [map_sub, velocityCup_swap (conjugationVelocity_mem hr Z),
      velocityCup_conjugationVelocity Z h4, neg_zero, sub_zero] at h3
  obtain ⟨Z, hZ⟩ : ∃ Z, adj u.1 = conjugationVelocity a Z := exists_coboundary_of_cup h1
  have h2 := (mem_complexHarmonic.1 u.2).2 (star Z)
  rw [← adj_conjugationVelocity, ← hZ, adj_adj, inner_self_eq_zero] at h2
  exact Subtype.ext h2

/-- The matrices of a tuple and their adjoints are closed under adjoints. -/
theorem star_mem_letters {s : Matrix (Fin n) (Fin n) ℂ} (hs : s ∈ letters a) :
    star s ∈ letters a := by
  obtain ⟨x, rfl | rfl⟩ := hs
  · exact ⟨x, Or.inr rfl⟩
  · exact ⟨x, Or.inl (star_star _)⟩

/-- Adjoints of matrices that commute with the tuple. -/
theorem star_mem_centralizer_letters (hA : A ∈ Subalgebra.centralizer ℂ (letters a)) :
    star A ∈ Subalgebra.centralizer ℂ (letters a) := fun s hs => by
  have h := congrArg star (hA (star s) (star_mem_letters hs))
  rw [star_mul, star_mul, star_star] at h
  exact h.symm

/-- Matrices that commute with the tuple preserve the infinitesimal conjugations. -/
theorem velocitySandwich_conjugationVelocity (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) (Z : Matrix (Fin n) (Fin n) ℂ) :
    velocitySandwich g A B (conjugationVelocity a Z) = conjugationVelocity a (A * Z * B) :=
  funext fun x => by
    show A * (Z - wordAd a (FreeGroup.of x) Z) * B =
      A * Z * B - wordAd a (FreeGroup.of x) (A * Z * B)
    rw [wordAd_sandwich hA hB, mul_sub, sub_mul]

/-- Matrices that commute with the tuple preserve the harmonic velocities. -/
theorem velocitySandwich_mem (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) {u : Velocity g n}
    (hu : u ∈ complexHarmonic a) : velocitySandwich g A B u ∈ complexHarmonic a := by
  rw [mem_complexHarmonic] at hu ⊢
  refine ⟨sandwich_mem_cocycles hA hB hu.1, fun Z => ?_⟩
  rw [← inner_conj_symm, inner_velocitySandwich, velocitySandwich_conjugationVelocity
    (star_mem_centralizer_letters hA) (star_mem_centralizer_letters hB), inner_conj_symm, hu.2]

/-- The adjoint of a harmonic velocity is harmonic. -/
theorem adj_mem_complexHarmonic {u : Velocity g n} (hu : u ∈ complexHarmonic a) :
    adj u ∈ complexHarmonic a := by
  rw [mem_complexHarmonic] at hu ⊢
  refine ⟨adj_mem_velocityCocycles hu.1, fun Z => ?_⟩
  rw [← star_star Z, ← adj_conjugationVelocity, inner_adj, ← inner_conj_symm, hu.2, map_zero]

/-- The multiplication of harmonic velocities by matrices that commute with the tuple. -/
def harmonicSandwich (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) : complexHarmonic a →ₗ[ℂ] complexHarmonic a :=
  (velocitySandwich g A B).restrict fun _ => velocitySandwich_mem hA hB

/-- The adjoint of the multiplication by matrices. -/
theorem inner_harmonicSandwich (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) (u v : complexHarmonic a) :
    ⟪harmonicSandwich hA hB u, v⟫_ℂ = ⟪u, harmonicSandwich (star_mem_centralizer_letters hA)
      (star_mem_centralizer_letters hB) v⟫_ℂ :=
  inner_velocitySandwich u.1 v.1

/-- The operator of the cup product commutes with the multiplications by matrices. -/
theorem cupOperator_harmonicSandwich (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) (u : complexHarmonic a) :
    cupOperator a (harmonicSandwich hA hB u) = harmonicSandwich hA hB (cupOperator a u) :=
  ext_inner_right ℂ fun v => by
    rw [inner_harmonicSandwich, inner_cupOperator, inner_cupOperator]
    congr 1
    show velocityCup a (adj (velocitySandwich g A B u.1)) v.1 =
      velocityCup a (adj u.1) (velocitySandwich g (star A) (star B) v.1)
    rw [adj_velocitySandwich]
    exact cup_sandwich (star_mem_centralizer_letters hB) (star_mem_centralizer_letters hA)

variable (a) in
/-- The conjugation of the harmonic velocities that fixes those with values in `su(n)`. -/
def harmonicConj (u : complexHarmonic a) : complexHarmonic a :=
  ⟨-adj u.1, neg_mem (adj_mem_complexHarmonic u.2)⟩

/-- The operator of the cup product changes its sign under the conjugation. -/
theorem cupOperator_harmonicConj (u : complexHarmonic a) :
    cupOperator a (harmonicConj a u) = -harmonicConj a (cupOperator a u) :=
  ext_inner_right ℂ fun v => by
    have h1 : ⟪-harmonicConj a (cupOperator a u), v⟫_ℂ =
        ⟪(⟨adj v.1, adj_mem_complexHarmonic v.2⟩ : complexHarmonic a), cupOperator a u⟫_ℂ := by
      show ⟪-(-adj (cupOperator a u).1), v.1⟫_ℂ = ⟪adj v.1, (cupOperator a u).1⟫_ℂ
      rw [neg_neg, ← inner_adj, adj_adj]
    rw [h1, ← isSymmetric_cupOperator, inner_cupOperator, inner_cupOperator, adj_adj]
    show Complex.I * velocityCup a (adj (-adj u.1)) v.1 = _
    rw [adj_neg, adj_adj, velocityCup_swap (mem_complexHarmonic.1 u.2).1, map_neg,
      LinearMap.neg_apply]

end LaszloCone

end
