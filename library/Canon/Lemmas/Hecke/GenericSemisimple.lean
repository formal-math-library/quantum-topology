import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Semisimple.Deformation
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generic semisimplicity of the Hecke algebra and its simple modules

The Hecke algebra of type `A` on `n` strands is a free family of algebras over its parameters
whose fibre at `a = 0`, `b = 1` is the group algebra of the symmetric group. The deformation
principle of `Canon.Lemmas.Semisimple.Deformation` then gives semisimplicity, and simple modules
indexed by the partitions of `n`, for all parameters outside the zeros of a polynomial
(`HeckeAlgebraB.generic_semisimple_classification`).

## Main results

* `Equiv.Perm.natCard_conjClasses`: the conjugacy classes of the permutations of a finite type
  are as many as the partitions of its cardinality.
* `MonoidAlgebra.finrank_center`: the centre of the group algebra of a finite group over a field
  has dimension the number of conjugacy classes.
* `HeckeAlgebraB.permAlgEquiv`: for `a = 0`, `b = 1` the Hecke algebra on `n` strands over a field
  is the group algebra of the symmetric group on `n` points; hence it is semisimple in
  characteristic zero and its centre has dimension the number of partitions of `n`.
* `HeckeAlgebraB.mapRingHom`, `HeckeAlgebraB.baseChangeEquiv`, `HeckeAlgebraB.exists_basis_mapRingHom`:
  the Hecke algebra over a `P`-algebra `K` is the base change of the Hecke algebra over `P`, and
  the map induced by a ring homomorphism carries bases to bases.
* `HeckeAlgebraB.rescale`, `HeckeAlgebraB.kauffmanEquiv`: rescaling the generators by a unit `c`
  changes the parameters `a`, `b` to `c * a`, `c ^ 2 * b`; so the algebra with the relation
  `T ^ 2 = (A - A⁻³) T + A⁻²` is the one with `T ^ 2 = (q - 1) T + q` at `q = A ^ 4`.
* `HeckeAlgebraB.exists_forall_isSemisimpleRing_and_finrank_center_of_family`: in a one-parameter
  family of parameters through `a = 0`, `b = 1`, the algebra is semisimple with a centre of
  dimension the number of partitions of `n` outside the zeros of a polynomial that does not
  vanish at the base point; the case `T ^ 2 = (q - 1) T + q` near `q = 1` is stated separately.
* `HeckeAlgebraB.generic_semisimple_classification`: the resulting classification of the simple
  modules for the relation `T ^ 2 = (A - A⁻³) T + A⁻²`, for `A` outside the zeros of a nonzero
  polynomial.
-/

universe u v

open Equiv

/-- The conjugacy classes of the permutations of a finite type correspond to the partitions of
its cardinality. -/
theorem Equiv.Perm.natCard_conjClasses (α : Type*) [Fintype α] [DecidableEq α] :
    Nat.card (ConjClasses (Perm α)) = Nat.card (Nat.Partition (Fintype.card α)) := by
  have hwd : ∀ σ τ : Perm α, IsConj σ τ → σ.partition = τ.partition := fun σ τ h =>
    Equiv.Perm.partition_eq_of_isConj.mp h
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun σ : Perm α => σ.partition) hwd) ⟨?_, ?_⟩)
  · intro c d
    induction c using Quotient.inductionOn with | _ σ => ?_
    induction d using Quotient.inductionOn with | _ τ => ?_
    intro h
    exact Quotient.sound (Equiv.Perm.partition_eq_of_isConj.mpr h)
  · intro p
    set m : Multiset ℕ := p.parts.filter fun k => 2 ≤ k with hm
    set r : Multiset ℕ := p.parts.filter fun k => ¬ 2 ≤ k with hr
    have hsplit : p.parts = m + r := (Multiset.filter_add_not _ _).symm
    have hr1 : ∀ k ∈ r, k = 1 := by
      intro k hk
      have h1 := Multiset.of_mem_filter hk
      have h2 := p.parts_pos (Multiset.mem_of_mem_filter hk)
      omega
    have hrr : r = Multiset.replicate (Multiset.card r) 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, hr1⟩
    have hrsum : r.sum = Multiset.card r := by
      conv_lhs => rw [hrr]
      simp
    have hsum : m.sum + Multiset.card r = Fintype.card α := by
      rw [← hrsum, ← Multiset.sum_add, ← hsplit, p.parts_sum]
    obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := α) (m := m)).mpr
      ⟨by omega, fun k hk => Multiset.of_mem_filter hk⟩
    refine ⟨Quotient.mk _ g, ?_⟩
    show g.partition = p
    apply Nat.Partition.ext
    rw [Equiv.Perm.parts_partition, hg, hsplit]
    congr 1
    have hs : g.support.card = m.sum := by rw [← hg, Equiv.Perm.sum_cycleType]
    rw [hs]
    conv_rhs => rw [hrr]
    congr 1
    omega

namespace MonoidAlgebra

variable (K : Type*) [Field K] (G : Type*) [Group G] [Finite G]

/-- The linear map sending a function on the conjugacy classes of a finite group to the element
of the group algebra with these coefficients. -/
noncomputable def ofClassFunction : (ConjClasses G → K) →ₗ[K] MonoidAlgebra K G :=
  (coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    (Finsupp.linearEquivFunOnFinite K K G).symm.toLinearMap ∘ₗ LinearMap.funLeft K K ConjClasses.mk

/-- The coefficients of the element of the group algebra given by a class function. -/
theorem coeff_ofClassFunction (f : ConjClasses G → K) (g : G) :
    (ofClassFunction K G f).coeff g = f (ConjClasses.mk g) := by
  simp [ofClassFunction, coeffLinearEquiv]

/-- The map from class functions to the group algebra is injective. -/
theorem ofClassFunction_injective : Function.Injective (ofClassFunction K G) := by
  intro f f' h
  funext c
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  have h1 := coeff_ofClassFunction K G f g
  rw [h, coeff_ofClassFunction] at h1
  exact h1.symm

/-- An element of the group algebra is central exactly when it comes from a class function. -/
theorem mem_center_iff_mem_range_ofClassFunction (x : MonoidAlgebra K G) :
    x ∈ Subalgebra.center K (MonoidAlgebra K G) ↔ x ∈ LinearMap.range (ofClassFunction K G) := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hx
    have hconj : ∀ g c : G, x.coeff (c * g * c⁻¹) = x.coeff g := by
      intro g c
      have h := congrArg (fun y : MonoidAlgebra K G => y.coeff (c * g)) (hx (single c 1))
      simp only [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
        inv_mul_cancel_left] at h
      exact h.symm
    refine ⟨Quotient.lift (fun g => x.coeff g) ?_, ?_⟩
    · intro g g' hgg'
      obtain ⟨c, hc⟩ := isConj_iff.mp (show IsConj g g' from hgg')
      show x.coeff g = x.coeff g'
      rw [← hc, hconj]
    · apply coeff_injective
      ext g
      exact coeff_ofClassFunction K G _ g
  · rintro ⟨f, rfl⟩ b
    induction b using MonoidAlgebra.induction_on with
    | of g =>
      apply coeff_injective
      ext h
      simp only [of_apply, coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
        coeff_ofClassFunction]
      congr 1
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨g, by group⟩
    | add y z hy hz => rw [add_mul, mul_add, hy, hz]
    | smul r y hy => rw [smul_mul_assoc, mul_smul_comm, hy]

/-- The centre of the group algebra of a finite group over a field has dimension the number of
conjugacy classes. -/
theorem finrank_center :
    Module.finrank K (Subalgebra.center K (MonoidAlgebra K G)) = Nat.card (ConjClasses G) := by
  have hfin' : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  have hfin : Fintype (ConjClasses G) := Fintype.ofFinite _
  have h : Subalgebra.toSubmodule (Subalgebra.center K (MonoidAlgebra K G)) =
      LinearMap.range (ofClassFunction K G) := by
    ext x
    exact mem_center_iff_mem_range_ofClassFunction K G x
  have h1 : Module.finrank K (Subalgebra.center K (MonoidAlgebra K G)) =
      Module.finrank K (LinearMap.range (ofClassFunction K G)) := by
    rw [← h]
    rfl
  rw [h1, LinearMap.finrank_range_of_inj (ofClassFunction_injective K G),
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end MonoidAlgebra

namespace HeckeAlgebraB

open Equiv

section Perm

variable (K : Type*) [Field K] (n : ℕ)

/-- The transposition of the points `i` and `i + 1` of `Fin n`. -/
def finSwap (i : Fin (n - 1)) : Perm (Fin n) :=
  swap ⟨i.val, by have := i.isLt; omega⟩ ⟨i.val + 1, by have := i.isLt; omega⟩

/-- An adjacent transposition squares to one. -/
theorem finSwap_mul_self (i : Fin (n - 1)) : finSwap n i * finSwap n i = 1 :=
  swap_mul_self _ _

/-- Neighbouring adjacent transpositions satisfy the braid relation. -/
theorem finSwap_braid (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    finSwap n i * finSwap n j * finSwap n i = finSwap n j * finSwap n i * finSwap n j := by
  have hi := i.isLt
  have hj := j.isLt
  set x : Fin n := ⟨i.val, by omega⟩ with hx
  set y : Fin n := ⟨i.val + 1, by omega⟩ with hy
  set z : Fin n := ⟨j.val + 1, by omega⟩ with hz
  have hjy : (⟨j.val, by omega⟩ : Fin n) = y := Fin.ext h
  have hxy : x ≠ y := by simp [hx, hy, Fin.ext_iff]
  have hxz : x ≠ z := by simp [hx, hz, Fin.ext_iff]; omega
  have hyz : y ≠ z := by simp [hy, hz, Fin.ext_iff]; omega
  show swap x y * swap ⟨j.val, _⟩ z * swap x y = swap ⟨j.val, _⟩ z * swap x y * swap ⟨j.val, _⟩ z
  rw [hjy, swap_mul_swap_mul_swap (x := x) (y := y) (z := z) hxy hxz, swap_comm x y,
    swap_comm y z, swap_mul_swap_mul_swap (x := z) (y := y) (z := x) hyz.symm hxz.symm, swap_comm]

/-- Adjacent transpositions at distance at least two commute. -/
theorem finSwap_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    finSwap n i * finSwap n j = finSwap n j * finSwap n i := by
  have hd : Perm.Disjoint (finSwap n i) (finSwap n j) :=
    Perm.disjoint_swap_swap (by simp [Fin.ext_iff]; omega)
  exact hd.commute.eq

variable {K} {n}

/-- For `a = 0` and `b = 1` the algebra map from the Hecke algebra on `n` strands to the group
algebra of the permutations of `Fin n` that sends the generator `T i` to the transposition of
`i` and `i + 1`. -/
noncomputable def toPermAlgebra (a b : K) (ha : a = 0) (hb : b = 1) :
    HeckeAlgebraB K a b n →ₐ[K] MonoidAlgebra K (Perm (Fin n)) :=
  lift a b (fun i => MonoidAlgebra.of K (Perm (Fin n)) (finSwap n i))
    (fun i => by rw [← map_mul, finSwap_mul_self, ha, hb, zero_smul, zero_add, map_one, map_one])
    (fun i j h => by simp only [← map_mul, finSwap_braid n i j h])
    (fun i j h => by simp only [← map_mul, finSwap_comm n i j h])

/-- The map to the group algebra sends `T i` to the transposition of `i` and `i + 1`. -/
theorem toPermAlgebra_T (a b : K) (ha : a = 0) (hb : b = 1) (i : Fin (n - 1)) :
    toPermAlgebra a b ha hb (T a b i) = MonoidAlgebra.of K (Perm (Fin n)) (finSwap n i) :=
  lift_T a b _ _ _ _ i

/-- Every permutation of `Fin n` is a product of the transpositions of neighbours. -/
theorem closure_range_finSwap (n : ℕ) : Submonoid.closure (Set.range (finSwap n)) = ⊤ := by
  cases n with
  | zero =>
    apply top_unique
    intro σ _
    have : σ = 1 := Subsingleton.elim _ _
    rw [this]
    exact one_mem _
  | succ m =>
    rw [← Perm.mclosure_swap_castSucc_succ m]
    rfl

/-- The map from the Hecke algebra with `a = 0`, `b = 1` to the group algebra is surjective. -/
theorem toPermAlgebra_surjective (a b : K) (ha : a = 0) (hb : b = 1) :
    Function.Surjective (toPermAlgebra (n := n) a b ha hb) := by
  have hof : ∀ σ : Perm (Fin n),
      MonoidAlgebra.of K (Perm (Fin n)) σ ∈ (toPermAlgebra (n := n) a b ha hb).range := by
    intro σ
    have hσ : σ ∈ Submonoid.closure (Set.range (finSwap n)) := by
      rw [closure_range_finSwap]
      trivial
    induction hσ using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨T a b i, toPermAlgebra_T a b ha hb i⟩
    | one => rw [map_one]; exact one_mem _
    | mul σ τ _ _ hσ hτ => rw [map_mul]; exact mul_mem hσ hτ
  intro x
  show x ∈ (toPermAlgebra (n := n) a b ha hb).range
  induction x using MonoidAlgebra.induction_on with
  | of σ => exact hof σ
  | add y z hy hz => exact add_mem hy hz
  | smul r y hy => exact Subalgebra.smul_mem _ hy r

set_option backward.isDefEq.respectTransparency false in
/-- For `a = 0` and `b = 1` the Hecke algebra on `n` strands over a field is the group algebra of
the symmetric group on `n` points. -/
noncomputable def permAlgEquiv (a b : K) (ha : a = 0) (hb : b = 1) :
    HeckeAlgebraB K a b n ≃ₐ[K] MonoidAlgebra K (Perm (Fin n)) :=
  AlgEquiv.ofBijective (toPermAlgebra a b ha hb) (by
    have := free K a b n
    have := finite K a b n
    have hfin : Module.Finite K (MonoidAlgebra K (Perm (Fin n))) :=
      Module.Finite.of_basis (MonoidAlgebra.basis (Perm (Fin n)) K)
    have hrank : Module.finrank K (HeckeAlgebraB K a b n) =
        Module.finrank K (MonoidAlgebra K (Perm (Fin n))) := by
      rw [finrank_eq_factorial K a b n,
        Module.finrank_eq_card_basis (MonoidAlgebra.basis (Perm (Fin n)) K),
        Fintype.card_perm, Fintype.card_fin]
    have hsurj := toPermAlgebra_surjective (n := n) a b ha hb
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := (toPermAlgebra a b ha hb).toLinearMap)).mpr hsurj, hsurj⟩)

/-- The dimension of the centre is invariant under isomorphisms of algebras. -/
theorem finrank_center_eq_of_algEquiv {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A]
    [Algebra F B] (e : A ≃ₐ[F] B) :
    Module.finrank F (Subalgebra.center F A) = Module.finrank F (Subalgebra.center F B) := by
  have h : Subalgebra.toSubmodule (Subalgebra.center F B) =
      (Subalgebra.toSubmodule (Subalgebra.center F A)).map e.toLinearEquiv.toLinearMap := by
    ext y
    simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
    constructor
    · intro hy
      refine ⟨e.symm y, fun a => ?_, by simp⟩
      apply e.injective
      simp [hy (e a)]
    · rintro ⟨x, hx, rfl⟩ b
      have := congrArg e (hx (e.symm b))
      simpa using this
  show Module.finrank F (Subalgebra.toSubmodule (Subalgebra.center F A)) =
    Module.finrank F (Subalgebra.toSubmodule (Subalgebra.center F B))
  rw [h]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

/-- In characteristic zero the Hecke algebra with `a = 0`, `b = 1` is semisimple. -/
theorem isSemisimpleRing_of_zero_one [CharZero K] (a b : K) (ha : a = 0) (hb : b = 1) :
    IsSemisimpleRing (HeckeAlgebraB K a b n) := by
  have : NeZero (Nat.card (Perm (Fin n)) : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (permAlgEquiv (n := n) a b ha hb).symm.toRingEquiv.isSemisimpleRing

/-- The centre of the Hecke algebra on `n` strands with `a = 0`, `b = 1` over a field has
dimension the number of partitions of `n`. -/
theorem finrank_center_of_zero_one (a b : K) (ha : a = 0) (hb : b = 1) :
    Module.finrank K (Subalgebra.center K (HeckeAlgebraB K a b n)) =
      Nat.card (Nat.Partition n) := by
  rw [finrank_center_eq_of_algEquiv (permAlgEquiv (n := n) a b ha hb),
    MonoidAlgebra.finrank_center, Equiv.Perm.natCard_conjClasses, Fintype.card_fin]

end Perm

open scoped TensorProduct

section Map

variable {P : Type*} {K : Type*} [CommRing P] [CommRing K] (φ : P →+* K) (a b : P) (n : ℕ)

/-- The ring homomorphism between Hecke algebras induced by a ring homomorphism of the base
rings; it sends generators to generators. -/
noncomputable def mapRingHom : HeckeAlgebraB P a b n →+* HeckeAlgebraB K (φ a) (φ b) n :=
  letI : Algebra P (HeckeAlgebraB K (φ a) (φ b) n) := Algebra.compHom _ φ
  (lift a b (fun i => T (φ a) (φ b) i) (fun i => T_mul_self _ _ i)
    (fun _ _ h => T_braid _ _ _ _ h) (fun _ _ h => T_comm _ _ _ _ h) :
    HeckeAlgebraB P a b n →ₐ[P] HeckeAlgebraB K (φ a) (φ b) n).toRingHom

/-- The induced map sends a generator to the generator with the same index. -/
theorem mapRingHom_T (i : Fin (n - 1)) : mapRingHom φ a b n (T a b i) = T (φ a) (φ b) i := by
  let _ : Algebra P (HeckeAlgebraB K (φ a) (φ b) n) := Algebra.compHom _ φ
  exact lift_T ..

/-- The induced map is semilinear over the homomorphism of the base rings. -/
theorem mapRingHom_smul (r : P) (x : HeckeAlgebraB P a b n) :
    mapRingHom φ a b n (r • x) = φ r • mapRingHom φ a b n x := by
  let _ : Algebra P (HeckeAlgebraB K (φ a) (φ b) n) := Algebra.compHom _ φ
  exact map_smul (lift a b (fun i => T (φ a) (φ b) i) _ _ _ :
    HeckeAlgebraB P a b n →ₐ[P] HeckeAlgebraB K (φ a) (φ b) n) r x

end Map

section BaseChange

variable {P : Type*} {K : Type*} [CommRing P] [CommRing K] [Algebra P K] (a b : P) (n : ℕ)

/-- The comparison map from the Hecke algebra over an algebra `K` of the base ring `P` to the
base change of the Hecke algebra over `P`; it sends `T i` to `1 ⊗ T i`. -/
noncomputable def toBaseChange :
    HeckeAlgebraB K (algebraMap P K a) (algebraMap P K b) n →ₐ[K] K ⊗[P] HeckeAlgebraB P a b n :=
  lift _ _ (fun i => (1 : K) ⊗ₜ[P] T a b i)
    (fun i => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        HeckeAlgebraB P a b n →ₐ[P] K ⊗[P] HeckeAlgebraB P a b n) (T_mul_self a b i)
      rw [map_mul] at this
      simpa [map_add, map_smul, algebraMap_smul, Algebra.TensorProduct.one_def,
        ← IsScalarTower.algebraMap_apply] using this)
    (fun i j h => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        HeckeAlgebraB P a b n →ₐ[P] K ⊗[P] HeckeAlgebraB P a b n) (T_braid a b i j h)
      simp only [map_mul] at this
      simpa using this)
    (fun i j h => by
      have := congrArg (Algebra.TensorProduct.includeRight :
        HeckeAlgebraB P a b n →ₐ[P] K ⊗[P] HeckeAlgebraB P a b n) (T_comm a b i j h)
      simp only [map_mul] at this
      simpa using this)

/-- The comparison map sends a generator `T i` to `1 ⊗ T i`. -/
theorem toBaseChange_T (i : Fin (n - 1)) :
    toBaseChange (K := K) a b n (T (algebraMap P K a) (algebraMap P K b) i) =
      (1 : K) ⊗ₜ[P] T a b i :=
  lift_T ..

/-- The map from the base change of the Hecke algebra over `P` to the Hecke algebra over a
`P`-algebra `K`, sending `k ⊗ T i` to `k • T i`. -/
noncomputable def ofBaseChange :
    K ⊗[P] HeckeAlgebraB P a b n →ₐ[K] HeckeAlgebraB K (algebraMap P K a) (algebraMap P K b) n :=
  letI : Algebra P (HeckeAlgebraB K (algebraMap P K a) (algebraMap P K b) n) :=
    Algebra.compHom _ (algebraMap P K)
  haveI : IsScalarTower P K (HeckeAlgebraB K (algebraMap P K a) (algebraMap P K b) n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId K _)
    (lift a b (fun i => T (algebraMap P K a) (algebraMap P K b) i) (fun i => T_mul_self _ _ i)
      (fun _ _ h => T_braid _ _ _ _ h) (fun _ _ h => T_comm _ _ _ _ h))
    (fun x _ => Algebra.commute_algebraMap_left x _)

/-- The value of the map from the base change on a pure tensor. -/
theorem ofBaseChange_tmul (k : K) (x : HeckeAlgebraB P a b n) :
    ofBaseChange a b n (k ⊗ₜ[P] x) = k • mapRingHom (algebraMap P K) a b n x := by
  rw [Algebra.smul_def]
  rfl

/-- The comparison map after the map from the base change is the identity. -/
theorem toBaseChange_comp_ofBaseChange :
    (toBaseChange (K := K) a b n).comp (ofBaseChange a b n) = AlgHom.id K _ := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro k
    simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      ofBaseChange_tmul, map_one, map_smul, AlgHom.coe_id, id_eq]
    show k • ((1 : K) ⊗ₜ[P] (1 : HeckeAlgebraB P a b n)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · apply algHom_ext a b
    intro i
    simp [ofBaseChange_tmul, mapRingHom_T, toBaseChange_T]

/-- The map from the base change after the comparison map is the identity. -/
theorem ofBaseChange_comp_toBaseChange :
    (ofBaseChange (K := K) a b n).comp (toBaseChange a b n) = AlgHom.id K _ := by
  apply algHom_ext
  intro i
  simp [ofBaseChange_tmul, mapRingHom_T, toBaseChange_T]

/-- The Hecke algebra over a `P`-algebra `K` is the base change of the Hecke algebra over
`P`. -/
noncomputable def baseChangeEquiv :
    K ⊗[P] HeckeAlgebraB P a b n ≃ₐ[K] HeckeAlgebraB K (algebraMap P K a) (algebraMap P K b) n :=
  AlgEquiv.ofAlgHom (ofBaseChange a b n) (toBaseChange a b n)
    (ofBaseChange_comp_toBaseChange a b n) (toBaseChange_comp_ofBaseChange a b n)

end BaseChange

section Basis

variable {P : Type*} {K : Type*} [CommRing P] [CommRing K] (φ : P →+* K) (a b : P) (n : ℕ)

/-- The image of a basis of the Hecke algebra over `P` under the map induced by a ring
homomorphism `φ : P →+* K` is a basis of the Hecke algebra over `K` with the image parameters. -/
theorem exists_basis_mapRingHom {ι : Type*} (e : Module.Basis ι P (HeckeAlgebraB P a b n)) :
    ∃ e' : Module.Basis ι K (HeckeAlgebraB K (φ a) (φ b) n),
      ∀ i, e' i = mapRingHom φ a b n (e i) := by
  let _ : Algebra P K := φ.toAlgebra
  refine ⟨(Algebra.TensorProduct.basis K e).map (baseChangeEquiv (K := K) a b n).toLinearEquiv,
    fun i => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  show ofBaseChange a b n ((1 : K) ⊗ₜ[P] e i) = _
  rw [ofBaseChange_tmul, one_smul]
  rfl

end Basis

section Rescale

variable {K : Type*} [CommRing K] (n : ℕ)

/-- Equal parameters give the same Hecke algebra. -/
noncomputable def congrParam {a a' b b' : K} (ha : a = a') (hb : b = b') :
    HeckeAlgebraB K a b n ≃ₐ[K] HeckeAlgebraB K a' b' n := by
  subst ha hb
  exact AlgEquiv.refl

/-- The algebra map of the rescaling of the generators: `T i` goes to `c⁻¹ • T i`, from parameters
`a`, `b` to parameters `c * a`, `c ^ 2 * b`. -/
noncomputable def rescaleHom (c : Kˣ) (a b : K) :
    HeckeAlgebraB K a b n →ₐ[K] HeckeAlgebraB K ((c : K) * a) ((c : K) ^ 2 * b) n :=
  lift a b (fun i => ((c⁻¹ : Kˣ) : K) • T ((c : K) * a) ((c : K) ^ 2 * b) i)
    (fun i => by
      rw [smul_mul_smul_comm, T_mul_self, smul_add, smul_smul, smul_smul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      have hc : ((c⁻¹ : Kˣ) : K) * (c : K) = 1 := Units.inv_mul c
      congr 2
      · calc ((c⁻¹ : Kˣ) : K) * ((c⁻¹ : Kˣ) : K) * ((c : K) * a)
            = ((c⁻¹ : Kˣ) : K) * (c : K) * (a * ((c⁻¹ : Kˣ) : K)) := by ring
          _ = a * ((c⁻¹ : Kˣ) : K) := by rw [hc, one_mul]
      · calc ((c⁻¹ : Kˣ) : K) * ((c⁻¹ : Kˣ) : K) * ((c : K) ^ 2 * b)
            = (((c⁻¹ : Kˣ) : K) * (c : K)) ^ 2 * b := by ring
          _ = b := by rw [hc, one_pow, one_mul])
    (fun i j h => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [T_braid _ _ i j h])
    (fun i j h => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [T_comm _ _ i j h])

/-- The value of the rescaling map on a generator. -/
theorem rescaleHom_T (c : Kˣ) (a b : K) (i : Fin (n - 1)) :
    rescaleHom n c a b (T a b i) = ((c⁻¹ : Kˣ) : K) • T ((c : K) * a) ((c : K) ^ 2 * b) i :=
  lift_T ..

/-- The algebra map inverse to the rescaling of the generators: `T i` goes to `c • T i`. -/
noncomputable def rescaleInvHom (c : Kˣ) (a b : K) :
    HeckeAlgebraB K ((c : K) * a) ((c : K) ^ 2 * b) n →ₐ[K] HeckeAlgebraB K a b n :=
  lift _ _ (fun i => (c : K) • T a b i)
    (fun i => by
      rw [smul_mul_smul_comm, T_mul_self, smul_add, smul_smul, smul_smul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 2
      · ring
      · ring)
    (fun i j h => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [T_braid _ _ i j h])
    (fun i j h => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [T_comm _ _ i j h])

/-- The value of the inverse rescaling map on a generator. -/
theorem rescaleInvHom_T (c : Kˣ) (a b : K) (i : Fin (n - 1)) :
    rescaleInvHom n c a b (T ((c : K) * a) ((c : K) ^ 2 * b) i) = (c : K) • T a b i :=
  lift_T ..

/-- Rescaling the generators by a unit `c` identifies the Hecke algebra with parameters `a`, `b`
with the one with parameters `c * a`, `c ^ 2 * b`. -/
noncomputable def rescale (c : Kˣ) (a b : K) :
    HeckeAlgebraB K a b n ≃ₐ[K] HeckeAlgebraB K ((c : K) * a) ((c : K) ^ 2 * b) n :=
  AlgEquiv.ofAlgHom (rescaleHom n c a b) (rescaleInvHom n c a b)
    (algHom_ext _ _ fun i => by
      simp only [AlgHom.coe_comp, Function.comp_apply, rescaleInvHom_T, map_smul, rescaleHom_T,
        smul_smul, Units.mul_inv, one_smul, AlgHom.coe_id, id_eq])
    (algHom_ext _ _ fun i => by
      simp only [AlgHom.coe_comp, Function.comp_apply, rescaleInvHom_T, map_smul, rescaleHom_T,
        smul_smul, Units.inv_mul, one_smul, AlgHom.coe_id, id_eq])

/-- Over a field, for `A ≠ 0`, the Hecke algebra with the quadratic relation
`T ^ 2 = (A - A⁻³) T + A⁻²` is the Hecke algebra with the relation `T ^ 2 = (q - 1) T + q` at
`q = A ^ 4`. -/
noncomputable def kauffmanEquiv {F : Type*} [Field F] (A : F) (hA : A ≠ 0) :
    HeckeAlgebraB F (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n ≃ₐ[F] HeckeAlgebraB F (A ^ 4 - 1) (A ^ 4) n :=
  (rescale n (Units.mk0 A hA ^ 3) (A - A⁻¹ ^ 3) (A⁻¹ ^ 2)).trans
    (congrParam n (by
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
      field_simp) (by
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
      field_simp))

end Rescale

open Polynomial

section Generic

variable (K : Type u) [Field K] [CharZero K] (n : ℕ)

/-- **Generic semisimplicity in a one-parameter family.** Let the parameters `a`, `b` of the
Hecke algebra be polynomials in one variable that take the values `0`, `1` at a point `q₀`.
Then there is a polynomial `f₀` with `f₀ q₀ ≠ 0` such that for every `q` with `f₀ q ≠ 0` the
Hecke algebra with parameters `a q`, `b q` is semisimple and its centre has dimension the number
of partitions of `n`. -/
theorem exists_forall_isSemisimpleRing_and_finrank_center_of_family (a b : K[X]) (q₀ : K)
    (ha : a.eval q₀ = 0) (hb : b.eval q₀ = 1) :
    ∃ f₀ : K[X], f₀.eval q₀ ≠ 0 ∧ ∀ q : K, f₀.eval q ≠ 0 →
      IsSemisimpleRing (HeckeAlgebraB K (a.eval q) (b.eval q) n) ∧
        Module.finrank K (Subalgebra.center K (HeckeAlgebraB K (a.eval q) (b.eval q) n)) =
          Nat.card (Nat.Partition n) := by
  classical
  have hfree := free K[X] a b n
  have hfin := finite K[X] a b n
  let ι := Module.Free.ChooseBasisIndex K[X] (HeckeAlgebraB K[X] a b n)
  let c : Module.Basis ι K[X] (HeckeAlgebraB K[X] a b n) := Module.Free.chooseBasis _ _
  have hfib : ∀ q : K, ∃ e : Module.Basis ι K
      (HeckeAlgebraB K ((aeval q : K[X] →ₐ[K] K) a) ((aeval q : K[X] →ₐ[K] K) b) n),
      RegularTrace.IsFibre c ((aeval q : K[X] →ₐ[K] K) : K[X] →+* K)
        (mapRingHom ((aeval q : K[X] →ₐ[K] K) : K[X] →+* K) a b n) e := by
    intro q
    obtain ⟨e, he⟩ := exists_basis_mapRingHom ((aeval q : K[X] →ₐ[K] K) : K[X] →+* K) a b n c
    exact ⟨e, ⟨fun r x => mapRingHom_smul _ _ _ _ r x, fun i => (he i).symm⟩⟩
  obtain ⟨e₀, h₀⟩ := hfib q₀
  have hss : IsSemisimpleRing
      (HeckeAlgebraB K ((aeval q₀ : K[X] →ₐ[K] K) a) ((aeval q₀ : K[X] →ₐ[K] K) b) n) :=
    isSemisimpleRing_of_zero_one _ _ (by simpa [coe_aeval_eq_eval] using ha)
      (by simpa [coe_aeval_eq_eval] using hb)
  obtain ⟨f₀, hf₀, hf⟩ := RegularTrace.exists_forall_isSemisimpleRing_and_finrank_center
    c (aeval q₀) _ e₀ h₀
  refine ⟨f₀, by simpa [coe_aeval_eq_eval] using hf₀, fun q hq => ?_⟩
  obtain ⟨e, he⟩ := hfib q
  obtain ⟨h1, h2⟩ := hf (aeval q) (by simpa [coe_aeval_eq_eval] using hq) _ _ e he
  have E : HeckeAlgebraB K (a.eval q) (b.eval q) n ≃ₐ[K]
      HeckeAlgebraB K ((aeval q : K[X] →ₐ[K] K) a) ((aeval q : K[X] →ₐ[K] K) b) n :=
    congrParam n (by simp [coe_aeval_eq_eval]) (by simp [coe_aeval_eq_eval])
  refine ⟨E.symm.toRingEquiv.isSemisimpleRing, ?_⟩
  rw [finrank_center_eq_of_algEquiv E, h2,
    finrank_center_of_zero_one _ _ (by simpa [coe_aeval_eq_eval] using ha)
      (by simpa [coe_aeval_eq_eval] using hb)]

/-- There is a polynomial `f₀` with `f₀ 1 ≠ 0` such that for every `q` with `f₀ q ≠ 0` the Hecke
algebra with the relation `T ^ 2 = (q - 1) T + q` is semisimple and its centre has dimension the
number of partitions of `n`. -/
theorem exists_forall_isSemisimpleRing_and_finrank_center :
    ∃ f₀ : K[X], f₀.eval 1 ≠ 0 ∧ ∀ q : K, f₀.eval q ≠ 0 →
      IsSemisimpleRing (HeckeAlgebraB K (q - 1) q n) ∧
        Module.finrank K (Subalgebra.center K (HeckeAlgebraB K (q - 1) q n)) =
          Nat.card (Nat.Partition n) := by
  obtain ⟨f₀, hf₀, hf⟩ := exists_forall_isSemisimpleRing_and_finrank_center_of_family K n
    (X - 1) X 1 (by simp) (by simp)
  refine ⟨f₀, hf₀, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hf q hq
  have E : HeckeAlgebraB K (q - 1) q n ≃ₐ[K]
      HeckeAlgebraB K ((X - 1 : K[X]).eval q) ((X : K[X]).eval q) n :=
    congrParam n (by simp) (by simp)
  exact ⟨E.symm.toRingEquiv.isSemisimpleRing, by rw [finrank_center_eq_of_algEquiv E, h2]⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Generic semisimplicity and classification of the simple modules of the Hecke algebra.**
Over an algebraically closed field of characteristic zero there is a nonzero polynomial `f` such
that for every `A` with `f A ≠ 0` the Hecke algebra on `n` strands with the relation
`T ^ 2 = (A - A⁻³) T + A⁻²` is semisimple and has a family of simple modules indexed by the
partitions of `n` that are pairwise non-isomorphic and exhaust the simple modules up to
isomorphism. -/
theorem generic_semisimple_classification [IsAlgClosed K] :
    ∃ f : K[X], f ≠ 0 ∧ ∀ A : K, f.eval A ≠ 0 →
      IsSemisimpleRing (HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n) ∧
      ∃ V : Nat.Partition n → ModuleCat.{u} (HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n),
        (∀ i, IsSimpleModule (HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n) (V i)) ∧
        (∀ i j, Nonempty (V i ≃ₗ[HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n] V j) → i = j) ∧
        ∀ (M : Type v) [AddCommGroup M] [Module (HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n) M],
          IsSimpleModule (HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n) M →
            ∃ i, Nonempty (M ≃ₗ[HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n] V i) := by
  obtain ⟨f₀, hf₀, hf⟩ := exists_forall_isSemisimpleRing_and_finrank_center K n
  refine ⟨X * f₀.comp (X ^ 4), fun h => ?_, fun A hA => ?_⟩
  · have h1 := congrArg (eval 1) h
    simp only [eval_mul, eval_X, eval_comp, eval_pow, one_pow, one_mul, eval_zero] at h1
    exact hf₀ h1
  · simp only [eval_mul, eval_X, eval_comp, eval_pow, mul_ne_zero_iff] at hA
    obtain ⟨h1, h2⟩ := hf (A ^ 4) hA.2
    have hss : IsSemisimpleRing (HeckeAlgebraB K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n) :=
      (kauffmanEquiv n A hA.1).symm.toRingEquiv.isSemisimpleRing
    have hfin := finite K (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n
    refine ⟨hss, SimpleCount.exists_simple_family K _ ?_⟩
    rw [finrank_center_eq_of_algEquiv (kauffmanEquiv n A hA.1), h2, Nat.card_eq_fintype_card]

end Generic

end HeckeAlgebraB
