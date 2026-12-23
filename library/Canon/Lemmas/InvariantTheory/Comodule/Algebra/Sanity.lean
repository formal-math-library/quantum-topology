import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for comodule algebras

Every bialgebra `H` is a comodule algebra over itself, and so is `A ⊗ H` for every algebra `A`.
Over the monoid algebra `ℚ[ℕ]` of the multiplicative monoid of natural numbers the trivial
coaction of a matrix algebra is an algebra coaction; `r ↦ r ⊗ [0]` is multiplicative but not
unital, and a coaction on `ℚ × ℚ` giving `(1, 0)` the degree `2` is unital but not multiplicative.
Over the monoid algebra of any monoid the comodule algebras are the algebras graded by it.
Invariants are closed under products, modules over `A` and over `H` have a tensor product over `A`,
points of `H` act by algebra maps, and for cocommutative `H` the notion is the left one of
`Bialgebra.ComoduleAlgebra` with the factors exchanged.
-/

namespace RightComodule.AlgebraCoactionSanity

open Coalgebra HopfAlgebra TensorProduct WithConv Polynomial

/-- Over a field and for a Hopf algebra, as in the source: a comodule algebra is an algebra with a
comodule structure whose coaction is a map of algebras. -/
theorem isAlgebraCoaction_iff_exists_algHom {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring B] [Algebra k B] (P : RightComodule k H B) :
    P.IsAlgebraCoaction ↔ ∃ ρ : B →ₐ[k] B ⊗[k] H, ∀ b, ρ b = P.coact b :=
  ⟨fun h => ⟨AlgHom.ofLinearMap P.coact h.coact_one h.coact_mul, fun _ => rfl⟩,
    fun ⟨ρ, h⟩ => ⟨by rw [← h, map_one], fun a b => by rw [← h, map_mul, h, h]⟩⟩

/-- The polynomials are a comodule algebra over the algebra of the additive monoid `ℕ`: the
coaction of a monomial is its degree. -/
theorem exists_isAlgebraCoaction_polynomial :
    ∃ P : RightComodule ℚ (MonoidAlgebra ℚ (Multiplicative ℕ)) ℚ[X], P.IsAlgebraCoaction ∧
      ∀ n : ℕ, P.coact (X ^ n) =
        (X ^ n : ℚ[X]) ⊗ₜ MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd n) := by
  let ρ : ℚ[X] →ₐ[ℚ] ℚ[X] ⊗[ℚ] MonoidAlgebra ℚ (Multiplicative ℕ) :=
    aeval (X ⊗ₜ MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1))
  have hρ (n : ℕ) : ρ (X ^ n) =
      (X ^ n : ℚ[X]) ⊗ₜ MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd n) := by
    rw [map_pow, aeval_X, Algebra.TensorProduct.tmul_pow, ← map_pow, ← ofAdd_nsmul, smul_eq_mul,
      mul_one]
  refine ⟨ofAlgHom ρ (Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_)
    (Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_), isAlgebraCoaction_ofAlgHom _ _, hρ⟩
  · simp [Polynomial.monomial_one_right_eq_X_pow, hρ]
  · simp [Polynomial.monomial_one_right_eq_X_pow, hρ]

/-- A comodule algebra `B` acts on the tensor product of a module over `B` and one over `H`. -/
theorem exists_tensor_action {k H B M V : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring B]
    [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    {P : RightComodule k H B} (hP : P.IsAlgebraCoaction) (f : B →ₐ[k] Module.End k M)
    (g : H →ₐ[k] Module.End k V) :
    ∃ F : B →ₐ[k] Module.End k (M ⊗[k] V), ∀ b, F b =
      TensorProduct.homTensorHomMap (RingHom.id k) M V M V
        (TensorProduct.map f.toLinearMap g.toLinearMap (P.coact b)) := by
  refine ⟨(Module.endTensorEndAlgHom (R := k) (A := k)).comp ((Algebra.TensorProduct.map f g).comp
    (AlgHom.ofLinearMap P.coact hP.coact_one hP.coact_mul)), fun b => ?_⟩
  rfl

/-- The regular coaction of a bialgebra is an algebra coaction. -/
theorem isAlgebraCoaction_of_coact_eq_comul {k H : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] (P : RightComodule k H H) (h : P.coact = comul) : P.IsAlgebraCoaction :=
  ⟨by rw [h, Bialgebra.comul_one], fun a b => by simp only [h, Bialgebra.comul_mul]⟩

/-- Every bialgebra is a comodule algebra over itself. -/
theorem exists_isAlgebraCoaction_self (k H : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] : ∃ P : RightComodule k H H, P.coact = comul ∧ P.IsAlgebraCoaction :=
  ⟨RightComodule.self k H, rfl, isAlgebraCoaction_of_coact_eq_comul _ rfl⟩

/-- For every algebra `A` the comultiplication of `H` makes `A ⊗ H` a comodule algebra, the smash
product for the trivial action of `H` on `A`. -/
theorem exists_isAlgebraCoaction_tensor (k H A : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] [Semiring A] [Algebra k A] :
    ∃ P : RightComodule k H (A ⊗[k] H), P.IsAlgebraCoaction ∧
      ∀ a c, P.coact (a ⊗ₜ c) = (TensorProduct.assoc k A H H).symm (a ⊗ₜ comul c) := by
  let ρ : A ⊗[k] H →ₐ[k] (A ⊗[k] H) ⊗[k] H :=
    (Algebra.TensorProduct.assoc k k k A H H).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k H))
  have hρ (a : A) (c : H) : ρ (a ⊗ₜ c) = (TensorProduct.assoc k A H H).symm (a ⊗ₜ comul c) := rfl
  refine ⟨⟨ρ.toLinearMap, ?_, ?_⟩, ⟨map_one ρ, map_mul ρ⟩, hρ⟩
  · refine TensorProduct.ext' fun a c => ?_
    let F := (TensorProduct.mk k A H a).rTensor (H ⊗[k] H)
    have h₁ (t : H ⊗[k] H) : TensorProduct.assoc k (A ⊗[k] H) H H
        (ρ.toLinearMap.rTensor H ((TensorProduct.assoc k A H H).symm (a ⊗ₜ t))) =
          F (TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y =>
        simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, hρ]
        induction comul (R := k) x using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [tmul_add, add_tmul, map_add, hu, hv]
        | tmul u v => simp [F]
    have h₂ (t : H ⊗[k] H) : (comul (R := k) (A := H)).lTensor (A ⊗[k] H)
        ((TensorProduct.assoc k A H H).symm (a ⊗ₜ t)) =
          F ((comul (R := k) (A := H)).lTensor H t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y => simp [F]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, hρ, h₁, h₂]
    exact congrArg F (Coalgebra.coassoc_apply c)
  · refine TensorProduct.ext' fun a c => ?_
    have h (t : H ⊗[k] H) : TensorProduct.rid k (A ⊗[k] H)
        ((counit (R := k) (A := H)).lTensor (A ⊗[k] H)
          ((TensorProduct.assoc k A H H).symm (a ⊗ₜ t))) =
        a ⊗ₜ TensorProduct.rid k H ((counit (R := k) (A := H)).lTensor H t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y => simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, hρ, h]
    simp

/-- The trivial coaction of a matrix algebra, which is not commutative, is an algebra
coaction. -/
theorem isAlgebraCoaction_matrix
    (P : RightComodule ℚ (MonoidAlgebra ℚ ℕ) (Matrix (Fin 2) (Fin 2) ℚ))
    (h : ∀ a, P.coact a = a ⊗ₜ 1) : P.IsAlgebraCoaction :=
  ⟨by simp [h, Algebra.TensorProduct.one_def], fun a b => by simp [h]⟩

/-- A coaction `r ↦ r ⊗ g` by a group-like `g` that is not `1`: the idempotent `[0]` gives a
multiplicative coaction on `ℚ` that is not unital, so no algebra coaction. -/
theorem not_isAlgebraCoaction_zero (P : RightComodule ℚ (MonoidAlgebra ℚ ℕ) ℚ)
    (h : ∀ r, P.coact r = r ⊗ₜ MonoidAlgebra.of ℚ ℕ 0) : ¬ P.IsAlgebraCoaction := fun hP => by
  have h1 := congrArg (TensorProduct.lid ℚ _) hP.coact_one
  rw [h, Algebra.TensorProduct.one_def] at h1
  simp only [TensorProduct.lid_tmul, one_smul, MonoidAlgebra.of_apply,
    MonoidAlgebra.one_def] at h1
  exact zero_ne_one (MonoidAlgebra.single_left_injective one_ne_zero h1)

/-- The coaction `a ↦ a ⊗ [0]` of the matrices is multiplicative but not unital, so no algebra
coaction: the unit law is asked of algebras that are not commutative too. -/
theorem not_isAlgebraCoaction_zero_matrix
    (P : RightComodule ℚ (MonoidAlgebra ℚ ℕ) (Matrix (Fin 2) (Fin 2) ℚ))
    (h : ∀ a, P.coact a = a ⊗ₜ MonoidAlgebra.of ℚ ℕ 0) : ¬ P.IsAlgebraCoaction := fun hP => by
  have h1 := hP.coact_one
  rw [h, Algebra.TensorProduct.one_def] at h1
  have h2 := congrArg (TensorProduct.lid ℚ (MonoidAlgebra ℚ ℕ))
    (congrArg ((Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)).rTensor _) h1)
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Matrix.entryLinearMap_apply,
    Matrix.one_apply_eq, one_smul, MonoidAlgebra.of_apply, MonoidAlgebra.one_def] at h2
  exact zero_ne_one (MonoidAlgebra.single_left_injective one_ne_zero h2)

/-- The coaction on `ℚ` by the group-like `[0]`. -/
noncomputable def zeroCoaction : RightComodule ℚ (MonoidAlgebra ℚ ℕ) ℚ where
  coact := (TensorProduct.mk ℚ ℚ _).flip (MonoidAlgebra.of ℚ ℕ 0)
  coassoc := LinearMap.ext_ring (by simp)
  coact_counit := LinearMap.ext_ring (by simp)

/-- So some coaction on an algebra is not an algebra coaction. -/
theorem exists_not_isAlgebraCoaction :
    ∃ P : RightComodule ℚ (MonoidAlgebra ℚ ℕ) ℚ, ¬ P.IsAlgebraCoaction :=
  ⟨zeroCoaction, not_isAlgebraCoaction_zero _ fun _ => rfl⟩

/-- Giving `(1, 0)` the degree `2` and `(1, 1)` the degree `1` is a unital coaction on
`ℚ × ℚ` that is not an algebra coaction, as `(1, 0)` is idempotent. -/
theorem not_isAlgebraCoaction_twist (P : RightComodule ℚ (MonoidAlgebra ℚ ℕ) (ℚ × ℚ))
    (h : ∀ x, P.coact x = (x.1 - x.2, 0) ⊗ₜ MonoidAlgebra.of ℚ ℕ 2 +
      (x.2, x.2) ⊗ₜ MonoidAlgebra.of ℚ ℕ 1) : ¬ P.IsAlgebraCoaction := fun hP => by
  let ev : MonoidAlgebra ℚ ℕ →ₐ[ℚ] ℚ :=
    MonoidAlgebra.lift ℚ ℚ ℕ (Nat.castRingHom ℚ).toMonoidHom
  have h1 := congrArg (fun t => TensorProduct.rid ℚ (ℚ × ℚ) (ev.toLinearMap.lTensor _ t))
    (hP.coact_mul (1, 0) (1, 0))
  simp [h, ev, MonoidAlgebra.of_apply, Prod.mk_zero_zero, MonoidAlgebra.single_mul_single] at h1

section Graded

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Monoid M]

/-- The elements of degree `m` for a coaction of the monoid algebra of `M`. -/
noncomputable def part (P : RightComodule k (MonoidAlgebra k M) A) (m : M) : Submodule k A :=
  LinearMap.eqLocus P.coact ((TensorProduct.mk k A _).flip (MonoidAlgebra.of k M m))

/-- For a coaction of a monoid algebra every element is a sum of elements with a degree. -/
theorem mem_iSup_part (P : RightComodule k (MonoidAlgebra k M) A) (a : A) :
    a ∈ ⨆ m, part P m := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : M →₀ A, P.coact a = f.sum fun m x => x ⊗ₜ MonoidAlgebra.of k M m := by
    induction P.coact a using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f + g, (Finsupp.sum_add_index' (by simp) fun _ _ _ => add_tmul _ _ _).symm⟩
    | tmul x y =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add u v hu hv =>
        obtain ⟨f, hf⟩ := hu
        obtain ⟨g, hg⟩ := hv
        exact ⟨f + g, by rw [tmul_add, hf, hg,
          Finsupp.sum_add_index' (by simp) fun _ _ _ => add_tmul _ _ _]⟩
      | single m c => exact ⟨.single m (c • x), by
          simp [smul_tmul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]⟩
  have hpart (n : M) : f n ∈ part P n := by
    let L : (A ⊗[k] MonoidAlgebra k M) ⊗[k] MonoidAlgebra k M →ₗ[k] A ⊗[k] MonoidAlgebra k M :=
      (TensorProduct.rid k _).toLinearMap ∘ₗ
        (Finsupp.lapply n ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap).lTensor _
    have h := congrArg (fun t => L ((TensorProduct.assoc k A _ _).symm t))
      (LinearMap.congr_fun P.coassoc a)
    by_cases hn : f n = 0
    · exact hn ▸ zero_mem _
    · change P.coact (f n) = f n ⊗ₜ MonoidAlgebra.of k M n
      simpa [hf, Finsupp.sum, L, MonoidAlgebra.of_apply, Finsupp.single_apply, hn] using h
  have hsum : a = f.sum fun _ x => x := by
    have h := LinearMap.congr_fun P.coact_counit a
    simpa [hf, Finsupp.sum, MonoidAlgebra.of_apply, eq_comm] using h
  rw [hsum]
  exact sum_mem fun m _ => Submodule.mem_iSup_of_mem m (hpart m)

/-- **Comodule algebras of a monoid algebra are graded algebras**: the coaction is an algebra
coaction when `1` has degree `1` and degrees multiply, in this order. -/
theorem isAlgebraCoaction_iff_graded (P : RightComodule k (MonoidAlgebra k M) A) :
    P.IsAlgebraCoaction ↔ 1 ∈ part P 1 ∧
      ∀ m n, ∀ a ∈ part P m, ∀ b ∈ part P n, a * b ∈ part P (m * n) := by
  have hmem {m : M} {a : A} : a ∈ part P m ↔ P.coact a = a ⊗ₜ MonoidAlgebra.of k M m := Iff.rfl
  refine ⟨fun hP => ⟨hmem.2 ?_, fun m n a ha b hb => hmem.2 ?_⟩, fun ⟨h1, hmul⟩ => ⟨?_, ?_⟩⟩
  · rw [hP.coact_one, map_one]; rfl
  · rw [hP.coact_mul, hmem.1 ha, hmem.1 hb, map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  · rw [hmem.1 h1, map_one]; rfl
  · intro a b
    induction mem_iSup_part P a using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
    | mem m a ha =>
      induction mem_iSup_part P b using Submodule.iSup_induction' with
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
      | mem n b hb =>
        rw [hmem.1 (hmul m n a ha b hb), hmem.1 ha, hmem.1 hb, map_mul,
          Algebra.TensorProduct.tmul_mul_tmul]

end Graded

/-- The group algebra of the permutations of three letters, which do not commute, is a comodule
algebra over itself: it is graded by the permutations. -/
theorem exists_isAlgebraCoaction_perm :
    ∃ P : RightComodule ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))), P.coact = comul ∧ P.IsAlgebraCoaction :=
  exists_isAlgebraCoaction_self ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))

/-- The invariants are closed under products. -/
theorem mul_mem_invariants {k H A : Type*} [CommRing k] [Semiring H] [Bialgebra k H] [Ring A]
    [Algebra k A] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) {a b : A}
    (ha : a ∈ P.invariants) (hb : b ∈ P.invariants) : a * b ∈ P.invariants := by
  have ha' : P.coact a = a ⊗ₜ 1 := ha
  have hb' : P.coact b = b ⊗ₜ 1 := hb
  show P.coact (a * b) = (a * b) ⊗ₜ 1
  rw [hP.coact_mul, ha', hb', Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- A point of `H` acts by a unital multiplicative map. -/
theorem point_action_mul {k H A : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
    [Semiring A] [Algebra k A] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
    (t : H →ₐ[k] k) (a b : A) :
    TensorProduct.rid k A (t.toLinearMap.lTensor A (P.coact (a * b))) =
      TensorProduct.rid k A (t.toLinearMap.lTensor A (P.coact a)) *
        TensorProduct.rid k A (t.toLinearMap.lTensor A (P.coact b)) := by
  have key : ∀ x, TensorProduct.rid k A (t.toLinearMap.lTensor A x) =
      (Algebra.TensorProduct.rid k k A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k A) t) x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [key, hP.coact_mul, map_mul]

/-- For a module `M` over a comodule algebra and a module `V` over `H` the coaction makes `M ⊗ V`
a module over the comodule algebra. -/
theorem exists_algHom_end_tensor {k H A M V : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] [Semiring A] [Algebra k A] [AddCommMonoid M] [Module k M] [AddCommMonoid V]
    [Module k V] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
    (α : A →ₐ[k] Module.End k M) (β : H →ₐ[k] Module.End k V) :
    ∃ φ : A →ₐ[k] Module.End k (M ⊗[k] V), ∀ a, φ a =
      TensorProduct.homTensorHomMap (.id k) M V M V
        (TensorProduct.map α.toLinearMap β.toLinearMap (P.coact a)) :=
  ⟨Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map α β).comp
    (AlgHom.ofLinearMap P.coact hP.coact_one hP.coact_mul)), fun _ => rfl⟩

/-- An involution `σ` of `H` that reverses the coproduct turns right comodule algebras into left
ones. -/
theorem isAlgebraCoaction_iff_of_reverses {k H A : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] [Semiring A] [Algebra k A] (P : RightComodule k H A) (σ : H →ₐ[k] H)
    (hσ : ∀ h, comul (R := k) (σ h) = TensorProduct.map σ.toLinearMap σ.toLinearMap
      (TensorProduct.comm k H H (comul h)))
    (hε : ∀ h, counit (R := k) (σ h) = counit h) (hinv : ∀ h, σ (σ h) = h) :
    P.IsAlgebraCoaction ↔ ∃ C : Bialgebra.ComoduleAlgebra k H A,
      ∀ a, C.coact a = σ.toLinearMap.rTensor A (TensorProduct.comm k A H (P.coact a)) := by
  constructor
  · intro hP
    let ρ : A →ₐ[k] H ⊗[k] A := (Algebra.TensorProduct.map σ (AlgHom.id k A)).comp
      ((Algebra.TensorProduct.comm k A H).toAlgHom.comp
        (AlgHom.ofLinearMap P.coact hP.coact_one hP.coact_mul))
    have hρ : ∀ a, ρ a = σ.toLinearMap.rTensor A (TensorProduct.comm k A H (P.coact a)) :=
      fun a => rfl
    refine ⟨⟨ρ, ?_, ?_⟩, hρ⟩
    · refine LinearMap.ext fun a => ?_
      have h := LinearMap.congr_fun P.coassoc a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply] at h ⊢
      let Θ : A ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] (H ⊗[k] A) :=
        (TensorProduct.assoc k H H A).toLinearMap ∘ₗ
          (TensorProduct.map σ.toLinearMap σ.toLinearMap ∘ₗ
            (TensorProduct.comm k H H).toLinearMap).rTensor A ∘ₗ
              (TensorProduct.comm k A (H ⊗[k] H)).toLinearMap
      have e₁ : ∀ x : A ⊗[k] H, ρ.toLinearMap.lTensor H (σ.toLinearMap.rTensor A
          (TensorProduct.comm k A H x)) =
            Θ (TensorProduct.assoc k A H H (P.coact.rTensor H x)) := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul b c =>
          show σ c ⊗ₜ[k] ρ b = _
          rw [LinearMap.rTensor_tmul, hρ]
          induction P.coact b using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, tmul_add, add_tmul, hu, hv]
          | tmul u d => simp [Θ]
      rw [hρ, e₁, h]
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c =>
        simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          AlgHom.toLinearMap_apply, hσ, Θ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    · refine LinearMap.ext fun a => ?_
      have h := LinearMap.congr_fun P.coact_counit a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, hρ] at h ⊢
      conv_rhs => rw [← h]
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c => simp [hε]
  · rintro ⟨C, hC⟩
    have h : ∀ a, P.coact a = (Algebra.TensorProduct.comm k H A)
        (Algebra.TensorProduct.map σ (AlgHom.id k A) (C.coact a)) := fun a => by
      rw [hC]
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add] at hu hv ⊢
        rw [← hu, ← hv]
      | tmul b c => simp [hinv]
    exact ⟨by rw [h, map_one, map_one, map_one], fun a b => by simp only [h, map_mul]⟩

/-- For cocommutative `H`, right comodule algebras are the left ones with the factors
exchanged. -/
theorem isAlgebraCoaction_iff_comoduleAlgebra {k H A : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] [IsCocomm k H] [Semiring A] [Algebra k A] (P : RightComodule k H A) :
    P.IsAlgebraCoaction ↔ ∃ C : Bialgebra.ComoduleAlgebra k H A,
      ∀ a, C.coact a = TensorProduct.comm k A H (P.coact a) := by
  simpa using isAlgebraCoaction_iff_of_reverses P (.id k H) (fun h => by simp)
    (fun _ => rfl) fun _ => rfl

section Antipode

variable {k H : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]

/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem antipode_antipode (h : H) : antipode k (antipode k h) = h :=
  congr($(congrArg ofConv (inv_inv (toConv (AlgHom.id k H)))) h)

/-- The antipode of a commutative Hopf algebra reverses the coproduct. -/
theorem comul_antipode : (Bialgebra.comulAlgHom k H).comp (antipodeAlgHom k H) =
    ((Algebra.TensorProduct.map (antipodeAlgHom k H) (antipodeAlgHom k H)).comp
      (Algebra.TensorProduct.comm k H H).toAlgHom).comp (Bialgebra.comulAlgHom k H) := by
  let i : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have h : toConv (Bialgebra.comulAlgHom k H) = toConv i * toConv j := by
    rw [AlgHom.convMul_def, ← AlgHom.comp_assoc]
    refine congrArg toConv ((AlgHom.id_comp _).symm.trans (congrArg (AlgHom.comp · _) ?_))
    ext <;> simp [i, j]
  have h' : (toConv (Bialgebra.comulAlgHom k H))⁻¹ = (toConv j)⁻¹ * (toConv i)⁻¹ := by
    rw [h]
    exact mul_inv_rev (toConv i) (toConv j)
  refine (congrArg ofConv h').trans ?_
  rw [AlgHom.convMul_def, ← AlgHom.comp_assoc]
  refine congrArg (AlgHom.comp · _) ?_
  ext x
  · show j (antipode k x) * i (antipode k 1) = _
    simp [i, j]
  · show j (antipode k 1) * i (antipode k x) = _
    simp [i, j]

/-- **For the functions `H` of an affine group scheme,** cocommutative or not, right comodule
algebras are the left ones: the antipode changes the side, as the inverse does for actions. -/
theorem isAlgebraCoaction_iff_comoduleAlgebra_antipode {A : Type*} [Semiring A] [Algebra k A]
    (P : RightComodule k H A) : P.IsAlgebraCoaction ↔ ∃ C : Bialgebra.ComoduleAlgebra k H A,
      ∀ a, C.coact a = (antipode k).rTensor A (TensorProduct.comm k A H (P.coact a)) :=
  isAlgebraCoaction_iff_of_reverses P (antipodeAlgHom k H) (fun h => congr($comul_antipode h))
    (fun h => counit_antipode h) antipode_antipode

end Antipode

end RightComodule.AlgebraCoactionSanity
