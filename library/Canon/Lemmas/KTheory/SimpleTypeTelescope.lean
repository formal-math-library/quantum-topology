/-
Chain isomorphisms between complexes of simple type: their classes in `K̄₁` telescope.
-/
import Canon.Lemmas.KTheory.BasedClassBasic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Chain isomorphisms between complexes of simple type

A complex of simple type has the module `A n × A (n + 1)` in degree `n` and the differential
`(x, y) ↦ (0, x)` from degree `n + 1` to degree `n`.  A family of linear equivalences
`g n : A n × A (n + 1) ≃ A' n × A' (n + 1)` that commutes with these differentials is block
triangular: `g n (x, y) = (P n x, * + P (n + 1) y)` for linear equivalences `P n : A n ≃ A' n`.
Hence the alternating product of the classes of the `g n` in `K̄₁` is trivial.
-/

universe u v

open AlgebraicKTheory

namespace BasedModule

namespace SimpleType

variable {R : Type u} [Ring R]
variable {A A' : ℤ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module Rᵐᵒᵖ (A n)]
  [∀ n, AddCommGroup (A' n)] [∀ n, Module Rᵐᵒᵖ (A' n)]

/-- The family `g` commutes with the differentials `(x, y) ↦ (0, x)` of the complexes of simple
type on `A` and on `A'`. -/
def IsChain (g : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (A' n × A' (n + 1))) : Prop :=
  ∀ (n : ℤ) (x : A (n + 1)) (y : A (n + 1 + 1)), g n (0, x) = (0, (g (n + 1) (x, y)).1)

variable {g : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (A' n × A' (n + 1))}

/-- The inverse of a chain isomorphism is a chain isomorphism. -/
theorem IsChain.symm (hg : IsChain g) : IsChain fun n => (g n).symm := by
  intro n x' y'
  have h := hg n ((g (n + 1)).symm (x', y')).1 ((g (n + 1)).symm (x', y')).2
  rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
  exact (LinearEquiv.symm_apply_eq _).2 h.symm

/-- The diagonal block of a chain map between complexes of simple type. -/
def diag (g : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (A' n × A' (n + 1))) (n : ℤ) :
    A n →ₗ[Rᵐᵒᵖ] A' n :=
  LinearMap.fst Rᵐᵒᵖ (A' n) (A' (n + 1)) ∘ₗ (g n : (A n × A (n + 1)) →ₗ[Rᵐᵒᵖ] _) ∘ₗ
    LinearMap.inl Rᵐᵒᵖ (A n) (A (n + 1))

/-- The diagonal block is the first component of the value on the first factor. -/
theorem diag_apply (n : ℤ) (x : A n) : diag g n x = (g n (x, 0)).1 := rfl

/-- The first component of a chain map between complexes of simple type depends on the first
component only. -/
theorem IsChain.fst_apply (hg : IsChain g) (n : ℤ) (x : A n) (y : A (n + 1)) :
    (g n (x, y)).1 = diag g n x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  have h1 := hg m x y
  have h2 := hg m x 0
  rw [h1] at h2
  exact (Prod.mk.inj h2).2

/-- A chain map between complexes of simple type carries the second factor to the second
factor, by the next diagonal block. -/
theorem IsChain.apply_zero (hg : IsChain g) (n : ℤ) (x : A (n + 1)) :
    g n (0, x) = (0, diag g (n + 1) x) :=
  hg n x 0

/-- The diagonal block of the inverse is a left inverse of the diagonal block. -/
theorem IsChain.diag_symm_diag (hg : IsChain g) (n : ℤ) (x : A n) :
    diag (fun n => (g n).symm) n (diag g n x) = x := by
  have h1 : g n (x, 0) = (diag g n x, (g n (x, 0)).2) := Prod.ext rfl rfl
  have h2 := hg.symm.fst_apply n (diag g n x) (g n (x, 0)).2
  rw [← h2, ← h1, LinearEquiv.symm_apply_apply]

/-- The diagonal blocks of a chain isomorphism between complexes of simple type are linear
equivalences. -/
noncomputable def diagEquiv (hg : IsChain g) (n : ℤ) : A n ≃ₗ[Rᵐᵒᵖ] A' n :=
  LinearEquiv.ofLinearMap (diag g n) (diag (fun n => (g n).symm) n)
    (LinearMap.ext fun x => hg.symm.diag_symm_diag n x)
    (LinearMap.ext fun x => hg.diag_symm_diag n x)

/-- The linear equivalence of a diagonal block is the diagonal block. -/
theorem diagEquiv_apply (hg : IsChain g) (n : ℤ) (x : A n) :
    diagEquiv hg n x = diag g n x := rfl

variable {α α' : ℤ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (α' n)]

/-- The class of a chain isomorphism between complexes of simple type in degree `n` is the
product of the classes of its diagonal blocks in degrees `n` and `n + 1`. -/
theorem IsChain.reducedClass_eq (hg : IsChain g) (bA : ∀ n, Module.Basis (α n) Rᵐᵒᵖ (A n))
    (bA' : ∀ n, Module.Basis (α' n) Rᵐᵒᵖ (A' n))
    (hcard : ∀ n, Fintype.card (α n) = Fintype.card (α' n)) (n : ℤ) :
    reducedClass ((bA n).prod (bA (n + 1))) ((bA' n).prod (bA' (n + 1))) (g n) =
      reducedClass (bA n) (bA' n) (diagEquiv hg n) *
        reducedClass (bA (n + 1)) (bA' (n + 1)) (diagEquiv hg (n + 1)) :=
  reducedClass_prod_lower _ _ _ _ (hcard n) (hcard (n + 1)) (g n) _ _
    (fun x y => hg.fst_apply n x y) (fun y => hg.apply_zero n y)

end SimpleType

end BasedModule

namespace AlgebraicKTheory

/-- An alternating product over the integers of `p n * p (n + 1)` is trivial. -/
theorem finprod_mul_succ_zpow_negOnePow {G : Type*} [CommGroup G] (p : ℤ → G)
    (hp : (Function.mulSupport p).Finite) :
    ∏ᶠ n : ℤ, (p n * p (n + 1)) ^ ((n.negOnePow : ℤˣ) : ℤ) = 1 := by
  have h1 : (Function.mulSupport fun n : ℤ => p n ^ ((n.negOnePow : ℤˣ) : ℤ)).Finite :=
    hp.subset fun n hn => by
      simp only [Function.mem_mulSupport, ne_eq] at hn ⊢
      intro h0
      exact hn (by rw [h0, one_zpow])
  have h2 : (Function.mulSupport fun n : ℤ => p (n + 1) ^ ((n.negOnePow : ℤˣ) : ℤ)).Finite := by
    refine (hp.preimage (f := fun n : ℤ => n + 1) (add_left_injective 1).injOn).subset
      fun n hn => ?_
    simp only [Function.mem_mulSupport, ne_eq, Set.mem_preimage] at hn ⊢
    intro h0
    exact hn (by rw [h0, one_zpow])
  have h3 : ∀ n : ℤ, (p n * p (n + 1)) ^ ((n.negOnePow : ℤˣ) : ℤ) =
      p n ^ ((n.negOnePow : ℤˣ) : ℤ) * p (n + 1) ^ ((n.negOnePow : ℤˣ) : ℤ) :=
    fun n => mul_zpow _ _ _
  have h4 : ∀ n : ℤ, p (n + 1) ^ ((n.negOnePow : ℤˣ) : ℤ) =
      (p (n + 1) ^ (((n + 1).negOnePow : ℤˣ) : ℤ))⁻¹ := fun n => by
    rw [Int.negOnePow_succ, Units.val_neg, zpow_neg, inv_inv]
  have h5 : ∏ᶠ n : ℤ, p (n + 1) ^ (((n + 1).negOnePow : ℤˣ) : ℤ) =
      ∏ᶠ n : ℤ, p n ^ ((n.negOnePow : ℤˣ) : ℤ) :=
    finprod_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun n : ℤ => p n ^ ((n.negOnePow : ℤˣ) : ℤ))
  simp_rw [h3]
  rw [finprod_mul_distrib h1 h2]
  simp_rw [h4]
  rw [finprod_inv_distrib, h5, mul_inv_cancel]

end AlgebraicKTheory

namespace BasedModule

namespace SimpleType

variable {R : Type u} [Ring R]
variable {A A' : ℤ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module Rᵐᵒᵖ (A n)]
  [∀ n, AddCommGroup (A' n)] [∀ n, Module Rᵐᵒᵖ (A' n)]
variable {g : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (A' n × A' (n + 1))}
variable {α α' : ℤ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (α' n)]

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- **Telescoping.**  The alternating product of the classes in `K̄₁` of a chain isomorphism
between finite based complexes of simple type is trivial. -/
theorem IsChain.finprod_reducedClass (hg : IsChain g)
    (bA : ∀ n, Module.Basis (α n) Rᵐᵒᵖ (A n)) (bA' : ∀ n, Module.Basis (α' n) Rᵐᵒᵖ (A' n))
    (hcard : ∀ n, Fintype.card (α n) = Fintype.card (α' n))
    (hfin : {n | Fintype.card (α n) ≠ 0}.Finite) :
    ∏ᶠ n : ℤ, reducedClass ((bA n).prod (bA (n + 1))) ((bA' n).prod (bA' (n + 1))) (g n) ^
      ((n.negOnePow : ℤˣ) : ℤ) = 1 := by
  simp_rw [hg.reducedClass_eq bA bA' hcard]
  refine finprod_mul_succ_zpow_negOnePow _ (hfin.subset fun n hn => ?_)
  simp only [Function.mem_mulSupport, ne_eq, Set.mem_ofPred_eq] at hn ⊢
  intro h0
  have : IsEmpty (α n) := Fintype.card_eq_zero_iff.1 h0
  have : IsEmpty (α' n) := Fintype.card_eq_zero_iff.1 ((hcard n).symm.trans h0)
  exact hn (reducedClass_of_isEmpty _ _ _)

end SimpleType

end BasedModule
