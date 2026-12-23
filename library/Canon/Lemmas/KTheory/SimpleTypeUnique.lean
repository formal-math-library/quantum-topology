/-
Two simple stabilizations of one complex have the same alternating product of classes in `K̄₁`.
-/
import Canon.Lemmas.KTheory.SimpleTypeTelescope

/-!
# Independence of the simple stabilization, on the level of modules

Let `(X, d)` be a family of based modules with maps `d n : X (n + 1) → X n`.  A *stabilization*
is a family of linear equivalences `f n : A n × A (n + 1) ≃ X n × (B n × B (n + 1))` commuting
with the differentials, those of the complexes of simple type on `A` and `B` being
`(x, y) ↦ (0, x)`.  Given two stabilizations `f`, `f'`, the composite

`(A n × B' n) × (A (n+1) × B' (n+1)) ≃ (X n × F n) × F' n ≃ (X n × F' n) × F n
  ≃ (A' n × B n) × (A' (n+1) × B (n+1))`

is a chain isomorphism between complexes of simple type, so its classes telescope; and its class
in degree `n` is the quotient of the classes of `f n` and `f' n`.
`BasedModule.SimpleType.finprod_reducedClass_eq` is the result.
-/

universe u v

open AlgebraicKTheory

namespace BasedModule

namespace SimpleType

section Equivs

variable (K : Type*) [Semiring K] (M N P : Type*) [AddCommMonoid M] [Module K M]
  [AddCommMonoid N] [Module K N] [AddCommMonoid P] [Module K P]

/-- The linear equivalence `((x, u), v) ↦ ((x, v), u)`. -/
def prodRightComm : ((M × N) × P) ≃ₗ[K] ((M × P) × N) where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {K M N P}

/-- The value of the linear equivalence `((x, u), v) ↦ ((x, v), u)`. -/
@[simp] theorem prodRightComm_apply (x : (M × N) × P) :
    prodRightComm K M N P x = ((x.1.1, x.2), x.1.2) := rfl

end Equivs

/-- The bijection `(a ⊕ b) ⊕ c ≃ (a ⊕ c) ⊕ b` of index types. -/
def sumRightComm (a b c : Type*) : (a ⊕ b) ⊕ c ≃ (a ⊕ c) ⊕ b where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  left_inv := by rintro ((i | i) | i) <;> rfl
  right_inv := by rintro ((i | i) | i) <;> rfl

variable {R : Type u} [Ring R]
variable {X : ℤ → Type v} [∀ n, AddCommGroup (X n)] [∀ n, Module Rᵐᵒᵖ (X n)]
variable {A B A' B' : ℤ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module Rᵐᵒᵖ (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module Rᵐᵒᵖ (B n)]
  [∀ n, AddCommGroup (A' n)] [∀ n, Module Rᵐᵒᵖ (A' n)]
  [∀ n, AddCommGroup (B' n)] [∀ n, Module Rᵐᵒᵖ (B' n)]

/-- The family `f` commutes with the differentials: that of the complex of simple type on `A`,
and the sum of `d` and that of the complex of simple type on `B`. -/
def IsStabChain (d : ∀ n, X (n + 1) →ₗ[Rᵐᵒᵖ] X n)
    (f : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (X n × (B n × B (n + 1)))) : Prop :=
  ∀ (n : ℤ) (x : A (n + 1)) (y : A (n + 1 + 1)),
    f n (0, x) = (d n (f (n + 1) (x, y)).1, (0, (f (n + 1) (x, y)).2.1))

variable {d : ∀ n, X (n + 1) →ₗ[Rᵐᵒᵖ] X n}
variable {f : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (X n × (B n × B (n + 1)))}
variable {f' : ∀ n, (A' n × A' (n + 1)) ≃ₗ[Rᵐᵒᵖ] (X n × (B' n × B' (n + 1)))}

/-- The inverse of a stabilization commutes with the differentials. -/
theorem IsStabChain.symm_apply (hf : IsStabChain d f) (n : ℤ) (ξ : X (n + 1)) (b : B (n + 1))
    (b₂ : B (n + 1 + 1)) :
    (f n).symm (d n ξ, (0, b)) = (0, ((f (n + 1)).symm (ξ, (b, b₂))).1) := by
  have h := hf n ((f (n + 1)).symm (ξ, (b, b₂))).1 ((f (n + 1)).symm (ξ, (b, b₂))).2
  rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
  exact (LinearEquiv.symm_apply_eq _).2 h.symm

/-- The comparison of two stabilizations, a family of linear equivalences between complexes of
simple type. -/
noncomputable def comparison (f : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (X n × (B n × B (n + 1))))
    (f' : ∀ n, (A' n × A' (n + 1)) ≃ₗ[Rᵐᵒᵖ] (X n × (B' n × B' (n + 1)))) (n : ℤ) :
    ((A n × B' n) × (A (n + 1) × B' (n + 1))) ≃ₗ[Rᵐᵒᵖ]
      ((A' n × B n) × (A' (n + 1) × B (n + 1))) :=
  (LinearEquiv.prodProdProdComm Rᵐᵒᵖ (A n) (B' n) (A (n + 1)) (B' (n + 1))).trans <|
    ((f n).prodCongr (LinearEquiv.refl Rᵐᵒᵖ (B' n × B' (n + 1)))).trans <|
      (prodRightComm Rᵐᵒᵖ (X n) (B n × B (n + 1)) (B' n × B' (n + 1))).trans <|
        ((f' n).prodCongr (LinearEquiv.refl Rᵐᵒᵖ (B n × B (n + 1)))).symm.trans <|
          LinearEquiv.prodProdProdComm Rᵐᵒᵖ (A' n) (A' (n + 1)) (B n) (B (n + 1))

/-- The value of the comparison of two stabilizations. -/
theorem comparison_apply (n : ℤ) (a : A n) (b' : B' n) (a₁ : A (n + 1)) (b'₁ : B' (n + 1)) :
    comparison f f' n ((a, b'), (a₁, b'₁)) =
      ((((f' n).symm ((f n (a, a₁)).1, (b', b'₁))).1, (f n (a, a₁)).2.1),
        (((f' n).symm ((f n (a, a₁)).1, (b', b'₁))).2, (f n (a, a₁)).2.2)) := rfl

/-- The comparison of two stabilizations is a chain map. -/
theorem isChain_comparison (hf : IsStabChain d f) (hf' : IsStabChain d f') :
    IsChain (A := fun n => A n × B' n) (A' := fun n => A' n × B n) (comparison f f') := by
  rintro n ⟨a, b'⟩ ⟨a₂, b'₂⟩
  have h1 := hf n a a₂
  have h2 := hf'.symm_apply n (f (n + 1) (a, a₂)).1 b' b'₂
  have h0 : ((0 : A n × B' n), ((a, b') : A (n + 1) × B' (n + 1))) = ((0, 0), (a, b')) := rfl
  rw [h0, comparison_apply, comparison_apply, h1]
  dsimp only
  rw [h2]
  rfl

variable {ξ α β α' β' : ℤ → Type} [∀ n, Fintype (ξ n)] [∀ n, Fintype (α n)]
  [∀ n, Fintype (β n)] [∀ n, Fintype (α' n)] [∀ n, Fintype (β' n)]

/-- The class of the comparison of two stabilizations is the quotient of their classes. -/
theorem reducedClass_comparison (bX : ∀ n, Module.Basis (ξ n) Rᵐᵒᵖ (X n))
    (bA : ∀ n, Module.Basis (α n) Rᵐᵒᵖ (A n)) (bB : ∀ n, Module.Basis (β n) Rᵐᵒᵖ (B n))
    (bA' : ∀ n, Module.Basis (α' n) Rᵐᵒᵖ (A' n)) (bB' : ∀ n, Module.Basis (β' n) Rᵐᵒᵖ (B' n))
    (n : ℤ)
    (hc : Fintype.card (α n) + Fintype.card (α (n + 1)) =
      Fintype.card (ξ n) + (Fintype.card (β n) + Fintype.card (β (n + 1))))
    (hc' : Fintype.card (α' n) + Fintype.card (α' (n + 1)) =
      Fintype.card (ξ n) + (Fintype.card (β' n) + Fintype.card (β' (n + 1)))) :
    reducedClass (((bA n).prod (bB' n)).prod ((bA (n + 1)).prod (bB' (n + 1))))
        (((bA' n).prod (bB n)).prod ((bA' (n + 1)).prod (bB (n + 1)))) (comparison f f' n) =
      reducedClass ((bA n).prod (bA (n + 1))) ((bX n).prod ((bB n).prod (bB (n + 1)))) (f n) *
        (reducedClass ((bA' n).prod (bA' (n + 1)))
          ((bX n).prod ((bB' n).prod (bB' (n + 1)))) (f' n))⁻¹ := by
  have e1 : reducedClass (((bA n).prod (bB' n)).prod ((bA (n + 1)).prod (bB' (n + 1))))
      (((bA n).prod (bA (n + 1))).prod ((bB' n).prod (bB' (n + 1))))
      (LinearEquiv.prodProdProdComm Rᵐᵒᵖ (A n) (B' n) (A (n + 1)) (B' (n + 1))) = 1 :=
    reducedClass_eq_one_of_forall _ _ _ (Equiv.sumSumSumComm _ _ _ _) (by
      rintro ((i | i) | (i | i)) <;>
        simp [Module.Basis.prod_apply, LinearEquiv.prodProdProdComm_apply])
  have e2 : reducedClass (((bA n).prod (bA (n + 1))).prod ((bB' n).prod (bB' (n + 1))))
      (((bX n).prod ((bB n).prod (bB (n + 1)))).prod ((bB' n).prod (bB' (n + 1))))
      ((f n).prodCongr (LinearEquiv.refl Rᵐᵒᵖ (B' n × B' (n + 1)))) =
      reducedClass ((bA n).prod (bA (n + 1))) ((bX n).prod ((bB n).prod (bB (n + 1)))) (f n) :=
    reducedClass_prodCongr_refl _ _ _ _ (by simp only [Fintype.card_sum]; omega)
  have e3 : reducedClass (((bX n).prod ((bB n).prod (bB (n + 1)))).prod
        ((bB' n).prod (bB' (n + 1))))
      (((bX n).prod ((bB' n).prod (bB' (n + 1)))).prod ((bB n).prod (bB (n + 1))))
      (prodRightComm Rᵐᵒᵖ (X n) (B n × B (n + 1)) (B' n × B' (n + 1))) = 1 :=
    reducedClass_eq_one_of_forall _ _ _ (sumRightComm _ _ _) (by
      rintro ((i | i | i) | (i | i)) <;>
        simp [Module.Basis.prod_apply, sumRightComm])
  have e4 : reducedClass (((bX n).prod ((bB' n).prod (bB' (n + 1)))).prod
        ((bB n).prod (bB (n + 1))))
      (((bA' n).prod (bA' (n + 1))).prod ((bB n).prod (bB (n + 1))))
      ((f' n).prodCongr (LinearEquiv.refl Rᵐᵒᵖ (B n × B (n + 1)))).symm =
      (reducedClass ((bA' n).prod (bA' (n + 1)))
        ((bX n).prod ((bB' n).prod (bB' (n + 1)))) (f' n))⁻¹ := by
    rw [reducedClass_symm _ _ _ (by simp only [Fintype.card_sum]; omega),
      reducedClass_prodCongr_refl _ _ _ _ (by simp only [Fintype.card_sum]; omega)]
  have e5 : reducedClass (((bA' n).prod (bA' (n + 1))).prod ((bB n).prod (bB (n + 1))))
      (((bA' n).prod (bB n)).prod ((bA' (n + 1)).prod (bB (n + 1))))
      (LinearEquiv.prodProdProdComm Rᵐᵒᵖ (A' n) (A' (n + 1)) (B n) (B (n + 1))) = 1 :=
    reducedClass_eq_one_of_forall _ _ _ (Equiv.sumSumSumComm _ _ _ _) (by
      rintro ((i | i) | (i | i)) <;>
        simp [Module.Basis.prod_apply, LinearEquiv.prodProdProdComm_apply])
  unfold comparison
  rw [reducedClass_trans _ (((bA n).prod (bA (n + 1))).prod ((bB' n).prod (bB' (n + 1)))) _ _ _
      (by simp only [Fintype.card_sum]; omega) (by simp only [Fintype.card_sum]; omega),
    reducedClass_trans _ (((bX n).prod ((bB n).prod (bB (n + 1)))).prod
      ((bB' n).prod (bB' (n + 1)))) _ _ _
      (by simp only [Fintype.card_sum]; omega) (by simp only [Fintype.card_sum]; omega),
    reducedClass_trans _ (((bX n).prod ((bB' n).prod (bB' (n + 1)))).prod
      ((bB n).prod (bB (n + 1)))) _ _ _
      (by simp only [Fintype.card_sum]; omega) (by simp only [Fintype.card_sum]; omega),
    reducedClass_trans _ (((bA' n).prod (bA' (n + 1))).prod ((bB n).prod (bB (n + 1)))) _ _ _
      (by simp only [Fintype.card_sum]; omega) (by simp only [Fintype.card_sum]; omega),
    e1, e2, e3, e4, e5, one_mul, one_mul, mul_one]

/-- An integer sequence with `D n + D (n + 1) = 0` that vanishes outside a finite set is zero. -/
theorem eq_zero_of_add_succ_eq_zero {D : ℤ → ℤ} (h : ∀ n, D n + D (n + 1) = 0)
    (hfin : {n | D n ≠ 0}.Finite) (m : ℤ) : D m = 0 := by
  by_contra hm
  have hj : ∀ j : ℕ, D (m + j) ≠ 0 := by
    intro j
    induction j with
    | zero => simpa only [Nat.cast_zero, add_zero] using hm
    | succ j ih =>
      have := h (m + j)
      rw [Nat.cast_succ, ← add_assoc]
      intro h0
      rw [h0, add_zero] at this
      exact ih this
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => m + (j : ℤ)) ?_ hj hfin
  intro j j' hjj
  simpa only [add_right_inj, Nat.cast_inj] using hjj

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- **Independence of the simple stabilization.**  Two stabilizations of a family of based
modules with differentials have the same alternating product of classes in `K̄₁`. -/
theorem finprod_reducedClass_eq (hf : IsStabChain d f) (hf' : IsStabChain d f')
    (bX : ∀ n, Module.Basis (ξ n) Rᵐᵒᵖ (X n))
    (bA : ∀ n, Module.Basis (α n) Rᵐᵒᵖ (A n)) (bB : ∀ n, Module.Basis (β n) Rᵐᵒᵖ (B n))
    (bA' : ∀ n, Module.Basis (α' n) Rᵐᵒᵖ (A' n)) (bB' : ∀ n, Module.Basis (β' n) Rᵐᵒᵖ (B' n))
    (hc : ∀ n, Fintype.card (α n) + Fintype.card (α (n + 1)) =
      Fintype.card (ξ n) + (Fintype.card (β n) + Fintype.card (β (n + 1))))
    (hc' : ∀ n, Fintype.card (α' n) + Fintype.card (α' (n + 1)) =
      Fintype.card (ξ n) + (Fintype.card (β' n) + Fintype.card (β' (n + 1))))
    (hα : {n | Fintype.card (α n) ≠ 0}.Finite) (hβ : {n | Fintype.card (β n) ≠ 0}.Finite)
    (hα' : {n | Fintype.card (α' n) ≠ 0}.Finite) (hβ' : {n | Fintype.card (β' n) ≠ 0}.Finite) :
    ∏ᶠ n : ℤ, reducedClass ((bA n).prod (bA (n + 1)))
        ((bX n).prod ((bB n).prod (bB (n + 1)))) (f n) ^ ((n.negOnePow : ℤˣ) : ℤ) =
      ∏ᶠ n : ℤ, reducedClass ((bA' n).prod (bA' (n + 1)))
        ((bX n).prod ((bB' n).prod (bB' (n + 1)))) (f' n) ^ ((n.negOnePow : ℤˣ) : ℤ) := by
  -- the ranks of the two complexes of simple type agree
  have hD : ∀ n, Fintype.card (α n ⊕ β' n) = Fintype.card (α' n ⊕ β n) := by
    intro n
    have h0 := eq_zero_of_add_succ_eq_zero
      (D := fun n => ((Fintype.card (α n) : ℤ) + Fintype.card (β' n)) -
        (Fintype.card (α' n) + Fintype.card (β n)))
      (fun n => by have := hc n; have := hc' n; omega)
      (((hα.union hβ').union (hα'.union hβ)).subset fun n hn => by
        simp only [ne_eq, Set.mem_ofPred_eq, Set.mem_union] at hn ⊢
        omega) n
    simp only [Fintype.card_sum]
    omega
  have hfin : {n | Fintype.card (α n ⊕ β' n) ≠ 0}.Finite :=
    (hα.union hβ').subset fun n hn => by
      simp only [Fintype.card_sum, ne_eq, Set.mem_ofPred_eq, Set.mem_union] at hn ⊢
      omega
  have key := (isChain_comparison hf hf').finprod_reducedClass
    (fun n => (bA n).prod (bB' n)) (fun n => (bA' n).prod (bB n)) hD hfin
  simp_rw [reducedClass_comparison bX bA bB bA' bB' _ (hc _) (hc' _), mul_zpow, inv_zpow] at key
  -- the classes of a stabilization are trivial outside a finite set
  have hsupp : ∀ {α β : ℤ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
      {A B : ℤ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module Rᵐᵒᵖ (A n)]
      [∀ n, AddCommGroup (B n)] [∀ n, Module Rᵐᵒᵖ (B n)]
      (bA : ∀ n, Module.Basis (α n) Rᵐᵒᵖ (A n)) (bB : ∀ n, Module.Basis (β n) Rᵐᵒᵖ (B n))
      (f : ∀ n, (A n × A (n + 1)) ≃ₗ[Rᵐᵒᵖ] (X n × (B n × B (n + 1)))),
      (∀ n, Fintype.card (α n) + Fintype.card (α (n + 1)) =
        Fintype.card (ξ n) + (Fintype.card (β n) + Fintype.card (β (n + 1)))) →
      {n | Fintype.card (α n) ≠ 0}.Finite →
      (Function.mulSupport fun n : ℤ => reducedClass ((bA n).prod (bA (n + 1)))
        ((bX n).prod ((bB n).prod (bB (n + 1)))) (f n) ^ ((n.negOnePow : ℤˣ) : ℤ)).Finite := by
    intro α β _ _ A B _ _ _ _ bA bB f hc hα
    refine (hα.union (hα.preimage (f := fun n : ℤ => n + 1)
      (add_left_injective 1).injOn)).subset fun n hn => ?_
    simp only [Function.mem_mulSupport, ne_eq, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_preimage] at hn ⊢
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h1 : IsEmpty (α n ⊕ α (n + 1)) :=
      Fintype.card_eq_zero_iff.1 (by rw [Fintype.card_sum, hcon.1, hcon.2])
    have h2 : IsEmpty (ξ n ⊕ (β n ⊕ β (n + 1))) :=
      Fintype.card_eq_zero_iff.1 (by
        have := hc n
        simp only [Fintype.card_sum]
        omega)
    exact hn (by rw [reducedClass_of_isEmpty, one_zpow])
  rw [finprod_mul_distrib (hsupp bA bB f hc hα)
    ((hsupp bA' bB' f' hc' hα').subset fun n hn => by
      simp only [Function.mem_mulSupport, ne_eq, inv_eq_one] at hn ⊢
      exact hn), finprod_inv_distrib] at key
  exact mul_inv_eq_one.1 key

end SimpleType

end BasedModule
