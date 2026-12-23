import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Step
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The basis of the linked algebra

When each component has a basis of monomials that are eigenvectors of the scalings, the products
of one monomial for each component, the last component first, times the elements of the group are
a basis of the universal realisation.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.ComponentBases`: bases of the components.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.ComponentBases.word`: the products of monomials.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.ComponentBases.linkedBasis`: the basis.
-/

noncomputable section

open FreeAlgebra
open scoped TensorProduct

namespace GarsideBaxter.FiniteGeneration.Pointed

namespace Linking

variable {k ι Γ : Type*} [Field k] [CommGroup Γ] [DecidableEq ι] [Fintype ι]
  {D : Datum k Γ ι}

/-- Monomials that are eigenvectors of the scalings and give bases of the components. -/
structure ComponentBases (S : Linking D) (σ : Type*) [Fintype σ] where
  /-- The component of a variable. -/
  part : σ → ℕ
  /-- The degree of a variable. -/
  deg : σ → ι → ℕ
  /-- A variable has its degree in its component. -/
  comp_eq : ∀ r i, deg r i ≠ 0 → S.comp i = part r
  /-- The degrees are not zero. -/
  deg_ne_zero : ∀ r, deg r ≠ 0
  /-- The monomials. -/
  mono : (σ → ℕ) → FreeAlgebra k ι
  /-- The empty monomial. -/
  mono_zero : mono 0 = 1
  /-- The monomials are eigenvectors of the scalings. -/
  scale_mono : ∀ c α, scaleHom c (mono α) = (∏ i, c i ^ (∑ r, α r * deg r i)) • mono α
  /-- The monomials of a component are independent in it. -/
  linearIndependent : ∀ n, LinearIndependent k
    fun α : {α : σ → ℕ // ∀ r, part r ≠ n → α r = 0} => S.componentMk n (mono α)
  /-- The monomials of a component span it. -/
  span_eq_top : ∀ n, Submodule.span k (Set.range
    fun α : {α : σ → ℕ // ∀ r, part r ≠ n → α r = 0} => S.componentMk n (mono α)) = ⊤

namespace ComponentBases

variable {S : Linking D} {σ : Type*} [Fintype σ] (P : ComponentBases S σ)

/-- The exponents of one component. -/
abbrev ExpAt (n : ℕ) := {α : σ → ℕ // ∀ r, P.part r ≠ n → α r = 0}

/-- The exponents below a level. -/
abbrev ExpBelow (n : ℕ) := {α : σ → ℕ // ∀ r, n ≤ P.part r → α r = 0}

/-- The degree of an exponent. -/
def weight : (σ → ℕ) →+ (ι → ℕ) where
  toFun α i := ∑ r, α r * P.deg r i
  map_zero' := funext fun i => by simp
  map_add' α β := funext fun i => by simp [add_mul, Finset.sum_add_distrib]

/-- The degree of an exponent at an index. -/
theorem weight_apply (α : σ → ℕ) (i : ι) : P.weight α i = ∑ r, α r * P.deg r i := rfl

/-- The part of an exponent in one component. -/
def partOf (n : ℕ) : (σ → ℕ) →+ (σ → ℕ) where
  toFun α r := if P.part r = n then α r else 0
  map_zero' := funext fun r => by simp
  map_add' α β := funext fun r => by by_cases h : P.part r = n <;> simp [h]

/-- The part of an exponent below a level. -/
def below (n : ℕ) : (σ → ℕ) →+ (σ → ℕ) where
  toFun α r := if P.part r < n then α r else 0
  map_zero' := funext fun r => by simp
  map_add' α β := funext fun r => by by_cases h : P.part r < n <;> simp [h]

/-- The part below the next level splits. -/
theorem below_succ (n : ℕ) (α : σ → ℕ) :
    P.below (n + 1) α = P.partOf n α + P.below n α := funext fun r => by
  simp only [below, partOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
  split_ifs <;> omega

/-- The part below zero is zero. -/
theorem below_zero (α : σ → ℕ) : P.below 0 α = 0 := funext fun r => by simp [below]

/-- The product of the monomials of the components below a level, the last one first. -/
def word : ℕ → (σ → ℕ) → FreeAlgebra k ι
  | 0, _ => 1
  | n + 1, α => P.mono (P.partOf n α) * word n α

/-- The product only depends on the part below the level. -/
theorem word_congr {n : ℕ} {α β : σ → ℕ} (h : P.below n α = P.below n β) :
    P.word n α = P.word n β := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ : P.partOf n α = P.partOf n β := funext fun r => by
      have := congrFun h r
      simp only [below, partOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this ⊢
      split_ifs at this ⊢ <;> omega
    have h₂ : P.below n α = P.below n β := funext fun r => by
      have := congrFun h r
      simp only [below, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this ⊢
      split_ifs at this ⊢ <;> omega
    rw [word, word, h₁, ih h₂]

/-- The product is an eigenvector of the scalings. -/
theorem scaleHom_word (c : ι → k) (n : ℕ) (α : σ → ℕ) : scaleHom c (P.word n α) =
    (∏ i, c i ^ P.weight (P.below n α) i) • P.word n α := by
  induction n with
  | zero => simp [word, below_zero]
  | succ n ih =>
    rw [word, map_mul, P.scale_mono, ih, smul_mul_smul_comm, below_succ, map_add,
      ← Finset.prod_mul_distrib]
    simp only [Pi.add_apply, pow_add, weight_apply]

/-- The degree of an exponent of one component lies in the component. -/
theorem weight_eq_zero_of_ne {α : σ → ℕ} {i : ι} (h : ∀ r, P.part r = S.comp i → α r = 0) :
    P.weight α i = 0 :=
  Finset.sum_eq_zero fun r _ => by
    by_cases hd : P.deg r i = 0
    · rw [hd, mul_zero]
    · rw [h r (P.comp_eq r i hd).symm, zero_mul]

variable {A : Type*} [Ring A] [Algebra k A]

/-- A map out of the free algebra on a monomial of a component sees the component only. -/
theorem lift_mono_congr (x : ι → A) {n : ℕ} (α : P.ExpAt n) :
    lift k (fun i => (if S.comp i = n then (1 : k) else 0) • x i) (P.mono α) =
      lift k x (P.mono α) := by
  rw [← lift_scaleHom, P.scale_mono, map_smul, Finset.prod_eq_one fun i _ => ?_, one_smul]
  by_cases hi : S.comp i = n
  · rw [if_pos hi, one_pow]
  · rw [show ∑ r, α.1 r * P.deg r i = 0 from
      P.weight_eq_zero_of_ne fun r hr => α.2 r (hr ▸ hi), pow_zero]

/-- A map out of the free algebra on a product below a level sees the smaller components only. -/
theorem lift_word_congr (x : ι → A) (n : ℕ) (α : σ → ℕ) :
    lift k (fun i => (if S.comp i < n then (1 : k) else 0) • x i) (P.word n α) =
      lift k x (P.word n α) := by
  rw [← lift_scaleHom, scaleHom_word, map_smul, Finset.prod_eq_one fun i _ => ?_, one_smul]
  by_cases hi : S.comp i < n
  · rw [if_pos hi, one_pow]
  · have h : P.weight (P.below n α) i = 0 :=
      P.weight_eq_zero_of_ne fun r hr => if_neg (hr ▸ hi)
    rw [h, pow_zero]

/-- The member of the basis of an exponent and a group element. -/
def member (n : ℕ) (p : P.ExpBelow n × Γ) : S.LinkedAlgebra n :=
  lift k (S.gen n) (P.word n p.1) * S.group n p.2

/-- An exponent of the next level as one of the component and one below. -/
def splitEquiv (n : ℕ) : P.ExpAt n × (P.ExpBelow n × Γ) ≃ P.ExpBelow (n + 1) × Γ where
  toFun p := (⟨p.1.1 + p.2.1.1, fun r hr => by
    rw [Pi.add_apply, p.1.2 r (by omega), p.2.1.2 r (by omega)]⟩, p.2.2)
  invFun p := (⟨P.partOf n p.1.1, fun r hr => if_neg hr⟩,
    ⟨P.below n p.1.1, fun r hr => if_neg (by omega)⟩, p.2)
  left_inv p := by
    refine Prod.ext (Subtype.ext (funext fun r => ?_)) (Prod.ext (Subtype.ext (funext fun r => ?_))
      rfl)
    · by_cases h : P.part r = n
      · simp [partOf, h, p.2.1.2 r h.ge]
      · simp [partOf, h, p.1.2 r h]
    · by_cases h : P.part r < n
      · simp [below, h, p.1.2 r h.ne]
      · simp [below, h, p.2.1.2 r (not_lt.1 h)]
  right_inv p := Prod.ext (Subtype.ext (funext fun r => by
    simp only [partOf, below, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
    rcases lt_trichotomy (P.part r) n with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.not_gt, h.ne', p.1.2 r (by omega)])) rfl

/-- The smaller part of a product of the next level. -/
theorem lowerHom_member (n : ℕ) (p : P.ExpBelow n × Γ) : S.lowerHom n (P.member n p) =
    lift k (S.gen (n + 1)) (P.word n p.1) * S.group (n + 1) p.2 := by
  have h : (S.lowerHom n).comp (lift k (S.gen n)) =
      lift k fun i => (if S.comp i < n then (1 : k) else 0) • S.gen (n + 1) i :=
    FreeAlgebra.hom_ext (funext fun i => by simp [lowerHom])
  rw [member, map_mul, ← AlgHom.comp_apply (S.lowerHom n), h, P.lift_word_congr, lowerHom,
    IsRealisation.toHom_group]

/-- **The members form a basis at each level.** -/
theorem isBasis_member (n : ℕ) : LinearIndependent k (P.member n) ∧
    Submodule.span k (Set.range (P.member n)) = ⊤ := by
  induction n with
  | zero =>
    have hR : S.IsRealisation 0 (MonoidAlgebra.of k Γ) (0 : ι → MonoidAlgebra k Γ) :=
      { K_mul := fun μ i => by simp
        rel := fun u hu => by
          have h := lift_scaleHom (fun _ => (0 : MonoidAlgebra k Γ)) (0 : ι → k) u
          rw [S.rel_zero u hu, map_zero] at h
          simp only [Pi.zero_apply, zero_smul] at h
          exact h.symm
        link := fun i j _ hj => absurd hj (Nat.not_lt_zero _)
        eq_zero := fun i _ => rfl }
    let e : MonoidAlgebra k Γ ≃ₐ[k] S.LinkedAlgebra 0 :=
      AlgEquiv.ofAlgHom (MonoidAlgebra.lift k (S.LinkedAlgebra 0) Γ (S.group 0)) hR.toHom
        (AlgHom.ext fun a => by
          induction a using induction_on with
          | halg r => simp
          | hgroup μ => simp
          | hgen i => simp [(S.isRealisation 0).eq_zero i (Nat.zero_le _)]
          | hmul a b ha hb =>
            simp only [map_mul, AlgHom.comp_apply, AlgHom.id_apply] at ha hb ⊢
            rw [ha, hb]
          | hadd a b ha hb =>
            simp only [map_add, AlgHom.comp_apply, AlgHom.id_apply] at ha hb ⊢
            rw [ha, hb])
        (MonoidAlgebra.algHom_ext (fun μ => by simp) (AlgHom.ext fun r => by
          simp [MonoidAlgebra.one_def]))
    have : Unique (P.ExpBelow 0) :=
      { default := ⟨0, fun _ _ => rfl⟩
        uniq := fun α => Subtype.ext (funext fun r => α.2 r (Nat.zero_le _)) }
    let b := ((MonoidAlgebra.basis Γ k).map e.toLinearEquiv).reindex
      (Equiv.uniqueProd Γ (P.ExpBelow 0)).symm
    have hb : ⇑b = P.member 0 := funext fun p => by simp [b, e, member, word]
    exact hb ▸ ⟨b.linearIndependent, b.span_eq⟩
  | succ n ih =>
    let b := (((Module.Basis.mk (P.linearIndependent n) (P.span_eq_top n).ge).tensorProduct
      (Module.Basis.mk ih.1 ih.2.ge)).map (S.stepEquiv n)).reindex (P.splitEquiv n)
    have hb : ⇑b = P.member (n + 1) := funext fun p => by
      obtain ⟨⟨e, α, μ⟩, rfl⟩ := (P.splitEquiv n).surjective p
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        Module.Basis.tensorProduct_apply, Module.Basis.mk_apply, stepEquiv_tmul, componentHom_mk,
        lowerHom_member, lift_mono_congr]
      have h₁ : P.partOf n (e.1 + α.1) = e.1 :=
        congrArg (fun q => q.1.1) ((P.splitEquiv n).symm_apply_apply (e, α, μ))
      have h₂ : P.word n (e.1 + α.1) = P.word n α.1 := P.word_congr (funext fun r => by
        by_cases h : P.part r < n <;> simp [below, h, e.2 r, Nat.ne_of_lt])
      rw [member, ← mul_assoc]
      change _ = lift k (S.gen (n + 1)) (P.word (n + 1) (e.1 + α.1)) * S.group (n + 1) μ
      rw [word, h₁, h₂, map_mul]
    exact hb ▸ ⟨b.linearIndependent, b.span_eq⟩

/-- **The basis of the universal realisation.** -/
def linkedBasis (n : ℕ) : Module.Basis (P.ExpBelow n × Γ) k (S.LinkedAlgebra n) :=
  Module.Basis.mk (P.isBasis_member n).1 (P.isBasis_member n).2.ge

/-- The members of the basis. -/
@[simp]
theorem linkedBasis_apply (n : ℕ) (p : P.ExpBelow n × Γ) : P.linkedBasis n p =
    lift k (S.gen n) (P.word n p.1) * S.group n p.2 :=
  Module.Basis.mk_apply _ _ p

end ComponentBases

end Linking

end GarsideBaxter.FiniteGeneration.Pointed
