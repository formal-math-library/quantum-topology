import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.KhovanovRozansky.DiscComposition

/-!
# Changing one choice at a time in a tensor product of many factors

The tensor product of finitely many free modules with given bases has a basis of choices of a basis
element in every factor.  An operator that is the sum of operators in the single factors, with the
signs of the two gradings, changes one choice at a time by matrices.  These operators are studied
on functions of a choice: matrices that intertwine the single operators intertwine their sums, after
a change of signs when the factors are taken in another order.

## Main definitions

* `FurtherTheorems.TangleCobordism.changeOne`: changing one choice at a time by matrices.
* `FurtherTheorems.TangleCobordism.changeAll`: changing all choices by matrices.
* `FurtherTheorems.TangleCobordism.passingSign`: the sign of passing the factors before one.

## Main results

* `FurtherTheorems.TangleCobordism.exists_changeAll`: invertible matrices that intertwine the changes.
* `FurtherTheorems.TangleCobordism.exists_reorder`: the change of the order of the factors.
* `FurtherTheorems.TangleCobordism.sum_smul_changeOne_dual`: the transposed operator.
* `FurtherTheorems.TangleCobordism.changeOne_joinIndex`: the changes in two families of factors.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheorems.TangleCobordism

section change

variable {A N P : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P] [DecidableEq P]
  {G G' : P → Type} [∀ r, Fintype (G r)] [∀ r, Fintype (G' r)]

/-- The operator on functions of a choice in every factor that changes one choice at a time by a
matrix, with the signs `σ`. -/
def changeOne (σ : P → (∀ r, G r) → ℤ) (M : ∀ r, G r → G r → A) :
    ((∀ r, G r) → N) →ₗ[A] (∀ r, G r) → N where
  toFun v γ := ∑ r, σ r γ • ∑ h, M r (γ r) h • v (Function.update γ r h)
  map_add' v w := by
    funext γ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext γ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]

theorem changeOne_apply (σ : P → (∀ r, G r) → ℤ) (M : ∀ r, G r → G r → A) (v : (∀ r, G r) → N)
    (γ : ∀ r, G r) :
    changeOne σ M v γ = ∑ r, σ r γ • ∑ h, M r (γ r) h • v (Function.update γ r h) := rfl

/-- The operator that changes all choices, each by a matrix, with the signs `ε`. -/
def changeAll (ε : (∀ r, G r) → ℤ) (B : ∀ r, G r → G' r → A) :
    ((∀ r, G' r) → N) →ₗ[A] (∀ r, G r) → N where
  toFun v γ := ε γ • ∑ γ', (∏ r, B r (γ r) (γ' r)) • v γ'
  map_add' v w := by
    funext γ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext γ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]

omit [∀ r, Fintype (G r)] in
theorem changeAll_apply (ε : (∀ r, G r) → ℤ) (B : ∀ r, G r → G' r → A) (v : (∀ r, G' r) → N)
    (γ : ∀ r, G r) : changeAll ε B v γ = ε γ • ∑ γ', (∏ r, B r (γ r) (γ' r)) • v γ' := rfl

/-- Exchanging a choice in one factor with a free element of that factor. -/
def exchange (G : P → Type) (r : P) : (∀ r, G r) × G r ≃ (∀ r, G r) × G r where
  toFun x := (Function.update x.1 r x.2, x.1 r)
  invFun x := (Function.update x.1 r x.2, x.1 r)
  left_inv x := by simp
  right_inv x := by simp

omit [∀ r, Fintype (G r)] [∀ r, Fintype (G' r)] in
theorem prod_update_left (B : ∀ r, G r → G' r → A) (r : P) (γ : ∀ r, G r) (γ' : ∀ r, G' r)
    (h : G r) :
    ∏ s, B s (Function.update γ r h s) (γ' s) =
      B r h (γ' r) * ∏ s ∈ Finset.univ.erase r, B s (γ s) (γ' s) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]

omit [∀ r, Fintype (G r)] [∀ r, Fintype (G' r)] in
theorem prod_update_right (B : ∀ r, G r → G' r → A) (r : P) (γ : ∀ r, G r) (γ' : ∀ r, G' r)
    (b : G' r) :
    ∏ s, B s (γ s) (Function.update γ' r b s) =
      B r (γ r) b * ∏ s ∈ Finset.univ.erase r, B s (γ s) (γ' s) :=
  prod_update_left (fun s b a => B s a b) r γ' γ b

/-- Matrices that commute with the changes in every factor give an operator that commutes with
the sums of the changes, when the signs agree. -/
theorem changeOne_changeAll {σ : P → (∀ r, G r) → ℤ} {σ' : P → (∀ r, G' r) → ℤ}
    {M : ∀ r, G r → G r → A} {M' : ∀ r, G' r → G' r → A} {ε : (∀ r, G r) → ℤ}
    {B : ∀ r, G r → G' r → A}
    (hσ' : ∀ r γ b, σ' r (Function.update γ r b) = σ' r γ)
    (hB : ∀ r a c, ∑ h, M r a h * B r h c = ∑ b, B r a b * M' r b c)
    (hε : ∀ r γ γ' h, M r (γ r) h ≠ 0 → (∀ s ≠ r, B s (γ s) (γ' s) ≠ 0) →
      σ r γ * ε (Function.update γ r h) = ε γ * σ' r γ') (v : (∀ r, G' r) → N) :
    changeOne σ M (changeAll ε B v) = changeAll ε B (changeOne σ' M' v) := by
  funext γ
  simp only [changeOne_apply, changeAll_apply]
  have h₁ : ∀ r, ∑ γ', (∏ s, B s (γ s) (γ' s)) • (σ' r γ' • ∑ b, M' r (γ' r) b •
      v (Function.update γ' r b)) = ∑ γ', σ' r γ' • ((∏ s ∈ Finset.univ.erase r, B s (γ s) (γ' s)) *
        ∑ b, B r (γ r) b * M' r b (γ' r)) • v γ' := by
    intro r
    have e := (exchange G' r).sum_comp fun x : (∀ r, G' r) × G' r =>
      (∏ s, B s (γ s) (x.1 s)) • (σ' r x.1 • M' r (x.1 r) x.2 • v (Function.update x.1 r x.2))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
    refine Eq.trans ?_ (e.symm.trans ?_)
    · refine Finset.sum_congr rfl fun γ' _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun γ' _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      show (∏ s, B s (γ s) (Function.update γ' r b s)) • (σ' r (Function.update γ' r b) •
        M' r (Function.update γ' r b r) (γ' r) •
          v (Function.update (Function.update γ' r b) r (γ' r))) = _
      rw [prod_update_right, hσ', Function.update_self, Function.update_idem,
        Function.update_eq_self, smul_comm, smul_smul, mul_comm (B r (γ r) b), mul_assoc]
  have h₂ : ∑ γ', (∏ r, B r (γ r) (γ' r)) • ∑ r, σ' r γ' • ∑ b, M' r (γ' r) b •
      v (Function.update γ' r b) = ∑ r, ∑ γ', σ' r γ' •
        ((∏ s ∈ Finset.univ.erase r, B s (γ s) (γ' s)) *
          ∑ b, B r (γ r) b * M' r b (γ' r)) • v γ' := by
    simp only [Finset.smul_sum (s := Finset.univ (α := P))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => h₁ r
  rw [h₂, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.smul_sum, ← hB]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [prod_update_left, smul_comm (M r (γ r) h), smul_smul, smul_smul, smul_smul]
  by_cases hM : M r (γ r) h = 0
  · simp [hM]
  by_cases hs : ∀ s ≠ r, B s (γ s) (γ' s) ≠ 0
  · rw [hε r γ γ' h hM hs]
    congr 2
    ring
  · push Not at hs
    obtain ⟨s, hsr, hs⟩ := hs
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hsr, Finset.mem_univ s⟩) hs]
    simp

end change

section signs

/-- The sign, in the field with two elements, of exchanging elements of two bidegrees. -/
def koszul (x y : ZMod 2 × ZMod 2) : ZMod 2 := x.1 * y.1 + x.2 * y.2

theorem koszul_add_left (x x' y : ZMod 2 × ZMod 2) :
    koszul (x + x') y = koszul x y + koszul x' y := by
  simp only [koszul, Prod.fst_add, Prod.snd_add]
  ring

theorem koszul_add_right (x y y' : ZMod 2 × ZMod 2) :
    koszul x (y + y') = koszul x y + koszul x y' := by
  simp only [koszul, Prod.fst_add, Prod.snd_add]
  ring

theorem koszul_comm (x y : ZMod 2 × ZMod 2) : koszul x y = koszul y x := by
  simp only [koszul, mul_comm]

theorem koszul_smul_right (x : ZMod 2 × ZMod 2) (c : ZMod 2) (y : ZMod 2 × ZMod 2) :
    koszul x (c • y) = c * koszul x y := by
  simp only [koszul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem koszul_sum_right {ι : Type} (x : ZMod 2 × ZMod 2) (s : Finset ι)
    (y : ι → ZMod 2 × ZMod 2) : koszul x (∑ i ∈ s, y i) = ∑ i ∈ s, koszul x (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [koszul]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, koszul_add_right, ih]

theorem add_self_bidegree (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)

variable {P : Type} [Fintype P] [DecidableEq P]

/-- A quadratic function of bidegrees with given derivatives. -/
theorem exists_quadratic (c : P → P → ZMod 2) (hc : ∀ r s, r ≠ s → c r s = c s r)
    (l : P → ZMod 2 × ZMod 2) :
    ∃ Q : (P → ZMod 2 × ZMod 2) → ZMod 2, ∀ x r y, Q (Function.update x r y) =
      Q x + koszul (x r + y) (l r + ∑ s ∈ Finset.univ.erase r, c s r • x s) := by
  let e := Fintype.equivFin P
  let K : P → P → ZMod 2 := fun s t => if e s < e t then c s t else 0
  have hK : ∀ r, K r r = 0 := fun r => if_neg (lt_irrefl _)
  have hK' : ∀ r s, r ≠ s → K r s + K s r = c s r := by
    intro r s h
    rcases lt_trichotomy (e r) (e s) with h' | h' | h'
    · simp [K, if_pos h', if_neg h'.not_gt, hc r s h]
    · exact absurd (e.injective h') h
    · simp [K, if_pos h', if_neg h'.not_gt]
  refine ⟨fun x => ∑ r, koszul (l r) (x r) + ∑ s, ∑ t, K s t * koszul (x s) (x t),
    fun x r y => ?_⟩
  let d := x r + y
  have hx : ∀ s, Function.update x r y s = x s + if s = r then d else 0 := by
    intro s
    by_cases h : s = r
    · subst h
      rw [Function.update_self, if_pos rfl, ← add_assoc, add_self_bidegree, zero_add]
    · rw [Function.update_of_ne h, if_neg h, add_zero]
  have k₀ : ∀ z, koszul z 0 = 0 := fun z => by simp [koszul]
  have k₁ : ∀ (s : P) (z : ZMod 2 × ZMod 2), koszul z (if s = r then d else 0) =
      if s = r then koszul d z else 0 := fun s z => by
    split_ifs
    · exact koszul_comm _ _
    · exact k₀ z
  have h₁ : ∑ s, koszul (l s) (Function.update x r y s) = ∑ s, koszul (l s) (x s) +
      koszul d (l r) := by
    simp only [hx, koszul_add_right, Finset.sum_add_distrib, k₁, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h₂ : ∑ s, ∑ t, K s t * koszul (Function.update x r y s) (Function.update x r y t) =
      ∑ s, ∑ t, K s t * koszul (x s) (x t) + ∑ s, (K r s + K s r) * koszul d (x s) := by
    simp only [hx, koszul_add_right, koszul_add_left, k₁, mul_add, add_mul, Finset.sum_add_distrib]
    have h₃ : ∑ s, ∑ t, K s t * koszul (if s = r then d else 0) (x t) =
        ∑ t, K r t * koszul d (x t) := by
      rw [Finset.sum_eq_single r]
      · rw [if_pos rfl]
      · exact fun s _ hs => Finset.sum_eq_zero fun t _ => by
          rw [if_neg hs, koszul_comm, k₀, mul_zero]
      · exact fun h => absurd (Finset.mem_univ r) h
    have h₄ : ∑ s, ∑ t, K s t * (if t = r then koszul d (x s) + (if s = r then koszul d d else 0)
        else 0) = ∑ s, K s r * koszul d (x s) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s = r
      · subst hs
        rw [hK, zero_mul, zero_mul]
      · rw [if_neg hs, add_zero]
    rw [h₃, h₄, add_assoc]
  have h₃ : ∑ s, (K r s + K s r) * koszul d (x s) =
      koszul d (∑ s ∈ Finset.univ.erase r, c s r • x s) := by
    rw [koszul_sum_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hK, add_zero, zero_mul,
      zero_add]
    exact Finset.sum_congr rfl fun s hs => by
      rw [hK' r s (Finset.ne_of_mem_erase hs).symm, koszul_smul_right]
  show ∑ s, koszul (l s) (Function.update x r y s) +
    ∑ s, ∑ t, K s t * koszul (Function.update x r y s) (Function.update x r y t) = _
  rw [h₁, h₂, h₃, koszul_add_right]
  ring

variable {G G' : P → Type} {A : Type} [CommRing A]

/-- The order of the factors in a tensor product, as a function to the field with two elements:
`t s r = 1` when `s` comes before `r`. -/
structure IsOrder (t : P → P → ZMod 2) : Prop where
  self : ∀ r, t r r = 0
  add : ∀ r s, r ≠ s → t r s + t s r = 1

/-- The sign with which a map of bidegree `π` in the factor `r` passes the factors before it. -/
def passingSign (t : P → P → ZMod 2) (p : ∀ r, G r → ZMod 2 × ZMod 2) (π : ZMod 2 × ZMod 2) (r : P)
    (γ : ∀ r, G r) : ℤ :=
  paritySign (koszul π (∑ s, t s r • p s (γ s)))

theorem passingSign_update {t : P → P → ZMod 2} (ht : IsOrder t) (p : ∀ r, G r → ZMod 2 × ZMod 2)
    (π : ZMod 2 × ZMod 2) (r : P) (γ : ∀ r, G r) (h : G r) :
    passingSign t p π r (Function.update γ r h) = passingSign t p π r γ := by
  refine congrArg (fun x => paritySign (koszul π x)) (Finset.sum_congr rfl fun s _ => ?_)
  by_cases hs : s = r
  · subst hs
    rw [ht.self, zero_smul, zero_smul]
  · rw [Function.update_of_ne hs]

/-- Signs that exchange the Koszul signs of two orders of the factors. -/
theorem exists_sign {t t' : P → P → ZMod 2} (ht : IsOrder t) (ht' : IsOrder t')
    (B : ∀ r, G r → G' r → A) (p : ∀ r, G r → ZMod 2 × ZMod 2) (p' : ∀ r, G' r → ZMod 2 × ZMod 2)
    (π : P → ZMod 2 × ZMod 2) (hπ : ∀ r a b, B r a b ≠ 0 → p' r b = p r a + π r) :
    ∃ ε : (∀ r, G r) → ℤ, (∀ γ, ε γ * ε γ = 1) ∧
      ∀ r γ (γ' : ∀ r, G' r) h, (∀ s ≠ r, B s (γ s) (γ' s) ≠ 0) →
        passingSign t p (p r (γ r) + p r h) r γ * ε (Function.update γ r h) =
          ε γ * passingSign t' p' (p r (γ r) + p r h) r γ' := by
  obtain ⟨Q, hQ⟩ := exists_quadratic (fun r s => t r s + t' r s)
    (fun r s h => by
      have h₁ := ht.add r s h
      have h₂ := ht'.add r s h
      have h₃ : t r s + t' r s + (t s r + t' s r) = 0 := by
        rw [add_add_add_comm, h₁, h₂]
        rfl
      exact CharTwo.add_eq_zero.1 h₃)
    fun r => ∑ s ∈ Finset.univ.erase r, t' s r • π s
  refine ⟨fun γ => paritySign (Q fun s => p s (γ s)), fun γ => paritySign_mul_self _,
    fun r γ γ' h hB => ?_⟩
  have hu : (fun s => p s (Function.update γ r h s)) =
      Function.update (fun s => p s (γ s)) r (p r h) := by
    funext s
    by_cases hs : s = r
    · subst hs
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hs, Function.update_of_ne hs]
  have h₁ : ∑ s, t' s r • p' s (γ' s) = ∑ s ∈ Finset.univ.erase r, t' s r • (p s (γ s) + π s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ht'.self, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun s hs => by
      rw [hπ s _ _ (hB s (Finset.ne_of_mem_erase hs))]
  have h₂ : ∑ s, t s r • p s (γ s) = ∑ s ∈ Finset.univ.erase r, t s r • p s (γ s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ht.self, zero_smul, zero_add]
  show paritySign _ * paritySign _ = paritySign _ * paritySign _
  rw [← KhovanovRozansky.DiscMatching.paritySign_add,
    ← KhovanovRozansky.DiscMatching.paritySign_add,
    hu, hQ, h₁, h₂]
  congr 1
  simp only [add_smul, smul_add, Finset.sum_add_distrib, koszul_add_right]
  have h₃ := CharTwo.add_self_eq_zero
    (koszul (p r (γ r) + p r h) (∑ s ∈ Finset.univ.erase r, t s r • p s (γ s)))
  linear_combination h₃

end signs

section inverse

variable {A N P : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P] [DecidableEq P]
  {G G' : P → Type} [∀ r, Fintype (G r)] [∀ r, Fintype (G' r)]

omit [∀ r, Fintype (G r)] in
theorem sum_prod_eq_ite [∀ r, DecidableEq (G r)] {B : ∀ r, G r → G' r → A}
    {B' : ∀ r, G' r → G r → A}
    (h : ∀ r a c, ∑ b, B r a b * B' r b c = if a = c then 1 else 0) (γ δ : ∀ r, G r) :
    ∑ γ' : ∀ r, G' r, (∏ r, B r (γ r) (γ' r)) * ∏ r, B' r (γ' r) (δ r) =
      if γ = δ then 1 else 0 := by
  have e := Finset.prod_univ_sum (fun r => (Finset.univ : Finset (G' r)))
    fun r b => B r (γ r) b * B' r b (δ r)
  rw [Fintype.piFinset_univ] at e
  simp only [← Finset.prod_mul_distrib]
  rw [← e]
  simp only [h]
  by_cases hγ : γ = δ
  · subst hγ
    simp
  · rw [if_neg hγ]
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hγ
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-- The change of all choices by invertible matrices is bijective. -/
theorem changeAll_bijective [∀ r, DecidableEq (G r)] [∀ r, DecidableEq (G' r)]
    {ε : (∀ r, G r) → ℤ} (hε : ∀ γ, ε γ * ε γ = 1) {B : ∀ r, G r → G' r → A}
    (B' : ∀ r, G' r → G r → A) (h : ∀ r a c, ∑ b, B r a b * B' r b c = if a = c then 1 else 0)
    (h' : ∀ r a c, ∑ b, B' r a b * B r b c = if a = c then 1 else 0) :
    Function.Bijective (changeAll (N := N) ε B) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun w γ' => ∑ γ, (∏ r, B' r (γ' r) (γ r)) • (ε γ • w γ), fun v => ?_, fun w => ?_⟩
  · funext γ'
    show ∑ γ, (∏ r, B' r (γ' r) (γ r)) • (ε γ • (ε γ • ∑ δ, (∏ r, B r (γ r) (δ r)) • v δ)) = v γ'
    simp only [smul_smul (ε _) (ε _), hε, one_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [smul_smul, ← Finset.sum_smul, sum_prod_eq_ite h']
    simp
  · funext γ
    show ε γ • ∑ γ' : ∀ r, G' r, (∏ r, B r (γ r) (γ' r)) •
      ∑ δ, (∏ r, B' r (γ' r) (δ r)) • (ε δ • w δ) = w γ
    simp only [Finset.smul_sum (s := Finset.univ (α := ∀ r, G r))]
    rw [Finset.sum_comm]
    simp only [smul_smul (∏ r, B r (γ r) _), ← Finset.sum_smul, sum_prod_eq_ite h]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      smul_smul, hε]

/-- Invertible matrices in every factor give a bijection that exchanges the sums of the changes of
one choice by two families of matrices, whenever it does so in every factor.  The orders of the
factors may be different. -/
theorem exists_changeAll [∀ r, DecidableEq (G r)] [∀ r, DecidableEq (G' r)]
    {t t' : P → P → ZMod 2} (ht : IsOrder t) (ht' : IsOrder t') {p : ∀ r, G r → ZMod 2 × ZMod 2}
    {p' : ∀ r, G' r → ZMod 2 × ZMod 2} (π : P → ZMod 2 × ZMod 2) (B : ∀ r, G r → G' r → A)
    (B' : ∀ r, G' r → G r → A) (hB : ∀ r a b, B r a b ≠ 0 → p' r b = p r a + π r)
    (hBB' : ∀ r a c, ∑ b, B r a b * B' r b c = if a = c then 1 else 0)
    (hB'B : ∀ r a c, ∑ b, B' r a b * B r b c = if a = c then 1 else 0) :
    ∃ ε : (∀ r, G r) → ℤ, (∀ γ, ε γ * ε γ = 1) ∧ ∀ (N : Type) [AddCommGroup N] [Module A N],
      Function.Bijective (changeAll (N := N) ε B) ∧
      ∀ (ρ : ZMod 2 × ZMod 2) (M : ∀ r, G r → G r → A) (M' : ∀ r, G' r → G' r → A),
        (∀ r a h, M r a h ≠ 0 → p r a + p r h = ρ) →
        (∀ r a c, ∑ h, M r a h * B r h c = ∑ b, B r a b * M' r b c) →
        ∀ v : (∀ r, G' r) → N, changeOne (passingSign t p ρ) M (changeAll ε B v) =
          changeAll ε B (changeOne (passingSign t' p' ρ) M' v) := by
  obtain ⟨ε, h₁, h₂⟩ := exists_sign ht ht' B p p' π hB
  refine ⟨ε, h₁, fun N _ _ => ⟨changeAll_bijective h₁ B' hBB' hB'B, fun ρ M M' hM hBM =>
    changeOne_changeAll (fun r γ b => passingSign_update ht' p' ρ r γ b) hBM
      fun r γ γ' h hm hb => ?_⟩⟩
  rw [← hM r _ _ hm]
  exact h₂ r γ γ' h hb

end inverse

section dual

variable {A N P : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P] [DecidableEq P]
  {G : P → Type} [∀ r, Fintype (G r)]

/-- The sum of the changes of one choice is the transpose of that by the transposed matrices. -/
theorem sum_changeOne_smul {σ : P → (∀ r, G r) → ℤ}
    (hσ : ∀ r γ b, σ r (Function.update γ r b) = σ r γ) (M : ∀ r, G r → G r → A)
    (v : (∀ r, G r) → A) (F : (∀ r, G r) → N) :
    ∑ γ, changeOne σ M v γ • F γ = ∑ γ, v γ • changeOne σ (fun r a h => M r h a) F γ := by
  simp only [changeOne_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ∀ r, G r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e := (exchange G r).sum_comp fun x : (∀ r, G r) × G r =>
    (σ r x.1 • M r (x.1 r) x.2 • v (Function.update x.1 r x.2)) • F x.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  refine e.symm.trans (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun h _ => ?_)
  show (σ r (Function.update γ r h) • M r (Function.update γ r h r) (γ r) •
    v (Function.update (Function.update γ r h) r (γ r))) • F (Function.update γ r h) = _
  rw [hσ, Function.update_self, Function.update_idem, Function.update_eq_self, smul_assoc,
    smul_eq_mul, mul_comm, mul_smul, smul_comm (σ r γ)]

/-- The opposite order of the factors. -/
def opposite (t : P → P → ZMod 2) : P → P → ZMod 2 := fun s r => t r s

omit [Fintype P] [DecidableEq P] in
theorem IsOrder.opposite {t : P → P → ZMod 2} (ht : IsOrder t) : IsOrder (opposite t) where
  self := ht.self
  add r s h := ht.add s r h.symm

theorem sum_order_add {t : P → P → ZMod 2} (ht : IsOrder t) (x : P → ZMod 2 × ZMod 2) (r : P) :
    ∑ s, t s r • x s + ∑ s, x s = ∑ s, t r s • x s + x r := by
  have h₁ : ∑ s, (t s r + t r s) • x s = ∑ s, x s + x r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ht.self, add_zero, zero_smul, zero_add,
      ← Finset.add_sum_erase _ x (Finset.mem_univ r), add_right_comm, add_self_bidegree,
      zero_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [ht.add s r (Finset.ne_of_mem_erase hs), one_smul]
  have h₂ : ∑ s, t s r • x s + ∑ s, t r s • x s = ∑ s, x s + x r := by
    rw [← h₁, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [add_smul]
  have h₃ : ∑ s, t s r • x s + ∑ s, t r s • x s + ∑ s, t r s • x s + ∑ s, x s =
      ∑ s, x s + x r + ∑ s, t r s • x s + ∑ s, x s := by rw [h₂]
  rw [add_assoc (∑ s, t s r • x s), add_self_bidegree, add_zero] at h₃
  rw [h₃, add_right_comm, add_right_comm (∑ s, x s), add_self_bidegree, zero_add, add_comm]

/-- The sign of the bidegree of a choice, for a map of bidegree `ρ`. -/
def gradingSign (p : ∀ r, G r → ZMod 2 × ZMod 2) (ρ : ZMod 2 × ZMod 2) (γ : ∀ r, G r) : ℤ :=
  paritySign (koszul ρ (∑ r, p r (γ r)))

/-- The transposed matrices, with the signs of the dual. -/
def dualMatrix (p : ∀ r, G r → ZMod 2 × ZMod 2) (ρ : ZMod 2 × ZMod 2) (M : ∀ r, G r → G r → A)
    (r : P) (a h : G r) : A :=
  paritySign (koszul ρ (p r a)) • M r h a

/-- The sum of the changes by the dual matrices in the opposite order is the transpose of that by
the matrices themselves, after a sign. -/
theorem sum_smul_changeOne_dual {t : P → P → ZMod 2} (ht : IsOrder t)
    (p : ∀ r, G r → ZMod 2 × ZMod 2) (ρ : ZMod 2 × ZMod 2) (M : ∀ r, G r → G r → A)
    (v : (∀ r, G r) → A) (F : (∀ r, G r) → N) :
    ∑ γ, v γ • changeOne (passingSign (opposite t) p ρ) (dualMatrix p ρ M) F γ =
      ∑ γ, changeOne (passingSign t p ρ) M (fun γ => gradingSign p ρ γ • v γ) γ • F γ := by
  rw [sum_changeOne_smul fun r γ b => passingSign_update ht p ρ r γ b]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [smul_assoc, smul_comm (gradingSign p ρ γ)]
  congr 1
  simp only [changeOne_apply, Finset.smul_sum, dualMatrix, smul_smul, smul_assoc]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun h _ => ?_
  congr 1
  simp only [passingSign, gradingSign, ← KhovanovRozansky.DiscMatching.paritySign_add,
    ← koszul_add_right]
  rw [add_comm (∑ s, p s (γ s)), sum_order_add ht (fun s => p s (γ s)) r]
  rfl

end dual
section joint

variable {A N P₀ P₁ : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P₀]
  [DecidableEq P₀] [Fintype P₁] [DecidableEq P₁] {G : P₀ ⊕ P₁ → Type} [∀ r, Fintype (G r)]

/-- The factors of the second family, then those of the first one. -/
def jointOrder (t₀ : P₀ → P₀ → ZMod 2) (t₁ : P₁ → P₁ → ZMod 2) : P₀ ⊕ P₁ → P₀ ⊕ P₁ → ZMod 2
  | .inl s, .inl r => t₀ s r
  | .inr _, .inl _ => 1
  | .inl _, .inr _ => 0
  | .inr s, .inr r => t₁ s r

omit [Fintype P₀] [DecidableEq P₀] [Fintype P₁] [DecidableEq P₁] in
theorem IsOrder.joint {t₀ : P₀ → P₀ → ZMod 2} {t₁ : P₁ → P₁ → ZMod 2} (h₀ : IsOrder t₀)
    (h₁ : IsOrder t₁) : IsOrder (jointOrder t₀ t₁) where
  self := by
    rintro (r | r)
    · exact h₀.self r
    · exact h₁.self r
  add := by
    rintro (r | r) (s | s) h
    · exact h₀.add r s fun e => h (congrArg Sum.inl e)
    · exact zero_add 1
    · exact add_zero 1
    · exact h₁.add r s fun e => h (congrArg Sum.inr e)

/-- A choice in the factors of each of two families. -/
def joinIndex (γ₀ : ∀ r, G (.inl r)) (γ₁ : ∀ r, G (.inr r)) : ∀ r, G r :=
  (Equiv.sumPiEquivProdPi G).symm (γ₀, γ₁)

omit [Fintype P₀] [Fintype P₁] [DecidableEq P₁] [∀ r, Fintype (G r)] in
theorem update_joinIndex_inl [DecidableEq P₁] (γ₀ : ∀ r, G (.inl r)) (γ₁ : ∀ r, G (.inr r))
    (r : P₀) (h : G (.inl r)) :
    Function.update (joinIndex γ₀ γ₁) (.inl r) h = joinIndex (Function.update γ₀ r h) γ₁ := by
  funext s
  rcases s with s | s
  · by_cases hs : s = r
    · subst hs
      rw [Function.update_self]
      show h = Function.update γ₀ s h s
      rw [Function.update_self]
    · rw [Function.update_of_ne (show (Sum.inl s : P₀ ⊕ P₁) ≠ Sum.inl r by simpa using hs)]
      exact (Function.update_of_ne hs _ _).symm
  · rw [Function.update_of_ne (show (Sum.inr s : P₀ ⊕ P₁) ≠ Sum.inl r by simp)]
    rfl

omit [Fintype P₀] [DecidableEq P₀] [Fintype P₁] [∀ r, Fintype (G r)] in
theorem update_joinIndex_inr [DecidableEq P₀] (γ₀ : ∀ r, G (.inl r)) (γ₁ : ∀ r, G (.inr r))
    (r : P₁) (h : G (.inr r)) :
    Function.update (joinIndex γ₀ γ₁) (.inr r) h = joinIndex γ₀ (Function.update γ₁ r h) := by
  funext s
  rcases s with s | s
  · rw [Function.update_of_ne (show (Sum.inl s : P₀ ⊕ P₁) ≠ Sum.inr r by simp)]
    rfl
  · by_cases hs : s = r
    · subst hs
      rw [Function.update_self]
      show h = Function.update γ₁ s h s
      rw [Function.update_self]
    · rw [Function.update_of_ne (show (Sum.inr s : P₀ ⊕ P₁) ≠ Sum.inr r by simpa using hs)]
      exact (Function.update_of_ne hs _ _).symm

omit [DecidableEq P₀] [DecidableEq P₁] [∀ r, Fintype (G r)] in
theorem passingSign_joinIndex_inl (t₀ : P₀ → P₀ → ZMod 2) (t₁ : P₁ → P₁ → ZMod 2)
    (p : ∀ r, G r → ZMod 2 × ZMod 2) (ρ : ZMod 2 × ZMod 2) (γ₀ : ∀ r, G (.inl r))
    (γ₁ : ∀ r, G (.inr r)) (r : P₀) :
    passingSign (jointOrder t₀ t₁) p ρ (.inl r) (joinIndex γ₀ γ₁) =
      gradingSign (fun r => p (.inr r)) ρ γ₁ * passingSign t₀ (fun r => p (.inl r)) ρ r γ₀ := by
  rw [passingSign, Fintype.sum_sum_type, koszul_add_right, add_comm,
    KhovanovRozansky.DiscMatching.paritySign_add]
  refine congrArg₂ (· * ·) (congrArg (fun x => paritySign (koszul ρ x))
    (Finset.sum_congr rfl fun s _ => ?_)) rfl
  exact one_smul _ _

omit [DecidableEq P₀] [DecidableEq P₁] [∀ r, Fintype (G r)] in
theorem passingSign_joinIndex_inr (t₀ : P₀ → P₀ → ZMod 2) (t₁ : P₁ → P₁ → ZMod 2)
    (p : ∀ r, G r → ZMod 2 × ZMod 2) (ρ : ZMod 2 × ZMod 2) (γ₀ : ∀ r, G (.inl r))
    (γ₁ : ∀ r, G (.inr r)) (r : P₁) :
    passingSign (jointOrder t₀ t₁) p ρ (.inr r) (joinIndex γ₀ γ₁) =
      passingSign t₁ (fun r => p (.inr r)) ρ r γ₁ := by
  rw [passingSign, Fintype.sum_sum_type]
  refine congrArg (fun x => paritySign (koszul ρ x)) ((congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun s _ => ?_) rfl).trans (zero_add _))
  exact zero_smul _ _

/-- The sum of the changes of one choice in two families is that of the two sums, the second one
with the sign of the second family. -/
theorem changeOne_joinIndex (t₀ : P₀ → P₀ → ZMod 2) (t₁ : P₁ → P₁ → ZMod 2)
    (p : ∀ r, G r → ZMod 2 × ZMod 2) (ρ : ZMod 2 × ZMod 2) (M : ∀ r, G r → G r → A)
    (F : (∀ r, G r) → N) (γ₀ : ∀ r, G (.inl r)) (γ₁ : ∀ r, G (.inr r)) :
    changeOne (passingSign (jointOrder t₀ t₁) p ρ) M F (joinIndex γ₀ γ₁) =
      gradingSign (fun r => p (.inr r)) ρ γ₁ •
        changeOne (passingSign t₀ (fun r => p (.inl r)) ρ) (fun r => M (.inl r))
          (fun γ => F (joinIndex γ γ₁)) γ₀ +
      changeOne (passingSign t₁ (fun r => p (.inr r)) ρ) (fun r => M (.inr r))
        (fun γ => F (joinIndex γ₀ γ)) γ₁ := by
  rw [changeOne_apply, Fintype.sum_sum_type, changeOne_apply, changeOne_apply, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
    (Finset.sum_congr rfl fun r _ => ?_)
  · rw [passingSign_joinIndex_inl, mul_smul]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun h _ => by
      rw [update_joinIndex_inl]; rfl))
  · rw [passingSign_joinIndex_inr]
    exact congrArg _ (Finset.sum_congr rfl fun h _ => by rw [update_joinIndex_inr]; rfl)

end joint

section reindex

variable {A N P Q : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P] [DecidableEq P]
  [Fintype Q] [DecidableEq Q] {G : P → Type} {H : Q → Type} [∀ r, Fintype (G r)]
  [∀ q, Fintype (H q)]

/-- Choices in two families of factors that are matched. -/
def matchIndex (e : P ≃ Q) (f : ∀ q, G (e.symm q) ≃ H q) : (∀ r, G r) ≃ ∀ q, H q :=
  (Equiv.piCongrLeft' G e).trans (Equiv.piCongrRight f)

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [∀ r, Fintype (G r)]
  [∀ q, Fintype (H q)] in
theorem matchIndex_apply (e : P ≃ Q) (f : ∀ q, G (e.symm q) ≃ H q) (γ : ∀ r, G r) (q : Q) :
    matchIndex e f γ q = f q (γ (e.symm q)) := rfl

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [∀ r, Fintype (G r)]
  [∀ q, Fintype (H q)] in
theorem matchIndex_symm_apply (e : P ≃ Q) (f : ∀ q, G (e.symm q) ≃ H q) (δ : ∀ q, H q) (q : Q) :
    (matchIndex e f).symm δ (e.symm q) = (f q).symm (δ q) := by
  rw [Equiv.eq_symm_apply, ← matchIndex_apply, Equiv.apply_symm_apply]

omit [Fintype P] [Fintype Q] [∀ r, Fintype (G r)] [∀ q, Fintype (H q)] in
theorem matchIndex_symm_update (e : P ≃ Q) (f : ∀ q, G (e.symm q) ≃ H q) (δ : ∀ q, H q) (q : Q)
    (h : H q) :
    (matchIndex e f).symm (Function.update δ q h) =
      Function.update ((matchIndex e f).symm δ) (e.symm q) ((f q).symm h) := by
  refine (matchIndex e f).symm_apply_eq.2 (funext fun s => ?_)
  rw [matchIndex_apply]
  by_cases hs : s = q
  · subst hs
    rw [Function.update_self, Function.update_self, Equiv.apply_symm_apply]
  · rw [Function.update_of_ne hs, Function.update_of_ne fun h => hs (e.symm.injective h),
      matchIndex_symm_apply, Equiv.apply_symm_apply]

theorem changeOne_matchIndex (e : P ≃ Q) (f : ∀ q, G (e.symm q) ≃ H q)
    (σ : P → (∀ r, G r) → ℤ) (M : ∀ r, G r → G r → A) (v : (∀ r, G r) → N) (δ : ∀ q, H q) :
    changeOne σ M v ((matchIndex e f).symm δ) =
      changeOne (fun q δ => σ (e.symm q) ((matchIndex e f).symm δ))
        (fun q a h => M (e.symm q) ((f q).symm a) ((f q).symm h))
        (fun δ => v ((matchIndex e f).symm δ)) δ := by
  rw [changeOne_apply, changeOne_apply, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
  rw [← (f q).symm.sum_comp]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [matchIndex_symm_apply, matchIndex_symm_update]

/-- Signs that exchange the Koszul signs of the orders of two matched families of factors. -/
theorem exists_reorder [∀ q, DecidableEq (H q)] (e : P ≃ Q) (f : ∀ q, G (e.symm q) ≃ H q)
    {t : P → P → ZMod 2} {t' : Q → Q → ZMod 2} (ht : IsOrder t) (ht' : IsOrder t')
    {p : ∀ r, G r → ZMod 2 × ZMod 2} {p' : ∀ q, H q → ZMod 2 × ZMod 2}
    (hp : ∀ q a, p' q (f q a) = p (e.symm q) a) :
    ∃ ε : (∀ q, H q) → ℤ, (∀ δ, ε δ * ε δ = 1) ∧
      ∀ (A N : Type) [CommRing A] [AddCommGroup N] [Module A N] (ρ : ZMod 2 × ZMod 2)
        (M : ∀ r, G r → G r → A), (∀ r a h, M r a h ≠ 0 → p r a + p r h = ρ) →
        ∀ (v : (∀ r, G r) → N) (δ : ∀ q, H q),
          ε δ • changeOne (passingSign t p ρ) M v ((matchIndex e f).symm δ) =
            changeOne (passingSign t' p' ρ)
              (fun q a h => M (e.symm q) ((f q).symm a) ((f q).symm h))
              (fun δ => ε δ • v ((matchIndex e f).symm δ)) δ := by
  have ht₁ : IsOrder fun s r => t (e.symm s) (e.symm r) :=
    ⟨fun r => ht.self _, fun r s h => ht.add _ _ fun h' => h (e.symm.injective h')⟩
  obtain ⟨ε, h₁, h₂⟩ := exists_sign (A := ℤ) ht₁ ht' (fun q (a b : H q) => if a = b then 1 else 0)
    p' p' 0 fun r a b h => by
      by_cases hab : a = b
      · rw [hab, Pi.zero_apply, add_zero]
      · exact absurd (if_neg hab) h
  refine ⟨ε, h₁, fun A N _ _ _ ρ M hM v δ => ?_⟩
  rw [changeOne_matchIndex, changeOne_apply, changeOne_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hm : M (e.symm q) ((f q).symm (δ q)) ((f q).symm h) = 0
  · rw [hm, zero_smul, zero_smul, smul_zero, smul_zero, smul_zero]
  have hρ : p' q (δ q) + p' q h = ρ := by
    rw [← hM _ _ _ hm, ← hp, ← hp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hs := h₂ q δ δ h fun s _ => by simp
  rw [hρ] at hs
  have hs' : passingSign (fun s r => t (e.symm s) (e.symm r)) p' ρ q δ =
      passingSign t p ρ (e.symm q) ((matchIndex e f).symm δ) := by
    refine congrArg (fun x => paritySign (koszul ρ x)) ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [matchIndex_symm_apply, ← hp, Equiv.apply_symm_apply]
  rw [hs'] at hs
  have hs'' : ε δ * passingSign t p ρ (e.symm q) ((matchIndex e f).symm δ) =
      passingSign t' p' ρ q δ * ε (Function.update δ q h) := by
    have := congrArg (fun z => ε δ * z * ε (Function.update δ q h)) hs
    simp only [mul_assoc, h₁, mul_one] at this
    rw [this, ← mul_assoc, h₁, one_mul]
  rw [smul_smul, hs'', smul_comm (M _ _ _), smul_smul]

end reindex

section single

variable {A N P : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P] [DecidableEq P]
  {G : P → Type} [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]

/-- The sum of the changes of one choice at a function that is zero but at one choice. -/
theorem changeOne_single {σ : P → (∀ r, G r) → ℤ}
    (hσ : ∀ r γ b, σ r (Function.update γ r b) = σ r γ) (M : ∀ r, G r → G r → A) (γ : ∀ r, G r)
    (x : N) :
    changeOne σ M (Pi.single γ x) =
      ∑ r, ∑ h, Pi.single (Function.update γ r h) (σ r γ • M r h (γ r) • x) := by
  funext δ
  rw [changeOne_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  by_cases he : Function.update δ r (γ r) = γ
  · have ha : ∀ h, Function.update δ r h = γ ↔ h = γ r := fun h =>
      ⟨fun e => by rw [← e, Function.update_self], fun e => by rw [e, he]⟩
    have hb : ∀ h, δ = Function.update γ r h ↔ h = δ r := fun h =>
      ⟨fun e => by rw [e, Function.update_self], fun e => by
        rw [e, ← he, Function.update_idem, Function.update_eq_self]⟩
    simp only [ha, hb, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hσ r δ (γ r), he]
  · have ha : ∀ h, Function.update δ r h ≠ γ := fun h e =>
      he (by rw [← e, Function.update_self])
    have hb : ∀ h, δ ≠ Function.update γ r h := fun h e =>
      he (by rw [e, Function.update_idem, Function.update_eq_self])
    simp [ha, hb]

end single

section unit

/-- The matrices that take the basis element `a` of the factor `r` to `b`. -/
def unitMatrix {A P : Type} [Zero A] [One A] [DecidableEq P] {G : P → Type}
    [∀ r, DecidableEq (G r)] (r : P) (a b : G r) : ∀ s, G s → G s → A :=
  Function.update 0 r fun x y => if x = b ∧ y = a then 1 else 0

theorem changeOne_unitMatrix {A N P : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P]
    [DecidableEq P] {G : P → Type} [∀ r, Fintype (G r)] [∀ r, DecidableEq (G r)]
    (σ : P → (∀ r, G r) → ℤ) (r : P) (a b : G r) (v : (∀ r, G r) → N) (γ : ∀ r, G r) :
    changeOne σ (unitMatrix (A := A) r a b) v γ =
      if γ r = b then σ r γ • v (Function.update γ r a) else 0 := by
  rw [changeOne_apply, Finset.sum_eq_single r]
  · rw [unitMatrix, Function.update_self]
    by_cases h : γ r = b
    · simp [h]
    · simp [h]
  · intro s _ hs
    rw [unitMatrix, Function.update_of_ne hs]
    simp
  · exact fun h => absurd (Finset.mem_univ r) h

theorem unitMatrix_ne_zero {A P : Type} [CommRing A] [DecidableEq P] {G : P → Type}
    [∀ r, DecidableEq (G r)] (p : ∀ r, G r → ZMod 2 × ZMod 2) (r : P) (a b : G r) (s : P)
    (x y : G s) (h : unitMatrix (A := A) r a b s x y ≠ 0) : p s x + p s y = p r a + p r b := by
  by_cases hs : s = r
  · subst hs
    rw [unitMatrix, Function.update_self] at h
    obtain ⟨rfl, rfl⟩ : x = b ∧ y = a := by
      by_contra hxy
      exact h (if_neg hxy)
    exact add_comm _ _
  · rw [unitMatrix, Function.update_of_ne hs] at h
    exact absurd rfl h

end unit

end FurtherTheorems.TangleCobordism
