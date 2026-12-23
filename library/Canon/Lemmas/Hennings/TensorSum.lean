/-
Sums of products of words depend on the legs of the crossings only through their tensor.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Fintype.BigOperators

/-!
# The legs of the crossings enter a Hennings sum through their tensor

The Hennings algorithm puts two legs `x` and `y` of a two-tensor on the two strands of every
crossing, reads a word off every walk, applies a linear form to every word and multiplies the
values.  When every strand of every crossing is passed exactly once by the walks, the product is
linear in each leg, so it is the value of a linear form at `x ⊗ y`; the sum over the terms
`s j ⊗ t j` of a presentation of a two-tensor `R = ∑ j, s j ⊗ t j` then depends on `R` only.

## Main definitions

* `Hennings.legBead`: the bead of a passage when every crossing carries two elements.
* `Hennings.wordsValue`: the product over the walks of the values of a linear form at the words.
* `Hennings.legSum`: the sum over the indices of the crossings, for legs that may depend on the
  crossing.

## Main results

* `Hennings.exists_linearMap_wordsValue`: the product is linear in a bead that is met once.
* `Hennings.exists_linearMap_wordsValue_legBead`: the product is a linear form in the tensor of
  the two legs of a crossing.
* `Hennings.legSum_update`: changing the presentation of the tensor at one crossing does not
  change the sum.
* `Hennings.sum_wordsValue_eq_of_sum_tmul_eq`: two presentations of one tensor, over any two
  index types, give the same sum.
-/

namespace Hennings

open TensorProduct

variable {k H : Type*} [CommRing k] [Ring H] [Algebra k H]

/-- The bead of the passage `p = (c, o, h)` when the crossing `c < M` carries the element `a c`
on its overpassing strand and `b c` on its underpassing one, and the passage `p` applies the
linear map `Φ p` to the element that it meets; a passage through no crossing has the bead `1`. -/
def legBead {M : ℕ} (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (a b : Fin M → H) (p : ℕ × Bool × ℤ) : H :=
  if h : p.1 < M then Φ p (if p.2.1 then a ⟨p.1, h⟩ else b ⟨p.1, h⟩) else 1

/-- The product, over the walks `gs`, of the values of the form `lam` at the words: the word of
the walk `g` is the product of the beads `β p` of its passages `L g`, times `z g`. -/
def wordsValue {γ P : Type*} (lam : H →ₗ[k] k) (L : γ → List P) (z : γ → H) (β : P → H)
    (gs : List γ) : k :=
  (gs.map fun g => lam (((L g).map β).prod * z g)).prod

/-- A product over a list with no passage of the class does not depend on the element `x`. -/
theorem prod_map_ite_eq_of_countP_eq_zero {P : Type*} (C : P → Bool) (φ : P → H →ₗ[k] H)
    (β₀ : P → H) (l : List P) (h : l.countP C = 0) (x : H) :
    (l.map fun p => if C p then φ p x else β₀ p).prod = (l.map β₀).prod := by
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' : ¬ C p = true := by
    rw [List.countP_eq_zero] at h
    exact h p hp
  simp [hp']

/-- A product over a list with exactly one passage of the class is linear in the element `x`. -/
theorem exists_linearMap_prod_map_ite {P : Type*} (C : P → Bool) (φ : P → H →ₗ[k] H)
    (β₀ : P → H) (l : List P) (h : l.countP C = 1) :
    ∃ Λ : H →ₗ[k] H, ∀ x : H, (l.map fun p => if C p then φ p x else β₀ p).prod = Λ x := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases hp : C p = true
    · have h0 : l.countP C = 0 := by
        rw [List.countP_cons_of_pos hp] at h
        omega
      refine ⟨LinearMap.mulRight k (l.map β₀).prod ∘ₗ φ p, fun x => ?_⟩
      rw [List.map_cons, List.prod_cons, prod_map_ite_eq_of_countP_eq_zero C φ β₀ l h0 x]
      simp [hp]
    · have h1 : l.countP C = 1 := by
        rw [List.countP_cons_of_neg hp] at h
        exact h
      obtain ⟨Λ, hΛ⟩ := ih h1
      refine ⟨LinearMap.mulLeft k (β₀ p) ∘ₗ Λ, fun x => ?_⟩
      rw [List.map_cons, List.prod_cons, hΛ x]
      simp [hp]

/-- The value of the walks `g :: gs` is the value of the word of `g` times the value of `gs`. -/
theorem wordsValue_cons {γ P : Type*} (lam : H →ₗ[k] k) (L : γ → List P) (z : γ → H)
    (β : P → H) (g : γ) (gs : List γ) :
    wordsValue lam L z β (g :: gs) =
      lam (((L g).map β).prod * z g) * wordsValue lam L z β gs := by
  simp [wordsValue]

/-- The value of the walks does not depend on `x` when no passage of theirs is in the class. -/
theorem wordsValue_ite_eq_of_countP_eq_zero {γ P : Type*} (lam : H →ₗ[k] k) (L : γ → List P)
    (z : γ → H) (C : P → Bool) (φ : P → H →ₗ[k] H) (β₀ : P → H) (gs : List γ)
    (h : (gs.flatMap L).countP C = 0) (x : H) :
    wordsValue lam L z (fun p => if C p then φ p x else β₀ p) gs = wordsValue lam L z β₀ gs := by
  unfold wordsValue
  congr 1
  apply List.map_congr_left
  intro g hg
  have hg0 : (L g).countP C = 0 := by
    rw [List.countP_eq_zero] at h ⊢
    intro p hp
    exact h p (List.mem_flatMap.mpr ⟨g, hg, hp⟩)
  rw [prod_map_ite_eq_of_countP_eq_zero C φ β₀ (L g) hg0 x]

/-- The beads with `x` on the overpassing strand of `c`: the overpassages of `c` split off. -/
theorem legBead_update_over {M : ℕ} (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (a b : Fin M → H)
    (c : Fin M) (x : H) :
    legBead Φ (Function.update a c x) b =
      fun p => if decide (p.1 = c.val ∧ p.2.1 = true) then Φ p x
        else legBead Φ (Function.update a c 0) b p := by
  funext p
  unfold legBead
  by_cases h : p.1 < M
  · by_cases ho : p.2.1 = true
    · by_cases hc : p.1 = c.val
      · simp [ho, hc]
      · have hcc : (⟨p.1, h⟩ : Fin M) ≠ c := fun e => hc (congrArg Fin.val e)
        simp [h, ho, hc, Function.update_of_ne hcc]
    · simp [h, ho]
  · have hc : p.1 ≠ c.val := fun e => h (e ▸ c.isLt)
    simp [h, hc]

/-- The beads with `y` on the underpassing strand of `c`: the underpassages of `c` split off. -/
theorem legBead_update_under {M : ℕ} (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (a b : Fin M → H)
    (c : Fin M) (y : H) :
    legBead Φ a (Function.update b c y) =
      fun p => if decide (p.1 = c.val ∧ p.2.1 = false) then Φ p y
        else legBead Φ a (Function.update b c 0) p := by
  funext p
  unfold legBead
  by_cases h : p.1 < M
  · by_cases ho : p.2.1 = true
    · simp [h, ho]
    · by_cases hc : p.1 = c.val
      · simp [ho, hc]
      · have hcc : (⟨p.1, h⟩ : Fin M) ≠ c := fun e => hc (congrArg Fin.val e)
        simp [h, ho, hc, Function.update_of_ne hcc]
  · have hc : p.1 ≠ c.val := fun e => h (e ▸ c.isLt)
    simp [h, hc]

/-- If exactly one passage of the walks belongs to a class `C`, the product of the values of
`lam` at the words is a linear form in the element `x` to which that passage applies its linear
map, the beads of the other passages being fixed. -/
theorem exists_linearMap_wordsValue {γ P : Type*} (lam : H →ₗ[k] k) (L : γ → List P)
    (z : γ → H) (C : P → Bool) (φ : P → H →ₗ[k] H) (β₀ : P → H) (gs : List γ)
    (hC : (gs.flatMap L).countP C = 1) :
    ∃ Λ : H →ₗ[k] k, ∀ x : H,
      wordsValue lam L z (fun p => if C p then φ p x else β₀ p) gs = Λ x := by
  induction gs with
  | nil => simp at hC
  | cons g gs ih =>
    rw [List.flatMap_cons, List.countP_append] at hC
    by_cases hg : (L g).countP C = 0
    · have hrest : (gs.flatMap L).countP C = 1 := by omega
      obtain ⟨Λ, hΛ⟩ := ih hrest
      refine ⟨lam (((L g).map β₀).prod * z g) • Λ, fun x => ?_⟩
      rw [wordsValue_cons, prod_map_ite_eq_of_countP_eq_zero C φ β₀ (L g) hg x, hΛ x]
      simp
    · have hg1 : (L g).countP C = 1 := by omega
      have hrest : (gs.flatMap L).countP C = 0 := by omega
      obtain ⟨Λ', hΛ'⟩ := exists_linearMap_prod_map_ite C φ β₀ (L g) hg1
      refine ⟨wordsValue lam L z β₀ gs • (lam ∘ₗ LinearMap.mulRight k (z g) ∘ₗ Λ'),
        fun x => ?_⟩
      rw [wordsValue_cons, wordsValue_ite_eq_of_countP_eq_zero lam L z C φ β₀ gs hrest x,
        hΛ' x]
      simp [mul_comm]

/-- If the walks pass the crossing `c` exactly once over and exactly once under, the product of
the values of `lam` at the words is a linear form in the tensor `x ⊗ y` of the two legs `x` and
`y` put on the crossing `c`, the legs of the other crossings being fixed. -/
theorem exists_linearMap_wordsValue_legBead {γ : Type*} {M : ℕ} (lam : H →ₗ[k] k)
    (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H) (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (c : Fin M)
    (hc : ∀ o : Bool, (gs.flatMap L).countP (fun p => decide (p.1 = c.val ∧ p.2.1 = o)) = 1)
    (a b : Fin M → H) :
    ∃ T : H ⊗[k] H →ₗ[k] k, ∀ x y : H,
      wordsValue lam L z (legBead Φ (Function.update a c x) (Function.update b c y)) gs =
        T (x ⊗ₜ[k] y) := by
  have hx : ∀ y : H, ∃ Λ : H →ₗ[k] k, ∀ x : H,
      wordsValue lam L z (legBead Φ (Function.update a c x) (Function.update b c y)) gs =
        Λ x := by
    intro y
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_wordsValue lam L z
      (fun p => decide (p.1 = c.val ∧ p.2.1 = true)) Φ
      (legBead Φ (Function.update a c 0) (Function.update b c y)) gs (hc true)
    refine ⟨Λ, fun x => ?_⟩
    rw [legBead_update_over Φ a (Function.update b c y) c x]
    exact hΛ x
  have hy : ∀ x : H, ∃ Λ : H →ₗ[k] k, ∀ y : H,
      wordsValue lam L z (legBead Φ (Function.update a c x) (Function.update b c y)) gs =
        Λ y := by
    intro x
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_wordsValue lam L z
      (fun p => decide (p.1 = c.val ∧ p.2.1 = false)) Φ
      (legBead Φ (Function.update a c x) (Function.update b c 0)) gs (hc false)
    refine ⟨Λ, fun y => ?_⟩
    rw [legBead_update_under Φ (Function.update a c x) b c y]
    exact hΛ y
  refine ⟨TensorProduct.lift (LinearMap.mk₂ k
    (fun x y => wordsValue lam L z
      (legBead Φ (Function.update a c x) (Function.update b c y)) gs)
    (fun x x' y => by
      obtain ⟨Λ, hΛ⟩ := hx y
      rw [hΛ, hΛ, hΛ, map_add])
    (fun r x y => by
      obtain ⟨Λ, hΛ⟩ := hx y
      rw [hΛ, hΛ, map_smul])
    (fun x y y' => by
      obtain ⟨Λ, hΛ⟩ := hy x
      rw [hΛ, hΛ, hΛ, map_add])
    (fun r x y => by
      obtain ⟨Λ, hΛ⟩ := hy x
      rw [hΛ, hΛ, map_smul])), fun x y => ?_⟩
  rw [TensorProduct.lift.tmul]
  rfl

/-- The sum over the indices when the crossing `c` carries the legs `X c j` and `Y c j`. -/
def legSum {γ κ : Type*} [Fintype κ] {M : ℕ} (lam : H →ₗ[k] k)
    (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H) (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (X Y : Fin M → κ → H) : k :=
  ∑ f : Fin M → κ,
    wordsValue lam L z (legBead Φ (fun c => X c (f c)) (fun c => Y c (f c))) gs

/-- The legs of a family changed at the crossing `c₀`, at an index function split at `c₀`. -/
theorem update_funSplitAt_symm {κ : Type*} {M : ℕ} (c₀ : Fin M) (X : Fin M → κ → H)
    (u : κ → H) (j : κ) (f' : {c // c ≠ c₀} → κ) :
    (fun c => Function.update X c₀ u c ((Equiv.funSplitAt c₀ κ).symm (j, f') c)) =
      Function.update (fun c => if h : c = c₀ then 0 else X c (f' ⟨c, h⟩)) c₀ (u j) := by
  funext c
  by_cases hcc : c = c₀
  · subst hcc
    simp [Equiv.funSplitAt_symm_apply]
  · simp [Equiv.funSplitAt_symm_apply, hcc]

/-- The sum, with the legs changed at the crossing `c₀`, taken first over the index of `c₀`. -/
theorem legSum_update_eq {γ κ : Type*} [Fintype κ] {M : ℕ} (lam : H →ₗ[k] k)
    (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H) (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (c₀ : Fin M) (X Y : Fin M → κ → H) (u v : κ → H) :
    legSum lam L z Φ gs (Function.update X c₀ u) (Function.update Y c₀ v) =
      ∑ f' : {c // c ≠ c₀} → κ, ∑ j, wordsValue lam L z (legBead Φ
        (Function.update (fun c => if h : c = c₀ then 0 else X c (f' ⟨c, h⟩)) c₀ (u j))
        (Function.update (fun c => if h : c = c₀ then 0 else Y c (f' ⟨c, h⟩)) c₀ (v j))) gs := by
  unfold legSum
  rw [← (Equiv.funSplitAt c₀ κ).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun j _ => ?_
  rw [update_funSplitAt_symm, update_funSplitAt_symm]

/-- Changing the presentation of the tensor at one crossing does not change the sum. -/
theorem legSum_update {γ κ : Type*} [Fintype κ] {M : ℕ} (lam : H →ₗ[k] k)
    (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H) (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (c₀ : Fin M)
    (hc : ∀ o : Bool, (gs.flatMap L).countP (fun p => decide (p.1 = c₀.val ∧ p.2.1 = o)) = 1)
    (X Y : Fin M → κ → H) (s t s' t' : κ → H)
    (h : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) :
    legSum lam L z Φ gs (Function.update X c₀ s) (Function.update Y c₀ t) =
      legSum lam L z Φ gs (Function.update X c₀ s') (Function.update Y c₀ t') := by
  rw [legSum_update_eq, legSum_update_eq]
  refine Finset.sum_congr rfl fun f' _ => ?_
  obtain ⟨T, hT⟩ := exists_linearMap_wordsValue_legBead lam L z Φ gs c₀ hc
    (fun c => if h : c = c₀ then 0 else X c (f' ⟨c, h⟩))
    (fun c => if h : c = c₀ then 0 else Y c (f' ⟨c, h⟩))
  simp only [hT]
  rw [← map_sum, ← map_sum, h]

/-- A term with a zero leg on the overpassing strand of a crossing vanishes. -/
theorem wordsValue_legBead_eq_zero {γ : Type*} {M : ℕ} (lam : H →ₗ[k] k)
    (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H) (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (c : Fin M)
    (hc : ∀ o : Bool, (gs.flatMap L).countP (fun p => decide (p.1 = c.val ∧ p.2.1 = o)) = 1)
    (a b : Fin M → H) (ha : a c = 0) : wordsValue lam L z (legBead Φ a b) gs = 0 := by
  obtain ⟨T, hT⟩ := exists_linearMap_wordsValue_legBead lam L z Φ gs c hc a b
  have h1 : Function.update a c 0 = a := by rw [← ha, Function.update_eq_self]
  have h2 := hT 0 (b c)
  rw [h1, Function.update_eq_self, zero_tmul, map_zero] at h2
  exact h2

/-- The indices at which the legs on the overpassing strands vanish can be left out. -/
theorem sum_wordsValue_comp_of_injective {γ κ ι : Type*} [Fintype κ] [Fintype ι] {M : ℕ}
    (lam : H →ₗ[k] k) (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H)
    (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (hc : ∀ (c : Fin M) (o : Bool),
      (gs.flatMap L).countP (fun p => decide (p.1 = c.val ∧ p.2.1 = o)) = 1)
    (e : ι → κ) (he : Function.Injective e) (S T : κ → H)
    (hS : ∀ j, j ∉ Set.range e → S j = 0) :
    ∑ f : Fin M → κ,
        wordsValue lam L z (legBead Φ (fun c => S (f c)) (fun c => T (f c))) gs =
      ∑ f : Fin M → ι,
        wordsValue lam L z (legBead Φ (fun c => S (e (f c))) (fun c => T (e (f c)))) gs := by
  symm
  refine Fintype.sum_of_injective (fun f c => e (f c)) ?_ _ _ ?_ fun f => rfl
  · intro f g hfg
    funext c
    exact he (congrFun hfg c)
  · intro f hf
    have hex : ∃ c, f c ∉ Set.range e := by
      by_contra hne
      simp only [not_exists, not_not] at hne
      choose g hg using hne
      exact hf ⟨g, funext hg⟩
    obtain ⟨c, hcf⟩ := hex
    exact wordsValue_legBead_eq_zero lam L z Φ gs c (hc c) _ _ (hS _ hcf)

/-- If the walks pass every crossing exactly once over and exactly once under, two presentations
`∑ j, s j ⊗ t j = ∑ j, s' j ⊗ t' j` of one two-tensor over the same index type give the same sum,
over the indices of the crossings, of the products of the values of `lam` at the words. -/
theorem sum_wordsValue_eq_of_sum_tmul_eq_of_index {γ κ : Type*} [Fintype κ] {M : ℕ}
    (lam : H →ₗ[k] k) (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H)
    (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (hc : ∀ (c : Fin M) (o : Bool),
      (gs.flatMap L).countP (fun p => decide (p.1 = c.val ∧ p.2.1 = o)) = 1)
    (s t s' t' : κ → H) (h : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) :
    ∑ f : Fin M → κ,
        wordsValue lam L z (legBead Φ (fun c => s (f c)) (fun c => t (f c))) gs =
      ∑ f : Fin M → κ,
        wordsValue lam L z (legBead Φ (fun c => s' (f c)) (fun c => t' (f c))) gs := by
  have hA : ∀ A : Finset (Fin M),
      legSum lam L z Φ gs (fun _ : Fin M => s) (fun _ => t) =
        legSum lam L z Φ gs (fun c => if c ∈ A then s' else s)
          (fun c => if c ∈ A then t' else t) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert c₀ A hcA ih =>
      have e1 : ∀ u u' : κ → H, (fun c => if c ∈ A then u' else u) =
          Function.update (fun c => if c ∈ A then u' else u) c₀ u := by
        intro u u'
        rw [eq_comm, Function.update_eq_self_iff, if_neg hcA]
      have e2 : ∀ u u' : κ → H, (fun c => if c ∈ insert c₀ A then u' else u) =
          Function.update (fun c => if c ∈ A then u' else u) c₀ u' := by
        intro u u'
        funext c
        by_cases hcc : c = c₀
        · subst hcc
          simp
        · simp [hcc]
      have h3 := legSum_update lam L z Φ gs c₀ (hc c₀) (fun c => if c ∈ A then s' else s)
        (fun c => if c ∈ A then t' else t) s t s' t' h
      rw [← e1 s s', ← e1 t t'] at h3
      rw [ih, e2 s s', e2 t t', h3]
  have hU := hA Finset.univ
  simpa [legSum] using hU

/-- If the walks pass every crossing exactly once over and exactly once under, two presentations
`∑ j, s j ⊗ t j = ∑ j, s' j ⊗ t' j` of one two-tensor, over any two index types, give the same
sum, over the indices of the crossings, of the products of the values of `lam` at the words. -/
theorem sum_wordsValue_eq_of_sum_tmul_eq {γ ι ι' : Type*} [Fintype ι] [Fintype ι'] {M : ℕ}
    (lam : H →ₗ[k] k) (L : γ → List (ℕ × Bool × ℤ)) (z : γ → H)
    (Φ : ℕ × Bool × ℤ → H →ₗ[k] H) (gs : List γ)
    (hc : ∀ (c : Fin M) (o : Bool),
      (gs.flatMap L).countP (fun p => decide (p.1 = c.val ∧ p.2.1 = o)) = 1)
    (s t : ι → H) (s' t' : ι' → H) (h : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) :
    ∑ f : Fin M → ι,
        wordsValue lam L z (legBead Φ (fun c => s (f c)) (fun c => t (f c))) gs =
      ∑ f : Fin M → ι',
        wordsValue lam L z (legBead Φ (fun c => s' (f c)) (fun c => t' (f c))) gs := by
  have h1 := sum_wordsValue_eq_of_sum_tmul_eq_of_index lam L z Φ gs hc
    (Sum.elim s 0) (Sum.elim t 0) (Sum.elim 0 s') (Sum.elim 0 t')
    (by simpa [Fintype.sum_sum_type] using h)
  rw [sum_wordsValue_comp_of_injective lam L z Φ gs hc Sum.inl Sum.inl_injective (Sum.elim s 0)
      (Sum.elim t 0) (by rintro (j | j) hj <;> simp at hj ⊢),
    sum_wordsValue_comp_of_injective lam L z Φ gs hc Sum.inr Sum.inr_injective (Sum.elim 0 s')
      (Sum.elim 0 t') (by rintro (j | j) hj <;> simp at hj ⊢)] at h1
  exact h1

end Hennings
