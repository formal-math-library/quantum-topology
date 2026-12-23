/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.FlipBack

/-!
# A flip undone in every order of its corners

The four corners of a flip are named by their places round the quadrilateral, the first diagonal
between `1` and `3` and the second between `0` and `2`, and any linear order of the places says
how the labels and states are read.  The negative weight in these places times the positive one,
summed over the label of the second diagonal and the states of its two triangles, gives the
identity on the label and states at the first diagonal, divided by its dimension.

## Main results

* `StateSum.labelledState_eq_of_eq`: the states of a triangle see only its own state.
* `StateSum.tr_labelledState`: dual states are dual in every order of the corners.
* `StateSum.weightAt_id_labelledState`: the weight read in the places of an order.
* `StateSum.sum_negWeightAt_mul_posWeightAt`: the flip undone in any order of the places.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁ w

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  {J : Type*} (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The labels of a tetrahedron in the order `01, 02, 12, 23, 13, 03` of the pairs, by cases on
the numbers of the two corners, so that they are read off one by one and cheaply. -/
def placeLabels (a b c d e f : J) (x y : Fin 4) : J :=
  Nat.casesOn x.val
    (Nat.casesOn y.val a fun y => Nat.casesOn y a fun y => Nat.casesOn y b fun _ => f)
    fun x => Nat.casesOn x
      (Nat.casesOn y.val a fun y => Nat.casesOn y a fun y => Nat.casesOn y c fun _ => e)
      fun x => Nat.casesOn x
        (Nat.casesOn y.val b fun y => Nat.casesOn y c fun y => Nat.casesOn y c fun _ => d)
        fun _ => Nat.casesOn y.val f fun y => Nat.casesOn y e fun _ => d

omit [Linear k C] [Preadditive C] [MonoidalCategory C] in
/-- These labels are those of `pairsFour`. -/
theorem placeLabels_eq_pairsFour (a b c d e f : J) :
    placeLabels a b c d e f = pairsFour a b c d e f := by
  funext x y
  fin_cases x <;> fin_cases y <;> rfl

section States

variable {V : Type w} [LinearOrder V] (χ : V → V → J)

/-- **The states of a triangle see only its own state.** -/
theorem labelledState_eq_of_eq {s s' : V → V → V → I₀} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z)
    (h : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} → s a b c = s' a b c) :
    labelledState S S' D χ B B' s x y z hxy hxz hyz =
      labelledState S S' D χ B B' s' x y z hxy hxz hyz := by
  unfold labelledState EdgeObjects.toOrder
  split_ifs
  all_goals
    beta_reduce
    rw [h _ _ _ _ _ (by ext; simp [or_comm, or_left_comm])]
    all_goals first | assumption | order

omit [LinearOrder V] in
/-- The trace of a pair of morphisms with renamed objects. -/
theorem tr_eqToHom {a b c a' b' c' : C} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (f : b ⟶ a ⊗ c) (g : a ⊗ c ⟶ b) :
    tr b' ((eqToHom hb ≫ f ≫ (eqToHom ha.symm ⊗ₘ eqToHom hc.symm)) ≫
      (eqToHom ha ⊗ₘ eqToHom hc) ≫ g ≫ eqToHom hb.symm) = tr b (f ≫ g) := by
  subst ha hb hc
  simp

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  [DecidableEq I₀]

include hcyc

/-- **Dual states are dual in every order of the corners.** -/
theorem tr_labelledState {i i' : I₀} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} →
      tr _ (B (χ b c) (χ a c) (χ a b) i ≫ B' (χ b c) (χ a c) (χ a b) i') =
          (if i = i' then 1 else 0) ∧
        tr _ (B (χ b c) (χ a c) (χ a b) i' ≫ B' (χ b c) (χ a c) (χ a b) i) =
          if i = i' then 1 else 0) :
    tr _ ((labelledState S S' D χ B B' (fun _ _ _ => i) x y z hxy hxz hyz).1 ≫
      (labelledState S S' D χ B B' (fun _ _ _ => i') x y z hxy hxz hyz).2) =
        if i = i' then 1 else 0 := by
  have key : ∀ (a b c : V) (hab : a < b) (hbc : b < c) (m m' : I₀),
      tr _ ((increasingState S S' D χ B B' a b c hab hbc m).1 ≫
        (increasingState S S' D χ B B' a b c hab hbc m').2) =
      tr _ (B (χ b c) (χ a c) (χ a b) m ≫ B' (χ b c) (χ a c) (χ a b) m') :=
    fun a b c hab hbc m m' => tr_eqToHom (edgeObject_of_lt S S' χ hbc)
      (edgeObject_of_lt S S' χ (hab.trans hbc)) (edgeObject_of_lt S S' χ hab) _ _
  set δ : k := if i = i' then 1 else 0
  unfold labelledState EdgeObjects.toOrder
  split_ifs
  all_goals
    simp only [EdgeObjects.tr_swapFirst hcyc, EdgeObjects.tr_swapLast hcyc]
    rw [key]
    first | refine (h _ _ _ ?_ ?_ ?_).1 | refine (h _ _ _ ?_ ?_ ?_).2
    all_goals first | assumption | order | (ext; simp [or_comm, or_left_comm])

end States

section Places

variable [L : LinearOrder (Fin 4)] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype I₀]
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hB hsep

/-- **The weight in the places of an order**: when `τ` puts the places in their order, the weight
in the places is that of the labels read along `τ`, the sign changed by the parity of `τ`. -/
theorem weightAt_id_labelledState (σ : Bool) (τ : Equiv.Perm (Fin 4))
    (hτ : ∀ p q : Fin 4, L.lt p q ↔ (τ p).val < (τ q).val) (χ : Fin 4 → Fin 4 → J)
    (s : Fin 4 → Fin 4 → Fin 4 → I₀) :
    (labelledEdges S S' D χ).weightAt (labelledState S S' D χ B B' s) σ
        (id : Fin 4 → Fin 4) Function.injective_id =
      (if xor σ (decide (Equiv.Perm.sign τ = -1)) then (categoryLabelModel tr S B B' hB).gp
        else (categoryLabelModel tr S B B' hB).gn)
        (χ (τ.symm 0) (τ.symm 1)) (χ (τ.symm 0) (τ.symm 2)) (χ (τ.symm 1) (τ.symm 2))
        (χ (τ.symm 2) (τ.symm 3)) (χ (τ.symm 1) (τ.symm 3)) (χ (τ.symm 0) (τ.symm 3))
        (s (τ.symm 1) (τ.symm 2) (τ.symm 3)) (s (τ.symm 0) (τ.symm 2) (τ.symm 3))
        (s (τ.symm 0) (τ.symm 1) (τ.symm 3)) (s (τ.symm 0) (τ.symm 1) (τ.symm 2)) := by
  have hT : (labelledEdges S S' D χ).IsEquivariant (labelledState S S' D χ B B' s) :=
    EdgeObjects.isEquivariant_toOrder _ hcyc hsep _
  have h₁ := hT.weightAt_perm (O := labelledEdges S S' D χ) hcyc τ
    (xor σ (decide (Equiv.Perm.sign τ = -1))) τ.symm τ.symm.injective
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h₁
  have hid : (τ.symm : Fin 4 → Fin 4) ∘ τ = id := funext τ.symm_apply_apply
  simp only [hid] at h₁
  exact h₁.trans (weightAt_labelledState S S' D χ B B' hB _ τ.symm
    (fun p q hpq => (hτ (τ.symm p) (τ.symm q)).2 (by
      rw [τ.apply_symm_apply, τ.apply_symm_apply]; exact hpq)) s)

end Places

section Undone

variable [LinearOrder (Fin 4)] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype I₀]
  [DecidableEq J] [DecidableEq I₀]
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hcyc hB

/-- **A flip undone in any order of the places.** -/
theorem sum_negWeightAt_mul_posWeightAt (e01 e12 e23 e03 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr _ (𝟙 ((labelledEdges S S' D (placeLabels e01 j e12 e23 x e03)).obj 0 2)) •
        ∑ i, (labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' (fun _ _ _ => i) 0 1 2
              (by decide) (by decide) (by decide)).2 ≫
          (labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' (fun _ _ _ => i) 0 1 2
              (by decide) (by decide) (by decide)).1 =
      𝟙 ((labelledEdges S S' D (placeLabels e01 x e12 e23 x e03)).obj 1 2 ⊗
        (labelledEdges S S' D (placeLabels e01 x e12 e23 x e03)).obj 0 1))
    (hend : ∀ m (g : (labelledEdges S S' D (placeLabels e01 x e12 e23 m e03)).obj 1 3 ⟶
      (labelledEdges S S' D (placeLabels e01 x e12 e23 m e03)).obj 1 3), ∃ a : k, a • 𝟙 _ = g)
    (horth : ∀ m m', m ≠ m' →
      ∀ g : (labelledEdges S S' D (placeLabels e01 x e12 e23 m e03)).obj 1 3 ⟶
      (labelledEdges S S' D (placeLabels e01 x e12 e23 m' e03)).obj 1 3, g = 0)
    (hd : tr _ (𝟙 ((labelledEdges S S' D (placeLabels e01 x e12 e23 x e03)).obj 1 3)) ≠ 0)
    (s t s' t' : I₀)
    (hs : x = x' → tr _ ((labelledState S S' D (placeLabels e01 x e12 e23 x e03) B B'
          (fun _ _ _ => s) 1 2 3 (by decide) (by decide) (by decide)).1 ≫
        (labelledState S S' D (placeLabels e01 x e12 e23 x e03) B B'
          (fun _ _ _ => s') 1 2 3 (by decide) (by decide) (by decide)).2) =
      if s = s' then 1 else 0)
    (ht : x = x' → tr _ ((labelledState S S' D (placeLabels e01 x e12 e23 x e03) B B'
          (fun _ _ _ => t) 0 1 3 (by decide) (by decide) (by decide)).1 ≫
        (labelledState S S' D (placeLabels e01 x e12 e23 x e03) B B'
          (fun _ _ _ => t') 0 1 3 (by decide) (by decide) (by decide)).2) =
      if t = t' then 1 else 0) :
    ∑ j ∈ A, tr _ (𝟙 ((labelledEdges S S' D (placeLabels e01 j e12 e23 x e03)).obj 0 2)) *
      ∑ i, ∑ l,
        (labelledEdges S S' D (placeLabels e01 j e12 e23 x e03)).weightAt
            (labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' (statesFour s i t l))
            false (id : Fin 4 → Fin 4) Function.injective_id *
          (labelledEdges S S' D (placeLabels e01 j e12 e23 x' e03)).weightAt
            (labelledState S S' D (placeLabels e01 j e12 e23 x' e03) B B' (statesFour s' i t' l))
            true (id : Fin 4 → Fin 4) Function.injective_id =
      if x = x' ∧ s = s' ∧ t = t'
      then (tr _ (𝟙 ((labelledEdges S S' D (placeLabels e01 x e12 e23 x e03)).obj 1 3)))⁻¹
      else 0 := by
  let O := fun j m => labelledEdges S S' D (placeLabels e01 j e12 e23 m e03)
  let T := fun j m (i : I₀) => labelledState S S' D (placeLabels e01 j e12 e23 m e03) B B'
    fun _ _ _ => i
  have state : ∀ (j m : J) (i₀ i₁ i₂ i₃ : I₀) (p q r u : Fin 4) (h : p ≠ q) (h' : p ≠ r)
      (h'' : q ≠ r), u = 2 - (p + q + r) →
      labelledState S S' D (placeLabels e01 j e12 e23 m e03) B B'
          (statesFour i₀ i₁ i₂ i₃) p q r h h' h'' = T j m (![i₀, i₁, i₂, i₃] u) p q r h h' h'' := by
    intro j m i₀ i₁ i₂ i₃ p q r u h h' h'' hu
    refine labelledState_eq_of_eq S S' D B B' _ h h' h'' fun a b c hab hbc hset => ?_
    have hsum : a + b + c = p + q + r := by
      have e : ({a, b, c} : Finset (Fin 4)) = {p, q, r} :=
        Finset.coe_injective (by simpa using hset)
      have e' := congrArg (fun F : Finset (Fin 4) => F.sum id) e
      beta_reduce at e'
      have hab' : a ≠ b := ne_of_irrefl hab
      have hbc' : b ≠ c := ne_of_irrefl hbc
      have hac' : a ≠ c := ne_of_irrefl (_root_.trans hab hbc)
      rw [Finset.sum_insert (by simp [hab', hac']),
        Finset.sum_insert (by simp [hbc']), Finset.sum_singleton,
        Finset.sum_insert (by simp [h, h']), Finset.sum_insert (by simp [h'']),
        Finset.sum_singleton] at e'
      simpa [add_assoc] using e'
    show ![i₀, i₁, i₂, i₃] (2 - (a + b + c)) = ![i₀, i₁, i₂, i₃] u
    rw [hsum, ← hu]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl ?_)
    ((StateSum.sum_negWeight_mul_posWeight_eq_tr tr A
      (b := fun j => (O j x).obj 0 2) (a := (O x x).obj 0 1) (e := (O x x).obj 1 3)
      (e' := (O x x').obj 1 3) (c := (O x x).obj 1 2) (d := (O x x).obj 2 3)
      (f := (O x x).obj 0 3)
      (fun j i => (T j x i 0 2 3 (by decide) (by decide) (by decide)).1)
      (fun j i => (T j x i 0 2 3 (by decide) (by decide) (by decide)).2)
      (fun j i => (T j x i 0 1 2 (by decide) (by decide) (by decide)).1)
      (fun j i => (T j x i 0 1 2 (by decide) (by decide) (by decide)).2)
      hcompl
      (fun j _ => isDualPair_labelledState S S' D (placeLabels e01 j e12 e23 x e03) B B' hB hcyc
        (fun i _ _ _ => i) (by decide) (by decide) (by decide)
        fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun _ => rfl⟩)
      (T x x s 1 2 3 (by decide) (by decide) (by decide)).1
      (T x x t 0 1 3 (by decide) (by decide) (by decide)).1
      (T x x' s' 1 2 3 (by decide) (by decide) (by decide)).2
      (T x x' t' 0 1 3 (by decide) (by decide) (by decide)).2).trans
    ((tr_comp_whiskerRight_comp (tr := tr) (T := fun m => (O x m).obj 1 3)
      (f := (O x x).obj 0 3) (d := (O x x).obj 0 1)
      (Z := (O x x).obj 2 3 ⊗ (O x x).obj 1 2) hend horth
      (fun m i => (T x m i 0 1 3 (by decide) (by decide) (by decide)).1)
      (fun m i => (T x m i 0 1 3 (by decide) (by decide) (by decide)).2)
      (fun m i => (T x m i 1 2 3 (by decide) (by decide) (by decide)).1)
      (fun m i => (T x m i 1 2 3 (by decide) (by decide) (by decide)).2)
      x x' t t' s s' hd ht hs).trans ?_))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [EdgeObjects.weightAt, EdgeObjects.tetWeight, id, Bool.false_eq_true, if_false,
      if_true, state _ _ _ _ _ _ 1 2 3 0 _ _ _ (by decide),
      state _ _ _ _ _ _ 0 2 3 1 _ _ _ (by decide), state _ _ _ _ _ _ 0 1 3 2 _ _ _ (by decide),
      state _ _ _ _ _ _ 0 1 2 3 _ _ _ (by decide), Matrix.cons_val]
    rfl
  · simp only [and_comm]
    rfl

end Undone

end StateSum
