/-
The saddle between two cubes of resolutions, with Khovanov's structure constants.
-/
import Canon.Lemmas.Khovanov.LeeCubeProd

/-!
# Khovanov's saddle on abstract cubes of resolutions

Setting of `Canon/Lemmas/Khovanov/CubeCommutes.lean`, with integer coefficients and the structure
constants of `ℤ[x]/(x ^ 2)`.  Let two cubes have the same states, points and pairs of points at
the crossings, and let the circles of the second be those of the first with the circles through
`u` and `w` merged or cut.

## Main results

* `KhovanovB.CubeCommutes.saddle_mul_saddle`: a merge followed by the split back is the sum of
  the multiplications by `x` at the two points;
* `KhovanovB.CubeCommutes.khovanovMatrix_mul_saddle`: the saddle commutes with the differentials;
* `KhovanovB.CubeCommutes.xMul_prod_inl`, `KhovanovB.CubeCommutes.xMul_prod_inr`: multiplication
  by `x` at a point of one factor of a product cube;
* `KhovanovB.CubeCommutes.vecMul_box_khovanovMatrix`: the Leibniz rule on a product cube.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset

variable {n : ℕ} {X : Type*} [Fintype X] {CircA CircB : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (CircA s)] [∀ s, Fintype (CircA s)]
  [∀ s, DecidableEq (CircB s)] [∀ s, Fintype (CircB s)]

/-- The matrix of Khovanov's differential of an abstract cube. -/
def khovanovMatrix (c : ∀ s, X → CircA s) (p q : Fin n → X) :
    Matrix (Σ s : Fin n → Bool, CircA s → Bool) (Σ s : Fin n → Bool, CircA s → Bool) ℤ :=
  fun x y => cubeIncidence c p q mulCoeff comulCoeff x y

/-- The matrix of Khovanov's saddle from one cube to another with the same states, for the
strands through `u` and `w`. -/
def saddle (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X) :
    Matrix (Σ s : Fin n → Bool, CircA s → Bool) (Σ s : Fin n → Bool, CircB s → Bool) ℤ :=
  fun x y => if y.1 = x.1 then edgeCoeff (cA x.1) (cB y.1) u w mulCoeff comulCoeff x.2 y.2 else 0

/-- The matrix of multiplication by `x` on the circle through the point `e`. -/
def xMul (c : ∀ s, X → CircA s) (e : X) :
    Matrix (Σ s : Fin n → Bool, CircA s → Bool) (Σ s : Fin n → Bool, CircA s → Bool) ℤ :=
  fun x z =>
    if x.2 (c x.1 e) = false ∧ z = ⟨x.1, Function.update x.2 (c x.1 e) true⟩ then 1 else 0

/-- The variable of a point carries the image of an enhanced state to the image of the enhanced
state with the circle of the point relabelled `x`, and to zero if it is labelled `x` already. -/
theorem mulVar_image_eq_ite [DecidableEq X] {A : Type*} [DecidableEq A] [Fintype A] (f : X → A)
    (ℓ : A → Bool) (e : X) :
    mulVar e (image f ℓ) =
      fun L => if ℓ (f e) then 0 else image f (Function.update ℓ (f e) true) L := by
  funext L
  rw [mulVar_image]
  by_cases hℓ : ℓ (f e) = true
  · rw [if_pos hℓ, if_neg]
    intro h
    have := h (f e)
    rw [if_pos rfl, if_pos hℓ] at this
    omega
  · rw [if_neg hℓ]
    unfold image InImage
    refine if_congr (forall_congr' fun a => ?_) rfl rfl
    by_cases ha : a = f e
    · subst ha
      rw [Function.update_self, if_pos rfl, if_neg hℓ, if_pos rfl]
      omega
    · rw [Function.update_of_ne ha, if_neg ha, add_zero]

omit [∀ s, Fintype (CircB s)] [∀ s, DecidableEq (CircB s)] in
/-- The multiplication by `x`, seen in the ambient module. -/
theorem sum_xMul_mul_image [DecidableEq X] (c : ∀ s, X → CircA s) (e : X) (s : Fin n → Bool)
    (ℓ : CircA s → Bool) (L : X → Bool) :
    ∑ ℓ'' : CircA s → Bool, xMul c e ⟨s, ℓ⟩ ⟨s, ℓ''⟩ * image (c s) ℓ'' L =
      mulVar e (image (c s) ℓ) L := by
  rw [mulVar_image_eq_ite]
  by_cases hℓ : ℓ (c s e) = true
  · simp only [hℓ, if_true]
    refine Finset.sum_eq_zero fun ℓ'' _ => ?_
    rw [xMul, if_neg (fun h => by simp [hℓ] at h), zero_mul]
  · simp only [if_neg hℓ]
    rw [Finset.sum_eq_single (Function.update ℓ (c s e) true)]
    · rw [xMul, if_pos ⟨by simpa using hℓ, rfl⟩, one_mul]
    · intro b _ hb
      rw [xMul, if_neg, zero_mul]
      rintro ⟨-, h⟩
      exact hb (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · intro h
      exact absurd (mem_univ _) h

/-- **A merge followed by the split back** is the sum of the multiplications by `x` at the two
points. -/
theorem saddle_mul_saddle (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hS : ∀ s, Refines (cA s) (cB s) u w) :
    saddle cA cB u w * saddle cB cA u w = xMul cA u + xMul cA w := by
  classical
  ext ⟨s, ℓ⟩ ⟨t, m⟩
  rw [Matrix.mul_apply, Matrix.add_apply]
  by_cases hts : t = s
  · subst hts
    rw [Fintype.sum_sigma, Finset.sum_eq_single t]
    · simp only [saddle, if_true]
      refine congrFun (coeff_eq_of_sum_mul_image_eq (hsA t)
        (fun m => ∑ ℓ' : CircB t → Bool, edgeCoeff (cA t) (cB t) u w mulCoeff comulCoeff ℓ ℓ' *
          edgeCoeff (cB t) (cA t) u w mulCoeff comulCoeff ℓ' m)
        (fun m => xMul cA u ⟨t, ℓ⟩ ⟨t, m⟩ + xMul cA w ⟨t, ℓ⟩ ⟨t, m⟩) fun L => ?_) m
      simp only [add_mul, Finset.sum_add_distrib, sum_xMul_mul_image, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      simp only [sum_edgeCoeff (Or.inr (hS t)) (hsB t) (hsA t), edgeOp, if_pos (hS t).2.1]
      rw [sum_edgeCoeff (Or.inl (hS t)) (hsA t) (hsB t), edgeOp, if_neg (hS t).1]
    · intro r _ hr
      refine Finset.sum_eq_zero fun ℓ' _ => ?_
      simp only [saddle, if_neg hr, zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  · rw [Fintype.sum_sigma]
    have hx : ∀ e, xMul cA e ⟨s, ℓ⟩ ⟨t, m⟩ = 0 := fun e => by
      rw [xMul, if_neg]
      rintro ⟨-, h⟩
      exact hts (Sigma.mk.inj_iff.1 h).1
    rw [hx, hx, add_zero]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ℓ' _ => ?_
    simp only [saddle]
    by_cases hr : r = s
    · subst hr
      rw [if_neg hts, mul_zero]
    · rw [if_neg hr, zero_mul]

/-- **The saddle is a chain map.** -/
theorem khovanovMatrix_mul_saddle (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s)
    (p q : Fin n → X) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hMSA : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cA s) (cA s') (p c) (q c))
    (hMSB : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cB s) (cB s') (p c) (q c))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w) :
    khovanovMatrix cA p q * saddle cA cB u w = saddle cA cB u w * khovanovMatrix cB p q := by
  classical
  ext ⟨s, ℓ⟩ ⟨t, m⟩
  simp only [Matrix.mul_apply, khovanovMatrix, cubeIncidence_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : s c = false ∧ t = Function.update s c true
  · obtain ⟨hcs, rfl⟩ := hc
    rw [Fintype.sum_sigma, Finset.sum_eq_single (Function.update s c true)]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single s]
      · simp only [saddle, edgeEntry, hcs, and_self, if_true, mul_assoc]
        rw [← Finset.mul_sum]
        simp only [mul_left_comm _ (edgeSign s c)]
        rw [← Finset.mul_sum]
        congr 1
        refine congrFun (coeff_eq_of_sum_mul_image_eq (hsB _)
          (fun m => ∑ ℓ' : CircA (Function.update s c true) → Bool,
            edgeCoeff (cA s) (cA (Function.update s c true)) (p c) (q c) mulCoeff comulCoeff ℓ ℓ' *
              edgeCoeff (cA (Function.update s c true)) (cB (Function.update s c true)) u w
                mulCoeff comulCoeff ℓ' m)
          (fun m => ∑ ℓ' : CircB s → Bool, edgeCoeff (cA s) (cB s) u w mulCoeff comulCoeff ℓ ℓ' *
              edgeCoeff (cB s) (cB (Function.update s c true)) (p c) (q c) mulCoeff comulCoeff
                ℓ' m) fun L => ?_) m
        simp only [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        simp only [sum_edgeCoeff (hS _) (hsA _) (hsB _),
          sum_edgeCoeff (hMSB _ _ c hcs rfl) (hsB _) (hsB _), ← edgeOp_sum]
        have e1 : (fun L' => ∑ ℓ' : CircA (Function.update s c true) → Bool,
            edgeCoeff (cA s) (cA (Function.update s c true)) (p c) (q c) mulCoeff comulCoeff ℓ ℓ' *
              image (cA (Function.update s c true)) ℓ' L') =
            edgeOp (cA s) (p c) (q c) (image (cA s) ℓ) := funext fun L' =>
          sum_edgeCoeff (hMSA _ _ c hcs rfl) (hsA _) (hsA _) ℓ L'
        rw [e1]
        exact congrFun (face_commutes (hMSA _ _ c hcs rfl) (hS s) (hMSB _ _ c hcs rfl) (hS _) ℓ) L
      · intro r _ hr
        refine Finset.sum_eq_zero fun ℓ' _ => ?_
        simp only [saddle, if_neg hr, zero_mul]
      · intro h
        exact absurd (mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun ℓ' _ => ?_
      simp only [edgeEntry, if_neg (fun h : s c = false ∧ r = Function.update s c true => hr h.2),
        mul_zero, zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  · refine (Finset.sum_eq_zero fun y _ => ?_).trans (Finset.sum_eq_zero fun y _ => ?_).symm
    · simp only [saddle, edgeEntry]
      by_cases h1 : s c = false ∧ y.1 = Function.update s c true
      · rw [if_neg (fun h : t = y.1 => hc ⟨h1.1, h.trans h1.2⟩), mul_zero]
      · rw [if_neg h1, mul_zero, zero_mul]
    · simp only [saddle, edgeEntry]
      by_cases h1 : y.1 = s
      · rw [if_neg (fun h : y.1 c = false ∧ t = Function.update y.1 c true =>
          hc ⟨h1 ▸ h.1, h1 ▸ h.2⟩), mul_zero, mul_zero]
      · rw [if_neg h1, zero_mul]

end CubeCommutes

namespace CubeCommutes

open Finset LeeCube

variable {n₁ n₂ : ℕ} {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
  {Circ₁ : (Fin n₁ → Bool) → Type*} {Circ₂ : (Fin n₂ → Bool) → Type*}
  [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)]

/-- The product of a chain of the first cube and a chain of the second, with integer
coefficients. -/
def box (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ) :
    (Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) → ℤ :=
  fun x => u (prodFst x) * v (prodSnd x)

/-- A chain with the signs of the heights of its enhanced states. -/
def signed {n : ℕ} {Circ : (Fin n → Bool) → Type*}
    (u : (Σ s : Fin n → Bool, Circ s → Bool) → ℤ) : (Σ s : Fin n → Bool, Circ s → Bool) → ℤ :=
  fun x => (-1) ^ (univ.filter fun k => x.1 k = true).card * u x

/-- A sum over the enhanced states of a product cube of a product of two functions. -/
theorem sum_prod_eq {M : Type*} [CommSemiring M]
    (F : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → M)
    (G : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → M) :
    ∑ x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool,
        F (prodFst x) * G (prodSnd x) = (∑ a, F a) * ∑ b, G b := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Fintype.sum_bijective _ prodPair_bijective _ _ fun _ => rfl

/-- The vector product of a product chain with a matrix that acts on the first factor. -/
theorem sum_box_mul_fst (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ)
    (A : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (z : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    ∑ x, box u v x * (if prodSnd z = prodSnd x then A (prodFst x) (prodFst z) else 0) =
      (∑ a, u a * A a (prodFst z)) * v (prodSnd z) := by
  have h : ∀ x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool,
      box u v x * (if prodSnd z = prodSnd x then A (prodFst x) (prodFst z) else 0) =
        (fun a => u a * A a (prodFst z)) (prodFst x) *
          (fun b => if prodSnd z = b then v b else 0) (prodSnd x) := by
    intro x
    dsimp only [box]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x,
    sum_prod_eq (fun a => u a * A a (prodFst z)) fun b => if prodSnd z = b then v b else 0]
  simp

/-- The vector product of a product chain with a matrix that acts on the second factor. -/
theorem sum_box_mul_snd (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ)
    (B : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ)
    (z : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    ∑ x, box u v x * (if prodFst z = prodFst x then B (prodSnd x) (prodSnd z) else 0) =
      u (prodFst z) * ∑ b, v b * B b (prodSnd z) := by
  have h : ∀ x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool,
      box u v x * (if prodFst z = prodFst x then B (prodSnd x) (prodSnd z) else 0) =
        (fun a => if prodFst z = a then u a else 0) (prodFst x) *
          (fun b => v b * B b (prodSnd z)) (prodSnd x) := by
    intro x
    dsimp only [box]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x,
    sum_prod_eq (fun a => if prodFst z = a then u a else 0) fun b => v b * B b (prodSnd z)]
  simp

omit [Fintype X₁] [Fintype X₂] in
/-- Multiplication by `x` at a point of the first factor of a product cube. -/
theorem xMul_prod_inl (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s) (a : X₁)
    (x z : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    xMul (prodCircleOf c₁ c₂) (Sum.inl a) x z =
      if prodSnd z = prodSnd x then xMul c₁ a (prodFst x) (prodFst z) else 0 := by
  classical
  obtain ⟨s, ℓ⟩ := x
  have h1 : (fun C => Function.update ℓ (Sum.inl (c₁ (stateL s) a)) true (Sum.inl C)) =
      Function.update (fun C => ℓ (Sum.inl C)) (c₁ (stateL s) a) true := by
    funext C
    by_cases hC : C = c₁ (stateL s) a
    · subst hC
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hC, Function.update_of_ne fun e => hC (Sum.inl_injective e)]
  have h2 : (fun C => Function.update ℓ (Sum.inl (c₁ (stateL s) a)) true (Sum.inr C)) =
      fun C => ℓ (Sum.inr C) := by
    funext C
    rw [Function.update_of_ne Sum.inr_ne_inl]
  have hz : z = ⟨s, Function.update ℓ (Sum.inl (c₁ (stateL s) a)) true⟩ ↔
      prodSnd z = ⟨stateR s, fun C => ℓ (Sum.inr C)⟩ ∧
        prodFst z = ⟨stateL s, Function.update (fun C => ℓ (Sum.inl C)) (c₁ (stateL s) a) true⟩ := by
    constructor
    · rintro rfl
      exact ⟨congrArg (Sigma.mk (stateR s)) h2, congrArg (Sigma.mk (stateL s)) h1⟩
    · rintro ⟨hS, hF⟩
      refine prodPair_bijective.1 (Prod.ext ?_ ?_)
      · exact hF.trans (congrArg (Sigma.mk (stateL s)) h1.symm)
      · exact hS.trans (congrArg (Sigma.mk (stateR s)) h2.symm)
  show (if ℓ (Sum.inl (c₁ (stateL s) a)) = false ∧
      z = ⟨s, Function.update ℓ (Sum.inl (c₁ (stateL s) a)) true⟩ then (1 : ℤ) else 0) =
    if prodSnd z = ⟨stateR s, fun C => ℓ (Sum.inr C)⟩ then
      (if ℓ (Sum.inl (c₁ (stateL s) a)) = false ∧ prodFst z =
          ⟨stateL s, Function.update (fun C => ℓ (Sum.inl C)) (c₁ (stateL s) a) true⟩ then (1 : ℤ)
        else 0)
    else 0
  by_cases hS : prodSnd z = ⟨stateR s, fun C => ℓ (Sum.inr C)⟩
  · rw [if_pos hS]
    exact if_congr (and_congr_right' (hz.trans (and_iff_right hS))) rfl rfl
  · rw [if_neg hS, if_neg]
    exact fun h => hS (hz.1 h.2).1

omit [Fintype X₁] [Fintype X₂] in
/-- Multiplication by `x` at a point of the second factor of a product cube. -/
theorem xMul_prod_inr (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s) (b : X₂)
    (x z : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    xMul (prodCircleOf c₁ c₂) (Sum.inr b) x z =
      if prodFst z = prodFst x then xMul c₂ b (prodSnd x) (prodSnd z) else 0 := by
  classical
  obtain ⟨s, ℓ⟩ := x
  have h1 : (fun C => Function.update ℓ (Sum.inr (c₂ (stateR s) b)) true (Sum.inr C)) =
      Function.update (fun C => ℓ (Sum.inr C)) (c₂ (stateR s) b) true := by
    funext C
    by_cases hC : C = c₂ (stateR s) b
    · subst hC
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hC, Function.update_of_ne fun e => hC (Sum.inr_injective e)]
  have h2 : (fun C => Function.update ℓ (Sum.inr (c₂ (stateR s) b)) true (Sum.inl C)) =
      fun C => ℓ (Sum.inl C) := by
    funext C
    rw [Function.update_of_ne Sum.inl_ne_inr]
  have hz : z = ⟨s, Function.update ℓ (Sum.inr (c₂ (stateR s) b)) true⟩ ↔
      prodFst z = ⟨stateL s, fun C => ℓ (Sum.inl C)⟩ ∧
        prodSnd z = ⟨stateR s, Function.update (fun C => ℓ (Sum.inr C)) (c₂ (stateR s) b) true⟩ := by
    constructor
    · rintro rfl
      exact ⟨congrArg (Sigma.mk (stateL s)) h2, congrArg (Sigma.mk (stateR s)) h1⟩
    · rintro ⟨hS, hF⟩
      refine prodPair_bijective.1 (Prod.ext ?_ ?_)
      · exact hS.trans (congrArg (Sigma.mk (stateL s)) h2.symm)
      · exact hF.trans (congrArg (Sigma.mk (stateR s)) h1.symm)
  show (if ℓ (Sum.inr (c₂ (stateR s) b)) = false ∧
      z = ⟨s, Function.update ℓ (Sum.inr (c₂ (stateR s) b)) true⟩ then (1 : ℤ) else 0) =
    if prodFst z = ⟨stateL s, fun C => ℓ (Sum.inl C)⟩ then
      (if ℓ (Sum.inr (c₂ (stateR s) b)) = false ∧ prodSnd z =
          ⟨stateR s, Function.update (fun C => ℓ (Sum.inr C)) (c₂ (stateR s) b) true⟩ then (1 : ℤ)
        else 0)
    else 0
  by_cases hS : prodFst z = ⟨stateL s, fun C => ℓ (Sum.inl C)⟩
  · rw [if_pos hS]
    exact if_congr (and_congr_right' (hz.trans (and_iff_right hS))) rfl rfl
  · rw [if_neg hS, if_neg]
    exact fun h => hS (hz.1 h.2).1

/-- **The Leibniz rule** on a product cube. -/
theorem vecMul_box_khovanovMatrix (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂)
    (h₁ : ∀ s, Function.Surjective (c₁ s)) (h₂ : ∀ s, Function.Surjective (c₂ s))
    (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ) :
    Matrix.vecMul (box u v)
        (khovanovMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂)) =
      box (Matrix.vecMul u (khovanovMatrix c₁ p₁ q₁)) v +
        box (signed u) (Matrix.vecMul v (khovanovMatrix c₂ p₂ q₂)) := by
  funext z
  show ∑ x, box u v x * cubeIncidence _ _ _ mulCoeff comulCoeff x z = _
  simp only [cubeIncidence_prod c₁ c₂ p₁ q₁ p₂ q₂ h₁ h₂, mul_add, Finset.sum_add_distrib]
  rw [sum_box_mul_fst u v (fun a c => cubeIncidence c₁ p₁ q₁ mulCoeff comulCoeff a c)]
  have e : ∀ x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool,
      box u v x * (if prodFst z = prodFst x then
          (-1) ^ (univ.filter fun k => (prodFst x).1 k = true).card *
            cubeIncidence c₂ p₂ q₂ mulCoeff comulCoeff (prodSnd x) (prodSnd z) else 0) =
      box u v x * (if prodFst z = prodFst x then
          (fun b c => (-1) ^ (univ.filter fun k => (prodFst z).1 k = true).card *
            cubeIncidence c₂ p₂ q₂ mulCoeff comulCoeff b c) (prodSnd x) (prodSnd z) else 0) := by
    intro x
    by_cases h : prodFst z = prodFst x
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h]
  rw [Finset.sum_congr rfl fun x _ => e x, sum_box_mul_snd u v fun b c =>
    (-1) ^ (univ.filter fun k => (prodFst z).1 k = true).card *
      cubeIncidence c₂ p₂ q₂ mulCoeff comulCoeff b c]
  simp only [Pi.add_apply, box, signed, Matrix.vecMul, dotProduct, khovanovMatrix]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end CubeCommutes

end KhovanovB
