/-
Two-torsion of a connected sum of diagram codes from two-torsion of a summand.
-/
import Canon.Lemmas.Khovanov.Torsion.CubeSaddle
import Canon.Lemmas.Khovanov.Torsion.MarkedClass
import Canon.Lemmas.Lee.ConnectSum

/-!
# Two-torsion passes to connected sums

The cube of resolutions of a connected sum is the product of the cubes of the summands with the
circles through the two chosen darts merged.  Let chains `ξ`, `η` of one summand and a weight `w`
modulo two witness a class of order two, and let `y`, `g` be a class and a weight modulo two of the
other summand with `g (X y) = 1`.  Then half of the boundary of the merge of `ξ ⊗ y` is a cycle,
and the weight `(w ⊗ g)` after the split of the merged circle is `1` on it.

## Main results

* `KhovanovB.exists_hasTwoTorsionPairing_connectSum_left`,
  `KhovanovB.exists_hasTwoTorsionPairing_connectSum_right`: a pairing of either summand gives one
  of the connected sum.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset LeeCube

/-- The value modulo two of a weight on an integral chain. -/
def pairTwo {ι : Type*} [Fintype ι] (w : ι → ZMod 2) (f : ι → ℤ) : ZMod 2 :=
  ∑ x, (f x : ZMod 2) * w x

section General

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The value of a weight is additive. -/
theorem pairTwo_add (w : ι → ZMod 2) (f f' : ι → ℤ) :
    pairTwo w (f + f') = pairTwo w f + pairTwo w f' := by
  simp [pairTwo, add_mul, Finset.sum_add_distrib]

/-- A weight after a matrix is the weight of the image of the chain. -/
theorem pairTwo_vecMul (w : κ → ZMod 2) (f : ι → ℤ) (A : Matrix ι κ ℤ) :
    pairTwo w (Matrix.vecMul f A) =
      pairTwo (fun x => ∑ y, (A x y : ZMod 2) * w y) f := by
  simp only [pairTwo, Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- The signs of the heights do not matter modulo two. -/
theorem pairTwo_signed {n : ℕ} {Circ : (Fin n → Bool) → Type*} [∀ s, Fintype (Circ s)]
    [∀ s, DecidableEq (Circ s)] (w : (Σ s : Fin n → Bool, Circ s → Bool) → ZMod 2)
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℤ) : pairTwo w (signed f) = pairTwo w f := by
  unfold pairTwo signed
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]

end General

section MarkedCube

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- Chains and weights modulo two that witness that multiplication by `x` at the point `e` does
not kill the homology modulo two: chains `y`, `w₀` with `d y = 2 w₀` and a weight `g` that
vanishes on boundaries, is `1` on `X y` and `0` on `y`, `w₀` and `X w₀`. -/
def HasMarkedClass (c : ∀ s, X → Circ s) (p q : Fin n → X) (e : X) : Prop :=
  ∃ (y w₀ : (Σ s : Fin n → Bool, Circ s → Bool) → ℤ)
    (g : (Σ s : Fin n → Bool, Circ s → Bool) → ZMod 2),
    Matrix.vecMul y (khovanovMatrix c p q) = (2 : ℤ) • w₀ ∧
      (∀ x, ∑ z, (khovanovMatrix c p q x z : ZMod 2) * g z = 0) ∧
        pairTwo g (Matrix.vecMul y (xMul c e)) = 1 ∧ pairTwo g y = 0 ∧ pairTwo g w₀ = 0 ∧
          pairTwo g (Matrix.vecMul w₀ (xMul c e)) = 0

end MarkedCube

section Sum

variable {n₁ n₂ : ℕ} {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
  {Circ₁ : (Fin n₁ → Bool) → Type*} {Circ₂ : (Fin n₂ → Bool) → Type*}
  [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)]
  {CircB : (Fin (n₁ + n₂) → Bool) → Type*} [∀ s, DecidableEq (CircB s)] [∀ s, Fintype (CircB s)]
  {c₁ : ∀ s, X₁ → Circ₁ s} {c₂ : ∀ s, X₂ → Circ₂ s} {cB : ∀ s, X₁ ⊕ X₂ → CircB s}
  {p₁ q₁ : Fin n₁ → X₁} {p₂ q₂ : Fin n₂ → X₂} {a : X₁} {b : X₂}

omit [Fintype X₁] [Fintype X₂] in
/-- The value of a product of two weights on a product chain. -/
theorem pairTwo_box (w : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ZMod 2)
    (g : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ZMod 2)
    (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ) :
    pairTwo (fun x => w (prodFst x) * g (prodSnd x)) (box u v) = pairTwo w u * pairTwo g v := by
  unfold pairTwo
  rw [← sum_prod_eq (fun x => (u x : ZMod 2) * w x) fun x => (v x : ZMod 2) * g x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [box, Int.cast_mul]
  ring

omit [Fintype X₁] [Fintype X₂] in
/-- Multiplication by `x` at a point of the first factor, on a product chain. -/
theorem vecMul_box_xMul_inl (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ) :
    Matrix.vecMul (box u v) (xMul (prodCircleOf c₁ c₂) (Sum.inl a)) =
      box (Matrix.vecMul u (xMul c₁ a)) v := by
  funext z
  exact (Finset.sum_congr rfl fun x _ => congrArg (box u v x * ·)
    (xMul_prod_inl c₁ c₂ a x z)).trans (sum_box_mul_fst u v (fun x y => xMul c₁ a x y) z)

omit [Fintype X₁] [Fintype X₂] in
/-- Multiplication by `x` at a point of the second factor, on a product chain. -/
theorem vecMul_box_xMul_inr (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ) :
    Matrix.vecMul (box u v) (xMul (prodCircleOf c₁ c₂) (Sum.inr b)) =
      box u (Matrix.vecMul v (xMul c₂ b)) := by
  funext z
  exact (Finset.sum_congr rfl fun x _ => congrArg (box u v x * ·)
    (xMul_prod_inr c₁ c₂ b x z)).trans (sum_box_mul_snd u v (fun x y => xMul c₂ b x y) z)

/-- The product of two weights that vanish on boundaries vanishes on boundaries. -/
theorem sum_khovanovMatrix_prod_mul (h₁ : ∀ s, Function.Surjective (c₁ s))
    (h₂ : ∀ s, Function.Surjective (c₂ s))
    {w : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ZMod 2}
    {g : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ZMod 2}
    (hw : ∀ x, ∑ z, (khovanovMatrix c₁ p₁ q₁ x z : ZMod 2) * w z = 0)
    (hg : ∀ x, ∑ z, (khovanovMatrix c₂ p₂ q₂ x z : ZMod 2) * g z = 0)
    (x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    ∑ z, (khovanovMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂) x z : ZMod 2) *
      (w (prodFst z) * g (prodSnd z)) = 0 := by
  classical
  set u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ :=
    fun a => if a = prodFst x then 1 else 0 with hu
  set v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ :=
    fun a => if a = prodSnd x then 1 else 0 with hv
  have hsingle : box u v = fun z => if z = x then 1 else 0 := by
    funext z
    simp only [box, hu, hv]
    by_cases h : z = x
    · subst h
      simp
    · rw [if_neg h]
      by_cases h1 : prodFst z = prodFst x
      · rw [if_pos h1, if_neg (fun h2 => h (prodPair_bijective.1 (Prod.ext h1 h2))), mul_zero]
      · rw [if_neg h1, zero_mul]
  have h1 : pairTwo (fun z => w (prodFst z) * g (prodSnd z))
      (Matrix.vecMul (box u v)
        (khovanovMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂))) = 0 := by
    rw [vecMul_box_khovanovMatrix c₁ c₂ p₁ q₁ p₂ q₂ h₁ h₂, pairTwo_add, pairTwo_box, pairTwo_box,
      pairTwo_vecMul w, pairTwo_vecMul g]
    simp [pairTwo, hw, hg]
  rw [hsingle] at h1
  rw [← h1, pairTwo]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  simp [Matrix.vecMul, dotProduct]

/-- A chain of the product of two cubes with even boundary and a weight of the product that
vanishes on boundaries give, after the merge into the sum cube and with the weight pulled back
along the split, such chains and weight on the sum cube; the value of the weight on the half
boundary is its value after multiplication by `x` at the two points. -/
theorem exists_sum_weight (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (Ξ H : (Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) → ℤ)
    (W : (Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) → ZMod 2)
    (hΞ : Matrix.vecMul Ξ
      (khovanovMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂)) = (2 : ℤ) • H)
    (hW : ∀ x, ∑ z, (khovanovMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂)
      x z : ZMod 2) * W z = 0)
    (hH : pairTwo W (Matrix.vecMul H (xMul (prodCircleOf c₁ c₂) (Sum.inl a))) +
      pairTwo W (Matrix.vecMul H (xMul (prodCircleOf c₁ c₂) (Sum.inr b))) = 1) :
    ∃ (ξ η : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ℤ)
      (w : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ZMod 2),
      Matrix.vecMul ξ (khovanovMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂)) = (2 : ℤ) • η ∧
        (∀ x, ∑ z, (khovanovMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂) x z : ZMod 2) * w z = 0) ∧
          pairTwo w η = 1 := by
  classical
  have hsP := prodCircleOf_surjective h.surj₁ h.surj₂
  have hmP := mergeOrSplit_prodCircleOf h.ms₁ h.ms₂
  set M := saddle (prodCircleOf c₁ c₂) cB (Sum.inl a) (Sum.inr b) with hM
  set S := saddle cB (prodCircleOf c₁ c₂) (Sum.inl a) (Sum.inr b) with hS
  refine ⟨Matrix.vecMul Ξ M, Matrix.vecMul H M, fun y => ∑ z, (S y z : ZMod 2) * W z, ?_, ?_, ?_⟩
  · rw [Matrix.vecMul_vecMul, hM, ← khovanovMatrix_mul_saddle (prodCircleOf c₁ c₂) cB _ _ _ _
      hsP h.surj hmP h.ms (fun s => Or.inl (h.refines s)), ← Matrix.vecMul_vecMul, hΞ,
      Matrix.smul_vecMul]
  · intro x
    have hcomm := khovanovMatrix_mul_saddle cB (prodCircleOf c₁ c₂) (prodPoint p₁ p₂)
      (prodPoint q₁ q₂) (Sum.inl a) (Sum.inr b) h.surj hsP h.ms hmP
      (fun s => Or.inr (h.refines s))
    have e : ∀ z, ∑ y, (khovanovMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂) x y : ZMod 2) *
        (S y z : ZMod 2) = ∑ y, (S x y : ZMod 2) *
          (khovanovMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂) y z :
            ZMod 2) := by
      intro z
      have h1 := congrArg (Int.cast : ℤ → ZMod 2) (congrFun (congrFun hcomm x) z)
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, ← hS] at h1
      exact h1
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, e]
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hW, mul_zero, Finset.sum_const_zero]
  · rw [← pairTwo_vecMul W, Matrix.vecMul_vecMul,
      saddle_mul_saddle (prodCircleOf c₁ c₂) cB _ _ hsP h.surj h.refines, Matrix.vecMul_add,
      pairTwo_add]
    exact hH

/-- A witness of two-torsion in the first factor and a marked class in the second give a witness
in the sum cube. -/
theorem exists_sum_weight_left (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (ξ η : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℤ)
    (w : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ZMod 2)
    (hξ : Matrix.vecMul ξ (khovanovMatrix c₁ p₁ q₁) = (2 : ℤ) • η)
    (hw : ∀ x, ∑ z, (khovanovMatrix c₁ p₁ q₁ x z : ZMod 2) * w z = 0)
    (hη : pairTwo w η = 1) (hm : HasMarkedClass c₂ p₂ q₂ b) :
    ∃ (ξ η : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ℤ)
      (w : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ZMod 2),
      Matrix.vecMul ξ (khovanovMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂)) = (2 : ℤ) • η ∧
        (∀ x, ∑ z, (khovanovMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂) x z : ZMod 2) * w z = 0) ∧
          pairTwo w η = 1 := by
  obtain ⟨y, w₀, g, hy, hg, hgXy, hgy, hgw, hgXw⟩ := hm
  refine exists_sum_weight h (box ξ y) (box η y + box (signed ξ) w₀)
    (fun x => w (prodFst x) * g (prodSnd x)) ?_
    (sum_khovanovMatrix_prod_mul h.surj₁ h.surj₂ hw hg) ?_
  · rw [vecMul_box_khovanovMatrix c₁ c₂ p₁ q₁ p₂ q₂ h.surj₁ h.surj₂, hξ, hy]
    funext x
    simp only [box, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.add_vecMul, pairTwo_add, vecMul_box_xMul_inl, vecMul_box_xMul_inr,
      pairTwo_box, hgXy, hgy, hgw, hgXw, hη, mul_zero, mul_one, zero_add, add_zero]

/-- A witness of two-torsion in the second factor and a marked class in the first give a witness
in the sum cube. -/
theorem exists_sum_weight_right (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (ξ η : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℤ)
    (w : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ZMod 2)
    (hξ : Matrix.vecMul ξ (khovanovMatrix c₂ p₂ q₂) = (2 : ℤ) • η)
    (hw : ∀ x, ∑ z, (khovanovMatrix c₂ p₂ q₂ x z : ZMod 2) * w z = 0)
    (hη : pairTwo w η = 1) (hm : HasMarkedClass c₁ p₁ q₁ a) :
    ∃ (ξ η : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ℤ)
      (w : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ZMod 2),
      Matrix.vecMul ξ (khovanovMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂)) = (2 : ℤ) • η ∧
        (∀ x, ∑ z, (khovanovMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂) x z : ZMod 2) * w z = 0) ∧
          pairTwo w η = 1 := by
  obtain ⟨y, w₀, g, hy, hg, hgXy, hgy, hgw, hgXw⟩ := hm
  have hσ : pairTwo g (Matrix.vecMul (signed y) (xMul c₁ a)) = 1 := by
    rw [pairTwo_vecMul, pairTwo_signed, ← pairTwo_vecMul, hgXy]
  refine exists_sum_weight h (box y ξ) (box w₀ ξ + box (signed y) η)
    (fun x => g (prodFst x) * w (prodSnd x)) ?_
    (sum_khovanovMatrix_prod_mul h.surj₁ h.surj₂ hg hw) ?_
  · rw [vecMul_box_khovanovMatrix c₁ c₂ p₁ q₁ p₂ q₂ h.surj₁ h.surj₂, hξ, hy]
    funext x
    simp only [box, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.add_vecMul, pairTwo_add, vecMul_box_xMul_inl, vecMul_box_xMul_inr,
      pairTwo_box, pairTwo_signed, hσ, hgy, hgw, hgXw, hη, zero_mul, mul_one, zero_add, add_zero]

end Sum

end CubeCommutes

open Diagram CubeCommutes LeeCube Finset

variable {D D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- The incidence numbers of a code without components without crossings are the entries of the
matrix of its cube pointed by the darts. -/
theorem incidence_eq_khovanovMatrix (hl : D.loops = 0) (x y : EnhancedState D) :
    incidence D x y = khovanovMatrix D.dartCircle (fun c => ((c, 0) : D.Dart))
      (fun c => ((c, 2) : D.Dart)) (EnhancedState.equivSigma D x)
      (EnhancedState.equivSigma D y) := by
  rw [incidence_eq_planarCube D.isPlanar]
  unfold PlanarCube.incidence khovanovMatrix CubeCommutes.cubeIncidence
  refine Finset.sum_congr rfl fun c _ => ?_
  refine if_congr (and_congr_right fun _ => and_congr_right fun _ => ?_) rfl rfl
  exact (PD.edgeOf_surjective hl).forall

/-- A pairing of a code without components without crossings, as chains and a weight on the cube
pointed by the darts. -/
theorem exists_khovanovMatrix_weight (hl : D.loops = 0)
    (h : ∃ i j : ℤ, HasTwoTorsionPairing D i j) :
    ∃ (ξ η : (Σ s : D.State, D.Circle s → Bool) → ℤ)
      (w : (Σ s : D.State, D.Circle s → Bool) → ZMod 2),
      Matrix.vecMul ξ (khovanovMatrix D.dartCircle (fun c => ((c, 0) : D.Dart))
          (fun c => ((c, 2) : D.Dart))) = (2 : ℤ) • η ∧
        (∀ x, ∑ z, (khovanovMatrix D.dartCircle (fun c => ((c, 0) : D.Dart))
          (fun c => ((c, 2) : D.Dart)) x z : ZMod 2) * w z = 0) ∧ pairTwo w η = 1 := by
  obtain ⟨i, j, hp⟩ := h
  obtain ⟨ξ, η, w, hξ, hw, hη⟩ := hp.exists_weight
  set β := EnhancedState.equivSigma D
  refine ⟨fun z => ξ (β.symm z), fun z => η (β.symm z), fun z => w (β.symm z), funext fun z => ?_,
    fun x => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := β.surjective z
    have h1 := hξ z
    rw [differential_apply] at h1
    simp only [Int.cast_id, incidence_eq_khovanovMatrix hl] at h1
    rw [Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, ← h1]
    simp only [Matrix.vecMul, dotProduct]
    rw [← β.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rfl
  · obtain ⟨x, rfl⟩ := β.surjective x
    rw [← β.sum_comp, ← hw x]
    simp only [Equiv.symm_apply_apply, incidence_eq_khovanovMatrix hl]
    rfl
  · rw [pairTwo, ← β.sum_comp, ← hη]
    simp only [Equiv.symm_apply_apply]

/-- Every dart of a code without components without crossings carries a marked class modulo
two. -/
theorem hasMarkedClass_dartCircle (hl : D.loops = 0) (e : D.Dart) :
    HasMarkedClass D.dartCircle (fun c => ((c, 0) : D.Dart)) (fun c => ((c, 2) : D.Dart)) e := by
  classical
  obtain ⟨i, j, y, g, hy, hg, hdy, hgd, hXy⟩ := exists_markedClass D (D.edgeOf e)
  set β := EnhancedState.equivSigma D with hβ
  set yz : EnhancedState D → ℤ := fun x => ((y x).val : ℤ) with hyz
  have hcast : ∀ x, ((yz x : ℤ) : ZMod 2) = y x := fun x => by
    rw [hyz, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hyp : yz ∈ bracketPiece ℤ D i j := fun x hx => hy x fun h0 => hx (by simp [hyz, h0])
  have heven : ∀ t, (2 : ℤ) ∣ differential ℤ D yz t := by
    intro t
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have h1 := congrFun hdy t
    rw [differential_apply, Pi.zero_apply] at h1
    rw [differential_apply, Int.cast_sum, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Int.cast_mul, hcast, Int.cast_id]
  choose w₀ hw₀ using heven
  have hw0p : w₀ ∈ bracketPiece ℤ D (i + 1) j := fun t ht =>
    differential_mem_bracketPiece ℤ D.isPlanar hyp t (by rw [hw₀ t]; exact mul_ne_zero two_ne_zero ht)
  have hg0 : ∀ (f : EnhancedState D → ℤ) (i' j' : ℤ), f ∈ bracketPiece ℤ D i' j' →
      (i' ≠ i ∨ j' ≠ j - 2) → pairTwo (fun z => g (β.symm z)) (fun z => f (β.symm z)) = 0 := by
    intro f i' j' hf hne
    refine Finset.sum_eq_zero fun z _ => ?_
    by_contra h0
    obtain ⟨h1, h2⟩ := hf (β.symm z) fun hh => h0 (by simp [hh])
    obtain ⟨h3, h4⟩ := hg (β.symm z) fun hh => h0 (by simp [hh])
    omega
  have hxe : ∀ (f : EnhancedState D → ℤ),
      Matrix.vecMul (fun z => f (β.symm z)) (xMul D.dartCircle e) =
        fun z => xAt ℤ D (D.edgeOf e) f (β.symm z) := by
    intro f
    funext z
    obtain ⟨⟨t, m⟩, rfl⟩ := β.surjective z
    rw [Equiv.symm_apply_apply, xAt_apply]
    show ∑ x, f (β.symm x) * xMul D.dartCircle e x ⟨t, m⟩ = _
    simp only [xMul, mul_ite, mul_one, mul_zero]
    show _ = if m (D.dartCircle t e) = true then
      f ⟨t, Function.update m (D.dartCircle t e) false⟩ else 0
    by_cases hm : m (D.dartCircle t e) = true
    · rw [if_pos hm, Finset.sum_eq_single
        (⟨t, Function.update m (D.dartCircle t e) false⟩ : Σ s : D.State, D.Circle s → Bool)]
      · rw [if_pos]
        · rfl
        · refine ⟨Function.update_self .., congrArg (Sigma.mk t) ?_⟩
          show m = Function.update (Function.update m (D.dartCircle t e) false) (D.dartCircle t e)
            true
          rw [Function.update_idem, ← hm, Function.update_eq_self]
      · rintro ⟨s, ℓ⟩ _ hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
        apply hne
        refine congrArg (Sigma.mk t) ?_
        rw [eq_of_heq h3, Function.update_idem, ← h1, Function.update_eq_self]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun x _ => ?_
      obtain ⟨s, ℓ⟩ := x
      rw [if_neg]
      rintro ⟨-, h2⟩
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
      exact hm (by rw [eq_of_heq h3, Function.update_self])
  refine ⟨fun z => yz (β.symm z), fun z => w₀ (β.symm z), fun z => g (β.symm z),
    funext fun z => ?_, fun x => ?_, ?_, hg0 yz i j hyp (Or.inr (by omega)),
    hg0 w₀ (i + 1) j hw0p (Or.inl (by omega)), ?_⟩
  · obtain ⟨z, rfl⟩ := β.surjective z
    have h1 := hw₀ z
    rw [differential_apply] at h1
    simp only [Int.cast_id, incidence_eq_khovanovMatrix hl] at h1
    rw [Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, ← h1]
    simp only [Matrix.vecMul, dotProduct]
    rw [← β.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rfl
  · obtain ⟨x, rfl⟩ := β.surjective x
    rw [← β.sum_comp, ← hgd x]
    simp only [Equiv.symm_apply_apply, incidence_eq_khovanovMatrix hl]
    rfl
  · rw [hxe, pairTwo, ← β.sum_comp, ← hXy]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Equiv.symm_apply_apply, xAt_apply, xAt_apply]
    by_cases hz : z.label (D.circleOf z.state (D.edgeOf e)) = true
    · rw [if_pos hz, if_pos hz, hcast]
    · rw [if_neg hz, if_neg hz, Int.cast_zero]
  · rw [hxe]
    exact hg0 _ (i + 1) (j - 2) (xAt_mem_bracketPiece ℤ (D.edgeOf e) hw0p) (Or.inl (by omega))

/-- Chains and a weight on the sum cube of a connected sum give a pairing of the connected sum. -/
theorem exists_hasTwoTorsionPairing_of_sumCube (hl₁ : D₁.loops = 0) (hl₂ : D₂.loops = 0)
    (h : ∃ (ξ η : (Σ s : (D₁.connectSum a D₂ b).State,
        (D₁.connectSum a D₂ b).Circle s → Bool) → ℤ)
      (w : (Σ s : (D₁.connectSum a D₂ b).State,
        (D₁.connectSum a D₂ b).Circle s → Bool) → ZMod 2),
      Matrix.vecMul ξ (khovanovMatrix (sumCircleOf a b)
        (prodPoint (fun c => ((c, 0) : D₁.Dart)) (fun c => ((c, 0) : D₂.Dart)))
        (prodPoint (fun c => ((c, 2) : D₁.Dart)) (fun c => ((c, 2) : D₂.Dart)))) = (2 : ℤ) • η ∧
        (∀ x, ∑ z, (khovanovMatrix (sumCircleOf a b)
          (prodPoint (fun c => ((c, 0) : D₁.Dart)) (fun c => ((c, 0) : D₂.Dart)))
          (prodPoint (fun c => ((c, 2) : D₁.Dart)) (fun c => ((c, 2) : D₂.Dart))) x z : ZMod 2) *
            w z = 0) ∧ pairTwo w η = 1) :
    ∃ i j : ℤ, HasTwoTorsionPairing (D₁.connectSum a D₂ b) i j := by
  obtain ⟨ξ, η, w, hξ, hw, hη⟩ := h
  let β := EnhancedState.equivSigma (D₁.connectSum a D₂ b)
  have hlE : (D₁.connectSum a D₂ b).loops = 0 := by rw [PD.connectSum_loops, hl₁, hl₂]
  have hinc : ∀ x y : EnhancedState (D₁.connectSum a D₂ b), incidence (D₁.connectSum a D₂ b) x y = khovanovMatrix (sumCircleOf a b)
      (prodPoint (fun c => ((c, 0) : D₁.Dart)) (fun c => ((c, 0) : D₂.Dart)))
      (prodPoint (fun c => ((c, 2) : D₁.Dart)) (fun c => ((c, 2) : D₂.Dart))) (β x) (β y) := by
    intro x y
    rw [incidence_eq_khovanovMatrix hlE]
    unfold khovanovMatrix CubeCommutes.cubeIncidence sumCircleOf
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sumDart_prodPoint 0 c, sumDart_prodPoint 2 c]
    exact if_congr (and_congr_right fun _ => and_congr_right fun _ =>
      (PD.sumDart D₁ D₂).surjective.forall) rfl rfl
  refine exists_hasTwoTorsionPairing_of_weight (fun x => ξ (β x)) (fun x => η (β x))
    (fun x => w (β x)) (fun y => ?_) (fun x => ?_) ?_
  · have h1 := congrFun hξ (β y)
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [differential_apply, ← h1]
    simp only [Matrix.vecMul, dotProduct]
    rw [← β.sum_comp]
    simp only [Int.cast_id, hinc]
  · have h1 := hw (β x)
    rw [← β.sum_comp] at h1
    simp only [hinc]
    exact h1
  · rw [pairTwo, ← β.sum_comp] at hη
    exact hη

/-- **Two-torsion of the first summand passes to the connected sum.** -/
theorem exists_hasTwoTorsionPairing_connectSum_left (hl₁ : D₁.loops = 0) (hl₂ : D₂.loops = 0)
    (a : D₁.Dart) (b : D₂.Dart) (h : ∃ i j : ℤ, HasTwoTorsionPairing D₁ i j) :
    ∃ i j : ℤ, HasTwoTorsionPairing (D₁.connectSum a D₂ b) i j := by
  obtain ⟨ξ, η, w, hξ, hw, hη⟩ := exists_khovanovMatrix_weight hl₁ h
  exact exists_hasTwoTorsionPairing_of_sumCube hl₁ hl₂
    (exists_sum_weight_left (isSumCube_connectSum D₁.isPlanar D₂.isPlanar
      (D₁.connectSum a D₂ b).isPlanar hl₁ hl₂) ξ η w hξ hw hη (hasMarkedClass_dartCircle hl₂ b))

/-- **Two-torsion of the second summand passes to the connected sum.** -/
theorem exists_hasTwoTorsionPairing_connectSum_right (hl₁ : D₁.loops = 0) (hl₂ : D₂.loops = 0)
    (a : D₁.Dart) (b : D₂.Dart) (h : ∃ i j : ℤ, HasTwoTorsionPairing D₂ i j) :
    ∃ i j : ℤ, HasTwoTorsionPairing (D₁.connectSum a D₂ b) i j := by
  obtain ⟨ξ, η, w, hξ, hw, hη⟩ := exists_khovanovMatrix_weight hl₂ h
  exact exists_hasTwoTorsionPairing_of_sumCube hl₁ hl₂
    (exists_sum_weight_right (isSumCube_connectSum D₁.isPlanar D₂.isPlanar
      (D₁.connectSum a D₂ b).isPlanar hl₁ hl₂) ξ η w hξ hw hη (hasMarkedClass_dartCircle hl₁ a))

end KhovanovB
