import Canon.Lemmas.RingTheory.Hochschild.Graded
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The standard complex of Hochschild homology with Koszul signs

Over the integers the boundary with the Koszul sign has square zero and keeps the internal
degree; when the scalars commute with the algebra and act on the two sides of the bimodule up to
the Koszul sign, it preserves the relations of the tensor products over the scalars.
-/

universe u v

open Algebra Algebra.GradedHochschildHomology

namespace FoundationalLemmas.HochschildKoszul

section Parts

variable {N σN : Type*} [AddCommGroup N] [SetLike σN N] [AddSubgroupClass σN N]
  (𝒩 : ℤ → σN) [DirectSum.Decomposition 𝒩] {i : ℤ} {x : N}

/-- The even part of a homogeneous element is the element in even degree and zero in odd
degree. -/
theorem evenPart_of_mem (hx : x ∈ 𝒩 i) : evenPart 𝒩 x = if Even i then x else 0 := by
  have h : DirectSum.decomposeAddEquiv 𝒩 x = DirectSum.of (fun i => 𝒩 i) i ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem 𝒩 hx
  show DirectSum.toAddMonoid _ (DirectSum.decomposeAddEquiv 𝒩 x) = _
  rw [h, DirectSum.toAddMonoid_of]
  split <;> rfl

/-- The odd part of a homogeneous element is zero in even degree and the element in odd
degree. -/
theorem oddPart_of_mem (hx : x ∈ 𝒩 i) : oddPart 𝒩 x = if Even i then 0 else x := by
  show x - evenPart 𝒩 x = _
  rw [evenPart_of_mem 𝒩 hx]
  split <;> simp

/-- The even part minus the odd part of an element of degree `i` is `(-1)ⁱ` times it. -/
theorem evenPart_sub_oddPart_of_mem (hx : x ∈ 𝒩 i) :
    evenPart 𝒩 x - oddPart 𝒩 x = ((Int.negOnePow i : ℤˣ) : ℤ) • x := by
  rw [evenPart_of_mem 𝒩 hx, oddPart_of_mem 𝒩 hx]
  by_cases h : Even i
  · simp [h, Int.negOnePow_even i h]
  · simp [h, Int.negOnePow_odd i (Int.not_even_iff_odd.1 h)]

end Parts

section Signs

/-- The sign `(-1)ⁿ` as an integer is multiplicative in `n`. -/
theorem negOnePow_coe_add (m n : ℤ) :
    ((Int.negOnePow (m + n) : ℤˣ) : ℤ) = (Int.negOnePow m : ℤˣ) * (Int.negOnePow n : ℤˣ) := by
  rw [Int.negOnePow_add, Units.val_mul]

/-- The sign `(-1)ⁿ` squares to one. -/
theorem negOnePow_coe_mul_self (n : ℤ) :
    ((Int.negOnePow n : ℤˣ) : ℤ) * (Int.negOnePow n : ℤˣ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The cancellation behind `∂² = 0`: the inner faces cancel, and the two mixed terms and the two
terms of the last faces cancel in pairs, as `a b = c`. -/
theorem sign_cancel {N : Type*} [AddCommGroup N] (u v w z : N) (s a b c : ℤ) {t : ℤ}
    (ht : t = s * -1) (hc : a * b = c) (h : u + s • v = 0) :
    u + (s * a) • w + s • (v + (s * c) • z) + (t * a) • (w + (s * b) • z) = 0 := by
  subst ht hc
  linear_combination (norm := module) h

end Signs

section Complex

variable {A M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  {𝒜 : ℤ → σA} {ℳ : ℤ → σM} [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ]

omit [Module A M] [Module Aᵐᵒᵖ M] [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ] in
/-- The scalar multiplication of the chains by an integer is the multiple in the additive
group. -/
theorem chains_zsmul (p : ℕ) (n : ℤ) (x : chains ℤ A M p) :
    @HSMul.hSMul ℤ (chains ℤ A M p) (chains ℤ A M p)
      (@instHSMul ℤ (chains ℤ A M p) (chains ℤ A M p).isModule.toSMul) n x = n • x :=
  int_smul_eq_zsmul (chains ℤ A M p).isModule n x

omit [Module A M] [Module Aᵐᵒᵖ M] [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ] in
/-- A tensor is additive in the chain. -/
theorem tmul_zsmul (p : ℕ) (n : ℤ) (x : chains ℤ A M p) (a : A) :
    tmul ℤ A M p (n • x) a = n • tmul ℤ A M p x a :=
  (AddMonoidHom.mk' (fun x => tmul ℤ A M p x a) fun x y => by
    rw [map_add, LinearMap.add_apply]).map_zsmul n x

omit [Module A M] [Module Aᵐᵒᵖ M] in
/-- The parity of a chain of internal degree `n` is `(-1)ⁿ` times the chain. -/
theorem parity_of_mem_degree (p : ℕ) {n : ℤ} {x : chains ℤ A M p}
    (hx : x ∈ degree ℤ 𝒜 ℳ p n) :
    parity 𝒜 ℳ p x = ((Int.negOnePow n : ℤˣ) : ℤ) • x := by
  induction p generalizing n with
  | zero => exact evenPart_sub_oddPart_of_mem ℳ hx
  | succ p ih =>
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, j, rfl, y, hy, a, ha, rfl⟩ := hz
      show tmul ℤ A M p (parity 𝒜 ℳ p y) (evenPart 𝒜 a - oddPart 𝒜 a) = _
      rw [ih hy, evenPart_sub_oddPart_of_mem 𝒜 ha, map_zsmul, tmul_zsmul, negOnePow_coe_add,
        ← mul_zsmul, mul_comm]
    | zero => rw [map_zero, zsmul_zero]
    | add z w _ _ hz hw => rw [map_add, hz, hw, zsmul_add]
    | neg z _ hz => rw [map_neg, hz, zsmul_neg]

omit [Module A M] [Module Aᵐᵒᵖ M] in
/-- A property of the chains that is closed under sums and holds of the chains of each internal
degree holds of all chains. -/
theorem degree_induction (p : ℕ) {motive : chains ℤ A M p → Prop}
    (hom : ∀ n, ∀ x ∈ degree ℤ 𝒜 ℳ p n, motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : chains ℤ A M p) : motive x := by
  induction p with
  | zero =>
    induction x using DirectSum.Decomposition.inductionOn ℳ with
    | zero => exact hom 0 _ (zero_mem _)
    | homogeneous m => exact hom _ _ m.2
    | add m m' hm hm' => exact add _ _ hm hm' 
  | succ p ih =>
    induction x using chains_induction with
    | zero => exact hom 0 _ (zero_mem _)
    | tmul y a =>
      revert y
      intro y
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero =>
        rw [map_zero]
        exact hom 0 _ (zero_mem _)
      | @homogeneous j a =>
        refine ih (motive := fun y => motive (tmul ℤ A M p y a))
          (fun n y hy => hom (n + j) _ (tmul_mem_degree hy a.2)) ?_ y
        intro y z hy hz
        rw [map_add, LinearMap.add_apply]
        exact add _ _ hy hz
      | add a b ha hb =>
        rw [map_add]
        exact add _ _ ha hb
    | add z w hz hw => exact add _ _ hz hw

omit [Module A M] [Module Aᵐᵒᵖ M] in
/-- The twist of a tensor of homogeneous elements is the Koszul sign times the tensor. -/
theorem koszulTwist_tmul (p : ℕ) {i j : ℤ} {x : chains ℤ A M p}
    (hx : x ∈ degree ℤ 𝒜 ℳ p i) {a : A} (ha : a ∈ 𝒜 j) :
    koszulTwist 𝒜 ℳ p (tmul ℤ A M p x a) =
      ((Int.negOnePow (i * j) : ℤˣ) : ℤ) • tmul ℤ A M p x a := by
  show tmul ℤ A M p x (evenPart 𝒜 a) + tmul ℤ A M p (parity 𝒜 ℳ p x) (oddPart 𝒜 a) = _
  rw [evenPart_of_mem 𝒜 ha, oddPart_of_mem 𝒜 ha, parity_of_mem_degree p hx]
  by_cases h : Even j
  · simp [h, Int.negOnePow_even _ (h.mul_left i)]
  · have hj := Int.not_even_iff_odd.1 h
    have e : Int.negOnePow (i * j) = Int.negOnePow i := by
      obtain ⟨k, rfl⟩ := hj
      rw [show i * (2 * k + 1) = 2 * (i * k) + i by ring, Int.negOnePow_add,
        Int.negOnePow_two_mul, one_mul]
    rw [if_neg h, if_neg h, map_zero, zero_add, e, tmul_zsmul]

/-- The boundary of a tensor of homogeneous elements: the faces other than the last, and the
last face with the Koszul sign. -/
theorem koszulBoundary_tmul (p : ℕ) {i j : ℤ} {x : chains ℤ A M p}
    (hx : x ∈ degree ℤ 𝒜 ℳ p i) {a : A} (ha : a ∈ 𝒜 j) :
    koszulBoundary 𝒜 ℳ p (tmul ℤ A M p x a) =
      innerBoundary ℤ A M p (tmul ℤ A M p x a) +
        ((-1 : ℤ) ^ (p + 1) * (Int.negOnePow (i * j) : ℤˣ)) • leftAction ℤ A M p a x := by
  have h : ∀ (n : ℤ) (f : chains ℤ A M (p + 1) →ₗ[ℤ] chains ℤ A M p) y,
      (n • f) y = n • f y := fun n f y => rfl
  rw [koszulBoundary, LinearMap.add_apply, h, LinearMap.comp_apply, koszulTwist_tmul p hx ha,
      map_zsmul, lastFace_tmul, mul_zsmul]

variable [SetLike.GradedMul 𝒜] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]

/-- The boundary keeps the internal degree. -/
theorem koszulBoundary_mem_degree (p : ℕ) {q : ℤ} {y : chains ℤ A M (p + 1)}
    (hy : y ∈ degree ℤ 𝒜 ℳ (p + 1) q) :
    koszulBoundary 𝒜 ℳ p y ∈ degree ℤ 𝒜 ℳ p q := by
  refine map_mem_of_mem_degree (koszulBoundary 𝒜 ℳ p).toAddMonoidHom _ ?_ hy
  intro i j hij x hx a ha
  show koszulBoundary 𝒜 ℳ p (tmul ℤ A M p x a) ∈ _
  rw [koszulBoundary_tmul p hx ha]
  refine add_mem ?_ ?_
  · exact innerBoundary_mem_degree p (tmul_mem_degree_of_eq hij hx ha)
  · have h := leftAction_mem_degree p ha hx
    rw [add_comm, hij] at h
    exact AddSubgroup.zsmul_mem _ h _

variable [SMulCommClass A Aᵐᵒᵖ M]

/-- The boundary with the Koszul sign has square zero. -/
theorem koszulBoundary_koszulBoundary (p : ℕ) (z : chains ℤ A M (p + 2)) :
    koszulBoundary 𝒜 ℳ p (koszulBoundary 𝒜 ℳ (p + 1) z) = 0 := by
  induction z using degree_induction (𝒜 := 𝒜) (ℳ := ℳ) with
  | add z w hz hw => simp [hz, hw]
  | hom n z hz =>
    induction hz using AddSubgroup.closure_induction with
    | zero => simp
    | add z w _ _ hz hw => simp [hz, hw]
    | neg z _ hz => simp [hz]
    | mem z hz =>
      obtain ⟨i, k, rfl, y, hy, c, hc, rfl⟩ := hz
      have hy0 : y ∈ degree ℤ 𝒜 ℳ (p + 1) i := hy
      rw [koszulBoundary_tmul (p + 1) hy hc, map_add, map_zsmul]
      induction hy0 using AddSubgroup.closure_induction with
      | zero => simp only [map_zero, LinearMap.zero_apply, zsmul_zero, add_zero]
      | add y w hy1 hw1 hy2 hw2 =>
        simp only [map_add, LinearMap.add_apply, zsmul_add]
        rw [add_add_add_comm, hy2 hy1, hw2 hw1, add_zero]
      | neg y hy1 hy2 =>
        simp only [map_neg, LinearMap.neg_apply, zsmul_neg, ← neg_add, hy2 hy1, neg_zero]
      | mem y hy' =>
        obtain ⟨l, j, rfl, x, hx, a, ha, rfl⟩ := hy'
        have hxa : tmul ℤ A M p x a ∈ degree ℤ 𝒜 ℳ (p + 1) (l + j) := tmul_mem_degree hx ha
        have hcx := leftAction_mem_degree p hc hx
        have hac : a * c ∈ 𝒜 (j + k) := SetLike.GradedMul.mul_mem ha hc
        have hin := innerBoundary_mem_degree p hxa
        have hw : innerBoundary ℤ A M (p + 1)
            (tmul ℤ A M (p + 1) (tmul ℤ A M p x a) c) =
            tmul ℤ A M p (innerBoundary ℤ A M p (tmul ℤ A M p x a)) c +
              (-1 : ℤ) ^ (p + 1) • tmul ℤ A M p x (a * c) := by
          rw [innerBoundary_succ_tmul, rightMul_succ_tmul, chains_zsmul]
        have hz0 : innerBoundary ℤ A M p (innerBoundary ℤ A M (p + 1)
            (tmul ℤ A M (p + 1) (tmul ℤ A M p x a) c)) = 0 := innerBoundary_innerBoundary p _
        rw [hw, map_add, map_zsmul] at hz0 ⊢
        rw [koszulBoundary_tmul p hin hc, koszulBoundary_tmul p hx hac,
          leftAction_succ_tmul, koszulBoundary_tmul p hcx ha,
          ← leftAction_succ_tmul, innerBoundary_leftAction, ← leftAction_mul]
        have e1 : ((-1 : ℤ) ^ (p + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        have e2 : ((Int.negOnePow ((l + j) * k) : ℤˣ) : ℤ) * (Int.negOnePow ((k + l) * j) : ℤˣ) =
            (Int.negOnePow (l * (j + k)) : ℤˣ) := by
          rw [show (l + j) * k = l * k + j * k by ring, show (k + l) * j = j * k + l * j by ring,
            show l * (j + k) = l * j + l * k by ring, negOnePow_coe_add, negOnePow_coe_add,
            negOnePow_coe_add]
          linear_combination ((Int.negOnePow (l * k) : ℤˣ) : ℤ) * (Int.negOnePow (l * j) : ℤˣ) *
            negOnePow_coe_mul_self (j * k)
        exact sign_cancel _ _ _ _ _ _ _ _ (pow_succ (-1 : ℤ) (p + 1)) e2 hz0

end Complex

end FoundationalLemmas.HochschildKoszul
