import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Iterates of a derivation in characteristic `p`

For a derivation `D` of a commutative ring of prime characteristic `p` the iterate `D^[p-1]` of
`b ^ (p-1) * D b` is `b ^ (p-1) * D^[p] b - (D b) ^ p`: expanded by the Leibniz rule, the terms
fall into orbits of the rotation of the `p` derivations, and only those of the constant and of
the bijective distributions are left.

## Main statements

* `GarsideBaxter.FiniteGeneration.iterate_prod`: the Leibniz rule for an iterate and a product.
* `GarsideBaxter.FiniteGeneration.iterate_pred_pow_mul`: the identity.
-/

open Finset

namespace GarsideBaxter.FiniteGeneration

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (D : Derivation R S S)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A derivation of a finite product. -/
theorem derivation_prod (b : ι → S) :
    D (∏ j, b j) = ∑ a, D (b a) * ∏ j ∈ univ.erase a, b j := by
  have key : ∀ s : Finset ι, D (∏ j ∈ s, b j) = ∑ a ∈ s, D (b a) * ∏ j ∈ s.erase a, b j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [prod_insert hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, sum_insert hx,
        erase_insert hx, mul_sum, add_comm, mul_comm]
      refine congrArg _ (sum_congr rfl fun a ha => ?_)
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem ha hx).symm,
        prod_insert fun h => hx (mem_of_mem_erase h)]
      ring
  exact key univ

/-- **The Leibniz rule for an iterate and a product:** the derivatives are distributed among the
factors in every way. -/
theorem iterate_prod (κ : Type*) [Fintype κ] [DecidableEq κ] (b : ι → S) :
    D^[Fintype.card κ] (∏ j, b j) =
      ∑ f : κ → ι, ∏ j, D^[#{i | f i = j}] (b j) := by
  suffices h : ∀ n, D^[n] (∏ j, b j) = ∑ f : Fin n → ι, ∏ j, D^[#{i | f i = j}] (b j) by
    rw [h]
    let e := Fintype.equivFin κ
    refine Fintype.sum_equiv ((Equiv.arrowCongr e (Equiv.refl ι)).symm) _ _ fun f => ?_
    refine prod_congr rfl fun j _ => ?_
    congr 2
    exact (card_equiv e fun i => by simp).symm
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [derivation_prod]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => ι) _ _ fun af => ?_
    obtain ⟨a, f⟩ := af
    have hcount : ∀ j, #{i : Fin (n + 1) | (Fin.cons a f : Fin (n + 1) → ι) i = j} =
        (if a = j then 1 else 0) + #{i | f i = j} := fun j => by
      simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← mul_prod_erase univ _ (mem_univ a)]
    congr 1
    · show _ = D^[#{i : Fin (n + 1) | (Fin.cons a f : Fin (n + 1) → ι) i = a}] (b a)
      rw [hcount, if_pos rfl, add_comm, Function.iterate_succ_apply']
    · refine prod_congr rfl fun j hj => ?_
      show _ = D^[#{i : Fin (n + 1) | (Fin.cons a f : Fin (n + 1) → ι) i = j}] (b j)
      rw [hcount, if_neg (ne_of_mem_erase hj).symm, zero_add]

/-- The sum of a function that a map of order dividing `p` preserves is, in characteristic `p`,
the sum over the fixed points. -/
theorem sum_eq_sum_fixedPoints (p : ℕ) [Fact p.Prime] [CharP S p] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : α → α) (hσ : σ^[p] = id) (W : α → S) (hW : ∀ x, W (σ x) = W x) :
    ∑ x, W x = ∑ x with σ x = x, W x := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := univ.image W) (fun x _ => mem_image_of_mem W (mem_univ x))
      W,
    ← sum_fiberwise_of_maps_to (s := univ.filter fun x => σ x = x) (t := univ.image W)
      (fun x _ => mem_image_of_mem W (mem_univ x)) W]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun x hx => (mem_filter.1 hx).2,
    sum_congr rfl fun x hx => (mem_filter.1 hx).2, sum_const, sum_const]
  let τ : Function.End {x // W x = w} := fun x => ⟨σ x, (hW x).trans x.2⟩
  have hτ : ∀ (n : ℕ) (x : {x // W x = w}), ((τ^[n]) x).1 = σ^[n] x.1 := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]
  have hpow : ∀ n, τ ^ n = τ^[n] := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ', ← ih]
      rfl
  have hp : τ ^ p ^ 1 = 1 := by
    funext x
    refine Subtype.ext ?_
    rw [pow_one, hpow, hτ, hσ]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq hp
  rw [Fintype.card_subtype, ← (CharP.natCast_eq_natCast S p)] at hmod
  rw [nsmul_eq_mul, nsmul_eq_mul, hmod]
  congr 2
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
        congrArg Subtype.val x.2⟩, x.1.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (mem_filter.1 x.2).2⟩,
        Subtype.ext (mem_filter.1 (mem_filter.1 x.2).1).2⟩ }

/-- **The identity:** in characteristic `p`, `D^[p-1] (b ^ (p-1) * D b)` is
`b ^ (p-1) * D^[p] b - (D b) ^ p`. -/
theorem iterate_pred_pow_mul (p : ℕ) [Fact p.Prime] [CharP S p] (b : S) :
    D^[p - 1] (b ^ (p - 1) * D b) = b ^ (p - 1) * D^[p] b - D b ^ p := by
  classical
  let G := {g : ZMod p → ZMod p // g 0 = 0}
  let W : (ZMod p → ZMod p) → S := fun g => ∏ j, D^[#{i | g i = j}] b
  have hsum : D^[p - 1] (b ^ (p - 1) * D b) = ∑ g : G, W g.1 := by
    have hb : b ^ (p - 1) * D b = ∏ j : ZMod p, D^[if j = 0 then 1 else 0] b := by
      rw [← mul_prod_erase univ _ (mem_univ (0 : ZMod p)), if_pos rfl, Function.iterate_one,
        prod_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj), Function.iterate_zero_apply],
        prod_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, mul_comm]
    have hcard : Fintype.card {i : ZMod p // i ≠ 0} = p - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
    rw [hb, ← hcard, iterate_prod D {i : ZMod p // i ≠ 0}]
    let e : ({i : ZMod p // i ≠ 0} → ZMod p) ≃ G :=
      { toFun := fun f => ⟨fun i => if h : i = 0 then 0 else f ⟨i, h⟩, dif_pos rfl⟩
        invFun := fun g i => g.1 i.1
        left_inv := fun f => funext fun i => dif_neg i.2
        right_inv := fun g => Subtype.ext <| funext fun i => by
          by_cases h : i = 0
          · simp [h, g.2]
          · simp [h] }
    refine Fintype.sum_equiv e _ _ fun f => prod_congr rfl fun j => ?_
    intro _
    rw [← Function.iterate_add_apply]
    congr 2
    have h0 : (e f).1 0 = 0 := (e f).2
    rw [card_filter, card_filter, ← add_sum_erase univ _ (mem_univ (0 : ZMod p)), h0, add_comm]
    congr 1
    · simp [eq_comm]
    · rw [sum_subtype (univ.erase (0 : ZMod p)) (p := fun x => x ≠ 0) (fun x => by simp)
        fun i => if (e f).1 i = j then 1 else 0]
      refine sum_congr rfl fun i _ => ?_
      show _ = if (if h : i.1 = 0 then 0 else f ⟨i.1, h⟩) = j then 1 else 0
      rw [dif_neg i.2]
  let σ : G → G := fun g => ⟨fun i => g.1 (i + 1) - g.1 1, by simp⟩
  have hiter : ∀ (n : ℕ) (g : G) i, (σ^[n] g).1 i = g.1 (i + n) - g.1 n := fun n g => by
    induction n with
    | zero => intro i; simp [g.2]
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      show (σ^[n] g).1 (i + 1) - (σ^[n] g).1 1 = _
      rw [ih, ih, Nat.cast_succ, add_comm (n : ZMod p) 1, ← add_assoc]
      ring
  have hσ : σ^[p] = id := funext fun g => Subtype.ext <| funext fun i => by
    simp [hiter, g.2]
  have hW : ∀ g, W (σ g).1 = W g.1 := fun g => by
    refine Fintype.prod_equiv (Equiv.addRight (g.1 1)) _ _ fun j => ?_
    refine congrArg (fun n => D^[n] b) (card_equiv (Equiv.addRight (1 : ZMod p)) fun i => ?_)
    simp only [σ, mem_filter, mem_univ, true_and, sub_eq_iff_eq_add]
    exact Iff.rfl
  rw [hsum, sum_eq_sum_fixedPoints p σ hσ (fun g => W g.1) hW]
  -- the fixed points are the linear maps
  have hfix : ∀ g : G, σ g = g ↔ ∀ i, g.1 i = i * g.1 1 := fun g => by
    refine ⟨fun h i => ?_, fun h => Subtype.ext <| funext fun i => ?_⟩
    · have hstep : ∀ n : ℕ, g.1 n = n * g.1 1 := fun n => by
        induction n with
        | zero => simp [g.2]
        | succ n ih =>
          have hn := congrFun (congrArg Subtype.val h) (n : ZMod p)
          simp only [σ, sub_eq_iff_eq_add] at hn
          rw [Nat.cast_succ, hn, ih]
          ring
      simpa using hstep i.val
    · simp only [σ]
      rw [h (i + 1), h i]
      ring
  let lin : ZMod p → G := fun c => ⟨fun i => i * c, zero_mul c⟩
  have himage : (univ.filter fun g : G => σ g = g) = univ.image lin := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_image, hfix]
    exact ⟨fun h => ⟨g.1 1, Subtype.ext <| funext fun i => (h i).symm⟩, by
      rintro ⟨c, rfl⟩ i
      simp [lin]⟩
  have hlin : Function.Injective lin := fun c c' h => by
    simpa [lin] using congrFun (congrArg Subtype.val h) 1
  rw [himage, sum_image fun c _ c' _ h => hlin h,
    ← add_sum_erase univ _ (mem_univ (0 : ZMod p))]
  have h0 : W (lin 0).1 = b ^ (p - 1) * D^[p] b := by
    simp only [W, lin, mul_zero]
    rw [← mul_prod_erase univ _ (mem_univ (0 : ZMod p)),
      prod_congr rfl fun j hj => by
        rw [filter_eq_empty_iff.2 fun i _ h => ne_of_mem_erase hj h.symm, card_empty,
          Function.iterate_zero_apply],
      filter_true_of_mem fun i _ => rfl, card_univ, ZMod.card, prod_const,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card, mul_comm]
  have hc : ∀ c ∈ univ.erase (0 : ZMod p), W (lin c).1 = D b ^ p := fun c hc => by
    have hne := ne_of_mem_erase hc
    simp only [W, lin]
    rw [prod_congr rfl fun j _ => by
      rw [show (univ.filter fun i => i * c = j) = {j / c} from ext fun i => by
        simp [eq_div_iff hne], card_singleton, Function.iterate_one], prod_const, card_univ,
      ZMod.card]
  rw [h0, sum_congr rfl hc, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le, CharP.cast_eq_zero, Nat.cast_one]
  ring

end GarsideBaxter.FiniteGeneration
