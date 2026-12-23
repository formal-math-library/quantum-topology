/-
The algebra of a handle slide for Kuperberg's contraction.
-/
import Canon.Lemmas.Kuperberg.Contraction
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The handle slide for the contraction of a decorated code

When an upper circle with the linear form `ψ` slides over an upper circle `c` with an integral
`μ`, a parallel copy of every crossing of `c` appears on the first circle, and on the lower
circles next to the crossing which it copies: after it when the map of the crossing respects
coproducts, before it when the map reverses them. The crossings of the copies multiply to the
second factor of the coproduct of the product along `c`, and the law `μ(x₁) x₂ = μ(x) w` of the
integral turns them into the element `w`.

## Main results

* `Kuperberg.contraction_slide`: the contraction of the slid code is the contraction of the code.
-/

open WithConv Module TensorProduct

namespace Kuperberg

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X] {n : ℕ}

/-- The product of a list of pure tensors is the pure tensor of the two products. -/
theorem prod_ofFn_tmul (u v : Fin n → H) :
    (List.ofFn fun i => u i ⊗ₜ[k] v i).prod = (List.ofFn u).prod ⊗ₜ[k] (List.ofFn v).prod := by
  induction n with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ m ih => simp [List.ofFn_succ, ih, Algebra.TensorProduct.tmul_mul_tmul]

omit [Semiring H] [HopfAlgebra k H] in
/-- A tensor is the sum over a basis of its slices with the basis vectors. -/
theorem sum_rid_lTensor_coord_tmul {V : Type*} [AddCommMonoid V] [Module k V] (b : Basis ι k V)
    (t : V ⊗[k] V) :
    ∑ j, TensorProduct.rid k V ((b.coord j).lTensor V t) ⊗ₜ[k] b j = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum]
    simp [b.sum_repr]
  | add s t hs ht => simp [TensorProduct.add_tmul, Finset.sum_add_distrib, hs, ht]

/-- The product of the coordinates of the two legs of a tensor is the coordinate of its slice. -/
theorem mul'_map_eq_apply_rid_lTensor (f g : H →ₗ[k] k) (t : H ⊗[k] H) :
    LinearMap.mul' k k (TensorProduct.map f g t) =
      f (TensorProduct.rid k H (g.lTensor H t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [mul_comm]
  | add s t hs ht => simp [hs, ht]

omit [Semiring H] [HopfAlgebra k H] [Fintype ι] [Fintype X] [DecidableEq X] in
/-- An ordered product along a list of blocks is the ordered product of the products of the
blocks. -/
theorem prod_map_flatMap {M Y : Type*} [Monoid M] (m : Y → M) (g : X → List Y) (l : List X) :
    ((l.flatMap g).map m).prod = (l.map fun x => ((g x).map m).prod).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- The crossings which replace a crossing in a handle slide: the crossing itself and, next to
it, its copy if it has one, which comes first when `rev x` is true. -/
def slideCopy (pos : X → Option (Fin n)) (rev : X → Bool) (x : X) : List (X ⊕ Fin n) :=
  (pos x).elim [Sum.inl x] fun i =>
    bif rev x then [Sum.inr i, Sum.inl x] else [Sum.inl x, Sum.inr i]

/-- The coproduct of the lower circle at a crossing: reversed where `rev x` is true. -/
noncomputable def slideComul (rev : X → Bool) (x : X) : H →ₗ[k] H ⊗[k] H :=
  bif rev x then (TensorProduct.comm k H H).toLinearMap ∘ₗ Coalgebra.comul else Coalgebra.comul

/-- **Handle slide.** Let the upper circle `(ψ, d₁ ++ d₂)` slide over the upper circle
`(μ, c)`: each crossing `c i` gets a copy next to it on its lower circle, after it or, where
`rev` is true, before it, and the copies stand on the first circle between `d₁` and `d₂` in
the order of `c`. If the maps of the crossings of `c` send coproducts to coproducts, reversed
where `rev` is true, if `μ(x₁) x₂ = μ(x) w`, and if the form `ψ'` of the slid circle satisfies
`ψ'(p w q) = ψ(p q)` for the products `q` along `d₂`, then the contraction is unchanged. -/
theorem contraction_slide (b : Basis ι k H) (lower : List (H × List X))
    (u : List ((H →ₗ[k] k) × List X)) (μ ψ ψ' : H →ₗ[k] k) (c : Fin n → X) (d₁ d₂ : List X)
    (f : X → H →ₗ[k] H) (pos : X → Option (Fin n)) (rev : X → Bool) (w : H)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (((μ, List.ofFn c) :: (ψ, d₁ ++ d₂) :: u).map Prod.snd).flatten.count x = 1)
    (hpos : ∀ x i, pos x = some i ↔ c i = x)
    (hf : ∀ i y, Coalgebra.comul (f (c i) y) =
      TensorProduct.map (f (c i)) (f (c i)) (slideComul rev (c i) y))
    (hμ : ∀ x, TensorProduct.lid k H (μ.rTensor H (Coalgebra.comul x)) = μ x • w)
    (hψ : ∀ (p : H) (h : X → H),
      ψ' (p * w * (d₂.map h).prod) = ψ (p * (d₂.map h).prod)) :
    contraction b (lower.map fun l => (l.1, l.2.flatMap (slideCopy pos rev)))
        ((μ, (List.ofFn c).map Sum.inl) ::
          (ψ', d₁.map Sum.inl ++ (List.finRange n).map Sum.inr ++ d₂.map Sum.inl) ::
          u.map fun l => (l.1, l.2.map Sum.inl))
        (Sum.elim f fun i => f (c i)) =
      contraction b lower ((μ, List.ofFn c) :: (ψ, d₁ ++ d₂) :: u) f := by
  let : BEq (X ⊕ Fin n) := instBEqOfDecidableEq
  set U' := upperForm ((μ, (List.ofFn c).map Sum.inl) ::
      (ψ', d₁.map Sum.inl ++ (List.finRange n).map Sum.inr ++ d₂.map Sum.inl) ::
      u.map fun l => (l.1, l.2.map Sum.inl))
    (by
      have hin : ∀ (x : X) (l : List X),
          (l.map (Sum.inl (β := Fin n))).count (Sum.inl x) = l.count x := fun x l => by
        induction l <;> simp [List.count_cons, *]
      have hout : ∀ (i : Fin n) (l : List X),
          (l.map (Sum.inl (β := Fin n))).count (Sum.inr i) = 0 := fun i l => by
        induction l <;> simp [*]
      have hinr : ∀ x : X, ((List.finRange n).map (Sum.inr (α := X))).count (Sum.inl x) = 0 :=
        fun x => List.count_eq_zero.2 (by simp)
      have hself : ∀ i : Fin n,
          ((List.finRange n).map (Sum.inr (α := X))).count (Sum.inr i) = 1 := fun i =>
        List.count_eq_one_of_mem ((List.nodup_finRange n).map Sum.inr_injective) (by simp)
      have hflat : ((u.map fun l => (l.1, l.2.map (Sum.inl (β := Fin n)))).map
          Prod.snd).flatten = ((u.map Prod.snd).flatten).map Sum.inl := by
        simp [List.map_flatten, List.map_map, Function.comp_def]
      rintro (x | i)
      · have h := hu x
        simp only [List.map_cons, List.flatten_cons, List.count_append] at h ⊢
        rw [hflat, hin, hin, hin, hin, hinr]
        omega
      · simp only [List.map_cons, List.flatten_cons, List.count_append]
        rw [hflat, hout, hout, hout, hout, hself])
    (Sum.elim f fun i => f (c i)) with hU'
  set Φ : (X → ι) → (Fin n → ι) → X → Dual k H := fun a a' x =>
    (pos x).elim (b.coord (a x)) fun i =>
      LinearMap.mul' k k ∘ₗ TensorProduct.map (b.coord (a x)) (b.coord (a' i)) ∘ₗ
        slideComul rev x with hΦ
  set z : (X → ι) → (Fin n → ι) → X → H := fun e a' x =>
    (pos x).elim (b (e x)) fun i =>
      TensorProduct.rid k H ((b.coord (a' i)).lTensor H (slideComul rev x (b (e x)))) with hz
  have hlower : ∀ a a', circleWeight (fun (v : H) (F : WithConv (H →ₗ[k] k)) => F v)
      (lower.map fun l => (l.1, l.2.flatMap (slideCopy pos rev)))
      (fun y => toConv (b.coord (Sum.elim a a' y))) = lowerForm lower hl (Φ a a') := by
    intro a a'
    simp only [circleWeight, lowerForm, circleForm_apply, List.map_map, Function.comp_def,
      prod_map_flatMap]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    congr 3
    refine List.map_congr_left fun x _ => ?_
    simp only [hΦ, slideCopy, slideComul]
    cases pos x with
    | none => simp
    | some i =>
      cases rev x
      · simp
        rfl
      · simp
        refine WithConv.ofConv_injective (LinearMap.ext fun y => ?_)
        simp only [LinearMap.convMul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        generalize Coalgebra.comul (R := k) y = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp [mul_comm]
        | add p q hp hq => simp [hp, hq]
  have hΦz : ∀ a a' e x, Φ a a' x (b (e x)) = b.coord (a x) (z e a' x) := by
    intro a a' e x
    simp only [hΦ, hz]
    cases pos x with
    | none => rfl
    | some i => exact mul'_map_eq_apply_rid_lTensor _ _ _
  have hsum : ∀ e, ∑ a' : Fin n → ι, U' (Sum.elim (z e a') fun i => b (a' i)) =
      circleWeight (fun (φ : H →ₗ[k] k) (h : H) => φ h)
        ((μ, List.ofFn c) :: (ψ, d₁ ++ d₂) :: u) fun x => f x (b (e x)) := by
    intro e
    have hnc : ∀ x ∈ d₁ ++ d₂ ++ (u.map Prod.snd).flatten, pos x = none := by
      intro x hx
      refine Option.eq_none_iff_forall_ne_some.2 fun i hi => ?_
      have h1 : 0 < (List.ofFn c).count x :=
        List.count_pos_iff.2 (List.mem_ofFn.2 ⟨i, (hpos x i).1 hi⟩)
      have h2 : 0 < (d₁ ++ d₂ ++ (u.map Prod.snd).flatten).count x := List.count_pos_iff.2 hx
      have h := hu x
      simp only [List.map_cons, List.flatten_cons, List.count_append] at h h2
      omega
    have hval : ∀ a' : Fin n → ι, U' (Sum.elim (z e a') fun i => b (a' i)) =
        μ (List.ofFn fun i => f (c i) (z e a' (c i))).prod *
          ψ' ((d₁.map fun x => f x (b (e x))).prod *
            (List.ofFn fun i => f (c i) (b (a' i))).prod *
            (d₂.map fun x => f x (b (e x))).prod) *
          circleWeight (fun (φ : H →ₗ[k] k) (h : H) => φ h) u fun x => f x (b (e x)) := by
      intro a'
      have hd : ∀ l : List X, (∀ x ∈ l, pos x = none) →
          (l.map fun x => f x (z e a' x)) = l.map fun x => f x (b (e x)) := fun l hl =>
        List.map_congr_left fun x hx => by simp [hz, hl x hx]
      simp only [hU', upperForm, circleForm_apply, circleWeight, List.map_cons, List.prod_cons,
        List.map_append, List.prod_append, List.map_map, List.map_ofFn, Function.comp_def,
        Sum.elim_inl, Sum.elim_inr, ← List.ofFn_eq_map]
      rw [hd d₁ fun x hx => hnc x (List.mem_append_left _ (List.mem_append_left _ hx)),
        hd d₂ fun x hx => hnc x (List.mem_append_left _ (List.mem_append_right _ hx))]
      rw [← mul_assoc]
      congr 2
      refine List.map_congr_left fun l hl => ?_
      rw [hd l.2 fun x hx => hnc x (List.mem_append_right _
        (List.mem_flatten.2 ⟨l.2, List.mem_map.2 ⟨l, hl, rfl⟩, hx⟩))]
    simp only [circleWeight, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
      List.map_ofFn, Function.comp_def]
    simp_rw [hval]
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    set P := (d₁.map fun x => f x (b (e x))).prod
    set Q := (d₂.map fun x => f x (b (e x))).prod
    set L : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ
      TensorProduct.map μ (ψ' ∘ₗ LinearMap.mulLeft k P ∘ₗ LinearMap.mulRight k Q) with hL
    have hfac : ∀ i, ∑ j, f (c i) (TensorProduct.rid k H
        ((b.coord j).lTensor H (slideComul rev (c i) (b (e (c i)))))) ⊗ₜ[k] f (c i) (b j) =
        Coalgebra.comul (f (c i) (b (e (c i)))) := by
      intro i
      rw [hf, ← sum_rid_lTensor_coord_tmul b (slideComul rev (c i) (b (e (c i)))), map_sum]
      simp [sum_rid_lTensor_coord_tmul]
    have hprod : ∑ a' : Fin n → ι, (List.ofFn fun i => f (c i) (z e a' (c i)) ⊗ₜ[k]
        f (c i) (b (a' i))).prod =
        Coalgebra.comul (List.ofFn fun i => f (c i) (b (e (c i)))).prod := by
      have hzc : ∀ a' i, z e a' (c i) = TensorProduct.rid k H
          ((b.coord (a' i)).lTensor H (slideComul rev (c i) (b (e (c i))))) := fun a' i => by
        simp only [hz, (hpos _ i).2 rfl, Option.elim]
      simp_rw [hzc]
      rw [← Bialgebra.comulAlgHom_apply, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, Bialgebra.comulAlgHom_apply, ← hfac]
      exact ((MultilinearMap.mkPiAlgebraFin k n (H ⊗[k] H)).map_sum fun i j =>
        f (c i) (TensorProduct.rid k H ((b.coord j).lTensor H
          (slideComul rev (c i) (b (e (c i)))))) ⊗ₜ[k] f (c i) (b j)).symm
    have hLc : ∀ y, L (Coalgebra.comul y) = μ y * ψ (P * Q) := by
      intro y
      have h : ∀ t : H ⊗[k] H, L t =
          ψ' (P * TensorProduct.lid k H (μ.rTensor H t) * Q) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp [hL, mul_assoc]
        | add p q hp hq => simp [hp, hq, add_mul, mul_add]
      rw [h, hμ, mul_smul_comm, smul_mul_assoc, map_smul, hψ, smul_eq_mul]
    rw [← hLc, ← hprod, map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [prod_ofFn_tmul, hL]
    simp [mul_assoc]
  let := Classical.decEq ι
  unfold contraction
  rw [← (Equiv.sumArrowEquivProdArrow X (Fin n) ι).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  have hpair : ∀ (a : X → ι) (a' : Fin n → ι),
      (Equiv.sumArrowEquivProdArrow X (Fin n) ι).symm (a, a') = Sum.elim a a' := fun a a' => rfl
  simp only [hpair, hlower]
  have hUapp : ∀ a a', circleWeight (fun (φ : H →ₗ[k] k) (h : H) => φ h)
      ((μ, (List.ofFn c).map Sum.inl) ::
        (ψ', d₁.map Sum.inl ++ (List.finRange n).map Sum.inr ++ d₂.map Sum.inl) ::
        u.map fun l => (l.1, l.2.map Sum.inl))
      (fun y => Sum.elim f (fun i => f (c i)) y (b (Sum.elim a a' y))) =
      U' (Sum.elim (fun x => b (a x)) fun i => b (a' i)) := fun a a' => by
    rw [hU', show (Sum.elim (fun x => b (a x)) fun i => b (a' i)) =
      fun y => b (Sum.elim a a' y) from funext fun y => by cases y <;> rfl]
    rfl
  have hexp : ∀ a a', lowerForm lower hl (Φ a a') = ∑ e : X → ι,
      (∏ x, b.coord (a x) (z e a' x)) * lowerForm lower hl (fun x => b.coord (e x)) :=
    fun a a' => by
      rw [multilinear_dual_eq_sum_apply b]
      simp only [hΦz]
  simp only [hUapp, hexp, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← hsum e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  let ev : MultilinearMap k (fun _ : Fin n => H) k →ₗ[k] k :=
    { toFun := fun m => m fun i => b (a' i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hG : U' (Sum.elim (z e a') fun i => b (a' i)) = ∑ a : X → ι,
      (∏ x, b.coord (a x) (z e a' x)) * U' (Sum.elim (fun x => b (a x)) fun i => b (a' i)) :=
    multilinear_eq_sum_coord b (ev.compMultilinearMap U'.currySum) (z e a')
  rw [hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (circleWeight (fun (v : H) (F : WithConv (H →ₗ[k] k)) => F v) lower
      fun x => toConv (b.coord (e x))) = lowerForm lower hl (fun x => b.coord (e x)) from rfl]
  ring

end Kuperberg
