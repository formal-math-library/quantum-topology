import Canon.Lemmas.LieSuper.Ladder.Rung
import Canon.Lemmas.LieSuper.VogelCharacter

/-!
# The tensor of the ladder

For a Lie superalgebra `g` with a homogeneous basis `b`, metrized by a form `B`, the tensor of
the ladder with `k` rungs, Vogel's `x_k`, is read off from the ladder operator: its coefficient
at `a` is, up to the Koszul sign of the three legs, minus the value of the form on
`M_k(ad (d (a 2))) (d (a 0))` and `d (a 1)`, where `d` are the vectors dual to the basis and
`M_k` is the ladder operator.

The state sum of the ladder is computed in the row of half-edges in which the lower vertices
come first, from left to right, then the upper vertices from right to left, then the top vertex.
In this row the sign of the crossings of odd edges is the Koszul sign of the legs, and the sum
over the labels is computed rung by rung.

## Main results

* `LieSuperalgebraB.sum_prod_ladderFst`: the sum over the labels of the ladder without signs.
* `LieSuperalgebraB.diagramTensor_vogelX`: the tensor of `x_k`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

open LadderVertex

/-- The labellings of the half-edges at the vertices of the ladder with `k` rungs: the labels at
the top vertex and, for each rung, the labels at its lower and at its upper vertex. -/
def ladderLabels (ι : Type*) (k : ℕ) :
    (LadderVertex k × Fin 3 → ι) ≃ (Fin 3 → ι) × (Fin k → (Fin 3 → ι) × (Fin 3 → ι)) where
  toFun s := (fun j => s (apex, j), fun i => (fun j => s (lower i, j), fun j => s (upper i, j)))
  invFun t := fun x => match x with
    | (none, j) => t.1 j
    | (some (Sum.inl i), j) => (t.2 i).2 j
    | (some (Sum.inr i), j) => (t.2 i).1 j
  left_inv s := by
    funext ⟨v, j⟩
    rcases v with _ | i | i <;> rfl
  right_inv t := rfl

/-- A product over the edges of the ladder with `m + 1` rungs of a function of their two ends:
the rungs, the lower rail, the upper rail and the three other edges. -/
theorem prod_ladderFst {M : Type*} [CommMonoid M] (m : ℕ)
    (G : HalfEdge (LadderVertex (m + 1)) (Fin 3) → HalfEdge (LadderVertex (m + 1)) (Fin 3) → M) :
    ∏ e : LadderEdge m, G (ladderFst m e) ((vogelLadder (m + 1)).pair (ladderFst m e)) =
      (∏ i : Fin (m + 1), G (Sum.inl (lower i, 0)) (Sum.inl (upper i, 0))) *
        ((∏ i : Fin m, G (Sum.inl (lower i.castSucc, 2)) (Sum.inl (lower i.succ, 1))) *
          G (Sum.inl (lower (Fin.last m), 2)) (Sum.inr 1)) *
        (G (Sum.inl (upper 0, 2)) (Sum.inl (apex, 1)) *
          ∏ j : Fin m, G (Sum.inl (upper j.succ, 2)) (Sum.inl (upper j.castSucc, 1))) *
        (G (Sum.inl (lower 0, 1)) (Sum.inr 0) *
          G (Sum.inl (upper (Fin.last m), 1)) (Sum.inl (apex, 2)) *
          G (Sum.inl (apex, 0)) (Sum.inr 2)) := by
  have hpp := (vogelLadder (m + 1)).pair_pair
  have e1 : ∀ i : Fin (m + 1),
      (vogelLadder (m + 1)).pair (Sum.inl (lower i, 0)) = Sum.inl (upper i, 0) := fun i => by
    rw [← vogelLadder_pair_upper_zero m i, hpp]
  have e2 : ∀ i : Fin m, (vogelLadder (m + 1)).pair (Sum.inl (lower i.castSucc, 2)) =
      Sum.inl (lower i.succ, 1) := vogelLadder_pair_lower_castSucc_two m
  have e3 : (vogelLadder (m + 1)).pair (Sum.inl (lower (Fin.last m), 2)) = Sum.inr 1 := by
    rw [← vogelLadder_pair_leg_one m, hpp]
  have e4 : (vogelLadder (m + 1)).pair (Sum.inl (upper 0, 2)) = Sum.inl (apex, 1) := by
    rw [← vogelLadder_pair_apex_one m, hpp]
  have e5 : ∀ j : Fin m, (vogelLadder (m + 1)).pair (Sum.inl (upper j.succ, 2)) =
      Sum.inl (upper j.castSucc, 1) := fun j => by
    rw [← vogelLadder_pair_upper_castSucc_one m j, hpp]
  have e6 : (vogelLadder (m + 1)).pair (Sum.inl (lower 0, 1)) = Sum.inr 0 := by
    rw [← vogelLadder_pair_leg_zero m, hpp]
  have e7 : (vogelLadder (m + 1)).pair (Sum.inl (upper (Fin.last m), 1)) =
      Sum.inl (apex, 2) := by
    rw [← vogelLadder_pair_apex_two m, hpp]
  have e8 : (vogelLadder (m + 1)).pair (Sum.inl (apex, 0)) = Sum.inr 2 := by
    rw [← vogelLadder_pair_leg_two m, hpp]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_three]
  have p1 : ∏ i : Fin (m + 1), G (ladderFst m (Sum.inl i))
      ((vogelLadder (m + 1)).pair (ladderFst m (Sum.inl i))) =
      ∏ i : Fin (m + 1), G (Sum.inl (lower i, 0)) (Sum.inl (upper i, 0)) :=
    Finset.prod_congr rfl fun i _ => by rw [ladderFst, e1]
  have p2 : ∏ i : Fin (m + 1), G (ladderFst m (Sum.inr (Sum.inl i)))
      ((vogelLadder (m + 1)).pair (ladderFst m (Sum.inr (Sum.inl i)))) =
      (∏ i : Fin m, G (Sum.inl (lower i.castSucc, 2)) (Sum.inl (lower i.succ, 1))) *
        G (Sum.inl (lower (Fin.last m), 2)) (Sum.inr 1) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [ladderFst, e2]
    · rw [ladderFst, e3]
  have p3 : ∏ j : Fin (m + 1), G (ladderFst m (Sum.inr (Sum.inr (Sum.inl j))))
      ((vogelLadder (m + 1)).pair (ladderFst m (Sum.inr (Sum.inr (Sum.inl j))))) =
      G (Sum.inl (upper 0, 2)) (Sum.inl (apex, 1)) *
        ∏ j : Fin m, G (Sum.inl (upper j.succ, 2)) (Sum.inl (upper j.castSucc, 1)) := by
    rw [Fin.prod_univ_succ, ladderFst, e4]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [ladderFst, e5])
  rw [p1, p2, p3]
  simp only [ladderFst, e6, e7, e8, mul_assoc]

section Zero

variable {R : Type*} [CommRing R] {H : Type*} [Fintype H] {ι : Type*}

/-- The product of the coefficients over the edges of a matching of points in a row vanishes
when the two ends of some edge carry labels of different degrees. -/
theorem prod_ite_eq_zero_of_degree_ne {r : H → ℕ} (hr : Function.Injective r) (π : H → H)
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (p : ι → ZMod 2) (Ω : ι → ι → R)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (l : H → ι) {x : H} (hx : p (l (π x)) ≠ p (l x)) :
    (∏ x : H, if r x < r (π x) then Ω (l x) (l (π x)) else 1) = 0 := by
  rcases lt_or_gt_of_ne (fun e => hπ' x (hr e).symm) with h | h
  · exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [if_pos h, hΩ0 _ _ (Ne.symm hx)])
  · refine Finset.prod_eq_zero (Finset.mem_univ (π x)) ?_
    rw [hπ, if_pos h, hΩ0 _ _ hx]

/-- The sign of the legs of the ladder when the degree of the leg `2` is the sum of the other
two. -/
theorem ksgn_legs (x y : ZMod 2) :
    ksgn R x y * ksgn R (x + y) (x + y) = ksgn R x y * ksgn R x (x + y) * ksgn R y (x + y) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [ksgn, h11]

end Zero

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram LadderVertex

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The top vertex of the ladder: the labels of its two half-edges on the cycle are summed out
against the dual vector of the third leg. -/
theorem sum_casimirMatrix_mul_structure_eq_ladderTop (w : Module.Basis ι K L) (a₀ a₂ c p μ : ι) :
    ∑ i, ∑ j, casimirMatrix B w i a₂ * -B (g.bracket (w i) (w j)) (w c) *
        (casimirMatrix B w p a₀ * casimirMatrix B w μ j) =
      w.repr (dualVec B w a₀) p * ladderTop B w (g.bracket (dualVec B w a₂)) c μ := by
  have h1 : w.repr (dualVec B w a₀) p = casimirMatrix B w p a₀ := by
    simp only [dualVec, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1]
  unfold ladderTop
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : B (g.bracket (dualVec B w a₂) (w j)) (w c) =
      ∑ i, casimirMatrix B w i a₂ * B (g.bracket (w i) (w j)) (w c) := by
    simp only [dualVec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
  rw [h2, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The sum over the labels of the ladder.** The sum over the labellings of the half-edges at
the vertices of the ladder with `m + 1` rungs, of the product of the Casimir coefficients of the
edges and of the structure constants of the vertices, is a matrix coefficient of the ladder
operator. -/
theorem sum_prod_ladderFst (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (m : ℕ)
    (a : Fin 3 → ι) :
    ∑ s : LadderVertex (m + 1) × Fin 3 → ι,
        (∏ e : LadderEdge m, casimirMatrix B b.basis (Sum.elim s a (ladderFst m e))
          (Sum.elim s a ((vogelLadder (m + 1)).pair (ladderFst m e)))) *
        ∏ v : LadderVertex (m + 1),
          -B (g.bracket (b.basis (s (v, 0))) (b.basis (s (v, 1)))) (b.basis (s (v, 2))) =
      -B (ladderOp g B b (m + 1) (g.bracket (dualVec B b.basis (a 2)))
        (dualVec B b.basis (a 0))) (dualVec B b.basis (a 1)) := by
  set w := b.basis with hw
  rw [← (ladderLabels ι (m + 1)).symm.sum_comp, Fintype.sum_prod_type]
  have key : ∀ (α : Fin 3 → ι) (f : Fin (m + 1) → (Fin 3 → ι) × (Fin 3 → ι)),
      (∏ e : LadderEdge m,
          casimirMatrix B w (Sum.elim ((ladderLabels ι (m + 1)).symm (α, f)) a (ladderFst m e))
            (Sum.elim ((ladderLabels ι (m + 1)).symm (α, f)) a
              ((vogelLadder (m + 1)).pair (ladderFst m e)))) *
        ∏ v : LadderVertex (m + 1),
          -B (g.bracket (w ((ladderLabels ι (m + 1)).symm (α, f) (v, 0)))
            (w ((ladderLabels ι (m + 1)).symm (α, f) (v, 1))))
            (w ((ladderLabels ι (m + 1)).symm (α, f) (v, 2))) =
      casimirMatrix B w (α 0) (a 2) * -B (g.bracket (w (α 0)) (w (α 1))) (w (α 2)) *
        (casimirMatrix B w ((f 0).1 1) (a 0) * casimirMatrix B w ((f 0).2 2) (α 1) *
          (∏ i, rungWeight g B w (f i)) *
          (∏ i : Fin m, railWeight B w (f i.castSucc) (f i.succ)) *
          (casimirMatrix B w ((f (Fin.last m)).1 2) (a 1) *
            casimirMatrix B w ((f (Fin.last m)).2 1) (α 2))) := by
    intro α f
    rw [prod_ladderFst m (fun x y =>
      casimirMatrix B w (Sum.elim ((ladderLabels ι (m + 1)).symm (α, f)) a x)
        (Sum.elim ((ladderLabels ι (m + 1)).symm (α, f)) a y)),
      Fintype.prod_option, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ladderLabels, Equiv.coe_fn_symm_mk, rungWeight,
      railWeight, Finset.prod_mul_distrib]
    ring
  simp only [key, ← Finset.mul_sum]
  have h1 : ∀ α : Fin 3 → ι,
      ∑ f : Fin (m + 1) → (Fin 3 → ι) × (Fin 3 → ι),
        casimirMatrix B w ((f 0).1 1) (a 0) * casimirMatrix B w ((f 0).2 2) (α 1) *
          (∏ i, rungWeight g B w (f i)) *
          (∏ i : Fin m, railWeight B w (f i.castSucc) (f i.succ)) *
          (casimirMatrix B w ((f (Fin.last m)).1 2) (a 1) *
            casimirMatrix B w ((f (Fin.last m)).2 1) (α 2)) =
      chainSum (rungWeight g B w) (railWeight B w) m
        (fun x => casimirMatrix B w (x.1 1) (a 0) * casimirMatrix B w (x.2 2) (α 1))
        (fun x => casimirMatrix B w (x.1 2) (a 1) * casimirMatrix B w (x.2 1) (α 2)) :=
    fun α => rfl
  simp only [h1]
  rw [sum_fin_three (fun i j c => casimirMatrix B w i (a 2) * -B (g.bracket (w i) (w j)) (w c) *
    chainSum (rungWeight g B w) (railWeight B w) m
      (fun x => casimirMatrix B w (x.1 1) (a 0) * casimirMatrix B w (x.2 2) j)
      (fun x => casimirMatrix B w (x.1 2) (a 1) * casimirMatrix B w (x.2 1) c))]
  have h2 : ∀ i, ∑ j, ∑ c, casimirMatrix B w i (a 2) * -B (g.bracket (w i) (w j)) (w c) *
      chainSum (rungWeight g B w) (railWeight B w) m
        (fun x => casimirMatrix B w (x.1 1) (a 0) * casimirMatrix B w (x.2 2) j)
        (fun x => casimirMatrix B w (x.1 2) (a 1) * casimirMatrix B w (x.2 1) c) =
      ∑ c, ∑ j, casimirMatrix B w i (a 2) * -B (g.bracket (w i) (w j)) (w c) *
      chainSum (rungWeight g B w) (railWeight B w) m
        (fun x => casimirMatrix B w (x.1 1) (a 0) * casimirMatrix B w (x.2 2) j)
        (fun x => casimirMatrix B w (x.1 2) (a 1) * casimirMatrix B w (x.2 1) c) :=
    fun i => Finset.sum_comm
  simp only [h2]
  rw [Finset.sum_comm, ← sum_chainSum_rungWeight h b m]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [sum_mul_chainSum, ← chainSum_sum_left, sum_casimirMatrix_mul_structure_eq_ladderTop, ← hw]

/-- The state sum of the ladder with `m + 1` rungs in the folded row. -/
theorem tensorCoeff_relabel_vogelLadder (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (m : ℕ)
    (a : Fin 3 → ι) :
    g.tensorCoeff B b ((vogelLadder (m + 1)).relabel (ladderFold (m + 1))) a =
      -(ksgn K (b.degree (a 0)) (b.degree (a 1)) * ksgn K (b.degree (a 0)) (b.degree (a 2)) *
          ksgn K (b.degree (a 1)) (b.degree (a 2))) *
        B (ladderOp g B b (m + 1) (g.bracket (dualVec B b.basis (a 2)))
          (dualVec B b.basis (a 0))) (dualVec B b.basis (a 1)) := by
  have hG := h.isUnit_det_toMatrix b.basis
  have hΩ0 : ∀ i j, b.degree i ≠ b.degree j → casimirMatrix B b.basis i j = 0 :=
    fun i j hij => casimirMatrix_eq_zero h b.mem_part hG hij
  refine (superStateSum_relabel_eq_sum (p := b.degree) (Ω := casimirMatrix B b.basis)
    (F := fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (vogelLadder (m + 1)) (ladderFold (m + 1)) a).trans ?_
  have key : ∀ s : LadderVertex (m + 1) × Fin 3 → ι,
      edgeWeight b.degree (casimirMatrix B b.basis)
          (rank ∘ vertexEquiv (Fin 3) (ladderFold (m + 1))) (vogelLadder (m + 1)).pair
          (Sum.elim s a) *
        ∏ t : LadderVertex (m + 1),
          -B (g.bracket (b.basis (s (t, 0))) (b.basis (s (t, 1)))) (b.basis (s (t, 2))) =
      ksgn K (b.degree (a 0)) (b.degree (a 1)) * ksgn K (b.degree (a 0)) (b.degree (a 2)) *
          ksgn K (b.degree (a 1)) (b.degree (a 2)) *
        ((∏ e : LadderEdge m, casimirMatrix B b.basis (Sum.elim s a (ladderFst m e))
          (Sum.elim s a ((vogelLadder (m + 1)).pair (ladderFst m e)))) *
        ∏ t : LadderVertex (m + 1),
          -B (g.bracket (b.basis (s (t, 0))) (b.basis (s (t, 1)))) (b.basis (s (t, 2)))) := by
    intro s
    have h1 := edgeWeight_eq_crossSign_mul (ladderRow_injective (m + 1))
      (vogelLadder (m + 1)).pair (vogelLadder (m + 1)).pair_pair (vogelLadder (m + 1)).pair_ne
      b.degree (casimirMatrix B b.basis) hΩ0 (Sum.elim s a)
    have h2 := prod_firstEnds (ladderRow (m + 1)) (vogelLadder (m + 1)).pair
      (fun x => casimirMatrix B b.basis (Sum.elim s a x)
        (Sum.elim s a ((vogelLadder (m + 1)).pair x)))
      (ladderFst m) (ladderFst_injective m)
      (fun e => by
        rw [ladderRow_ladderFst, ladderRow_pair_ladderFst]
        exact ladderLo_lt_ladderHi m e)
      (not_ladderRow_lt_of_notMem_range m)
    change edgeWeight b.degree (casimirMatrix B b.basis) (ladderRow (m + 1))
      (vogelLadder (m + 1)).pair (Sum.elim s a) * _ = _
    rw [h1]
    by_cases hq : ∀ x, b.degree (Sum.elim s a ((vogelLadder (m + 1)).pair x)) =
        b.degree (Sum.elim s a x)
    · by_cases hv : ∀ v : LadderVertex (m + 1),
          b.degree (Sum.elim s a (Sum.inl (v, 0))) + b.degree (Sum.elim s a (Sum.inl (v, 1))) +
            b.degree (Sum.elim s a (Sum.inl (v, 2))) = 0
      · rw [crossSign_ladderRow (q := fun x => b.degree (Sum.elim s a x)) hq hv, h2]
        have h3 := degree_leg_two_eq (q := fun x => b.degree (Sum.elim s a x)) hq hv
        simp only [Sum.elim_inr] at h3 ⊢
        rw [h3, ksgn_legs, mul_assoc]
      · obtain ⟨v, hv⟩ := not_forall.mp hv
        have h4 : ∏ t : LadderVertex (m + 1),
            -B (g.bracket (b.basis (s (t, 0))) (b.basis (s (t, 1)))) (b.basis (s (t, 2))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (structure_eq_zero h b.mem_part hv)
        rw [h4, mul_zero, mul_zero, mul_zero]
    · obtain ⟨x, hx⟩ := not_forall.mp hq
      have h5 := prod_ite_eq_zero_of_degree_ne (ladderRow_injective (m + 1))
        (vogelLadder (m + 1)).pair (vogelLadder (m + 1)).pair_pair
        (vogelLadder (m + 1)).pair_ne b.degree (casimirMatrix B b.basis) hΩ0 (Sum.elim s a) hx
      rw [← h2, h5]
      simp only [mul_zero, zero_mul]
  simp only [key]
  rw [← Finset.mul_sum, sum_prod_ladderFst h b m a]
  ring

/-- **The tensor of the ladder.** The coefficient at `a` of the tensor of Vogel's `x_k`, the
ladder with `k` rungs, in a metrized Lie superalgebra with a homogeneous basis `b` and dual
vectors `d`: up to the Koszul sign of the three legs it is minus the value of the form on
`M_k(ad (d (a 2))) (d (a 0))` and `d (a 1)`, where `M_k` is the ladder operator. -/
theorem diagramTensor_vogelX [Algebra ℚ K] (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (k : ℕ) (a : Fin 3 → ι) :
    g.diagramTensor ℚ B b 3 (vogelX k : Space ℚ (Fin 3)) a =
      -(ksgn K (b.degree (a 0)) (b.degree (a 1)) * ksgn K (b.degree (a 0)) (b.degree (a 2)) *
          ksgn K (b.degree (a 1)) (b.degree (a 2))) *
        B (ladderOp g B b k (g.bracket (dualVec B b.basis (a 2))) (dualVec B b.basis (a 0)))
          (dualVec B b.basis (a 1)) := by
  change g.diagramTensor ℚ B b 3 ((vogelLadder k).cls ℚ) a = _
  cases k with
  | zero =>
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    rw [cls_vogelLadder_zero, map_zero, Pi.zero_apply, ladderOp,
      RungCalc.supertrace_bracket h b two_ne_zero, zero_smul, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, mul_zero]
  | succ m =>
    rw [cls_eq_of (vogelLadder (m + 1)) (ladderFold (m + 1)), diagramTensor_of_isMetrized ℚ h,
      tensorCoeff_relabel_vogelLadder h b m a]

end LieSuperalgebraB
