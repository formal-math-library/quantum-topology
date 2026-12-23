import Canon.Jacobi.Contract
import Canon.LieSuper.DiagramTensor
import Canon.Lemmas.LieSuper.DiagramTensor
import Canon.Lemmas.LieSuper.GluedLegs

/-!
# Gluing two legs contracts the tensor of a diagram

The tensor of a Jacobi diagram for a metrized Lie superalgebra is built from the tensors of its
chords and tripods by contracting pairs of factors with the invariant form.

## Main results

* `LieSuperalgebraB.diagramTensor_contract`: if the last two legs of a diagram are glued, the last
  two factors of its tensor are contracted; a circle counts the superdimension.
-/

namespace Jacobi

namespace Diagram

open Function

variable {n m : ℕ}

/-- The half-edges of a diagram with `m + 2` legs are those of a diagram with `m` legs and the last
two legs. -/
def lastLegs (n m : ℕ) : HalfEdge (Fin n) (Fin m) ⊕ Fin 2 ≃ HalfEdge (Fin n) (Fin (m + 2)) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)

theorem rank_comp_lastLegs :
    rank ∘ lastLegs n m = Sum.elim rank fun i : Fin 2 => 3 * n + m + (i : ℕ) := by
  funext z
  rcases z with (⟨v, i⟩ | l) | i <;> simp [lastLegs, rank, add_assoc]

theorem rank_lt (u : HalfEdge (Fin n) (Fin m)) : rank u < 3 * n + m := by
  rcases u with ⟨v, i⟩ | l <;> simp only [rank] <;> omega

theorem elim_append_comp_lastLegs {ι : Type*} (s : Fin n × Fin 3 → ι) (a : Fin m → ι) (i j : ι) :
    Sum.elim s (Fin.append a ![i, j]) ∘ lastLegs n m = Sum.elim (Sum.elim s a) ![i, j] := by
  funext z
  rcases z with (v | l) | i <;> simp [lastLegs]

section StateSum

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (p : ι → ZMod 2) (Ω : ι → ι → R)
  (F : ι → ι → ι → R) (D : Diagram (Fin n) (Fin (m + 2))) (D' : Diagram (Fin n) (Fin m))

omit [Fintype ι] in
theorem edgeWeight_append (s : Fin n × Fin 3 → ι) (a : Fin m → ι) (i j : ι) :
    edgeWeight p Ω rank D.pair (Sum.elim s (Fin.append a ![i, j])) =
      edgeWeight p Ω (Sum.elim rank fun i : Fin 2 => 3 * n + m + (i : ℕ))
        (((lastLegs n m).trans D.pair).trans (lastLegs n m).symm)
        (Sum.elim (Sum.elim s a) ![i, j]) := by
  rw [← rank_comp_lastLegs, ← elim_append_comp_lastLegs, ← edgeWeight_comp (lastLegs n m)]
  rfl

/-- **Gluing the last two legs contracts the state sum**, for coefficients `β` that are inverse to
those of the edges. -/
theorem sum_superStateSum_append {x y : HalfEdge (Fin n) (Fin m)}
    (h0 : D.pair (lastLegs n m (.inr 0)) = lastLegs n m (.inl x))
    (h1 : D.pair (lastLegs n m (.inr 1)) = lastLegs n m (.inl y)) (hxy : D'.pair x = y)
    (h : ∀ u, u ≠ x → u ≠ y → D.pair (lastLegs n m (.inl u)) = lastLegs n m (.inl (D'.pair u)))
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
    {β : ι → ι → R} (hβ0 : ∀ i j, p i ≠ p j → β i j = 0)
    (hβ : ∀ u w, ∑ i, ∑ j, β i j * (Ω u i * Ω j w) = Ω u w) (a : Fin m → ι) :
    ∑ i, ∑ j, β i j * superStateSum p Ω F D (Fin.append a ![i, j]) =
      superStateSum p Ω F D' a := by
  unfold superStateSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨C, hC, hC'⟩ := exists_edgeWeight_eq_mul p Ω
    (π := ((lastLegs n m).trans D.pair).trans (lastLegs n m).symm) (π' := D'.pair)
    (fun z => by simp) D'.pair_pair (by simp [h0]) (by simp [h1]) hxy
    (fun u hu hv => by simp [h u hu hv]) (rank_injective n m) rank_lt
    (fun z e => D.pair_ne (lastLegs n m z) (by simpa [Equiv.symm_apply_eq] using e)) D'.pair_ne hΩ0
    hΩ (Sum.elim s a)
  have key (i j : ι) : β i j * (edgeWeight p Ω rank D.pair (Sum.elim s (Fin.append a ![i, j])) *
      ∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2))) =
      β i j * (Ω (Sum.elim s a x) i * Ω j (Sum.elim s a y)) *
        (C * ∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2))) := by
    by_cases hij : p i = p j
    · rw [edgeWeight_append, hC i j hij]
      ring
    · rw [hβ0 i j hij]
      ring
  simp_rw [key, ← Finset.sum_mul]
  rw [hβ, hC']
  ring

/-- A pair of legs that are joined to each other is a factor of the state sum. -/
theorem superStateSum_append_circle
    (h0 : D.pair (lastLegs n m (.inr 0)) = lastLegs n m (.inr 1))
    (h : ∀ u, D.pair (lastLegs n m (.inl u)) = lastLegs n m (.inl (D'.pair u)))
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (a : Fin m → ι) (i j : ι) :
    superStateSum p Ω F D (Fin.append a ![i, j]) = superStateSum p Ω F D' a * Ω i j := by
  unfold superStateSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [edgeWeight_append, edgeWeight_circle p Ω (π' := D'.pair) (fun z => by simp) (by simp [h0])
    (fun u => by simp [h u]) (rank_injective n m) rank_lt hΩ0]
  ring

end StateSum

/-- The exchange of the last two legs. -/
abbrev lastSwap (m : ℕ) : Equiv.Perm (Fin (m + 2)) := Equiv.swap (Fin.natAdd m 0) (Fin.natAdd m 1)

theorem legMap_lastLegs_inl (u : HalfEdge (Fin n) (Fin m)) :
    legMap (lastSwap m) (lastLegs n m (.inl u)) = lastLegs n m (.inl u) := by
  rcases u with w | l
  · rfl
  · refine congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne ?_ ?_) <;>
      simp [Fin.ext_iff] <;> omega

theorem legMap_lastLegs_inr :
    legMap (lastSwap m) (lastLegs n m (.inr 0)) = lastLegs n m (.inr 1) ∧
      legMap (lastSwap m) (lastLegs n m (.inr 1)) = lastLegs n m (.inr 0) :=
  ⟨congrArg Sum.inr (Equiv.swap_apply_left _ _), congrArg Sum.inr (Equiv.swap_apply_right _ _)⟩

section Glue

variable (D : Diagram (Fin n) (Fin (m + 2))) (h : D.GlueValid (lastSwap m))
  {e : {l // lastSwap m l = l} ≃ Fin m} (he : ∀ i, (e.symm i : Fin (m + 2)) = Fin.castAdd 2 i)

include he in
theorem lastLegs_glue_pair (u : HalfEdge (Fin n) (Fin m)) :
    lastLegs n m (.inl (((D.glue (lastSwap m) h).relabelLegs e).pair u)) =
      D.glueEnd (lastSwap m) (lastLegs n m (.inl u)) := by
  have key (v : HalfEdge (Fin n) (Fin m)) :
      glueIncl (lastSwap m) (Equiv.sumCongr (Equiv.refl _) e.symm v) = lastLegs n m (.inl v) := by
    rcases v with w | l
    · rfl
    · exact congrArg Sum.inr (he l)
  rw [← key, ← key, ← glueIncl_glue_pair D h]
  exact congrArg _ ((legEquiv _ e).symm_apply_apply _)

omit he in
theorem glueEnd_of_pair {u v : HalfEdge (Fin n) (Fin m)}
    (huv : D.pair (lastLegs n m (.inl u)) = lastLegs n m (.inl v)) :
    D.glueEnd (lastSwap m) (lastLegs n m (.inl u)) = lastLegs n m (.inl v) := by
  rw [glueEnd, huv, chase_of_fixed _ _ _ (legMap_lastLegs_inl v)]

omit he in
theorem chase_lastLegs {i j : Fin 2} (hij : i ≠ j) {v : HalfEdge (Fin n) (Fin m)}
    (hj : D.pair (lastLegs n m (.inr j)) = lastLegs n m (.inl v)) (N : ℕ) :
    D.chase (lastSwap m) (N + 1) (lastLegs n m (.inr i)) = lastLegs n m (.inl v) := by
  have hi : legMap (lastSwap m) (lastLegs n m (.inr i)) = lastLegs n m (.inr j) := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact legMap_lastLegs_inr.1 |
      exact legMap_lastLegs_inr.2
  rw [chase_succ_of_ne _ _ _ (by
    rw [hi]
    exact fun e => hij (Sum.inr_injective ((lastLegs n m).injective e)).symm), hi, hj,
    chase_of_fixed _ _ _ (legMap_lastLegs_inl v)]

omit he in
/-- If the last two legs are not joined to each other, gluing them gives no circle. -/
theorem glueLoops_lastSwap_eq_zero {x y : HalfEdge (Fin n) (Fin m)}
    (h0 : D.pair (lastLegs n m (.inr 0)) = lastLegs n m (.inl x))
    (h1 : D.pair (lastLegs n m (.inr 1)) = lastLegs n m (.inl y)) :
    D.glueLoops (lastSwap m) = 0 := by
  rw [glueLoops, Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro l _
  rw [not_not, Fintype.card_fin]
  obtain ⟨z, hz⟩ := (lastLegs n m).surjective (.inr l)
  rw [← hz]
  rcases z with u | i
  · rw [chase_of_fixed _ _ _ (legMap_lastLegs_inl u), legMap_lastLegs_inl]
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [chase_lastLegs D (by decide) h1, legMap_lastLegs_inl]
    · rw [chase_lastLegs D (by decide) h0, legMap_lastLegs_inl]

omit he in
/-- If the last two legs are joined to each other, gluing them gives one circle. -/
theorem glueLoops_lastSwap_eq_one (h0 : D.pair (lastLegs n m (.inr 0)) = lastLegs n m (.inr 1)) :
    D.glueLoops (lastSwap m) = 1 := by
  have h1 : D.pair (lastLegs n m (.inr 1)) = lastLegs n m (.inr 0) := by rw [← h0, D.pair_pair]
  have fixed (i : Fin 2) :
      D.pair (legMap (lastSwap m) (lastLegs n m (.inr i))) = lastLegs n m (.inr i) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [legMap_lastLegs_inr.1, h1]
    · rw [legMap_lastLegs_inr.2, h0]
  have moved (i : Fin 2) :
      legMap (lastSwap m) (lastLegs n m (.inr i)) ≠ lastLegs n m (.inr i) := fun e => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [legMap_lastLegs_inr.1] at e
      simpa using (lastLegs n m).injective e
    · rw [legMap_lastLegs_inr.2] at e
      simpa using (lastLegs n m).injective e
  have stay (i : Fin 2) (N : ℕ) :
      D.chase (lastSwap m) N (lastLegs n m (.inr i)) = lastLegs n m (.inr i) := by
    induction N with
    | zero => rfl
    | succ N ih => rw [chase_succ_of_ne _ _ _ (moved i), fixed, ih]
  rw [glueLoops, Finset.card_eq_one]
  refine ⟨{Fin.natAdd m 0, Fin.natAdd m 1}, Finset.eq_singleton_iff_nonempty_unique_mem.2
    ⟨Finset.Nonempty.image ⟨Fin.natAdd m 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩ _,
      fun A hA => ?_⟩⟩
  · rw [show (Sum.inr (Fin.natAdd m 0) : HalfEdge (Fin n) (Fin (m + 2))) = lastLegs n m (.inr 0)
      from rfl, stay]
    exact moved 0
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨z, hz⟩ := (lastLegs n m).surjective (.inr l)
    rw [Finset.mem_filter, ← hz] at hl
    rcases z with u | i
    · exact (hl.2 (by rw [chase_of_fixed _ _ _ (legMap_lastLegs_inl u),
        legMap_lastLegs_inl])).elim
    · have hf (N : ℕ) : (fun z => D.pair (legMap (lastSwap m) z))^[N] (Sum.inr l) = Sum.inr l :=
        iterate_fixed (by rw [← hz]; exact fixed i) N
      have hl' : l = Fin.natAdd m i := Sum.inr_injective hz.symm
      ext l'
      simp only [chainLegs, hf, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_insert, Finset.mem_singleton]
      have hex : (∃ N ∈ Finset.range (Fintype.card (Fin (m + 2))), l = l' ∨ l = lastSwap m l') ↔
          l' = l ∨ l' = lastSwap m l :=
        ⟨fun ⟨_, _, h⟩ => h.imp Eq.symm fun h => (Equiv.swap_apply_eq_iff.1 h.symm),
          fun h => ⟨0, by simp, h.imp Eq.symm fun h => (Equiv.swap_apply_eq_iff.2 h).symm⟩⟩
      rw [hex, hl']
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_right, or_comm]

end Glue

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section Field

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **Gluing two legs contracts the tensor.** Let `x` be a combination of Jacobi diagrams with
`m + 2` legs. If their last two legs are glued, the tensor for a metrized Lie superalgebra is
contracted with the form at its last two factors. A circle, which arises if the two legs are the
ends of one chord, counts as the superdimension. -/
theorem diagramTensor_contract (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (k : Type*)
    [CommRing k] [Algebra k K] {m : ℕ} {e : {l // lastSwap m l = l} ≃ Fin m}
    (he : ∀ i, (e.symm i : Fin (m + 2)) = Fin.castAdd 2 i) (x : Space k (Fin (m + 2)))
    (a : Fin m → ι) :
    g.diagramTensor k B b m (Space.relabelLegs k e (Space.contract k
      (∑ i, (-1) ^ (b.degree i).val) (lastSwap m) (Equiv.swap_apply_self _ _) x)) a =
      ∑ i, ∑ j, B (b.basis i) (b.basis j) *
        g.diagramTensor k B b (m + 2) x (Fin.append a ![i, j]) := by
  have hG := h.isUnit_det_toMatrix b.basis
  have hβ (u j : ι) : ∑ i, casimirMatrix B b.basis u i * B (b.basis i) (b.basis j) =
      if u = j then 1 else 0 := by
    have e := congrFun (congrFun (Matrix.nonsing_inv_mul _ hG) u) j
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    simpa [casimirMatrix, LinearMap.BilinForm.toMatrix_apply] using e
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
  | hsmul c x hx => simp only [map_smul, Pi.smul_apply, hx, mul_smul_comm, Finset.smul_sum]
  | hof n D =>
    rw [Space.contract_of, map_smul, map_smul, cls_fin, Space.relabelLegs_of,
      diagramTensor_of_isMetrized k h, diagramTensor_of_isMetrized k h]
    have hp := b.mem_part
    have hΩ0 (i j : ι) (hij : b.degree i ≠ b.degree j) : casimirMatrix B b.basis i j = 0 :=
      casimirMatrix_eq_zero h hp hG hij
    have hβ0 (i j : ι) (hij : b.degree i ≠ b.degree j) : B (b.basis i) (b.basis j) = 0 :=
      form_basis_eq_zero h hp hij
    let D' := (D.glue (lastSwap m)
      (D.glueValid_of_involutive (Equiv.swap_apply_self _ _))).relabelLegs e
    have hpair {u v : HalfEdge (Fin n) (Fin m)}
        (huv : D.glueEnd (lastSwap m) (lastLegs n m (.inl u)) = lastLegs n m (.inl v)) :
        D'.pair u = v :=
      Sum.inl_injective ((lastLegs n m).injective ((lastLegs_glue_pair D _ he u).trans huv))
    have hrest (u : HalfEdge (Fin n) (Fin m))
        (hu : ∀ i, D.pair (lastLegs n m (.inr i)) ≠ lastLegs n m (.inl u)) :
        D.pair (lastLegs n m (.inl u)) = lastLegs n m (.inl (D'.pair u)) := by
      obtain ⟨v | i, hv⟩ := (lastLegs n m).surjective (D.pair (lastLegs n m (.inl u)))
      · rw [hpair (glueEnd_of_pair D hv.symm), hv]
      · exact (hu i (by rw [hv, D.pair_pair])).elim
    obtain ⟨x | i, hx⟩ := (lastLegs n m).surjective (D.pair (lastLegs n m (.inr 0)))
    · obtain ⟨y | i, hy⟩ := (lastLegs n m).surjective (D.pair (lastLegs n m (.inr 1)))
      · rw [glueLoops_lastSwap_eq_zero D hx.symm hy.symm, pow_zero, one_smul]
        refine (sum_superStateSum_append b.degree (casimirMatrix B b.basis)
          (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) D D' hx.symm hy.symm
          (hpair ?_) (fun u hu hv => hrest u fun i => ?_) hΩ0 (casimirMatrix_symm h hp hG) hβ0
          (fun u w => ?_) a).symm
        · rw [glueEnd, hx, D.pair_pair, Fintype.card_fin, chase_lastLegs D (by decide) hy.symm]
        · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · rw [← hx]
            exact fun e => hu (Sum.inl_injective ((lastLegs n m).injective e)).symm
          · rw [← hy]
            exact fun e => hv (Sum.inl_injective ((lastLegs n m).injective e)).symm
        · rw [Finset.sum_comm]
          have e (j : ι) : ∑ i, B (b.basis i) (b.basis j) *
              (casimirMatrix B b.basis u i * casimirMatrix B b.basis j w) =
              (if u = j then 1 else 0) * casimirMatrix B b.basis j w := by
            rw [← hβ, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          simp_rw [e]
          simp
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [hy, D.pair_pair] at hx
          simpa using (lastLegs n m).injective hx
        · exact (D.pair_ne _ hy.symm).elim
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (D.pair_ne _ hx.symm).elim
      have h1 : D.pair (lastLegs n m (.inr 1)) = lastLegs n m (.inr 0) := by rw [hx, D.pair_pair]
      rw [glueLoops_lastSwap_eq_one D hx.symm, pow_one]
      have key (i j : ι) := superStateSum_append_circle b.degree (casimirMatrix B b.basis)
        (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) D D' hx.symm
        (fun u => hrest u fun i => by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · rw [← hx]
            simp
          · rw [h1]
            simp) hΩ0 a i j
      have e (j : ι) : ∑ i, B (b.basis i) (b.basis j) * casimirMatrix B b.basis i j =
          (-1) ^ (b.degree j).val := by
        have hd : ∀ d : ZMod 2, d.val = d.val * d.val := by decide
        have e' (i : ι) : B (b.basis i) (b.basis j) * casimirMatrix B b.basis i j =
            ksgn K (b.degree j) (b.degree j) *
              (casimirMatrix B b.basis j i * B (b.basis i) (b.basis j)) := by
          by_cases hij : b.degree i = b.degree j
          · rw [casimirMatrix_symm h hp hG j i, hij]
            ring
          · rw [hβ0 i j hij]
            ring
        simp_rw [e', ← Finset.mul_sum]
        rw [hβ, if_pos rfl, mul_one, hd, neg_one_pow_val_mul]
      simp only [tensorCoeff, key]
      rw [Finset.sum_comm, Pi.smul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_left_comm (B _ _)]
      rw [← Finset.mul_sum, e, Algebra.smul_def, map_pow, map_neg, map_one, mul_comm]
      rfl

end Field

end LieSuperalgebraB
