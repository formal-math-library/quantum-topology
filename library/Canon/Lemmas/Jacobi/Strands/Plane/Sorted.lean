/-
The end value by the orders of the legs.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Merge
import Canon.Lemmas.Jacobi.Strands.Plane.Rename
import Canon.Lemmas.Jacobi.Strands.Sweep.Frame
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex

/-!
# Orders of the legs

At either side of a time of a line the signs contain a zero or order the legs of each strand by
their heights, ties broken by the velocities.  For such an order exactly one numbering of the legs
runs strand by strand and upwards.  So an end value is the sum over the numberings of the end
values restricted to their orders, and the class of an order is that of the numbered diagram.

## Main definitions

* `Jacobi.Strands.IsLegOrder`: signs that order the legs of each strand.
* `Jacobi.Strands.numberingWeight`: one for the order of a numbering, zero otherwise.

## Main results

* `Jacobi.Strands.IsLegOrder.sum_numberingWeight`, `Jacobi.Strands.endValue_congr`
* `Jacobi.Strands.orderClass_rename`, `Jacobi.Strands.IsLegOrder.orderedLegs_of_indexOrder`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram TangleDiagram

variable {t t' s s' m n : ℕ}

section Orders

variable (col : Fin s → Fin n)

/-- The signs say for any two legs of one strand which is above. -/
def IsLegOrder (σ : LegPair col → SignType) : Prop :=
  ∃ H : Fin s → ℝ ×ₗ ℝ, ∀ q : LegPair col,
    H q.1.1 ≠ H q.1.2 ∧ σ q = if H q.1.1 < H q.1.2 then 1 else -1

/-- The weight of the order in which the numbering `π` runs strand by strand and upwards. -/
def numberingWeight (π : Fin m ≃ Fin s) (σ : LegPair col → SignType) : ℝ :=
  if Monotone (col ∘ π) then indexOrder (col ∘ π) (σ ∘ legPairEquiv col π) else 0

variable {col} {σ : LegPair col → SignType}

theorem sign_eq_of_heights {H : Fin s → ℝ ×ₗ ℝ}
    (hH : ∀ q : LegPair col, H q.1.1 ≠ H q.1.2 ∧ σ q = if H q.1.1 < H q.1.2 then 1 else -1)
    (q : LegPair col) : σ q = 1 ↔ H q.1.1 < H q.1.2 := by
  rw [(hH q).2]
  split_ifs with h <;> simp [h]

theorem indexOrder_eq_one_iff :
    indexOrder col σ = 1 ↔ ∀ q : LegPair col, q.1.1 < q.1.2 → σ q = 1 := by
  rw [indexOrder]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

theorem indexOrder_ne_zero_iff : indexOrder col σ ≠ 0 ↔ indexOrder col σ = 1 := by
  rw [indexOrder]
  split_ifs <;> simp

/-- Leg orders restrict along maps of legs. -/
theorem IsLegOrder.comap {col' : Fin s' → Fin n} {σ' : LegPair col' → SignType}
    (h : IsLegOrder col' σ') (g : Fin s → Fin s') (ι : LegPair col → LegPair col')
    (hι : ∀ q, (ι q).1 = (g q.1.1, g q.1.2)) : IsLegOrder col (σ' ∘ ι) := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H ∘ g, fun q => by simpa [hι q] using hH (ι q)⟩

/-- **A leg order has exactly one numbering.** -/
theorem IsLegOrder.sum_numberingWeight (h : IsLegOrder col σ) :
    ∑ π : Equiv.Perm (Fin s), numberingWeight col π σ = 1 := by
  obtain ⟨H, hH⟩ := h
  set f : Fin s → Fin n ×ₗ (ℝ ×ₗ ℝ) := fun l => toLex (col l, H l) with hf
  have hinj : Function.Injective f := fun a b e => by
    by_contra hab
    obtain ⟨hc, hh⟩ := Prod.mk.injEq _ _ _ _ ▸ (toLex.injective e)
    exact (hH ⟨(a, b), hab, hc⟩).1 hh
  have hsort : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hinj.comp (Equiv.injective _))
  have hiff : ∀ π : Equiv.Perm (Fin s), numberingWeight col π σ =
      if π = Tuple.sort f then 1 else 0 := fun π => by
    have key : (Monotone (col ∘ π) ∧ indexOrder (col ∘ π) (σ ∘ legPairEquiv col π) = 1) ↔
        StrictMono (f ∘ π) := by
      rw [indexOrder_eq_one_iff]
      refine ⟨fun h i j hij => Prod.Lex.toLex_lt_toLex.2 ?_, fun h => ⟨fun i j hij => ?_, ?_⟩⟩
      · rcases (h.1 hij.le).lt_or_eq with hc | hc
        · exact Or.inl hc
        · exact Or.inr ⟨hc, (sign_eq_of_heights hH _).1 (h.2 ⟨(i, j), hij.ne, hc⟩ hij)⟩
      · rcases Prod.Lex.toLex_le_toLex.1 (h.monotone hij) with hc | hc
        · exact hc.le
        · exact hc.1.le
      · intro q hq
        refine (sign_eq_of_heights hH _).2 ?_
        rcases Prod.Lex.toLex_lt_toLex.1 (h hq) with hc | hc
        · exact absurd q.2.2 hc.ne
        · exact hc.2
    rw [numberingWeight]
    by_cases hπ : StrictMono (f ∘ π)
    · have e : f ∘ π = f ∘ Tuple.sort f :=
        StrictMono.range_inj hπ hsort |>.1 (by
          rw [Set.range_comp f π, Set.range_comp f (Tuple.sort f), Equiv.range_eq_univ,
            Equiv.range_eq_univ])
      rw [if_pos (key.2 hπ).1, (key.2 hπ).2,
        if_pos (Equiv.ext fun i => hinj (congrFun e i))]
    · rw [if_neg (fun e : π = Tuple.sort f => hπ (e ▸ hsort))]
      split_ifs with hm
      · by_contra h0
        exact hπ (key.1 ⟨hm, indexOrder_ne_zero_iff.1 h0⟩)
      · rfl
  rw [Finset.sum_congr rfl fun π _ => hiff π, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- The ordered legs of a numbering. -/
theorem IsLegOrder.orderedLegs_eq_map (h : IsLegOrder col σ) (π : Fin m ≃ Fin s)
    (hπ : indexOrder (col ∘ π) (σ ∘ legPairEquiv col π) = 1) (i : Fin n) :
    orderedLegs col σ i = ((List.finRange m).map π).filter fun l => col l = i := by
  obtain ⟨H, hH⟩ := h
  refine orderedLegs_eq col σ i _ (((List.nodup_finRange m).map π.injective).filter _)
    (fun a => by simp [(⟨π.symm a, π.apply_symm_apply a⟩ : ∃ x, π x = a)]) ?_
  refine (List.Pairwise.filter _ ?_)
  refine List.pairwise_map.2 ((List.pairwise_lt_finRange m).imp fun {x y} hxy q => ⟨?_, ?_⟩)
  · intro e
    have hc : (col ∘ π) x = (col ∘ π) y := by
      have h2 := q.2.2; rw [e] at h2; exact h2
    have hq : legPairEquiv col π ⟨(x, y), hxy.ne, hc⟩ = q := Subtype.ext e.symm
    have := indexOrder_eq_one_iff.1 hπ ⟨(x, y), hxy.ne, hc⟩ hxy
    rwa [Function.comp_apply, hq] at this
  · intro e
    have hc : col (π x) = col (π y) := by
      have h2 := q.2.2; rw [e] at h2; exact h2.symm
    have h1 := (indexOrder_eq_one_iff.1 hπ) ⟨(x, y), hxy.ne, hc⟩ hxy
    rw [ne_eq, sign_eq_of_heights hH, show q.1.1 = π y from (Prod.ext_iff.1 e).1,
      show q.1.2 = π x from (Prod.ext_iff.1 e).2]
    exact ((sign_eq_of_heights hH _).1 h1).asymm

/-- The legs in the order of their numbers. -/
theorem IsLegOrder.orderedLegs_of_indexOrder (h : IsLegOrder col σ) (h1 : indexOrder col σ = 1)
    (i : Fin n) : orderedLegs col σ i = (List.finRange s).filter fun l => col l = i := by
  have := h.orderedLegs_eq_map (Equiv.refl _) h1 i
  simpa using this

end Orders

section Rename

variable (col' : Fin s' → Fin n) (e : Fin t ≃ Fin t') (g : Fin s ≃ Fin s')
  (D : Diagram (Fin t) (Fin s))

theorem isLegLinked_rename_iff :
    (D.map (halfEdgeEquiv e g)).IsLegLinked ↔ D.IsLegLinked :=
  ⟨fun h => by
    have h' := Invariance.isLegLinked_rename e.symm g.symm h
    rwa [map_map, show (halfEdgeEquiv e g).trans (halfEdgeEquiv e.symm g.symm) = Equiv.refl _ from
      Equiv.ext fun x => by rcases x with ⟨v, i⟩ | l <;> simp, map_refl] at h',
    Invariance.isLegLinked_rename e g⟩

/-- **The class of an order of the legs after a renaming.** -/
theorem orderClass_rename {σ : LegPair (col' ∘ g) → SignType} (h : IsLegOrder (col' ∘ g) σ) :
    orderClass (D.map (halfEdgeEquiv e g)) col' (σ ∘ (legPairEquiv col' g).symm) =
      orderClass D (col' ∘ g) σ := by
  by_cases hl : D.IsLegLinked
  swap
  · rw [orderClass, orderClass, dif_neg hl, dif_neg (mt (isLegLinked_rename_iff e g D).1 hl)]
  rw [orderClass, orderClass, dif_pos hl, dif_pos ((isLegLinked_rename_iff e g D).2 hl)]
  refine TangleSpace.of_iso ⟨e, g, rfl, fun i => ?_⟩
  have h' : IsLegOrder col' (σ ∘ (legPairEquiv col' g).symm) :=
    h.comap g.symm _ fun q => rfl
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin s), numberingWeight (col' ∘ g) π σ ≠ 0 :=
    (Finset.exists_ne_zero_of_sum_ne_zero (by rw [h.sum_numberingWeight]; exact one_ne_zero)).imp
      fun _ hx => hx.2
  have h1 : indexOrder ((col' ∘ g) ∘ π) (σ ∘ legPairEquiv (col' ∘ g) π) = 1 := by
    rw [numberingWeight] at hπ
    split_ifs at hπ
    · exact indexOrder_ne_zero_iff.1 hπ
    · exact absurd rfl hπ
  have h2 : indexOrder (col' ∘ π.trans g)
      ((σ ∘ (legPairEquiv col' g).symm) ∘ legPairEquiv col' (π.trans g)) = 1 := by
    refine indexOrder_eq_one_iff.2 fun q hq => ?_
    refine Eq.trans (congrArg σ (Subtype.ext ?_)) (indexOrder_eq_one_iff.1 h1 q hq)
    exact Prod.ext (g.symm_apply_apply _) (g.symm_apply_apply _)
  change orderedLegs col' (σ ∘ (legPairEquiv col' g).symm) i =
    (orderedLegs (col' ∘ g) σ i).map g
  rw [h'.orderedLegs_eq_map (π.trans g) h2 i, h.orderedLegs_eq_map π h1 i]
  simp [List.filter_map, Function.comp_def, List.map_map]

/-- The weight of a class after a renaming. -/
theorem orderWeight_rename (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)
    {σ : LegPair (col' ∘ g) → SignType} (h : IsLegOrder (col' ∘ g) σ) :
    orderWeight (D.map (halfEdgeEquiv e g)) col' f (σ ∘ (legPairEquiv col' g).symm) =
      orderWeight D (col' ∘ g) f σ :=
  congrArg f (orderClass_rename col' e g D h)

end Rename

section Weights

variable (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  (T : Finset (HalfEdge (Fin t) (Fin s))) {Φ Φ' : (LegPair col → SignType) → ℝ}
  (ψ : PlaneCoord t s → ℝ)

/-- The signs beside a time order the legs or contain a zero. -/
theorem isLegOrder_sideSigns (x d : PlaneCoord t s) {sg : SignType} (hsg : sg = 1 ∨ sg = -1)
    (hne : ∀ q : LegPair col, sideSigns (fun c => planeConstraint p v w col D c x)
      (fun c => (planeConstraint p v w col D c).linear d) sg (Sum.inr q) ≠ 0) :
    IsLegOrder col fun q => sideSigns (fun c => planeConstraint p v w col D c x)
      (fun c => (planeConstraint p v w col D c).linear d) sg (Sum.inr q) := by
  refine ⟨fun l => toLex (x (Sum.inl (Sum.inr l)), (sg : ℝ) * d (Sum.inl (Sum.inr l))), fun q => ?_⟩
  have key : ∀ a b a' b' : ℝ,
      (if b - a = 0 then sg * SignType.sign (b' - a') else SignType.sign (b - a)) ≠ 0 →
        toLex (a, (sg : ℝ) * a') ≠ toLex (b, (sg : ℝ) * b') ∧
        (if b - a = 0 then sg * SignType.sign (b' - a') else SignType.sign (b - a)) =
          if toLex (a, (sg : ℝ) * a') < toLex (b, (sg : ℝ) * b') then 1 else -1 := by
    intro a b a' b' hq
    simp only [ne_eq, toLex_inj, Prod.mk.injEq, Prod.Lex.toLex_lt_toLex]
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, sub_ne_zero.2 h.ne', sign_pos (sub_pos.2 h)]
    · subst h
      rw [if_pos (sub_self a)] at hq ⊢
      have hd : a' ≠ b' := fun e => hq (by simp [e])
      rcases lt_or_gt_of_ne hd with h' | h' <;> rcases hsg with rfl | rfl <;>
        simp [h'.ne, h'.ne', h', h'.asymm, sign_pos (sub_pos.2 h'), sign_neg (sub_neg.2 h')]
    · simp [h.asymm, h.ne', sub_ne_zero.2 h.ne, sign_neg (sub_neg.2 h)]
  have hq := hne q
  simp only [sideSigns, planeConstraint, planeCoordinate, Sum.elim_inr, AffineMap.coe_sub,
    Pi.sub_apply, LinearMap.coe_toAffineMap, AffineMap.sub_linear, LinearMap.sub_apply,
    LinearMap.toAffineMap_linear, LinearMap.proj_apply] at hq ⊢
  exact key _ _ _ _ hq

/-- **Only the values on leg orders matter.** -/
theorem endValue_congr (h : ∀ σ, IsLegOrder col σ → Φ σ = Φ' σ) :
    endValue p v w col D T Φ ψ = endValue p v w col D T Φ' ψ := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  rw [endDensity, endDensity]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  have key : ∀ sg, sg = 1 ∨ sg = -1 →
      orientedWeight col T Φ (sideSigns (crossingValue p v w col D T c u)
        (constraintRate p v w col D T u) sg) =
      orientedWeight col T Φ' (sideSigns (crossingValue p v w col D T c u)
        (constraintRate p v w col D T u) sg) := fun sg hsg => by
    rw [orientedWeight, orientedWeight]
    split_ifs with h0
    · rfl
    · push Not at h0
      exact congrArg _ (h _ (isLegOrder_sideSigns p v w col D _ _ hsg fun q => h0 _))
  simp only [endTerm, jump, key 1 (Or.inl rfl), key (-1) (Or.inr rfl)]

/-- The end value is linear in the weight. -/
theorem endValue_sum {ι : Type*} (I : Finset ι) (W : ι → (LegPair col → SignType) → ℝ)
    (hT : D.IsEdgeDirection T) (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) :
    endValue p v w col D T (fun σ => ∑ i ∈ I, W i σ) ψ =
      ∑ i ∈ I, endValue p v w col D T (W i) ψ := by
  simp only [endValue]
  rw [← integral_finsetSum I fun i _ => integrable_endDensity p v w col D (W i) ψ hT hψ hM]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [endDensity, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  have e : ∀ σ, orientedWeight col T (fun σ => ∑ i ∈ I, W i σ) σ =
      ∑ i ∈ I, orientedWeight col T (W i) σ := fun σ => by
    simp only [orientedWeight]
    split_ifs <;> simp [Finset.mul_sum]
  simp only [endTerm, jump, e]
  split_ifs <;> simp [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

/-- A factor of the weight is a factor of the end value. -/
theorem endValue_const_mul (a : ℝ) :
    endValue p v w col D T (fun σ => a * Φ σ) ψ = a * endValue p v w col D T Φ ψ := by
  simp only [endValue, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [endDensity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∀ σ, orientedWeight col T (fun σ => a * Φ σ) σ = a * orientedWeight col T Φ σ :=
    fun σ => by
      simp only [orientedWeight]
      split_ifs <;> ring
  simp only [endTerm, jump, e]
  split_ifs <;> ring

end Weights

end Jacobi.Strands

end
