/-
Prescribed sums over the periods of the translates of an axis.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Freeness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Prescribed sums over the periods of the translates of an axis

Let `w` have a primitive axis, let `n ≥ 1` and let `N` be the normal closure of `wⁿ`.  In the
graph of the orbits of `N` the translates of `n` periods of the axis by representatives of the
different cosets of `N⟨w⟩` are linearly independent over `ℚ`: one of any finitely many of them has
an edge of its own.  So edge functions invariant under `N` take prescribed sums on them.

## Main results

* `TreeSpelling.LoopSystem.Admissible.exists_private_subset`.
* `TreeSpelling.Axis.exists_periodSum_eq`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Finset
open scoped Classical

/-- In an admissible system each non-empty subfamily has a private traversal. -/
theorem LoopSystem.Admissible.exists_private_subset {S P Ed Ve : Type*}
    {L : LoopSystem S P Ed Ve} [Fintype P] [Fintype Ve] [DecidableEq S] [DecidableEq Ed]
    [DecidableEq Ve] {R : Finset S} {Ed' : Finset Ed} (h : L.Admissible R Ed') {Q : Finset S}
    (hQR : Q ⊆ R) (hQ : Q.Nonempty) : ∃ p, L.loop p ∈ Q ∧ L.IsPrivate Q p := by
  induction R using Finset.strongInduction generalizing Ed' with
  | _ R ih =>
    obtain ⟨p, hp, hpriv⟩ := h.exists_private (hQ.mono hQR)
    by_cases hpQ : L.loop p ∈ Q
    · exact ⟨p, hpQ, fun q hq => hpriv q (hQR hq)⟩
    · exact ih _ (erase_ssubset hp) (h.erase hp hpriv) (subset_erase.2 ⟨hQR, hpQ⟩)

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V] {T : FreeTree G E V} {w : G}

namespace Axis

variable (A : Axis T w)

/-- The sum of an edge function over `n` periods of the translate of the axis, with the signs of
the directions. -/
def periodSum {M : Type*} [AddCommGroup M] (k : E → M) (n : ℕ) (x : G) : M :=
  ∑ j ∈ range (n * A.period),
    if (A.dart j).2 then k (x • (A.dart j).1) else -k (x • (A.dart j).1)

variable {A}

/-- The sum over the periods depends on the coset only. -/
theorem periodSum_mul_zpow {M : Type*} [AddCommGroup M] {k : E → M} {n : ℕ}
    (hk : ∀ u ∈ Subgroup.normalClosure ({w ^ n} : Set G), ∀ e, k (u • e) = k e)
    {u : G} (hu : u ∈ Subgroup.normalClosure ({w ^ n} : Set G)) (x : G) (m : ℤ) :
    A.periodSum k n (u * x * w ^ m) = A.periodSum k n x := by
  have hleft : ∀ y, A.periodSum k n (u * y) = A.periodSum k n y := fun y => by
    simp only [periodSum, mul_smul, hk u hu]
  have hwn : ∀ y e, k (y • w ^ n • e) = k (y • e) := fun y e => by
    rw [show y • w ^ n • e = (y * w ^ n * y⁻¹) • y • e by rw [mul_smul, inv_smul_smul, mul_smul]]
    exact hk _ ((Subgroup.normalClosure_normal (s := ({w ^ n} : Set G))).conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton _)) y) _
  let F : G → ℤ → M := fun y j =>
    if (A.dart j).2 then k (y • (A.dart j).1) else -k (y • (A.dart j).1)
  have hFper : ∀ y j, F y (j + (n * A.period : ℕ)) = F y j := fun y j => by
    have h := A.translates_zpow n j
    rw [show ((n : ℤ) * A.period) = ((n * A.period : ℕ) : ℤ) by push_cast; ring] at h
    simp only [F, ← h, moveDart_fst, moveDart_snd, zpow_natCast, hwn]
  have hsum : ∀ y (c : ℤ), ∑ j ∈ range (n * A.period), F y ((j : ℤ) + c) =
      ∑ j ∈ range (n * A.period), F y (j : ℤ) := by
    intro y
    have hstep : ∀ c : ℤ, ∑ j ∈ range (n * A.period), F y ((j : ℤ) + (c + 1)) =
        ∑ j ∈ range (n * A.period), F y ((j : ℤ) + c) := by
      intro c
      have h₁ := sum_range_succ' (fun j : ℕ => F y ((j : ℤ) + c)) (n * A.period)
      have h₂ := sum_range_succ (fun j : ℕ => F y ((j : ℤ) + c)) (n * A.period)
      rw [h₂] at h₁
      have h₃ : F y (((n * A.period : ℕ) : ℤ) + c) = F y ((0 : ℕ) + c) := by
        rw [add_comm, hFper]; simp
      rw [h₃] at h₁
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (add_right_cancel h₁).symm
      push_cast; ring_nf
    intro c
    induction c using Int.induction_on with
    | zero => simp
    | succ c ih => rw [hstep, ih]
    | pred c ih =>
      rw [← ih]
      conv_rhs => rw [show -(c : ℤ) = -(c : ℤ) - 1 + 1 by ring]
      rw [hstep]
  rw [mul_assoc, hleft]
  show ∑ j ∈ range (n * A.period), F (x * w ^ m) (j : ℤ) = _
  rw [← show ∑ j ∈ range (n * A.period), F x ((j : ℤ) + m * A.period) =
    A.periodSum k n x from hsum x _]
  refine sum_congr rfl fun j _ => ?_
  simp only [F, ← A.translates_zpow m (j : ℤ), moveDart_fst, moveDart_snd, mul_smul]

variable (A)

/-- **Prescribed sums.**  Every function of the cosets of `N⟨w⟩` is the sum over the periods of
an edge function invariant under `N`. -/
theorem exists_periodSum_eq (hA : A.Primitive)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) {n : ℕ} (hn : 0 < n)
    {M : Type*} [AddCommGroup M] [Module ℚ M] (f : G → M)
    (hf : ∀ u ∈ Subgroup.normalClosure ({w ^ n} : Set G), ∀ x (m : ℤ),
      f (u * x * w ^ m) = f x) :
    ∃ k : E → M, (∀ u ∈ Subgroup.normalClosure ({w ^ n} : Set G), ∀ e, k (u • e) = k e) ∧
      ∀ x, A.periodSum k n x = f x := by
  have : NeZero A.period := ⟨A.period_pos.ne'⟩
  set N := Subgroup.normalClosure ({w ^ n} : Set G)
  let vec : G → (EdgeClass N E →₀ ℚ) := fun x =>
    ∑ j ∈ range (n * A.period),
      Finsupp.single (cls N (x • (A.dart j).1)) (if (A.dart j).2 then 1 else -1)
  set D := N ⊔ Subgroup.zpowers w
  have hD : ∀ {x y : G}, x⁻¹ * y ∈ D → ∃ u ∈ N, ∃ m : ℤ, y = u * x * w ^ m := fun {x y} h => by
    obtain ⟨u, hu, z, ⟨m, rfl⟩, huz⟩ := Subgroup.mem_sup_of_normal_left.1 h
    refine ⟨x * u * x⁻¹, (Subgroup.normalClosure_normal (s := ({w ^ n} : Set G))).conj_mem _ hu x,
      m, ?_⟩
    rw [show y = x * (u * w ^ m) by rw [huz, mul_inv_cancel_left]]
    group
  have hli : LinearIndependent ℚ fun q : G ⧸ D => vec q.out := by
    rw [linearIndependent_iff']
    intro s c hc q₀ hq₀
    by_contra hne₀
    set Q := s.filter fun q => c q ≠ 0
    have hq₀Q : q₀ ∈ Q := mem_filter.2 ⟨hq₀, hne₀⟩
    -- Conjugators for the coincidences among the finitely many translates.
    have hU : ∀ t : ((G ⧸ D) × ℕ) × ((G ⧸ D) × ℕ), ∃ S : Finset G,
        (∃ u ∈ N, u • t.1.1.out • (A.dart t.1.2).1 = t.2.1.out • (A.dart t.2.2).1) →
        ∃ u ∈ N, u • t.1.1.out • (A.dart t.1.2).1 = t.2.1.out • (A.dart t.2.2).1 ∧
          u ∈ Subgroup.closure ((fun z => z * w ^ n * z⁻¹) '' (S : Set G)) := fun t => by
      by_cases h : ∃ u ∈ N, u • t.1.1.out • (A.dart t.1.2).1 = t.2.1.out • (A.dart t.2.2).1
      · obtain ⟨u, hu, he⟩ := h
        obtain ⟨S, -, hS⟩ := exists_finset_of_mem_normalClosure hu
        exact ⟨S, fun _ => ⟨u, hu, he, hS⟩⟩
      · exact ⟨∅, fun h' => absurd h' h⟩
    choose U hU using hU
    let J := Q ×ˢ range (n * A.period)
    let S : Finset G := Q.image Quotient.out ∪ (J ×ˢ J).biUnion U
    set H := Subgroup.closure ((fun z => z * w * z⁻¹) '' (S : Set G)) with hH
    obtain ⟨hfg, R, F, -, hreps, hs⟩ :=
      exists_family A hA hloc (S := S) ⟨_, mem_union_left _ (mem_image_of_mem _ hq₀Q)⟩ ∅ hH
    have hrep : ∀ q : ↥Q, ∃ f : ↥R, ∃ h ∈ H, q.1.out = h * F.rep f := fun q =>
      hreps _ (mem_union_left _ (mem_image_of_mem _ q.2))
    choose fr hr hhr hrep using hrep
    obtain ⟨⟨g, i₀⟩, hg, hpriv⟩ := (F.admissible hfg hloc hs).exists_private_subset
      (Q := (univ : Finset ↥Q).image fr) (subset_univ _) ⟨_, mem_image_of_mem _ (mem_univ ⟨q₀, hq₀Q⟩)⟩
    obtain ⟨⟨q, hq⟩, -, hqg⟩ := mem_image.1 hg
    change fr ⟨q, hq⟩ = g at hqg
    set e₀ := q.out • (A.dart i₀).1
    have hcoef : ∀ q', q' ∈ Q → ∀ j ∈ range (n * A.period),
        cls N (q'.out • (A.dart j).1) = cls N e₀ → q' = q ∧ (A.dart j).2 = (A.dart i₀).2 := by
      intro q' hq' j hj hcls
      have hi₀ : (i₀ : ℕ) ∈ range (n * A.period) := mem_range.2
        (lt_of_lt_of_le i₀.2 (Nat.le_mul_of_pos_left _ hn))
      obtain ⟨u, hu, hue, hucl⟩ := hU ((q, i₀), (q', j)) (by
        obtain ⟨u, hu, he⟩ := cls_eq_iff.1 hcls
        exact ⟨u, hu, he⟩)
      have huH : u ∈ H := by
        refine (Subgroup.closure_le _).2 ?_ hucl
        rintro _ ⟨z, hz, rfl⟩
        show z * w ^ n * z⁻¹ ∈ H
        rw [← conj_pow]
        exact pow_mem (Subgroup.subset_closure (k := (fun z => z * w * z⁻¹) '' (S : Set G))
          ⟨z, mem_union_right _ (mem_biUnion.2 ⟨((q, (i₀ : ℕ)), (q', j)),
            mem_product.2 ⟨mem_product.2 ⟨hq, hi₀⟩, mem_product.2 ⟨hq', hj⟩⟩, hz⟩), rfl⟩) n
      obtain ⟨k, a, hka⟩ : ∃ (k : Fin A.period) (a : ℤ), (j : ℤ) = (k : ℤ) + a * A.period := by
        refine ⟨⟨j % A.period, Nat.mod_lt _ A.period_pos⟩, (j / A.period : ℕ), ?_⟩
        have := Nat.mod_add_div j A.period
        push_cast
        exact_mod_cast (by rw [mul_comm] at this; exact this.symm)
      have hHcls : cls H (F.rep (fr ⟨q', hq'⟩) • (A.dart k).1) =
          cls H (F.rep g • (A.dart i₀).1) := by
        rw [← F.cls_edge_periodic _ _ a, ← hka, ← cls_smul (hhr ⟨q', hq'⟩) (F.rep _ • _),
          ← mul_smul, ← hrep]
        show cls H (q'.out • (A.dart j).1) = _
        rw [← hue, cls_smul huH, hrep ⟨q, hq⟩, mul_smul, cls_smul (hhr _), hqg]
      have hp := hpriv (fr ⟨q', hq'⟩, k) (mem_image_of_mem _ (mem_univ _)) hHcls
      obtain rfl : k = i₀ := (Prod.ext_iff.1 hp).2
      have hdart : (A.dart (j : ℤ)).1 = w ^ a • (A.dart (k : ℤ)).1 ∧
          (A.dart (j : ℤ)).2 = (A.dart (k : ℤ)).2 := by
        rw [hka, ← A.translates_zpow a]
        exact ⟨rfl, rfl⟩
      refine ⟨?_, hdart.2⟩
      have he : q'.out * w ^ a = u * q.out := by
        refine T.smul_left_cancel (e := (A.dart (k : ℤ)).1) ?_
        rw [mul_smul, ← hdart.1, mul_smul]
        exact hue.symm
      rw [← QuotientGroup.out_eq' q', ← QuotientGroup.out_eq' q, QuotientGroup.eq]
      have hu' := (Subgroup.normalClosure_normal (s := ({w ^ n} : Set G))).conj_mem _
        (inv_mem hu) q'.out⁻¹
      rw [inv_inv] at hu'
      refine Subgroup.mem_sup_of_normal_left.2
        ⟨q'.out⁻¹ * u⁻¹ * q'.out, hu', w ^ a, Subgroup.zpow_mem_zpowers w a, ?_⟩
      rw [mul_assoc, mul_assoc, he, inv_mul_cancel_left]
    have happly : ∀ q' ∈ s, c q' • vec q'.out (cls N e₀) =
        if q' = q then c q * vec q.out (cls N e₀) else 0 := fun q' hq' => by
      by_cases hqq : q' = q
      · rw [if_pos hqq, hqq, smul_eq_mul]
      rw [if_neg hqq]
      by_cases hc0 : c q' = 0
      · rw [hc0, zero_smul]
      simp only [vec, Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
      rw [sum_eq_zero, mul_zero]
      intro j hj
      refine Finsupp.single_eq_of_ne fun h => hqq ?_
      exact (hcoef q' (mem_filter.2 ⟨hq', hc0⟩) j hj h.symm).1
    have h₁ := congrArg (fun φ => φ (cls N e₀)) hc
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h₁
    rw [sum_congr rfl happly, sum_ite_eq', if_pos (mem_filter.1 hq).1] at h₁
    have h₂ : vec q.out (cls N e₀) = (if (A.dart i₀).2 then 1 else -1) *
        ((range (n * A.period)).filter fun j : ℕ =>
          cls N (q.out • (A.dart j).1) = cls N e₀).card := by
      simp only [vec, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
      rw [← sum_filter, sum_congr rfl fun j hj => by
        rw [(hcoef q hq j (mem_filter.1 hj).1 (mem_filter.1 hj).2).2],
        sum_const, nsmul_eq_mul, mul_comm]
    have h₃ : 0 < ((range (n * A.period)).filter fun j : ℕ =>
        cls N (q.out • (A.dart j).1) = cls N e₀).card :=
      card_pos.2 ⟨i₀, mem_filter.2 ⟨mem_range.2
        (lt_of_lt_of_le i₀.2 (Nat.le_mul_of_pos_left _ hn)), rfl⟩⟩
    rw [h₂] at h₁
    refine (mem_filter.1 hq).2 ((mul_eq_zero.1 h₁).resolve_right ?_)
    refine mul_ne_zero ?_ (Nat.cast_ne_zero.2 h₃.ne')
    split <;> norm_num
  obtain ⟨L, hL⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr ℚ fun q => f q.out)
  let k : E → M := fun e => L (Finsupp.single (cls N e) 1)
  have hk : ∀ u ∈ N, ∀ e, k (u • e) = k e := fun u hu e => by simp only [k, cls_smul hu]
  refine ⟨k, hk, fun x => ?_⟩
  set q : G ⧸ D := QuotientGroup.mk x
  obtain ⟨u, hu, m, hx⟩ := hD (x := q.out) (y := x)
    (QuotientGroup.eq.1 (QuotientGroup.out_eq' q))
  rw [hx, periodSum_mul_zpow hk hu, hf u hu]
  have hvec : A.periodSum k n q.out = L (vec q.out) := by
    simp only [periodSum, vec, map_sum]
    refine sum_congr rfl fun j _ => ?_
    split
    · rfl
    · rw [Finsupp.single_neg, map_neg]
  have h := LinearMap.congr_fun hL (Module.Basis.span hli q)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis,
    congrArg Subtype.val (Module.Basis.span_apply hli q)] at h
  rw [hvec]
  exact h

end Axis

end TreeSpelling
