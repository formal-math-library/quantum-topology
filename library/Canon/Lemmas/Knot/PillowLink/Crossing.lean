/-
Paths above Schubert's normal form and their crossings beneath the bridges.
-/
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FundamentalGroup.SheetPair
import Canon.Lemmas.Knot.PillowLink.Overlap

/-!
# Crossings beneath the bridges

The upper part of the complement of Schubert's normal form and the two caps beneath the bridges have
a free fundamental group on two generators, one for each bridge.  The word of a loop is read off
from its passages beneath the bridges.

## Main definitions and results

* `Knot.PillowLink.upper`: the upper part and the caps.
* `Knot.PillowLink.IsCrossing Ψ`: the function `Ψ` on paths reads off their passages.
* `Knot.PillowLink.exists_isCrossing`: the isomorphism with the free group.
* `Knot.PillowLink.IsCrossing.arcPath_cross`: one passage contributes one letter.
-/

open Real Set Metric Function Knot.TwoBridgeCover FundamentalGroup MulOpposite
open scoped unitInterval Topology

noncomputable section

namespace Knot.PillowLink

/-- The upper part of the complement, completed by the caps beneath the bridges. -/
def upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  part 1 (Homeomorph.refl _) ∪ ⋃ i, cap i

/-- The function `Ψ` on paths reads off their passages beneath the bridges.  Its values lie in the
opposite group, as the fundamental group composes loops from right to left. -/
structure IsCrossing (Ψ : ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ) : Prop where
  /-- The function is multiplicative on composable paths. -/
  mul : ∀ {a b c} (p : Path a b) (q : Path b c), (∀ t, p t ∈ upper) → (∀ t, q t ∈ upper) →
    Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q
  /-- Homotopic paths have the same value. -/
  homotopic : ∀ {a b} (p q : Path a b) (hp : ∀ t, p t ∈ upper) (hq : ∀ t, q t ∈ upper),
    (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q
  /-- Nothing is passed in the upper part. -/
  eq_one : ∀ {a b} (p : Path a b), (∀ t, p t ∈ part 1 (Homeomorph.refl _)) → Ψ _ _ p = 1
  /-- In a cap the two sides of the wall differ by the generator of the bridge. -/
  eq_op : ∀ i {a b} (p : Path a b), (∀ t, p t ∈ cap i) →
    Ψ _ _ p = op (sideValue (halfCap (-1)) b * (sideValue (halfCap (-1)) a)⁻¹)

/-- The upper pole lies in the upper part. -/
theorem pole_mem_upper : pole 1 (one_pow 2) ∈ upper := .inl (pole_mem_part _)

/-- The upper part and the caps have a free group on two generators. -/
theorem exists_isCrossing :
    ∃ (ψ : FundamentalGroup ↥upper ⟨pole 1 (one_pow 2), pole_mem_upper⟩ ≃* FreeGroup (Fin 2))
      (Ψ : ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ),
      IsCrossing Ψ ∧ ∀ (l : Path (pole 1 (one_pow 2)) (pole 1 (one_pow 2))) (hl : ∀ t, l t ∈ upper),
        ψ (VanKampen.loopClass pole_mem_upper l hl) = (Ψ _ _ l).unop := by
  obtain ⟨ψ, Ψ, h1, h2, h3, h4, h5⟩ := exists_mulEquiv_cocycle_of_sheets (isOpen_part 1) isOpen_cap
    (isSimplyConnected_part (one_pow 2)) isSimplyConnected_cap (fun _ _ => disjoint_cap)
    (isOpen_halfCap 1) (isOpen_halfCap (-1)) cap_inter_part
    (fun i => disjoint_left.2 fun z h h' => by linarith [h.2, h'.2])
    (fun i => (isSimplyConnected_halfCap (one_pow 2) i).isPathConnected)
    (fun i => (isSimplyConnected_halfCap neg_one_sq i).isPathConnected) (pole_mem_part (one_pow 2))
  exact ⟨ψ, Ψ, ⟨h1, h2, h3, h4⟩, h5⟩

/-- The value on the far side of a wall is the generator of its bridge. -/
theorem sideValue_of_mem_halfCap {i : Fin 2} {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : z ∈ halfCap (-1) i) : sideValue (halfCap (-1)) z = FreeGroup.of i :=
  sideValue_of_mem (fun i j x hi hj => by
    by_contra hij
    exact (disjoint_cap hij).le_bot ⟨hi.1, hj.1⟩) h

/-- The value on the near side of a wall is trivial. -/
theorem sideValue_of_mem_halfCap_one {i : Fin 2} {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : z ∈ halfCap 1 i) : sideValue (halfCap (-1)) z = 1 :=
  sideValue_of_forall_notMem fun j hj => by
    obtain rfl | hij := eq_or_ne i j
    · linarith [h.2, hj.2]
    · exact (disjoint_cap hij).le_bot ⟨h.1, hj.1⟩

variable {Ψ : ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ}

/-- The values on consecutive arcs of a curve are multiplied. -/
theorem IsCrossing.arcPath_mul (h : IsCrossing Ψ)
    {E : C(ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : ∀ s, E s ∈ upper) (a b c : ℝ) :
    Ψ _ _ (arcPath E a c) = Ψ _ _ (arcPath E a b) * Ψ _ _ (arcPath E b c) := by
  rw [← h.mul _ _ (fun _ => hE _) fun _ => hE _]
  refine h.homotopic _ _ (fun _ => hE _) (Path.trans_mem (fun _ => hE _) fun _ => hE _) ?_
  have key := (SimplyConnectedSpace.paths_homotopic (arcPath (ContinuousMap.id ℝ) a c)
    ((arcPath (ContinuousMap.id ℝ) a b).trans (arcPath (ContinuousMap.id ℝ) b c))).map
      (⟨fun s => ⟨E s, hE s⟩, by fun_prop⟩ : C(ℝ, ↥upper))
  rw [Path.map_trans] at key
  rw [Path.subtypeMk_trans _ _ (fun _ => hE _) fun _ => hE _]
  exact key

/-- The letter of one passage beneath a bridge. -/
theorem IsCrossing.arcPath_cross (h : IsCrossing Ψ)
    {E : C(ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : ∀ s, E s ∈ upper) {a b k : ℝ}
    (hak : a < k) (hkb : k < b) (hpart : ∀ s ∈ Icc a b, s ≠ k → E s ∈ part 1 (Homeomorph.refl _))
    {i : Fin 2} (hk : E k ∈ cap i) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (h1 : ∀ᶠ s in 𝓝[<] k, 0 < n * (sgn i * (E s).1 3))
    (h2 : ∀ᶠ s in 𝓝[>] k, 0 < -n * (sgn i * (E s).1 3)) :
    Ψ _ _ (arcPath E a b) = op (FreeGroup.of i ^ n) := by
  have hcap : ∀ᶠ s in 𝓝 k, E s ∈ cap i := E.continuous.continuousAt ((isOpen_cap i).mem_nhds hk)
  obtain ⟨ε, hε, hcap⟩ := Metric.eventually_nhds_iff.1 hcap
  obtain ⟨a', ha', ha1, ha2⟩ := (h1.and (Ioo_mem_nhdsLT (max_lt hak (sub_lt_self k hε)))).exists
  obtain ⟨b', hb', hb1, hb2⟩ := (h2.and
    (Ioo_mem_nhdsGT (lt_min hkb (lt_add_of_pos_right k hε)))).exists
  rw [max_lt_iff] at ha1
  rw [lt_min_iff] at hb2
  have hmid : ∀ s ∈ Icc a' b', E s ∈ cap i := fun s hs => hcap (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  rw [h.arcPath_mul hE a a' b, h.arcPath_mul hE a' b' b,
    h.eq_one (arcPath E a a') fun t => ?_, h.eq_one (arcPath E b' b) fun t => ?_, one_mul, mul_one,
    h.eq_op i (arcPath E a' b') fun t => hmid _ (add_mul_sub_mem_Icc (ha2.trans hb1).le t)]
  · have hA : E a' ∈ cap i := hmid _ ⟨le_rfl, (ha2.trans hb1).le⟩
    have hB : E b' ∈ cap i := hmid _ ⟨(ha2.trans hb1).le, le_rfl⟩
    rcases hn with rfl | rfl
    · rw [sideValue_of_mem_halfCap_one ⟨hA, by simpa using ha'⟩,
        sideValue_of_mem_halfCap ⟨hB, by simpa using hb'⟩, inv_one, mul_one, zpow_one]
    · rw [sideValue_of_mem_halfCap ⟨hA, by simpa using ha'⟩,
        sideValue_of_mem_halfCap_one ⟨hB, by simpa using hb'⟩, one_mul, zpow_neg_one]
  · have ht := add_mul_sub_mem_Icc hb2.1.le t
    exact hpart _ ⟨(hak.trans hb1).le.trans ht.1, ht.2⟩ (hb1.trans_le ht.1).ne'
  · have ht := add_mul_sub_mem_Icc ha1.1.le t
    exact hpart _ ⟨ht.1, ht.2.trans (ha2.trans hkb).le⟩ (ht.2.trans_lt ha2).ne

end Knot.PillowLink
