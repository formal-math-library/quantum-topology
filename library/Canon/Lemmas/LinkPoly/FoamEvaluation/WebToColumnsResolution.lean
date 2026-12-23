/-
Resolutions can be swept.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepOrder
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Set.Infinite

/-!
# Resolutions can be swept

Only finitely many tilts give two end points of a web one height, so some positive tilt gives
them different heights.  A vertex of a resolution is a
point inside a crossing halfway between a corner and the centroid; as the diagonals cross, its
three segments never all go up, nor all down.

## Main results

* `GlFoam.PlaneWeb.exists_injOn_level`: a positive tilt separates the end points of a web.
* `GlFoam.DrawnDiagram.exists_isSweep_resolution`: every resolution has a sweep with a positive
  tilt.
-/

namespace GlFoam

namespace PlaneWeb

/-- Some positively tilted height separates the end points of a web. -/
theorem exists_injOn_level (Γ : PlaneWeb) :
    ∃ ε, 0 < ε ∧ Set.InjOn (level ε) (Γ.points : Set (ℝ × ℝ)) := by
  classical
  obtain ⟨ε, hε0, hε⟩ := Set.Infinite.exists_notMem_finset (Set.Ioi_infinite (0 : ℝ))
    ((Γ.points ×ˢ Γ.points).image fun x => (x.1.2 - x.2.2) / (x.1.1 - x.2.1))
  refine ⟨ε, hε0, fun p hp q hq heq => ?_⟩
  simp only [level] at heq
  by_cases hx : p.1 = q.1
  · rw [hx] at heq
    exact Prod.ext hx (by linarith)
  · refine absurd (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩) hε
    rw [div_eq_iff (sub_ne_zero.2 hx)]
    linarith

end PlaneWeb

namespace DrawnDiagram

open PlaneWeb

variable (D : DrawnDiagram) (r : D.State)

open Classical in
/-- A point at which three segments of a resolution meet lies inside a crossing. -/
theorem exists_node_of_three {p : ℝ × ℝ}
    (h : 3 ≤ (Finset.univ.filter fun e : Fin (D.resolution r).numEdges =>
      (D.resolution r).tail e = p ∨ (D.resolution r).head e = p).card) :
    ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ D.node c k = p := by
  by_contra hp
  simp only [not_exists, not_and] at hp
  obtain ⟨h1, h2⟩ := D.endWeight_outside r (g := fun n => min n 1) rfl hp
  have e : ∀ f : D.Piece → ℝ × ℝ, (∑ i, if f (D.pieceAt r i) = p then 1 else 0) =
      D.endWeight r f (fun n => min n 1) p := fun f => by
    rw [D.sum_pieceAt r fun x => if f x = p then 1 else 0]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : D.pieceThickness r x = 0
    · simp [h]
    · simp [h, Nat.min_eq_right (Nat.one_le_iff_ne_zero.2 h)]
  have hone : ∀ g : Fin D.numEdges → ℝ × ℝ, g.Injective →
      (∑ x, if g x = p then min (D.colour x) 1 else 0) ≤ 1 := fun g hg =>
    calc (∑ x, if g x = p then min (D.colour x) 1 else 0) ≤ ∑ x, if g x = p then 1 else 0 :=
          Finset.sum_le_sum fun x _ => by split_ifs <;> simp
      _ = (Finset.univ.filter fun x => g x = p).card := (Finset.card_filter _ _).symm
      _ ≤ 1 := Finset.card_le_one.2 fun a ha b hb => hg
          ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  have hhead : Function.Injective D.head := fun a b hab => by
    obtain ⟨a', ha, -⟩ := D.existsUnique_next a
    exact (D.existsUnique_prev a').unique ha.symm (hab.symm.trans ha.symm)
  have htail : Function.Injective D.tail := fun a b hab => by
    obtain ⟨a', ha, -⟩ := D.existsUnique_prev a
    exact (D.existsUnique_next a').unique ha.symm (hab.symm.trans ha.symm)
  have hle : (Finset.univ.filter fun e : Fin (D.resolution r).numEdges =>
      (D.resolution r).tail e = p ∨ (D.resolution r).head e = p).card ≤
      (∑ i, if D.pieceTail (D.pieceAt r i) = p then 1 else 0) +
        ∑ i, if D.pieceHead (D.pieceAt r i) = p then 1 else 0 := by
    rw [← Finset.card_filter, ← Finset.card_filter, Finset.filter_or]
    exact Finset.card_union_le _ _
  rw [e, e, h1, h2] at hle
  have := hone _ hhead
  have := hone _ htail
  omega

/-- If the diagonals `P R` and `Q S` of a quadrilateral cross, the value at `P` of a linear form
is not below those at `Q` and `S` and above the mean of all four. -/
theorem diagonal_not_extremal {P Q R S a b a' b' : ℝ} (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') (hab : a + b = 1) (hab' : a' + b' = 1)
    (hcross : a * P + b * R = a' * Q + b' * S) (hQ : P < Q) (hS : P < S)
    (hmean : (P + Q + R + S) / 4 < P) : False := by
  have hR : R < P := by linarith
  have h1 : a * P + b * R < P :=
    calc a * P + b * R < a * P + b * P := by
          linarith [mul_lt_mul_of_pos_left hR hb]
      _ = P := by rw [← add_mul, hab, one_mul]
  have h2 : P < a' * Q + b' * S :=
    calc P = a' * P + b' * P := by rw [← add_mul, hab', one_mul]
      _ < a' * Q + b' * S := by
          linarith [mul_lt_mul_of_pos_left hQ ha', mul_lt_mul_of_pos_left hS hb']
  linarith

open Classical in
/-- The segments at a point inside a crossing do not all lie on one side of its height. -/
theorem not_all_above (ε σ : ℝ) (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k)
    (hσ : ∀ i, ladderSource i = k ∨ ladderTarget i = k →
      σ * level ε (D.node c k) < σ * level ε (D.node c (ladderSource i)) ∨
        σ * level ε (D.node c k) < σ * level ε (D.node c (ladderTarget i))) : False := by
  obtain ⟨z, ⟨a, b, ha, hb, hab, hza⟩, ⟨a', b', ha', hb', hab', hzb⟩⟩ := (D.strands_cross c).2
  rw [← hza] at hzb
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hzb
  obtain ⟨hx, hy⟩ := hzb
  set L : ℝ × ℝ → ℝ := fun q => σ * level ε q
  have hcross : a * L (D.tail (D.leftStrand c)) + b * L (D.head (D.leftStrand c)) =
      a' * L (D.tail (D.rightStrand c)) + b' * L (D.head (D.rightStrand c)) := by
    simp only [L, level]
    linear_combination (σ * ε) * hx - σ * hy
  fin_cases k
  all_goals first
    | exact absurd hk (by decide)
    | skip
  · have h0 := hσ 0 (by decide)
    have h2 := hσ 2 (by decide)
    have h4 := hσ 4 (by decide)
    simp [node, ladderNode, ladderCentre, halfway, ladderSource, ladderTarget, level] at h0 h2 h4
    simp only [L, level] at hcross
    exact diagonal_not_extremal hb ha' hb' hab hab' hcross (by linarith) (by linarith)
      (by linarith)
  · have h0 := hσ 1 (by decide)
    have h2 := hσ 3 (by decide)
    have h4 := hσ 4 (by decide)
    simp [node, ladderNode, ladderCentre, halfway, ladderSource, ladderTarget, level] at h0 h2 h4
    simp only [L, level] at hcross
    exact diagonal_not_extremal hb' ha hb hab' hab hcross.symm (by linarith) (by linarith)
      (by linarith)
  · have h0 := hσ 6 (by decide)
    have h2 := hσ 3 (by decide)
    have h4 := hσ 5 (by decide)
    simp [node, ladderNode, ladderCentre, halfway, ladderSource, ladderTarget, level] at h0 h2 h4
    simp only [L, level] at hcross
    exact diagonal_not_extremal ha ha' hb' (by linarith) hab' ((add_comm _ _).trans hcross)
      (by linarith) (by linarith) (by linarith)
  · have h0 := hσ 7 (by decide)
    have h2 := hσ 2 (by decide)
    have h4 := hσ 5 (by decide)
    simp [node, ladderNode, ladderCentre, halfway, ladderSource, ladderTarget, level] at h0 h2 h4
    simp only [L, level] at hcross
    exact diagonal_not_extremal ha' ha hb (by linarith) hab ((add_comm _ _).trans hcross.symm)
      (by linarith) (by linarith) (by linarith)

open Classical in
/-- Not all three segments at a point of a resolution leave it to one side of its height. -/
theorem card_le_two_of_forall_lt (ε σ : ℝ) {p : ℝ × ℝ}
    (S : Finset (Fin (D.resolution r).numEdges))
    (hS : ∀ e ∈ S, (D.resolution r).tail e = p ∧
        σ * level ε p < σ * level ε ((D.resolution r).head e) ∨
      (D.resolution r).head e = p ∧ σ * level ε p < σ * level ε ((D.resolution r).tail e)) :
    S.card ≤ 2 := by
  by_contra hcard
  obtain ⟨c, k, hk, rfl⟩ := D.exists_node_of_three r (p := p) (le_trans (by omega)
    (Finset.card_le_card (s := S) fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ e,
      (hS e he).imp And.left And.left⟩))
  have hpiece : ∀ e ∈ S, ∃ i, D.pieceAt r e = .inr (c, i) ∧
      (ladderSource i = k ∧ σ * level ε (D.node c k) <
          σ * level ε (D.node c (ladderTarget i)) ∨
        ladderTarget i = k ∧ σ * level ε (D.node c k) <
          σ * level ε (D.node c (ladderSource i))) := by
    intro e he
    have h' := hS e he
    simp only [resolution] at h'
    rcases hpc : D.pieceAt r e with x | ⟨c', i⟩
    · simp only [hpc, pieceTail, pieceHead, Sum.elim_inl] at h'
      rcases h' with ⟨h', -⟩ | ⟨h', -⟩
      · exact absurd h'.symm (D.inner_ne_end c hk x).1
      · exact absurd h'.symm (D.inner_ne_end c hk x).2
    · simp only [hpc, pieceTail, pieceHead, Sum.elim_inr] at h'
      rcases h' with ⟨h', hlt⟩ | ⟨h', hlt⟩ <;> obtain ⟨rfl, rfl⟩ := D.inner_inj hk h'.symm
      · exact ⟨i, rfl, Or.inl ⟨rfl, hlt⟩⟩
      · exact ⟨i, rfl, Or.inr ⟨rfl, hlt⟩⟩
  choose f hf hfk using hpiece
  let g : S → Fin 8 := fun e => f e.1 e.2
  have hg : Function.Injective g := fun a b hab => by
    refine Subtype.ext (D.pieceAt_injective r ?_)
    rw [hf a.1 a.2, hf b.1 b.2]
    exact congrArg (fun i => Sum.inr (c, i)) hab
  set T : Finset (Fin 8) := Finset.univ.filter fun i => ladderSource i = k ∨ ladderTarget i = k
  have hsub : Finset.univ.image g ⊆ T := fun i hi => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfk a.1 a.2).imp And.left And.left⟩
  have hT : T.card ≤ (Finset.univ.image g).card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe]
    refine le_trans ?_ (show 3 ≤ S.card by omega)
    revert hk
    fin_cases k <;> decide
  refine D.not_all_above ε σ c hk fun i hi => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1
    ((Finset.eq_of_subset_of_card_le hsub hT).symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩ :
      i ∈ Finset.univ.image g)
  rcases hfk a.1 a.2 with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact Or.inr h'
  · exact Or.inl h'

/-- Every resolution of a drawn diagram has a sweep with a positive tilt. -/
theorem exists_isSweep_resolution : ∃ ε, 0 < ε ∧ (D.resolution r).IsSweep ε := by
  obtain ⟨ε, hε0, hε⟩ := (D.resolution r).exists_injOn_level
  refine ⟨ε, hε0, hε, fun p => ?_, fun p => ?_⟩
  · exact D.card_le_two_of_forall_lt r ε 1 _ fun e he => by
      simpa only [one_mul] using mem_upperEnds.1 he
  · exact D.card_le_two_of_forall_lt r ε (-1) _ fun e he => by
      simpa only [neg_one_mul, neg_lt_neg_iff] using mem_lowerEnds.1 he

end DrawnDiagram

end GlFoam
