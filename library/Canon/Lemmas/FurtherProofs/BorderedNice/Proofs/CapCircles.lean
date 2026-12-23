/-
Circles on the side of the cap.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Cap
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.SmallCircle

/-!
# Circles on the side of the cap

The collar and, on the side of the cap, a small circle across each α-circle of the cap and across
all but one of half of the glued arcs are as many circles as the cap has β-circles.  They cross
the lower circles and complete every family of β-circles of the diagram.

## Main definitions

* `FurtherProofs.BorderedNice.IsCapSystem`: the families that complete the β-circles.

## Main results

* `FurtherProofs.BorderedNice.exists_isCapSystem`: such a family exists.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice

noncomputable section

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- The side of the cap is open. -/
theorem isOpen_capSide : IsOpen (capSide C H) := by
  have h : outer C H ∪ range (collar C H) = closure (outer C H) ∪ range (collar C H) := by
    refine subset_antisymm (union_subset_union_left _ subset_closure)
      (union_subset (closure_outer_subset C H) subset_union_right)
  rw [capSide, h]
  exact (isClosed_closure.union
    (isCompact_range (isSmoothEmbedding_collar C H).isEmbedding.continuous).isClosed).isOpen_compl

/-- Families of circles that complete the β-circles of the diagram: the collar and circles on the
side of the cap, which cross the lower circles, each α-circle of the cap at least once. -/
structure IsCapSystem (c : Fin C.genus → Circle → GluedSurface C H) : Prop where
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l)
  /-- They are disjoint. -/
  disjoint : Pairwise fun l l' => Disjoint (range (c l)) (range (c l'))
  /-- One is the collar, and the others are on the side of the cap. -/
  exists_collar : ∃ l₀, c l₀ = collar C H ∧ ∀ l, l ≠ l₀ → ∀ t, c l t ∈ capSide C H
  /-- They cross the lower circles. -/
  crosses : ∀ i l s t, lowerCircle C H i s = c l t →
    (conj (velocity (lowerCircle C H i) s) * velocity (c l) t).im ≠ 0
  /-- Each of them has a crossing. -/
  exists_crossing : ∀ l, ∃ t, c l t ∈ circleSet (lowerCircle C H)
  /-- Each α-circle of the cap has a crossing. -/
  exists_alpha : ∀ i, ∃ l t, c l t ∈ range (lowerCircle C H (.inl (.inl i)))

variable {C H} in
/-- The circles of the cap are off the side of the diagram. -/
theorem IsCapSystem.notMem_outer {c : Fin C.genus → Circle → GluedSurface C H}
    (hc : IsCapSystem C H c) (l : Fin C.genus) (t : Circle) : c l t ∉ outer C H := by
  obtain ⟨l₀, hl₀, hl⟩ := hc.exists_collar
  by_cases h : l = l₀
  · rw [h, hl₀]
    exact collar_notMem_outer C H t
  · exact fun ho => hl l h t (.inl ho)

variable {C H} in
/-- The circles of the cap are off the side of the diagram. -/
theorem IsCapSystem.disjoint_outer {c : Fin C.genus → Circle → GluedSurface C H}
    (hc : IsCapSystem C H c) : Disjoint (⋃ l, range (c l)) (outer C H) := by
  rw [Set.disjoint_iUnion_left]
  rintro l
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩
  exact hc.notMem_outer l t

variable {C H} in
/-- The collar is one of the circles of the cap. -/
theorem IsCapSystem.range_collar_subset {c : Fin C.genus → Circle → GluedSurface C H}
    (hc : IsCapSystem C H c) : range (collar C H) ⊆ ⋃ l, range (c l) := by
  obtain ⟨l₀, hl₀, -⟩ := hc.exists_collar
  exact hl₀ ▸ subset_iUnion (fun l => range (c l)) l₀

variable {C H} in
/-- As the collar has a crossing, there are arcs. -/
theorem IsCapSystem.pos {c : Fin C.genus → Circle → GluedSurface C H}
    (hc : IsCapSystem C H c) : 0 < k := by
  obtain ⟨l₀, hl₀, -⟩ := hc.exists_collar
  obtain ⟨t, ht⟩ := hc.exists_crossing l₀
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 ht
  rw [hl₀] at hs
  rcases i with (i | i) | i
  · exact absurd (.inr ⟨t, hs.symm⟩) (left_outside_mem_capSide C H
      (notMem_disc C (alpha_notMem C i s) (ball_subset_ball (by norm_num))))
  · refine absurd ?_ (alpha_notMem H i s)
    rw [(right C H).injOn (mem_piece' C H
      (notMem_disc H (alpha_notMem H i s) (ball_subset_ball (by norm_num))))
      (mem_piece' C H (halfCircle_spec H t).2.2) hs]
    exact (halfCircle_spec H t).1
  · exact Nat.pos_of_ne_zero fun h => by simpa [h] using i.2

/-- The collar meets the arcs. -/
theorem exists_collar_crossing (q : Fin (4 * k)) :
    collar C H (Circle.exp (H.angle q)) ∈ circleSet (lowerCircle C H) := by
  obtain ⟨-, -, hb⟩ := halfCircle_spec H (Circle.exp (H.angle q))
  refine (right_mem_lower_iff C H hb).2 (.inr (mem_iUnion.2 ⟨Z.matching q, ?_⟩))
  refine (H.arc_rays _ _ (mem_ball_zero_iff.2 ?_)).2 (.inr ⟨q, rfl, ?_⟩)
  · rw [norm_half]; norm_num
  · rw [norm_half, Circle.coe_exp]
    push_cast
    ring

/-- An α-circle of the cap and a glued arc have points on the side of the cap. -/
theorem exists_lower_mem_capSide (i) (hi : ∀ j, i ≠ .inl (.inr j)) :
    ∃ s, lowerCircle C H i s ∈ capSide C H := by
  rcases i with (i | i) | i
  · exact ⟨1, left_outside_mem_capSide C H
      (notMem_disc C (alpha_notMem C i 1) (ball_subset_ball (by norm_num)))⟩
  · exact absurd rfl (hi i)
  · obtain ⟨q, hq⟩ : ∃ q, Z.reverse.matching q = i := by
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (Z.reverse.card_fiber i ▸ (by norm_num : 0 < 2))
      exact ⟨q, (Finset.mem_filter.1 hq).2⟩
    have h : left C H (rayPoint C q (1 / 2)) ∈ range (gluedArcCircle C H i) := by
      rw [range_gluedArcCircle, mem_gluedArc_iff]
      exact .inl ⟨_, hq ▸ rayPoint_half_mem C q, rfl⟩
    obtain ⟨s, hs⟩ := h
    refine ⟨s, ?_⟩
    rw [show lowerCircle C H (.inr i) s = _ from hs]
    exact left_outside_mem_capSide C H (rayPoint_half_mem C q).2

/-- **The circles that complete the β-circles.** -/
theorem exists_isCapSystem (hk : 0 < k) :
    ∃ c : Fin C.genus → Circle → GluedSurface C H, IsCapSystem C H c := by
  classical
  have hg : C.genus = k + C.alphaCount := rfl
  -- the lower circle crossed by each small circle
  let ι : Fin C.genus → (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k) := fun l =>
    if h : l.val < C.alphaCount then .inl (.inl ⟨l, h⟩)
    else .inr ⟨l - C.alphaCount, by have := l.2; omega⟩
  have hι : ∀ l j, ι l ≠ .inl (.inr j) := fun l j => by
    simp only [ι]
    split_ifs <;> simp
  have hinj : Injective ι := fun l l' h => by
    simp only [ι] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by simpa using h)
    · have : l.val - C.alphaCount = l'.val - C.alphaCount := by simpa using h
      exact Fin.ext (by omega)
  choose s hs using fun l => exists_lower_mem_capSide C H (ι l) (hι l)
  set p : Fin C.genus → GluedSurface C H := fun l => lowerCircle C H (ι l) (s l)
  have hdis := (lowerCircle_spec C H).2
  have hp : Injective p := fun l l' h => hinj <| by
    by_contra hne
    exact Set.disjoint_left.1 (hdis hne) (mem_range_self (s l)) ⟨s l', h.symm⟩
  obtain ⟨U, hU, hUd⟩ := (finite_range p).t2_separation
  -- the neighbourhoods
  set V : Fin C.genus → Set (GluedSurface C H) := fun l =>
    (U (p l) ∩ capSide C H) ∩ ⋂ i ∈ {i | i ≠ ι l}, (range (lowerCircle C H i))ᶜ
  have hV : ∀ l, V l ∈ 𝓝 (p l) := fun l => by
    refine inter_mem (inter_mem ((hU _).2.mem_nhds (hU _).1)
      ((isOpen_capSide C H).mem_nhds (hs l))) ((biInter_mem (toFinite _)).2 fun i hi => ?_)
    exact (isCompact_range ((lowerCircle_spec C H).1 i).isEmbedding.continuous).isClosed
      |>.isOpen_compl.mem_nhds (Set.disjoint_left.1 (hdis (Ne.symm hi)) (mem_range_self (s l)))
  choose e he heV hmeet hcross using fun l =>
    exists_smallCircle ((lowerCircle_spec C H).1 (ι l)) (s l) (hV l)
  have hother : ∀ l i t u, lowerCircle C H i t = e l u → i = ι l := fun l i t u h => by
    by_contra hne
    exact mem_iInter₂.1 (heV l (mem_range_self u)).2 i hne ⟨t, h⟩
  -- the last one is replaced by the collar
  set l₀ : Fin C.genus := ⟨C.alphaCount + (k - 1), by omega⟩
  have hcol : ∀ {l}, Disjoint (range (collar C H)) (range (e l)) := fun {l} =>
    Set.disjoint_left.2 fun y hy hy' => (heV l hy').1.2 (.inr hy)
  refine ⟨fun l => if l = l₀ then collar C H else e l, ⟨fun l => ?_, fun l l' h => ?_,
    ⟨l₀, if_pos rfl, fun l hl t => ?_⟩, fun i l t u h => ?_, fun l => ?_, fun i => ?_⟩⟩
  · split_ifs
    exacts [isSmoothEmbedding_collar C H, he l]
  · dsimp only
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) h
    · exact hcol
    · exact hcol.symm
    · exact (hUd (mem_range_self l) (mem_range_self l') (hp.ne h)).mono
        (fun y hy => (heV l hy).1.1) fun y hy => (heV l' hy).1.1
  · rw [if_neg hl]
    exact (heV l (mem_range_self t)).1.2
  · split_ifs at h ⊢ with h1
    · exact crosses_collar C H i t u h
    · obtain rfl := hother l i t u h
      exact hcross l t u h
  · split_ifs
    · exact ⟨_, exists_collar_crossing C H ⟨0, by omega⟩⟩
    · obtain ⟨t, u, htu⟩ := hmeet l
      exact ⟨u, mem_iUnion.2 ⟨ι l, t, htu⟩⟩
  · obtain ⟨t, u, htu⟩ := hmeet ⟨i, by omega⟩
    have hne : (⟨i, by omega⟩ : Fin C.genus) ≠ l₀ := fun h => by
      have := congrArg Fin.val h
      simp only [l₀] at this
      omega
    refine ⟨⟨i, by omega⟩, u, ?_⟩
    rw [if_neg hne]
    refine ⟨t, ?_⟩
    rw [← htu]
    simp [ι]

end FurtherProofs.BorderedNice

end
