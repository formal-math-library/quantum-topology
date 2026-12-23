/-
The resolutions of a flat step.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Data
import Canon.Lemmas.FloerLinks.FlatMap.ConvexCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar

/-!
# Resolutions of a flat step

For equal choices at the crossings the resolutions of the two diagrams of a flat step differ by a
step round the polygon, and circles along it have exits.

* `FloerLinks.IsFlatStep.isPolygonStep`: the polygon step.
* `FloerLinks.IsFlatStep.exists_isCycleStep`: the cycle step.
* `FloerLinks.IsFlatStep.hasExits`: the exits.
-/

namespace FloerLinks

open GlFoam FoamCat

variable {n : ℕ} [NeZero n] {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ}
  {C : ℝ × ℝ}

/-- A segment in the disc of a diagram without crossings there is plain. -/
theorem isPlain_of_inDisc (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U D.numCrossings) {e : Fin D.numEdges} (he : InDisc D U e) : D.IsPlain e :=
  fun c => ⟨fun h => (not_inDisc_of_outer hU hint hD c.isLt).1 (h ▸ he),
    fun h => (not_inDisc_of_outer hU hint hD c.isLt).2 (h ▸ he)⟩

/-- A segment of a resolution with both ends in the disc is one of the diagram. -/
theorem mem_discSegments_of_resolution (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U D.numCrossings) (r : D.State) (i : Fin (D.resolution r).numEdges)
    (ht : (D.resolution r).tail i ∈ U) (hh : (D.resolution r).head i ∈ U) :
    ((D.resolution r).tail i, (D.resolution r).head i) ∈ discSegments D U := by
  change D.pieceTail (D.pieceAt r i) ∈ U at ht
  change D.pieceHead (D.pieceAt r i) ∈ U at hh
  change (D.pieceTail (D.pieceAt r i), D.pieceHead (D.pieceAt r i)) ∈ _
  generalize D.pieceAt r i = x at *
  rcases x with e | ⟨c, k⟩
  · exact ⟨e, ⟨ht, hh⟩, rfl⟩
  · obtain ⟨hend, -⟩ := piece_mem_interior c k
    have hout := fun {x : ℝ × ℝ} (hx : x ∈ interior (convexHull ℝ (corners D c))) =>
      notMem_of_mem_interior hU hint (hD.2.2.1 c c.isLt) hx
    exact absurd (hend.imp (fun q => hout q ht) fun q => hout q hh) (by simp)

/-- The segments of a diagram in the disc are those of every resolution there. -/
theorem exists_resolution_of_discSegments (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U D.numCrossings) (r : D.State)
    {s : (ℝ × ℝ) × (ℝ × ℝ)} (hs : s ∈ discSegments D U) :
    ∃ i, (D.resolution r).tail i = s.1 ∧ (D.resolution r).head i = s.2 := by
  obtain ⟨e, he, rfl⟩ := hs
  obtain ⟨i, ht, hh, -⟩ := ResolutionPieces.exists_segment D r (.inl e) (by
    simp [DrawnDiagram.pieceThickness, isPlain_of_inDisc hU hint hD he, hDu e])
  exact ⟨i, ht, hh⟩

/-- Segments of one diagram in the disc coincide or meet in common ends. -/
theorem meet_of_discSegments (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U D.numCrossings) {s t : (ℝ × ℝ) × (ℝ × ℝ)} (hs : s ∈ discSegments D U)
    (ht : t ∈ discSegments D U) :
    ({s.1, s.2} : Set (ℝ × ℝ)) = {t.1, t.2} ∨
      segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2 ⊆ ({s.1, s.2} : Set (ℝ × ℝ)) ∩ {t.1, t.2} := by
  obtain ⟨e, he, rfl⟩ := hs
  obtain ⟨e', -, rfl⟩ := ht
  by_cases hee : e = e'
  · exact .inl (by rw [hee])
  · exact .inr (D.meet e e' hee fun c =>
      ⟨fun h => (isPlain_of_inDisc hU hint hD he c).1 h.1,
        fun h => (isPlain_of_inDisc hU hint hD he c).2 h.2⟩)

namespace IsFlatStep

variable (h : IsFlatStep D D' U P C)
include h

/-- The disc is convex with interior, and the diagrams fit it. -/
theorem disc : Convex ℝ U ∧ (interior U).Nonempty ∧ FitsDisc D U D.numCrossings ∧
    FitsDisc D' U D'.numCrossings ∧ D.IsUncoloured ∧ D'.IsUncoloured :=
  ⟨h.agree.1.convex, h.agree.2.2.1, h.agree.2.2.2.2.2.1, h.card.symm ▸ h.agree.2.2.2.2.2.2.1,
    h.agree.2.2.2.1, h.agree.2.2.2.2.1⟩

variable {r : D.State} {s : D'.State} (hrs : SameOuter D D' D.numCrossings r s)
include hrs

/-- A segment of either resolution is in the disc or in both resolutions and outside. -/
theorem union_cases (x : Fin (D.resolution r).numEdges ⊕ Fin (D'.resolution s).numEdges) :
    (unionTail (D.resolution r) (D'.resolution s) x,
        unionHead (D.resolution r) (D'.resolution s) x) ∈ discSegments D U ∪ discSegments D' U ∨
      (∃ i, (D.resolution r).tail i = unionTail (D.resolution r) (D'.resolution s) x ∧
        (D.resolution r).head i = unionHead (D.resolution r) (D'.resolution s) x) ∧
      (∃ i, (D'.resolution s).tail i = unionTail (D.resolution r) (D'.resolution s) x ∧
        (D'.resolution s).head i = unionHead (D.resolution r) (D'.resolution s) x) ∧
      segment ℝ (unionTail (D.resolution r) (D'.resolution s) x)
        (unionHead (D.resolution r) (D'.resolution s) x) ∩ interior U = ∅ := by
  obtain ⟨hU, hint, hD, hD', hDu, hDu'⟩ := h.disc
  have hout := outerSegments_resolution_congr h.agree r s hrs
  rcases x with i | i
  · rcases isClearOutside_resolution hU hint hD
        (hasClearSegments_of_strictConvex h.agree.1 hD) r i with hin | ⟨hseg, -⟩
    · exact .inl (.inl (mem_discSegments_of_resolution hU hint hD r i hin.1 hin.2))
    by_cases hin : (D.resolution r).tail i ∈ U ∧ (D.resolution r).head i ∈ U
    · exact .inl (.inl (mem_discSegments_of_resolution hU hint hD r i hin.1 hin.2))
    have hm : ((D.resolution r).tail i, (D.resolution r).head i) ∈
        outerSegments U (D.resolution r) := ⟨i, not_and_or.1 hin, rfl⟩
    rw [hout] at hm
    obtain ⟨j, -, hj⟩ := hm
    exact .inr ⟨⟨i, rfl, rfl⟩, ⟨j, (Prod.mk.inj hj).1.symm, (Prod.mk.inj hj).2.symm⟩, hseg⟩
  · rcases isClearOutside_resolution hU hint hD'
        (hasClearSegments_of_strictConvex h.agree.1 hD') s i with hin | ⟨hseg, -⟩
    · exact .inl (.inr (mem_discSegments_of_resolution hU hint hD' s i hin.1 hin.2))
    by_cases hin : (D'.resolution s).tail i ∈ U ∧ (D'.resolution s).head i ∈ U
    · exact .inl (.inr (mem_discSegments_of_resolution hU hint hD' s i hin.1 hin.2))
    have hm : ((D'.resolution s).tail i, (D'.resolution s).head i) ∈
        outerSegments U (D'.resolution s) := ⟨i, not_and_or.1 hin, rfl⟩
    rw [← hout] at hm
    obtain ⟨j, -, hj⟩ := hm
    exact .inr ⟨⟨j, (Prod.mk.inj hj).1.symm, (Prod.mk.inj hj).2.symm⟩, ⟨i, rfl, rfl⟩, hseg⟩

/-- A segment with an end off the interior is in both resolutions. -/
theorem exists_both (x : Fin (D.resolution r).numEdges ⊕ Fin (D'.resolution s).numEdges)
    (hx : unionTail (D.resolution r) (D'.resolution s) x ∉ interior U ∨
      unionHead (D.resolution r) (D'.resolution s) x ∉ interior U) :
    ∃ i, (D.resolution r).tail i = unionTail (D.resolution r) (D'.resolution s) x ∧
      (D.resolution r).head i = unionHead (D.resolution r) (D'.resolution s) x := by
  obtain ⟨hU, hint, hD, -, hDu, -⟩ := h.disc
  rcases h.union_cases hrs x with hs | ⟨h₁, -⟩
  · exact exists_resolution_of_discSegments hU hint hDu hD r (h.rim _ hs hx).1
  · exact h₁

/-- Segments of the two resolutions coincide or meet in common ends. -/
theorem meet_union (x y : Fin (D.resolution r).numEdges ⊕ Fin (D'.resolution s).numEdges) :
    ({unionTail (D.resolution r) (D'.resolution s) x,
        unionHead (D.resolution r) (D'.resolution s) x} : Set (ℝ × ℝ)) =
        {unionTail (D.resolution r) (D'.resolution s) y,
          unionHead (D.resolution r) (D'.resolution s) y} ∨
      segment ℝ (unionTail (D.resolution r) (D'.resolution s) x)
          (unionHead (D.resolution r) (D'.resolution s) x) ∩
        segment ℝ (unionTail (D.resolution r) (D'.resolution s) y)
          (unionHead (D.resolution r) (D'.resolution s) y) ⊆
      ({unionTail (D.resolution r) (D'.resolution s) x,
          unionHead (D.resolution r) (D'.resolution s) x} : Set (ℝ × ℝ)) ∩
        {unionTail (D.resolution r) (D'.resolution s) y,
          unionHead (D.resolution r) (D'.resolution s) y} := by
  obtain ⟨hU, hint, hD, hD', hDu, hDu'⟩ := h.disc
  have web : ∀ (Γ : PlaneWeb) {a b a' b' : ℝ × ℝ}, (∃ i, Γ.tail i = a ∧ Γ.head i = b) →
      (∃ i, Γ.tail i = a' ∧ Γ.head i = b') → ({a, b} : Set (ℝ × ℝ)) = {a', b'} ∨
        segment ℝ a b ∩ segment ℝ a' b' ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {a', b'} := by
    rintro Γ a b a' b' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    by_cases hij : i = j
    · exact .inl (by rw [hij])
    · exact .inr (Γ.meet i j hij)
  set a := unionTail (D.resolution r) (D'.resolution s) x
  set b := unionHead (D.resolution r) (D'.resolution s) x
  set a' := unionTail (D.resolution r) (D'.resolution s) y
  set b' := unionHead (D.resolution r) (D'.resolution s) y
  have inD := fun {t} => exists_resolution_of_discSegments (s := t) hU hint hDu hD r
  have inD' := fun {t} => exists_resolution_of_discSegments (s := t) hU hint hDu' hD' s
  rcases h.union_cases hrs x with hx | ⟨hx₁, hx₂, -⟩ <;>
    rcases h.union_cases hrs y with hy | ⟨hy₁, hy₂, -⟩
  · rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact meet_of_discSegments hU hint hD hx hy
    · exact h.meet _ hx _ hy
    · rcases h.meet _ hy _ hx with e | e
      · exact .inl e.symm
      · exact .inr fun z hz => And.symm (e ⟨hz.2, hz.1⟩)
    · exact meet_of_discSegments hU hint hD' hx hy
  · rcases hx with hx | hx
    exacts [web _ (inD hx) hy₁, web _ (inD' hx) hy₂]
  · rcases hy with hy | hy
    exacts [web _ hx₁ (inD hy), web _ hx₂ (inD' hy)]
  · exact web _ hx₁ hy₁

/-- At most three segments of the two resolutions leave a point. -/
theorem valence_union (p : ℝ × ℝ) : Set.ncard {q | ∃ x,
    (unionTail (D.resolution r) (D'.resolution s) x = p ∧
      unionHead (D.resolution r) (D'.resolution s) x = q) ∨
    (unionTail (D.resolution r) (D'.resolution s) x = q ∧
      unionHead (D.resolution r) (D'.resolution s) x = p)} ≤ 3 := by
  classical
  by_cases hp : p ∈ interior U
  · refine le_trans (Set.ncard_le_ncard ?_ ?_) (h.valence p hp)
    · rintro q ⟨x, hx⟩
      rcases h.union_cases hrs x with hs | ⟨-, -, hseg⟩
      · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl hs, .inr hs]
      · refine absurd ⟨?_, hp⟩ (Set.eq_empty_iff_forall_notMem.1 hseg p)
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    · refine ((Set.finite_range D.tail).union (Set.finite_range D.head)).union
        ((Set.finite_range D'.tail).union (Set.finite_range D'.head)) |>.subset ?_
      rintro q ((⟨e, -, he⟩ | ⟨e, -, he⟩) | ⟨e, -, he⟩ | ⟨e, -, he⟩) <;>
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he <;> simp [h₁, h₂]
  · set Γ := D.resolution r
    let S := Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p
    have hsub : {q | ∃ x, (unionTail Γ (D'.resolution s) x = p ∧
        unionHead Γ (D'.resolution s) x = q) ∨ (unionTail Γ (D'.resolution s) x = q ∧
        unionHead Γ (D'.resolution s) x = p)} ⊆
        ↑(S.image fun e => if Γ.tail e = p then Γ.head e else Γ.tail e) := by
      rintro q ⟨x, hx⟩
      obtain ⟨i, hi₁, hi₂⟩ := h.exists_both hrs x (by
        rcases hx with ⟨e, -⟩ | ⟨-, e⟩
        exacts [.inl (e ▸ hp), .inr (e ▸ hp)])
      rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at hi₁ <;> rw [e₂] at hi₂
      · exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl hi₁⟩, by rw [if_pos hi₁, hi₂]⟩
      · exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr hi₂⟩,
          by rw [if_neg fun e => Γ.tail_ne_head i (e.trans hi₂.symm), hi₁]⟩
    refine le_trans (Set.ncard_le_ncard hsub (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    by_cases hmem : p ∈ Set.range Γ.tail ∪ Set.range Γ.head
    · have := Γ.degree p hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      show S.card ≤ 3
      rcases this with h' | h' <;>
        · refine le_trans (le_of_eq (Eq.trans ?_ h')) (by norm_num)
          congr 1
    · have hS : S = ∅ := Finset.filter_eq_empty_iff.2 fun e _ he =>
        hmem (he.imp (fun a => ⟨e, a⟩) fun a => ⟨e, a⟩)
      simp [hS]

/-- **The resolutions differ by a step round the polygon.** -/
theorem isPolygonStep : IsPolygonStep (D.resolution r) (D'.resolution s) 1 P C := by
  obtain ⟨σ, hσ, -⟩ := h.convex
  refine ⟨one_pos, ⟨σ, hσ⟩, fun p q => ?_, h.meet_union hrs, fun x => ?_, h.valence_union hrs⟩
  · rw [h.netFlow_resolution_eq hrs p q]
    simp [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole]
  · rcases h.union_cases hrs x with hs | ⟨-, -, hseg⟩
    · exact h.polygon _ hs
    · refine .inr fun z hz => absurd ⟨hz.2, ?_⟩ (Set.eq_empty_iff_forall_notMem.1 hseg z)
      exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact h.corner_mem j)
        h.disc.1.interior hz.1

/-- The resolutions differ by a step round the cycle of the corners. -/
theorem exists_isCycleStep :
    ∃ left, IsCycleStep (D.resolution r) (D'.resolution s) 1 P left := by
  obtain ⟨σ, -, hσ⟩ := h.convex
  exact exists_isCycleStep_of_strict (h.isPolygonStep hrs) hσ

omit hrs in
/-- Along a side the flow of a resolution is that of the diagram. -/
theorem netFlow_side (r : D.State) {p q : ℝ × ℝ} (hp : p ∈ interior U) :
    (D.resolution r).netFlow p q = edgeFlow D p q := by
  classical
  obtain ⟨hU, hint, hD, -, hDu, -⟩ := h.disc
  have e := netFlow_resolution_split hDu r p q
  have z₁ : ∀ x : Fin D.numCrossings ⊕ Fin D.numCrossings,
      D.tail (Sum.elim D.overEdge D.underEdge x) ≠ p ∧
        D.head (Sum.elim D.overEdge D.underEdge x) ≠ p := by
    have key : ∀ (c : Fin D.numCrossings) z, z ∈ corners D c → z ≠ p := fun c z hz e =>
      Set.eq_empty_iff_forall_notMem.1 (hD.2.2.1 c c.isLt) p
        ⟨subset_convexHull ℝ _ (e ▸ hz), hp⟩
    rintro (c | c) <;>
      exact ⟨key c _ (by simp [corners]), key c _ (by simp [corners])⟩
  have z₂ : ∀ x : Fin D.numCrossings × Fin 8,
      D.pieceTail (.inr x) ≠ p ∧ D.pieceHead (.inr x) ≠ p := fun x =>
    ⟨fun e => Set.eq_empty_iff_forall_notMem.1 (hD.2.2.1 x.1 x.1.isLt) p
        ⟨e ▸ D.node_mem_hull x.1 _, hp⟩,
      fun e => Set.eq_empty_iff_forall_notMem.1 (hD.2.2.1 x.1 x.1.isLt) p
        ⟨e ▸ D.node_mem_hull x.1 _, hp⟩⟩
  simpa [fun x => (z₁ x).1, fun x => (z₁ x).2, fun x => (z₂ x).1, fun x => (z₂ x).2] using e

/-- Along a side the flow of a resolution of the second diagram is that of the diagram. -/
theorem netFlow_side' (j : Fin n) :
    (D'.resolution s).netFlow (P j) (P (j + 1)) = edgeFlow D' (P j) (P (j + 1)) := by
  rw [h.netFlow_resolution_eq hrs, h.netFlow_side r (h.corner_mem j), h.step]

/-- **Circles along the polygon have exits.** -/
theorem hasExits : HasExits (D.resolution r) (D'.resolution s) P := by
  refine ⟨h.exit_first.imp fun j hj => ?_, h.exit_second.imp fun j hj => ?_,
    h.exit_both.imp fun j hj => ?_⟩
  · rwa [h.netFlow_side r (h.corner_mem j)]
  · rwa [h.netFlow_side' hrs]
  · rwa [h.netFlow_side r (h.corner_mem j), h.netFlow_side' hrs]

end IsFlatStep

end FloerLinks
