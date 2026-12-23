/-
The counted polygons of the reflected code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Counts
import Canon.Lemmas.FloerTheory.DiagonalPiece.Linked
import Canon.Lemmas.BorderedFloer.CodeGluing.Count

/-!
# Counted polygons of the reflected code

A counted polygon of the new code without labels is one of the old code together with the
rectangle on the right of a path with its labels, which multiplies the crossing in the piece from
the left.  One with labels is a rectangle at the top alone, whose path multiplies from the right.

## Main statements

* `FloerTheory.DiagonalPiece.labelCount_empty`, `FloerTheory.DiagonalPiece.labelCount_nonempty`: the
  counts.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ S₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {T : Finset (Fin 4 × Fin 4)} {x y : Finset (Fin m)} {π π' p : Path}

variable (h : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hx : IsBorderedGenerator p₀ low₀ up₀ x) (hy : IsBorderedGenerator p₀ low₀ up₀ y)
  (hπ : generatorIdem low₀ x + 1 = π.start) (hπ' : generatorIdem low₀ y + 1 = π'.start)

include h hup hx hy hπ hπ' in
/-- **The polygons without labels at the new extra point.** -/
theorem isCountedPolygon_side_iff (hp : π'.coeff (p.elem * π.elem) = 1)
    (hS₀ : IsFaceUnion edge₀ P₀ S₀) (hJ : pointLabels p₀ S₀ = pathLabels p) :
    IsCountedPolygon (oldPoint p₀) (edge p₀ edge₀) (joinRegion p₀ S₀ (sideCells p π))
        (capGenerator x π) (capGenerator y π') ↔
      IsCountedPolygon p₀ edge₀ S₀ x y := by
  obtain ⟨hT, hthin, hbd, hside, htop, hturn, hcon, hnil, -, -⟩ := sideCells_spec p π π' hp
  have hl : sideLabels (sideCells p π) = pointLabels p₀ S₀ := hside.trans hJ.symm
  have hN := isLoopCode h hup
  have hX := isBorderedGenerator_capGenerator hx hπ
  have hY := isBorderedGenerator_capGenerator hy hπ'
  have hS := isFaceUnion_joinRegion h hS₀ hT hl
  have hrun := hJ.symm ▸ (pathLabels_spec p).2.1
  have htt := card_turns_joinRegion (p₀ := p₀) (S₀ := S₀) (T := sideCells p π)
  have hbb := card_bigonCorners_joinRegion h hS₀ hT hl
  have hlab : pointLabels (oldPoint p₀) (joinRegion p₀ S₀ (sideCells p π)) = ∅ :=
    pointLabels_joinRegion.trans htop
  rw [isCountedPolygon_iff hN hS, isCountedPolygon_iff h hS₀, if_pos hlab,
    isLocal_joinRegion hx.1 hy.1]
  constructor
  · rintro ⟨⟨hloc, -, -⟩, hdisc, ht⟩
    have hloc' := (isLocal_joinRegion (π := π) (π' := π') hx.1 hy.1).2 ⟨hloc, hthin, hbd⟩
    obtain ⟨hχ, -, ⟨d, hd⟩, hlink⟩ := (isEmbeddedDisc_iff hN.edge_edge hS.1).1 hdisc
    have he := euler_half hN hS hloc' hX hY
    rw [if_pos hlab, ends, hbb] at he
    have hlink₀ := isLinked_oldHalf h hS₀ hT hl htop hrun hlink
    refine ⟨hloc, ?_⟩
    by_cases hz : pathLabels p = ∅
    · rw [if_pos hz] at hturn
      have he₀ := euler_half h hS₀ hloc hx hy
      rw [if_pos (hJ.trans hz), ends] at he₀
      refine ⟨(isEmbeddedDisc_iff h.edge_edge hS₀.1).2 ⟨by omega,
        no_opposite h hS₀ hloc hx hy, ?_, hlink₀⟩, ?_⟩
      · obtain ⟨z, j⟩ := d
        rw [hnil hz] at hd
        rcases point_cases z with ⟨r, rfl⟩ | ⟨q, rfl⟩
        · by_cases hr : r = p₀
          · rw [hr, mem_joinRegion_extra] at hd
            exact absurd hd (Finset.notMem_empty _)
          · exact ⟨_, (mem_joinRegion_old hr j).1 hd⟩
        · exact absurd ((mem_joinRegion_new q j).1 hd) (Finset.notMem_empty _)
      · rw [if_pos (hJ.trans hz)]
        omega
    · rw [if_neg hz] at hturn
      obtain ⟨h2, hd₀⟩ := turns_eq_two h hS₀ hloc hx hy hlink₀ (hJ ▸ hz) (by omega)
      exact ⟨hd₀, by rwa [if_neg (hJ ▸ hz)]⟩
  · rintro ⟨hloc, hdisc, ht⟩
    refine ⟨⟨hloc, hthin, hbd⟩, ?_⟩
    have hloc' := (isLocal_joinRegion (π := π) (π' := π') hx.1 hy.1).2 ⟨hloc, hthin, hbd⟩
    obtain ⟨hχ, -, ⟨d, hd⟩, hlink⟩ := (isEmbeddedDisc_iff h.edge_edge hS₀.1).1 hdisc
    have he := euler_half hN hS hloc' hX hY
    rw [if_pos hlab, ends, hbb] at he
    have he₀ := euler_half h hS₀ hloc hx hy
    rw [ends] at he₀
    refine ⟨(isEmbeddedDisc_iff hN.edge_edge hS.1).2 ⟨?_, no_opposite hN hS hloc' hX hY,
      ⟨_, (mem_joinRegion_reflectCorner hl d).2 hd⟩,
      isLinked_joinRegion_side h hS₀ hT hl htop hcon (fun e => hnil (hside ▸ e)) hlink⟩, ?_⟩
    · rw [hJ] at he₀
      by_cases hz : pathLabels p = ∅
      · rw [if_pos hz] at he₀ hturn
        omega
      · rw [if_neg hz] at he₀ hturn
        omega
    · rw [hJ] at ht
      by_cases hz : pathLabels p = ∅
      · rw [if_pos hz] at ht hturn
        omega
      · rw [if_neg hz] at ht hturn
        omega

include h hup hx hy hπ hπ' in
/-- **The polygons with labels at the new extra point.** -/
theorem isCountedPolygon_top_iff (hp : π'.coeff (π.elem * p.elem) = 1) (hne : pathLabels p ≠ ∅)
    (hS₀ : IsFaceUnion edge₀ P₀ S₀) (hJ : pointLabels p₀ S₀ = ∅) :
    IsCountedPolygon (oldPoint p₀) (edge p₀ edge₀) (joinRegion p₀ S₀ (topCells π p))
        (capGenerator x π) (capGenerator y π') ↔
      S₀ = ∅ ∧ x = y := by
  obtain ⟨hT, hthin, hbd, htop, hside, hturn, hcon, -, -⟩ := topCells_spec p π π' hp
  rw [if_neg hne] at hturn
  have hl : sideLabels (topCells π p) = pointLabels p₀ S₀ := hside.trans hJ.symm
  have hN := isLoopCode h hup
  have hX := isBorderedGenerator_capGenerator hx hπ
  have hY := isBorderedGenerator_capGenerator hy hπ'
  have hS := isFaceUnion_joinRegion h hS₀ hT hl
  have hlab : pointLabels (oldPoint p₀) (joinRegion p₀ S₀ (topCells π p)) ≠ ∅ := by
    rw [pointLabels_joinRegion, htop]
    exact hne
  have htt := card_turns_joinRegion (p₀ := p₀) (S₀ := S₀) (T := topCells π p)
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 (htop.symm ▸ hne)
  have hcell : cornerCell (topCorner i).1 (topCorner i).2 ∈ topCells π p :=
    (Finset.mem_filter.1 hi).2
  rw [isCountedPolygon_iff hN hS, if_neg hlab, isLocal_joinRegion hx.1 hy.1]
  constructor
  · rintro ⟨⟨hloc, -, -⟩, hdisc, ht⟩
    obtain ⟨-, -, -, hlink⟩ := (isEmbeddedDisc_iff hN.edge_edge hS.1).1 hdisc
    exact ⟨eq_empty_of_isLinked hT hl hJ ⟨_, hcell⟩ hlink,
      eq_of_turns_eq_empty hloc (Finset.card_eq_zero.1 (by omega)) hx.1 hy.1⟩
  · rintro ⟨rfl, rfl⟩
    have hloc : IsLocal p₀ (∅ : Finset (Fin m × ZMod 4)) x x :=
      ⟨fun q _ => by simp [jump], fun q _ => by simp [cornerCount],
        fun q _ => by simp [cornerCount], fun q j _ hj => absurd hj (Finset.notMem_empty _)⟩
    have hloc' := (isLocal_joinRegion (π := π) (π' := π') hx.1 hy.1).2 ⟨hloc, hthin, hbd⟩
    have he := euler_half hN hS hloc' hX hY
    rw [if_neg hlab, ends, card_bigonCorners_joinRegion h hS₀ hT hl, bigonCorners_empty,
      Finset.card_empty] at he
    rw [turns_empty, Finset.card_empty] at htt
    exact ⟨⟨hloc, hthin, hbd⟩, (isEmbeddedDisc_iff hN.edge_edge hS.1).2 ⟨by omega,
      no_opposite hN hS hloc' hX hY, ⟨_, (mem_joinRegion_extra i).2 hcell⟩,
      isLinked_joinRegion_top h hT hside hcon⟩, by omega⟩

include hx hy in
/-- The cells of a counted polygon form a rectangle. -/
theorem cellsOf_cases {S : Finset (Fin (m + 8) × ZMod 4)}
    (hS : IsFaceUnion (edge p₀ edge₀) (marked p₀ P₀) S)
    (hN : IsLoopCode (oldPoint p₀) (edge p₀ edge₀) (low up₀) (marked p₀ P₀))
    (hc : IsCountedPolygon (oldPoint p₀) (edge p₀ edge₀) S (capGenerator x π) (capGenerator y π')) :
    (∃ p : Path, π'.coeff (p.elem * π.elem) = 1 ∧ cellsOf S = sideCells p π) ∨
      ∃ p : Path, π'.coeff (π.elem * p.elem) = 1 ∧ cellsOf S = topCells π p := by
  have hloc := ((isCountedPolygon_iff hN hS).1 hc).1
  rw [← joinRegion_parts hS, isLocal_joinRegion hx.1 hy.1] at hloc
  exact pattern_cases ⟨fun c hc => not_isOuterCell_of_mem_cellsOf hc, hloc.2.1, hloc.2.2⟩

/-- A coefficient is zero or one. -/
theorem coeff_eq_ite (p : Path) (a : TorusAlgebra) :
    p.coeff a = if p.coeff a = 1 then 1 else 0 := by
  have bit : ∀ i : ZMod 2, i = if i = 1 then 1 else 0 := by decide
  exact bit _

include h hup hx hy hπ hπ' in
/-- **The count without labels at the new extra point.** -/
theorem labelCount_empty :
    labelCount (oldPoint p₀) (edge p₀ edge₀) (marked p₀ P₀) ∅ (capGenerator x π)
        (capGenerator y π') =
      ∑ p : Path, π'.coeff (p.elem * π.elem) * labelCount p₀ edge₀ P₀ (pathLabels p) x y := by
  have hN := isLoopCode h hup
  have hcard : (labelledPolygons (oldPoint p₀) (edge p₀ edge₀) (marked p₀ P₀) ∅
      (capGenerator x π) (capGenerator y π')).card =
      ((Finset.univ.filter fun p : Path => π'.coeff (p.elem * π.elem) = 1).sigma
        fun p => labelledPolygons p₀ edge₀ P₀ (pathLabels p) x y).card := by
    symm
    refine Finset.card_bij (fun z _ => joinRegion p₀ z.2 (sideCells z.1 π))
      (fun z hz => ?_) (fun z hz z' hz' e => ?_) fun S hS => ?_
    · obtain ⟨hp, hS₀⟩ := Finset.mem_sigma.1 hz
      obtain ⟨-, hu, hc, hJ⟩ := Finset.mem_filter.1 hS₀
      have hp' := (Finset.mem_filter.1 hp).2
      obtain ⟨hT, -, -, hside, htop, -⟩ := sideCells_spec _ _ _ hp'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        isFaceUnion_joinRegion h hu hT (hside.trans hJ.symm),
        (isCountedPolygon_side_iff h hup hx hy hπ hπ' hp' hu hJ).2 hc,
        pointLabels_joinRegion.trans htop⟩
    · obtain ⟨q, S₁⟩ := z
      obtain ⟨q', S₂⟩ := z'
      obtain ⟨hp, hS₀⟩ := Finset.mem_sigma.1 hz
      obtain ⟨hp', hS₀'⟩ := Finset.mem_sigma.1 hz'
      obtain ⟨hT, -, -, hs, -, -, -, -, hq, -⟩ :=
        sideCells_spec _ _ _ (Finset.mem_filter.1 hp).2
      obtain ⟨hT', -, -, hs', -, -, -, -, hq', -⟩ :=
        sideCells_spec _ _ _ (Finset.mem_filter.1 hp').2
      have hl := hs.trans (Finset.mem_filter.1 hS₀).2.2.2.symm
      have hl' := hs'.trans (Finset.mem_filter.1 hS₀').2.2.2.symm
      have eT := congrArg cellsOf e
      rw [cellsOf_joinRegion hT, cellsOf_joinRegion hT'] at eT
      obtain rfl : q = q' := eq_of_pathLabels q q'
        (by rw [← hs, ← hs', eT]) (Or.inl (hq.trans hq'.symm))
      have eS := congrArg (oldHalf p₀) e
      rw [oldHalf_joinRegion hl, oldHalf_joinRegion hl'] at eS
      obtain rfl : S₁ = S₂ := eS
      rfl
    · obtain ⟨-, hu, hc, hJ⟩ := Finset.mem_filter.1 hS
      have hjoin := joinRegion_parts hu
      have hu₀ := isFaceUnion_oldHalf h hu
      have hl := sideLabels_cellsOf hu
      obtain ⟨p, hp, hT⟩ : ∃ p : Path, π'.coeff (p.elem * π.elem) = 1 ∧
          cellsOf S = sideCells p π := by
        rcases cellsOf_cases hx hy hu hN hc with hs | ⟨p, hp, hT⟩
        · exact hs
        · obtain ⟨-, -, -, htop, -, -, -, hnil, -⟩ := topCells_spec _ _ _ hp
          have hz : pathLabels p = ∅ := by
            rw [← htop, ← hT, ← pointLabels_joinRegion (p₀ := p₀) (S₀ := oldHalf p₀ S), hjoin, hJ]
          obtain ⟨hTe, rfl⟩ := hnil hz
          obtain ⟨p', hp', hz'⟩ := exists_constant_path π
          obtain ⟨-, -, -, -, -, -, -, hnil', -⟩ := sideCells_spec _ _ _ hp'
          exact ⟨p', hp', by rw [hT, hTe, hnil' hz']⟩
      obtain ⟨-, -, -, hside, -⟩ := sideCells_spec _ _ _ hp
      have hJ₀ : pointLabels p₀ (oldHalf p₀ S) = pathLabels p := by rw [← hl, hT, hside]
      refine ⟨⟨p, oldHalf p₀ S⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀,
          (isCountedPolygon_side_iff h hup hx hy hπ hπ' hp hu₀ hJ₀).1 ?_, hJ₀⟩⟩, ?_⟩
      · rw [← hT, hjoin]
        exact hc
      · show joinRegion p₀ (oldHalf p₀ S) (sideCells p π) = S
        rw [← hT, hjoin]
  rw [← natCast_card_labelledPolygons, hcard, Finset.card_sigma, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [coeff_eq_ite π' (p.elem * π.elem)]
  rw [ite_mul, one_mul, zero_mul, natCast_card_labelledPolygons]

include h hup hx hy hπ hπ' in
/-- **The count with given labels at the new extra point.** -/
theorem labelCount_nonempty {J : Finset (ZMod 4)} (hJne : J ≠ ∅) :
    labelCount (oldPoint p₀) (edge p₀ edge₀) (marked p₀ P₀) J (capGenerator x π)
        (capGenerator y π') =
      if x = y then ∑ p : Path, if pathLabels p = J then π'.coeff (π.elem * p.elem) else 0
      else 0 := by
  have hN := isLoopCode h hup
  have hempty : IsFaceUnion edge₀ P₀ (∅ : Finset (Fin m × ZMod 4)) :=
    ⟨fun d => by simp, fun d hd => absurd hd (Finset.notMem_empty d)⟩
  have hnolab : pointLabels p₀ (∅ : Finset (Fin m × ZMod 4)) = ∅ := by simp [pointLabels]
  have hcard : (labelledPolygons (oldPoint p₀) (edge p₀ edge₀) (marked p₀ P₀) J
      (capGenerator x π) (capGenerator y π')).card =
      (Finset.univ.filter fun p : Path =>
        (x = y ∧ pathLabels p = J) ∧ π'.coeff (π.elem * p.elem) = 1).card := by
    symm
    refine Finset.card_bij (fun p _ => joinRegion p₀ ∅ (topCells π p)) (fun p hp => ?_)
      (fun p hp p' hp' e => ?_) fun S hS => ?_
    · obtain ⟨-, ⟨hxy, hpJ⟩, hp⟩ := Finset.mem_filter.1 hp
      obtain ⟨hT, -, -, htop, hside, -⟩ := topCells_spec _ _ _ hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        isFaceUnion_joinRegion h hempty hT (hside.trans hnolab.symm),
        (isCountedPolygon_top_iff h hup hx hy hπ hπ' hp (hpJ ▸ hJne) hempty hnolab).2 ⟨rfl, hxy⟩,
        pointLabels_joinRegion.trans (htop.trans hpJ)⟩
    · obtain ⟨-, ⟨-, hpJ⟩, hp⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, ⟨-, hpJ'⟩, hp'⟩ := Finset.mem_filter.1 hp'
      obtain ⟨-, -, -, -, -, -, -, -, hq⟩ := topCells_spec _ _ _ hp
      obtain ⟨-, -, -, -, -, -, -, -, hq'⟩ := topCells_spec _ _ _ hp'
      exact eq_of_pathLabels p p' (hpJ.trans hpJ'.symm) (Or.inr (hq.trans hq'.symm))
    · obtain ⟨-, hu, hc, hJ⟩ := Finset.mem_filter.1 hS
      have hjoin := joinRegion_parts hu
      have hu₀ := isFaceUnion_oldHalf h hu
      have hl := sideLabels_cellsOf hu
      rcases cellsOf_cases hx hy hu hN hc with ⟨p, hp, hT⟩ | ⟨p, hp, hT⟩
      · obtain ⟨-, -, -, -, htop, -⟩ := sideCells_spec _ _ _ hp
        refine absurd ?_ hJne
        rw [← hJ, ← hjoin, pointLabels_joinRegion, hT, htop]
      · obtain ⟨-, -, -, htop, hside, -⟩ := topCells_spec _ _ _ hp
        have hpJ : pathLabels p = J := by
          rw [← htop, ← hT, ← pointLabels_joinRegion (p₀ := p₀) (S₀ := oldHalf p₀ S), hjoin, hJ]
        rw [hT, hside] at hl
        rw [← hjoin, hT] at hc
        obtain ⟨hS₀, hxy⟩ :=
          (isCountedPolygon_top_iff h hup hx hy hπ hπ' hp (hpJ ▸ hJne) hu₀ hl.symm).1 hc
        refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hxy, hpJ⟩, hp⟩, ?_⟩
        show joinRegion p₀ ∅ (topCells π p) = S
        rw [← hT, ← hS₀, hjoin]
  rw [← natCast_card_labelledPolygons, hcard, Finset.card_filter, Nat.cast_sum]
  by_cases hxy : x = y
  · rw [if_pos hxy]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_rhs => rw [coeff_eq_ite π' (π.elem * p.elem)]
    simp only [hxy, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← ite_and]
  · simp [hxy]

end FloerTheory.DiagonalPiece
