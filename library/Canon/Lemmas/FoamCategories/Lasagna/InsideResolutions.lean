/-
Resolutions of diagrams that agree inside or outside a disc.
-/
import Canon.Lemmas.FoamCategories.Lasagna.ClearResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle
import Mathlib.Analysis.Convex.Strict

/-!
# Resolutions of agreeing diagrams

Diagrams that agree inside a disc have, for equal choices inside, resolutions with the same
segments there, and diagrams that agree outside have, for equal choices outside, resolutions with
the same segments that leave the disc.

* `FoamCat.innerSegments_resolution_congr`: inside.
* `FoamCat.outerSegments_resolution_eq`, `FoamCat.outerSegments_resolution_congr`: outside.
* `FoamCat.hasClearSegments_of_strictConvex`: in a strictly convex disc segments are clear.
-/

namespace FoamCat

open GlFoam

variable {D E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- Crossings with the same four ends have the same sign and the same ladder. -/
theorem node_congr {c : Fin D.numCrossings} {c' : Fin E.numCrossings}
    (h₁ : D.tail (D.overEdge c) = E.tail (E.overEdge c'))
    (h₂ : D.head (D.overEdge c) = E.head (E.overEdge c'))
    (h₃ : D.tail (D.underEdge c) = E.tail (E.underEdge c'))
    (h₄ : D.head (D.underEdge c) = E.head (E.underEdge c')) :
    D.node c = E.node c' ∧ (D.IsPositive c ↔ E.IsPositive c') := by
  have hpos : D.IsPositive c ↔ E.IsPositive c' := by
    rw [DrawnDiagram.IsPositive, DrawnDiagram.IsPositive, h₁, h₂, h₃, h₄]
  refine ⟨?_, hpos⟩
  unfold DrawnDiagram.node DrawnDiagram.leftStrand DrawnDiagram.rightStrand
  by_cases h : D.IsPositive c
  · rw [if_pos h, if_pos h, if_pos (hpos.1 h), if_pos (hpos.1 h), h₁, h₂, h₃, h₄]
  · rw [if_neg h, if_neg h, if_neg (mt hpos.2 h), if_neg (mt hpos.2 h), h₁, h₂, h₃, h₄]

/-- In a strictly convex disc every segment that misses the interior is clear. -/
theorem hasClearSegments_of_strictConvex (hU : StrictConvex ℝ U) (hD : FitsDisc D U m) :
    HasClearSegments D U := by
  intro e
  rcases hD.2.1 e with h | h
  · exact .inl h
  refine .inr (or_iff_not_imp_left.2 fun hmid => ?_)
  rw [not_not] at hmid
  set M := (1 / 2 : ℝ) • (D.tail e + D.head e) with hM
  have hmem : M ∈ segment ℝ (D.tail e) (D.head e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have key : ∀ p ∈ segment ℝ (D.tail e) (D.head e), p ≠ M → p ∉ U := fun p hp hne hpU => by
    have hin : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • M ∈ interior U :=
      hU hpU hmid hne (by norm_num) (by norm_num) (by norm_num)
    refine Set.eq_empty_iff_forall_notMem.1 h _ ⟨?_, hin⟩
    exact convex_segment _ _ hp hmem (by norm_num) (by norm_num) (by norm_num)
  refine ⟨key _ (left_mem_segment ℝ _ _) fun e' => D.tail_ne_head e ?_,
    key _ (right_mem_segment ℝ _ _) fun e' => D.tail_ne_head e ?_⟩
  all_goals
    rw [hM] at e'
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at e' ⊢
    exact ⟨by linarith [e'.1], by linarith [e'.2]⟩

/-- A crossing outside the disc has no segment in it. -/
theorem not_inDisc_of_outer (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U m) {c : Fin D.numCrossings} (hc : (c : ℕ) < m) :
    ¬InDisc D U (D.overEdge c) ∧ ¬InDisc D U (D.underEdge c) := by
  have hS : Convex ℝ (convexHull ℝ (corners D c)) := convex_convexHull ℝ _
  have hmem : ∀ z ∈ corners D c, z ∈ convexHull ℝ (corners D c) :=
    fun z hz => subset_convexHull ℝ _ hz
  obtain ⟨hdet, -⟩ := D.crosses c
  have hout : ∀ x, x ∈ interior (convexHull ℝ (corners D c)) → x ∉ U := fun x =>
    notMem_of_mem_interior hU hint (hD.2.2.1 c hc)
  obtain ⟨x, hxo, hxu⟩ := (D.crosses c).2
  have hx : x ∈ interior (convexHull ℝ (corners D c)) := by
    rw [openSegment_eq_image'] at hxo hxu
    obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hxo
    obtain ⟨t, ⟨ht, ht'⟩, he⟩ := hxu
    simp only at he
    set a := D.tail (D.overEdge c)
    set b := D.head (D.overEdge c)
    set p := D.tail (D.underEdge c)
    set q := D.head (D.underEdge c)
    have hd : det2 (b - a) (p - a) ≠ 0 := by
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at he
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet ⊢
      intro h0
      have key : t * ((b.1 - a.1) * (q.2 - p.2) - (b.2 - a.2) * (q.1 - p.1)) = 0 := by
        linear_combination (b.1 - a.1) * he.2 - (b.2 - a.2) * he.1 - h0
      exact hdet ((mul_eq_zero.1 key).resolve_left ht.ne')
    have hg := centroid_mem_interior hS (hmem a (by simp [corners, a]))
      (hmem b (by simp [corners, b])) (hmem p (by simp [corners, p])) hd
    set g := (1 / 3 : ℝ) • (a + b + p)
    set X := a + s • (b - a)
    obtain ⟨μ, hμ, h₁, h₂, h₃⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ (1 - s) / 2 ∧ μ ≤ s / 2 ∧
        μ ≤ (1 - t) / 2 :=
      ⟨min (min ((1 - s) / 2) (s / 2)) ((1 - t) / 2),
        lt_min (lt_min (by linarith) (by linarith)) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    have hrest : (0 : ℝ) < 1 - 3 * μ := by linarith
    have hY := hS.sum_mem (t := Finset.univ) (z := ![a, b, p, q])
      (w := ![((1 - s) / 2 - μ) / (1 - 3 * μ), (s / 2 - μ) / (1 - 3 * μ),
        ((1 - t) / 2 - μ) / (1 - 3 * μ), t / 2 / (1 - 3 * μ)])
      (fun i _ => by fin_cases i <;> simp <;> apply div_nonneg <;> linarith)
      (by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hrest.ne']
        ring)
      (fun i _ => by fin_cases i <;> exact hmem _ (by simp [corners, a, b, p, q]))
    rw [Fin.sum_univ_four] at hY
    have hXe := hS.combo_interior_self_mem_interior hg hY (a := 3 * μ) (b := 1 - 3 * μ)
      (by positivity) hrest.le (by ring)
    convert hXe using 1
    have hhalf : X = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (p + t • (q - p)) := by
      rw [he]; module
    show X = _
    refine hhalf.trans ?_
    simp only [g, X, smul_add, smul_smul, smul_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    constructor <;> field_simp <;> ring
  constructor <;> intro hin
  · exact hout x hx (hU.openSegment_subset hin.1 hin.2 hxo)
  · exact hout x hx (hU.openSegment_subset hin.1 hin.2 hxu)

/-- The segments in the disc of one of two diagrams that agree inside are in the other. -/
theorem exists_inDisc_of_sameInside (h : SameInside D E U m m') {e : Fin D.numEdges}
    (he : InDisc D U e) :
    ∃ e', InDisc E U e' ∧ D.tail e = E.tail e' ∧ D.head e = E.head e' := by
  have hmem : (D.tail e, D.head e) ∈
      {x | ∃ e, InDisc D U e ∧ x = (D.tail e, D.head e)} := ⟨e, he, rfl⟩
  rw [h.1] at hmem
  obtain ⟨e', hin, he'⟩ := hmem
  exact ⟨e', hin, Prod.mk.inj he'⟩

/-- Agreeing inside is symmetric. -/
theorem sameInside_symm (h : SameInside D E U m m') : SameInside E D U m' m := by
  refine ⟨h.1.symm, by have := h.2.1; omega, fun c' c hc he => ?_⟩
  obtain ⟨a, b, x, y⟩ := h.2.2 c c' (by omega) he.symm
  exact ⟨a.symm, b.symm, x.symm, y.symm⟩

/-- A crossing inside corresponds to one of the other diagram. -/
theorem exists_crossing_of_sameInside (h : SameInside D E U m m')
    {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) :
    ∃ c' : Fin E.numCrossings, m' ≤ (c' : ℕ) ∧ (c : ℕ) + m' = c' + m ∧
      D.tail (D.overEdge c) = E.tail (E.overEdge c') ∧
      D.head (D.overEdge c) = E.head (E.overEdge c') ∧
      D.tail (D.underEdge c) = E.tail (E.underEdge c') ∧
      D.head (D.underEdge c) = E.head (E.underEdge c') := by
  have hc₂ := c.isLt
  have h₂ := h.2.1
  refine ⟨⟨(c : ℕ) - m + m', by omega⟩, Nat.le_add_left _ _, ?_, ?_⟩
  · show (c : ℕ) + m' = (c : ℕ) - m + m' + m
    omega
  · exact h.2.2 c _ hc (by show (c : ℕ) + m' = (c : ℕ) - m + m' + m; omega)

/-- A segment in the disc that takes part in no crossing does so in an agreeing diagram. -/
theorem isPlain_of_sameInside (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (h : SameInside D E U m m') (hE : FitsDisc E U m')
    {e : Fin D.numEdges} {e' : Fin E.numEdges} (he' : InDisc E U e')
    (ht : D.tail e = E.tail e') (hp : D.IsPlain e) : E.IsPlain e' := by
  intro c'
  by_cases hc' : (c' : ℕ) < m'
  · obtain ⟨ho, hu⟩ := not_inDisc_of_outer hU hint hE hc'
    exact ⟨fun q => ho (q ▸ he'), fun q => hu (q ▸ he')⟩
  · obtain ⟨c, hc, -, q₁, -, q₃, -⟩ :=
      exists_crossing_of_sameInside (sameInside_symm h) (not_lt.1 hc')
    exact ⟨fun q => (hp c).1 (D.tail_injective (by rw [ht, ← q, q₁])),
      fun q => (hp c).2 (D.tail_injective (by rw [ht, ← q, q₃]))⟩

/-- The thickness of a piece of a ladder of strands of colour one. -/
theorem pieceThickness_ladder (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings)
    (k : Fin 8) : D.pieceThickness r (.inr (c, k)) = ladderLabel 1 1 (r c) k := by
  show ladderLabel (D.leftColour c) (D.rightColour c) (D.rung r c) k = _
  simp only [DrawnDiagram.rung, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _,
    Nat.sub_self, Nat.zero_add]

/-- The segments inside of a resolution are among those of an agreeing one. -/
theorem innerSegments_resolution_subset (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hEu : E.IsUncoloured) (h : SameInside D E U m m')
    (hD : FitsDisc D U m) (hE : FitsDisc E U m') (r : D.State) (r' : E.State)
    (hr : ∀ i, innerState D m r i = innerState E m' r' i) :
    innerSegments U (D.resolution r) ⊆ innerSegments U (E.resolution r') := by
  rintro _ ⟨i, hti, hhi, rfl⟩
  have hne := D.pieceThickness_pieceAt r i
  change (D.pieceTail (D.pieceAt r i)) ∈ U at hti
  change (D.pieceHead (D.pieceAt r i)) ∈ U at hhi
  suffices hs : ∃ y, E.pieceTail y = D.pieceTail (D.pieceAt r i) ∧
      E.pieceHead y = D.pieceHead (D.pieceAt r i) ∧
      E.pieceThickness r' y = D.pieceThickness r (D.pieceAt r i) by
    obtain ⟨y, yt, yh, yth⟩ := hs
    obtain ⟨j, jt, jh, jth⟩ := ResolutionPieces.exists_segment E r' y (yth ▸ hne)
    exact ⟨j, by rw [jt, yt]; exact hti, by rw [jh, yh]; exact hhi,
      Prod.ext (yt.symm.trans jt.symm) (Prod.ext (yh.symm.trans jh.symm) (yth.symm.trans jth.symm))⟩
  generalize D.pieceAt r i = x at *
  rcases x with e | ⟨c, k⟩
  · have hplain := D.isPlain_of_present r hne
    obtain ⟨e', he', ht, hh⟩ := exists_inDisc_of_sameInside h
      (show InDisc D U e from ⟨hti, hhi⟩)
    have hplain' := isPlain_of_sameInside hU hint h hE he' ht hplain
    refine ⟨.inl e', ht.symm, hh.symm, ?_⟩
    simp [DrawnDiagram.pieceThickness, hplain, hplain', hDu e, hEu e']
  · have hc : m ≤ (c : ℕ) := by
      by_contra hlt
      obtain ⟨hend, -⟩ := piece_mem_interior c k
      have hout := fun {x : ℝ × ℝ} (hx : x ∈ interior (convexHull ℝ (corners D c))) =>
        notMem_of_mem_interior hU hint (hD.2.2.1 c (not_le.1 hlt)) hx
      rcases hend with q | q
      exacts [hout q hti, hout q hhi]
    obtain ⟨c', hc', hcc, q₁, q₂, q₃, q₄⟩ := exists_crossing_of_sameInside h hc
    obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
    refine ⟨.inr (c', k), ?_, ?_, ?_⟩
    · show E.node c' _ = D.node c _
      rw [hnode]
    · show E.node c' _ = D.node c _
      rw [hnode]
    · rw [pieceThickness_ladder hEu, pieceThickness_ladder hDu]
      have hi := hr ((c : ℕ) - m)
      have hlt : m + ((c : ℕ) - m) < D.numCrossings := by omega
      have hlt' : m' + ((c : ℕ) - m) < E.numCrossings := by have := c'.isLt; omega
      rw [innerState, innerState, dif_pos hlt, dif_pos hlt'] at hi
      have e₁ : (⟨m + ((c : ℕ) - m), hlt⟩ : Fin D.numCrossings) = c := Fin.ext (by simp; omega)
      have e₂ : (⟨m' + ((c : ℕ) - m), hlt'⟩ : Fin E.numCrossings) = c' := Fin.ext (by simp; omega)
      rw [e₁, e₂] at hi
      rw [hi]

/-- **Equal choices inside agreeing diagrams give the same segments inside.** -/
theorem innerSegments_resolution_congr (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hEu : E.IsUncoloured) (h : SameInside D E U m m')
    (hD : FitsDisc D U m) (hE : FitsDisc E U m') (r : D.State) (r' : E.State)
    (hr : ∀ i, innerState D m r i = innerState E m' r' i) :
    innerSegments U (D.resolution r) = innerSegments U (E.resolution r') :=
  (innerSegments_resolution_subset hU hint hDu hEu h hD hE r r' hr).antisymm
    (innerSegments_resolution_subset hU hint hEu hDu (sameInside_symm h) hE hD r' r
      fun i => (hr i).symm)

/-- The segments leaving the disc of a resolution are among those of an agreeing one. -/
theorem outerSegments_resolution_subset (hU : Convex ℝ U)
    (hDu : D.IsUncoloured) (hEu : E.IsUncoloured) (hD : FitsDisc D U m) (hE : FitsDisc E U m)
    (hout : ∀ e, ¬InDisc D U e → ∃ e', ¬InDisc E U e' ∧ D.tail e = E.tail e' ∧
      D.head e = E.head e')
    (hcross : ∀ (c : Fin D.numCrossings) (c' : Fin E.numCrossings), (c : ℕ) = c' → (c : ℕ) < m →
      D.tail (D.overEdge c) = E.tail (E.overEdge c') ∧
      D.head (D.overEdge c) = E.head (E.overEdge c') ∧
      D.tail (D.underEdge c) = E.tail (E.underEdge c') ∧
      D.head (D.underEdge c) = E.head (E.underEdge c'))
    (r : D.State) (r' : E.State) (hr : SameOuter D E m r r') :
    outerSegments U (D.resolution r) ⊆ outerSegments U (E.resolution r') := by
  rintro _ ⟨i, hi, rfl⟩
  have hne := D.pieceThickness_pieceAt r i
  change (D.pieceTail (D.pieceAt r i)) ∉ U ∨ (D.pieceHead (D.pieceAt r i)) ∉ U at hi
  suffices hs : ∃ y, E.pieceTail y = D.pieceTail (D.pieceAt r i) ∧
      E.pieceHead y = D.pieceHead (D.pieceAt r i) ∧ E.pieceThickness r' y ≠ 0 by
    obtain ⟨y, yt, yh, yth⟩ := hs
    obtain ⟨j, jt, jh, -⟩ := ResolutionPieces.exists_segment E r' y yth
    exact ⟨j, by rw [jt, jh, yt, yh]; exact hi,
      Prod.ext (yt.symm.trans jt.symm) (yh.symm.trans jh.symm)⟩
  generalize D.pieceAt r i = x at *
  rcases x with e | ⟨c, k⟩
  · have hplain := D.isPlain_of_present r hne
    obtain ⟨e', hnot, ht, hh⟩ := hout e fun hin => hi.elim (fun q => q hin.1) fun q => q hin.2
    refine ⟨.inl e', ht.symm, hh.symm, ?_⟩
    have hplain' : E.IsPlain e' := by
      intro c'
      by_cases hc' : (c' : ℕ) < m
      · obtain ⟨q₁, -, q₃, -⟩ := hcross ⟨c', lt_of_lt_of_le hc' hD.1⟩ c' rfl hc'
        exact ⟨fun q => (hplain _).1 (D.tail_injective (by rw [ht, ← q, q₁])),
          fun q => (hplain _).2 (D.tail_injective (by rw [ht, ← q, q₃]))⟩
      · obtain ⟨ho, hu⟩ := hE.2.2.2 c' (not_lt.1 hc')
        exact ⟨fun q => hnot (q ▸ ho), fun q => hnot (q ▸ hu)⟩
    simp [DrawnDiagram.pieceThickness, hplain', hEu e']
  · have hc : (c : ℕ) < m := by
      by_contra hge
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 c (not_lt.1 hge)
      have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
        rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU
      exact hi.elim (fun q => q (hsub (D.node_mem_hull c _))) fun q =>
        q (hsub (D.node_mem_hull c _))
    obtain ⟨c', hcc⟩ : ∃ c' : Fin E.numCrossings, (c : ℕ) = c' :=
      ⟨⟨c, lt_of_lt_of_le hc hE.1⟩, rfl⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross c c' hcc hc
    obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
    refine ⟨.inr (c', k), ?_, ?_, ?_⟩
    · show E.node c' _ = D.node c _
      rw [hnode]
    · show E.node c' _ = D.node c _
      rw [hnode]
    · rw [pieceThickness_ladder hEu, ← hr c c' hcc hc, ← pieceThickness_ladder hDu]
      exact hne

/-- **Equal choices outside in one diagram give the same segments leaving the disc.** -/
theorem outerSegments_resolution_eq (hU : Convex ℝ U)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U m) (r r' : D.State) (hr : SameOuter D D m r r') :
    outerSegments U (D.resolution r) = outerSegments U (D.resolution r') :=
  (outerSegments_resolution_subset hU hDu hDu hD hD (fun e he => ⟨e, he, rfl, rfl⟩)
    (fun c c' h _ => by rw [Fin.ext h]; exact ⟨rfl, rfl, rfl, rfl⟩) r r' hr).antisymm
    (outerSegments_resolution_subset hU hDu hDu hD hD (fun e he => ⟨e, he, rfl, rfl⟩)
      (fun c c' h _ => by rw [Fin.ext h]; exact ⟨rfl, rfl, rfl, rfl⟩) r' r
      fun c c' h hc => (hr c' c h.symm (h ▸ hc)).symm)

/-- **Equal choices outside in agreeing diagrams give the same segments leaving the disc.** -/
theorem outerSegments_resolution_congr {D' : DrawnDiagram} (h : AgreeOutside D D' U m)
    (r : D.State) (r' : D'.State) (hr : SameOuter D D' m r r') :
    outerSegments U (D.resolution r) = outerSegments U (D'.resolution r') := by
  obtain ⟨hU, -, -, hDu, hDu', hD, hD', hseg, hcross⟩ := h
  have hout : ∀ e, ¬InDisc D U e →
      ∃ e', ¬InDisc D' U e' ∧ D.tail e = D'.tail e' ∧ D.head e = D'.head e' := by
    intro e he
    have hmem : (D.tail e, D.head e) ∈
        {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)} := ⟨e, he, rfl⟩
    rw [hseg] at hmem
    obtain ⟨e', hn, he'⟩ := hmem
    exact ⟨e', hn, Prod.mk.inj he'⟩
  have hout' : ∀ e, ¬InDisc D' U e →
      ∃ e', ¬InDisc D U e' ∧ D'.tail e = D.tail e' ∧ D'.head e = D.head e' := by
    intro e he
    have hmem : (D'.tail e, D'.head e) ∈
        {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} := ⟨e, he, rfl⟩
    rw [← hseg] at hmem
    obtain ⟨e', hn, he'⟩ := hmem
    exact ⟨e', hn, Prod.mk.inj he'⟩
  refine (outerSegments_resolution_subset hU.convex hDu hDu' hD hD' hout hcross r r' hr).antisymm
    (outerSegments_resolution_subset hU.convex hDu' hDu hD' hD hout'
      (fun c c' e hc => ?_) r' r fun c c' e hc => (hr c' c e.symm (e ▸ hc)).symm)
  obtain ⟨a, b, x, y⟩ := hcross c' c e.symm (e ▸ hc)
  exact ⟨a.symm, b.symm, x.symm, y.symm⟩

end FoamCat
