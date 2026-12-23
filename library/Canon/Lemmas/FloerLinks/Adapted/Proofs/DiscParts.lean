/-
The parts of diagrams in and outside a disc, numbered.
-/
import Canon.Lemmas.FloerLinks.Adapted.Fitting

/-!
# The parts of diagrams in and outside a disc

A segment is known by its two ends and a crossing by its four.  Diagrams that agree outside a disc
have the same segments and crossings not in it, and diagrams with the same tangle in discs have
the same in them.  Conversely, two diagrams with the same parts outside a disc agree there after
renumbering, and then those in the disc may be put in the order of a given diagram with the same.

## Main definitions

* `FloerLinks.Adapted.segmentSet`: the segments as pairs of ends.
* `FloerLinks.Adapted.endSet`: the four ends of a crossing as a set.

## Main results

* `FloerLinks.Adapted.exists_agreeOutside_numbering`: the numbering of equal outer parts.
* `FloerLinks.Adapted.exists_renumber_sameInside`: the numbering of equal inner parts.
-/

open Set GlFoam FoamCat
open FloerLinks.MoveStep (crossingEnds crossingEnds_injective)

noncomputable section

namespace FloerLinks.Adapted

variable {D E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m n : ℕ}

/-- The segments of a diagram, as pairs of ends. -/
def segmentSet (D : DrawnDiagram) : Set ((ℝ × ℝ) × ℝ × ℝ) :=
  range fun e => (D.tail e, D.head e)

/-- The four ends of a crossing, as a set. -/
def endSet (q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

/-- A segment in a disc meets the interior within the hull of a crossing it belongs to. -/
theorem hull_inter_ne_empty (hU : StrictConvex ℝ U) {x : Fin D.numCrossings} {e : Fin D.numEdges}
    (he : e = D.overEdge x ∨ e = D.underEdge x) (hin : InDisc D U e) :
    convexHull ℝ (corners D x) ∩ interior U ≠ ∅ := fun h => by
  obtain ⟨y, hy⟩ : (openSegment ℝ (D.tail e) (D.head e)).Nonempty :=
    ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  refine eq_empty_iff_forall_notMem.1 h y ⟨segment_subset_convexHull ?_ ?_
    (openSegment_subset_segment ℝ _ _ hy),
    hU.openSegment_subset hin.1 hin.2 (D.tail_ne_head e) hy⟩ <;>
      rcases he with rfl | rfl <;> simp [corners]

/-- In a fitting diagram the crossings in the disc are those numbered last. -/
theorem inDisc_over_iff (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    (x : Fin D.numCrossings) : InDisc D U (D.overEdge x) ↔ m ≤ (x : ℕ) :=
  ⟨fun h => not_lt.1 fun hlt => hull_inter_ne_empty hU (.inl rfl) h (hfit.2.2.1 x hlt),
    fun h => (hfit.2.2.2 x h).1⟩

/-- In a fitting diagram a crossing in the disc has its corners there. -/
theorem corners_subset_of_fits (hfit : FitsDisc D U m) {x : Fin D.numCrossings}
    (hx : m ≤ (x : ℕ)) : corners D x ⊆ U := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hfit.2.2.2 x hx
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [h1, h2, h3, h4]

/-- A renumbered diagram has the same crossings. -/
theorem range_crossingEnds_renumber (σ : Equiv.Perm (Fin D.numCrossings)) :
    range (crossingEnds (renumber D σ)) = range (crossingEnds D) :=
  σ.symm.surjective.range_comp (crossingEnds D)

/-- Diagrams that agree outside a disc have the same segments not in it. -/
theorem segmentSet_iff_of_agree (h : AgreeOutside D E U m) {p : (ℝ × ℝ) × ℝ × ℝ}
    (hp : p ∉ U ×ˢ U) : p ∈ segmentSet D ↔ p ∈ segmentSet E := by
  constructor <;> rintro ⟨e, rfl⟩
  · obtain ⟨e', -, h1, h2⟩ := h.exists_not_inDisc (e := e) hp
    exact ⟨e', Prod.ext h1.symm h2.symm⟩
  · obtain ⟨e', -, h1, h2⟩ := h.symm.exists_not_inDisc (e := e) hp
    exact ⟨e', Prod.ext h1.symm h2.symm⟩

/-- Diagrams that agree outside a disc have the same crossings not in it. -/
theorem crossings_iff_of_agree (h : AgreeOutside D E U m)
    {q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ} (hq : (q.1, q.2.1) ∉ U ×ˢ U) :
    q ∈ range (crossingEnds D) ↔ q ∈ range (crossingEnds E) := by
  obtain ⟨-, -, -, -, -, hD, hE, -, hx⟩ := h
  constructor <;> rintro ⟨x, rfl⟩
  · have hlt : (x : ℕ) < m := not_le.1 fun hle => hq (hD.2.2.2 x hle).1
    obtain ⟨a, b, c, d⟩ := hx x ⟨x, hlt.trans_le hE.1⟩ rfl hlt
    exact ⟨⟨x, hlt.trans_le hE.1⟩, by simp only [crossingEnds, a, b, c, d]⟩
  · have hlt : (x : ℕ) < m := not_le.1 fun hle => hq (hE.2.2.2 x hle).1
    obtain ⟨a, b, c, d⟩ := hx ⟨x, hlt.trans_le hD.1⟩ x rfl hlt
    exact ⟨⟨x, hlt.trans_le hD.1⟩, by simp only [crossingEnds, a, b, c, d]⟩

/-- Diagrams with the same tangle in a disc have the same segments in it. -/
theorem segmentSet_iff_of_same (h : SameInside D E U m n) {p : (ℝ × ℝ) × ℝ × ℝ}
    (hp : p ∈ U ×ˢ U) : p ∈ segmentSet D ↔ p ∈ segmentSet E := by
  constructor <;> rintro ⟨e, rfl⟩
  · obtain ⟨e', -, h'⟩ := h.1.subset ⟨e, hp, rfl⟩
    exact ⟨e', h'.symm⟩
  · obtain ⟨e', -, h'⟩ := h.1.superset ⟨e, hp, rfl⟩
    exact ⟨e', h'.symm⟩

/-- Diagrams with the same tangle in a disc have the same crossings in it. -/
theorem crossings_iff_of_same (hU : StrictConvex ℝ U) (h : SameInside D E U m n)
    (hD : FitsDisc D U m) (hE : FitsDisc E U n)
    {q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ} (hq : (q.1, q.2.1) ∈ U ×ˢ U) :
    q ∈ range (crossingEnds D) ↔ q ∈ range (crossingEnds E) := by
  have hcount := h.2.1
  have hDn := hD.1
  have hEn := hE.1
  constructor <;> rintro ⟨x, rfl⟩
  · have hle := (inDisc_over_iff hU hD x).1 hq
    have hlt := x.2
    obtain ⟨a, b, c, d⟩ := h.2.2 x ⟨x + n - m, by omega⟩ hle
      (show (x : ℕ) + n = x + n - m + m by omega)
    exact ⟨⟨x + n - m, by omega⟩, by simp only [crossingEnds, a, b, c, d]⟩
  · have hle := (inDisc_over_iff hU hE x).1 hq
    have hlt := x.2
    obtain ⟨a, b, c, d⟩ := h.2.2 ⟨x + m - n, by omega⟩ x (show m ≤ x + m - n by omega)
      (show x + m - n + n = _ by omega)
    exact ⟨⟨x + m - n, by omega⟩, by simp only [crossingEnds, a, b, c, d]⟩

/-- **Equal outer parts are numbered alike.**  Diagrams with each segment and crossing on one side
of a disc and the same ones not in it agree outside it, renumbered. -/
theorem exists_agreeOutside_numbering (hU : StrictConvex ℝ U) (hUc : IsCompact U)
    (hUi : (interior U).Nonempty) (hD : D.IsUncoloured) (hE : E.IsUncoloured)
    (hseg : ∀ p ∈ segmentSet D ∪ segmentSet E,
      p ∈ U ×ˢ U ∨ segment ℝ p.1 p.2 ∩ interior U = ∅)
    (hcr : ∀ q ∈ range (crossingEnds D) ∪ range (crossingEnds E),
      endSet q ⊆ U ∨ convexHull ℝ (endSet q) ∩ interior U = ∅)
    (hS : ∀ p, p ∉ U ×ˢ U → (p ∈ segmentSet D ↔ p ∈ segmentSet E))
    (hC : ∀ q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ, (q.1, q.2.1) ∉ U ×ˢ U →
      (q ∈ range (crossingEnds D) ↔ q ∈ range (crossingEnds E))) :
    ∃ (σ : Equiv.Perm (Fin D.numCrossings)) (τ : Equiv.Perm (Fin E.numCrossings)) (k : ℕ),
      AgreeOutside (renumber D σ) (renumber E τ) U k := by
  let F : Fin 2 → DrawnDiagram := ![D, E]
  have hmem : ∀ i x, crossingEnds (F i) x ∈ range (crossingEnds D) ∪ range (crossingEnds E) :=
    fun i => by fin_cases i <;> intro x <;> [exact .inl ⟨x, rfl⟩; exact .inr ⟨x, rfl⟩]
  have hside : ∀ i x, corners (F i) x ⊆ U ∨
      convexHull ℝ (corners (F i) x) ∩ interior U = ∅ := fun i x => hcr _ (hmem i x)
  have hout : ∀ p, (∃ e, ¬InDisc D U e ∧ p = (D.tail e, D.head e)) ↔
      p ∈ segmentSet D ∧ p ∉ U ×ˢ U := fun p =>
    ⟨fun ⟨e, he, hp⟩ => hp ▸ ⟨⟨e, rfl⟩, he⟩, fun ⟨⟨e, he⟩, hp⟩ => by
      subst he
      exact ⟨e, hp, rfl⟩⟩
  have hout' : ∀ p, (∃ e, ¬InDisc E U e ∧ p = (E.tail e, E.head e)) ↔
      p ∈ segmentSet E ∧ p ∉ U ×ˢ U := fun p =>
    ⟨fun ⟨e, he, hp⟩ => hp ▸ ⟨⟨e, rfl⟩, he⟩, fun ⟨⟨e, he⟩, hp⟩ => by
      subst he
      exact ⟨e, hp, rfl⟩⟩
  obtain ⟨σ, k, hag, -⟩ := MoveStep.exists_agreeOutside_renumber (D := F) hU hUc hUi
    (fun i => by fin_cases i <;> assumption)
    (fun i a => hseg ((F i).tail a, (F i).head a)
      (by fin_cases i <;> [exact .inl ⟨a, rfl⟩; exact .inr ⟨a, rfl⟩]))
    (fun i x => by
      rcases hside i x with h | h
      · exact iff_of_true ⟨h (by simp [corners]), h (by simp [corners])⟩
          ⟨h (by simp [corners]), h (by simp [corners])⟩
      · exact iff_of_false (fun hin => hull_inter_ne_empty hU (.inl rfl) hin h)
          fun hin => hull_inter_ne_empty hU (.inr rfl) hin h)
    (fun i x hx => (hside i x).resolve_left fun h =>
      hx ⟨h (by simp [corners]), h (by simp [corners])⟩)
    (ext fun p => ((hout p).trans (and_congr_left fun hp => hS p hp)).trans (hout' p).symm)
    fun i i' x hx => by
      have h : crossingEnds (F i) x ∈ range (crossingEnds (F i')) := by
        have hD' := hC (crossingEnds (F i) x) hx
        rcases hmem i x with h | h <;> fin_cases i'
        exacts [h, hD'.1 h, hD'.2 h, h]
      obtain ⟨x', hx'⟩ := h
      refine ⟨x', fun hin => hx ?_, hx'⟩
      show ((crossingEnds (F i) x).1, (crossingEnds (F i) x).2.1) ∈ U ×ˢ U
      rw [← hx']
      exact hin
  exact ⟨σ 0, σ 1, k, hag⟩

/-- **Equal inner parts are numbered alike.**  If the diagrams have the same segments and
crossings in the disc, the crossings there of the first may be put in the order of those of the
second, the others staying. -/
theorem exists_renumber_sameInside (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    (hfitE : FitsDisc E U n) (hS : ∀ p ∈ U ×ˢ U, p ∈ segmentSet D ↔ p ∈ segmentSet E)
    (hC : ∀ q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ, (q.1, q.2.1) ∈ U ×ˢ U →
      (q ∈ range (crossingEnds D) ↔ q ∈ range (crossingEnds E))) :
    ∃ π : Equiv.Perm (Fin D.numCrossings), (∀ x : Fin D.numCrossings, (x : ℕ) < m → π x = x) ∧
      FitsDisc (renumber D π) U m ∧ SameInside E (renumber D π) U n m := by
  classical
  have hto : ∀ y : {y : Fin E.numCrossings // n ≤ (y : ℕ)}, ∃ x : Fin D.numCrossings,
      m ≤ (x : ℕ) ∧ crossingEnds D x = crossingEnds E y := fun y => by
    have hy := (inDisc_over_iff hU hfitE y.1).2 y.2
    obtain ⟨x, hx⟩ := (hC (crossingEnds E y.1) hy).2 ⟨y, rfl⟩
    refine ⟨x, (inDisc_over_iff hU hfit x).1 ?_, hx⟩
    show ((crossingEnds D x).1, (crossingEnds D x).2.1) ∈ U ×ˢ U
    rw [hx]
    exact hy
  choose g hgm hge using hto
  have hg : Function.Bijective fun y => (⟨g y, hgm y⟩ : {x : Fin D.numCrossings // m ≤ (x : ℕ)}) :=
    ⟨fun y y' h => Subtype.ext (crossingEnds_injective E
      ((hge y).symm.trans ((congrArg (crossingEnds D) (congrArg Subtype.val h)).trans (hge y')))),
      fun ⟨x, hx⟩ => by
        have hxin := (inDisc_over_iff hU hfit x).2 hx
        obtain ⟨y, hy⟩ := (hC (crossingEnds D x) hxin).1 ⟨x, rfl⟩
        have hle : n ≤ (y : ℕ) := (inDisc_over_iff hU hfitE y).1 (by
          show ((crossingEnds E y).1, (crossingEnds E y).2.1) ∈ U ×ˢ U
          rw [hy]
          exact hxin)
        exact ⟨⟨y, hle⟩, Subtype.ext (crossingEnds_injective D ((hge _).trans hy))⟩⟩
  have hsplit : ∀ {N k : ℕ}, k ≤ N → Nat.card {x : Fin N // k ≤ (x : ℕ)} = N - k := by
    intro N k hk
    rw [Nat.card_congr (α := {x : Fin N // k ≤ (x : ℕ)}) (β := Fin (N - k))
      ⟨fun x => ⟨x.1 - k, by have := x.1.2; have := x.2; omega⟩,
        fun i => ⟨⟨k + i, by omega⟩, Nat.le_add_right _ _⟩,
        fun x => Subtype.ext (Fin.ext (by have := x.2; simp only; omega)),
        fun i => Fin.ext (by simp)⟩, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcount : D.numCrossings - m = E.numCrossings - n := by
    rw [← hsplit hfit.1, ← hsplit hfitE.1]
    exact (Nat.card_congr (Equiv.ofBijective _ hg)).symm
  have hDn := hfit.1
  have hEn := hfitE.1
  let inv : Fin D.numCrossings → Fin D.numCrossings := fun x =>
    if hx : (x : ℕ) < m then x else g ⟨⟨x + n - m, by omega⟩, show n ≤ x + n - m by omega⟩
  have hinv : ∀ x : Fin D.numCrossings, ¬(x : ℕ) < m → m ≤ (inv x : ℕ) := fun x hx => by
    simp only [inv, dif_neg hx]
    exact hgm _
  have hbij : Function.Bijective inv := Finite.injective_iff_bijective.1 fun x x' h => by
    by_cases hx : (x : ℕ) < m <;> by_cases hx' : (x' : ℕ) < m
    · simpa [inv, hx, hx'] using h
    · have := hinv x' hx'
      rw [← h, show inv x = x from dif_pos hx] at this
      omega
    · have := hinv x hx
      rw [h, show inv x' = x' from dif_pos hx'] at this
      omega
    · simp only [inv, dif_neg hx, dif_neg hx'] at h
      have := congrArg Subtype.val (hg.injective (Subtype.ext h))
      simp only [Fin.ext_iff] at this ⊢
      omega
  refine ⟨(Equiv.ofBijective inv hbij).symm, fun x hx => ?_, ?_, ?_, ?_, fun y x hy hxy => ?_⟩
  · rw [Equiv.symm_apply_eq]
    simp [inv, hx]
  · refine ⟨hfit.1, hfit.2.1, fun x hx => ?_, fun x hx => ?_⟩
    · have he : (Equiv.ofBijective inv hbij).symm.symm x = x := by simp [inv, hx]
      show convexHull ℝ (corners D _) ∩ interior U = ∅
      rw [he]
      exact hfit.2.2.1 x hx
    · exact hfit.2.2.2 _ (hinv x (not_lt.2 hx))
  · ext p
    constructor <;> rintro ⟨e, he, rfl⟩
    · obtain ⟨e', he'⟩ := (hS _ he).2 ⟨e, rfl⟩
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ he'
      refine ⟨e', ?_, he'.symm⟩
      show D.tail e' ∈ U ∧ D.head e' ∈ U
      rw [h1, h2]
      exact he
    · obtain ⟨e', he'⟩ := (hS _ he).1 ⟨e, rfl⟩
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ he'
      refine ⟨e', ?_, he'.symm⟩
      show E.tail e' ∈ U ∧ E.head e' ∈ U
      rw [h1, h2]
      exact he
  · show E.numCrossings + m = D.numCrossings + n
    omega
  · have hx : ¬(x : ℕ) < m := by omega
    have he : (Equiv.ofBijective inv hbij).symm.symm x =
        g ⟨y, hy⟩ := by
      simp only [Equiv.symm_symm, Equiv.ofBijective_apply, inv, dif_neg hx]
      congr 2
      exact Fin.ext (show (x : ℕ) + n - m = y by omega)
    have hq := (hge ⟨y, hy⟩).symm
    rw [← he] at hq
    simpa only [crossingEnds, Prod.mk.injEq] using hq

/-- Renumberings that keep the crossings outside keep agreement. -/
theorem agreeOutside_renumber (h : AgreeOutside D E U m)
    {σ : Equiv.Perm (Fin D.numCrossings)} {τ : Equiv.Perm (Fin E.numCrossings)}
    (hσ : ∀ x : Fin D.numCrossings, (x : ℕ) < m → σ x = x)
    (hτ : ∀ x : Fin E.numCrossings, (x : ℕ) < m → τ x = x)
    (hfit : FitsDisc (renumber D σ) U m) (hfit' : FitsDisc (renumber E τ) U m) :
    AgreeOutside (renumber D σ) (renumber E τ) U m := by
  obtain ⟨hU, hc, hi, hu, hu', -, -, hseg, hx⟩ := h
  refine ⟨hU, hc, hi, hu, hu', hfit, hfit', hseg, fun x y hxy hlt => ?_⟩
  have h1 : σ.symm x = x := σ.symm_apply_eq.2 (hσ x hlt).symm
  have h2 : τ.symm y = y := τ.symm_apply_eq.2 (hτ y (hxy ▸ hlt)).symm
  show D.tail (D.overEdge (σ.symm x)) = E.tail (E.overEdge (τ.symm y)) ∧
    D.head (D.overEdge (σ.symm x)) = E.head (E.overEdge (τ.symm y)) ∧
    D.tail (D.underEdge (σ.symm x)) = E.tail (E.underEdge (τ.symm y)) ∧
    D.head (D.underEdge (σ.symm x)) = E.head (E.underEdge (τ.symm y))
  rw [h1, h2]
  exact hx x y hxy hlt

/-- A renumbering is undone by the inverse. -/
theorem renumber_renumber_symm (σ : Equiv.Perm (Fin D.numCrossings)) :
    renumber (renumber D σ) σ.symm = D := by
  cases D
  simp [renumber, Equiv.symm_apply_apply]

end FloerLinks.Adapted

end
