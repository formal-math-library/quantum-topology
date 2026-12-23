/-
The moves that exchange the circles of the two orders.
-/
import Canon.Lemmas.FloerLinks.Interchange.Middle
import Canon.Lemmas.FloerLinks.Interchange.Storeys

/-!
# Moves between the two orders

Over each disc a piece is slid past the level of the other, and everything upright is pushed into
a plane.  So each circle goes to a circle with the same sense in the other order and back to
itself.

## Main definitions

* `FloerLinks.Interchange.exchangeMove`: the move.
* `FloerLinks.Interchange.IsExchanged`: twin colourings of the two orders.

## Main results

* `FloerLinks.Interchange.IsExchanged.isCircleExchange`: **the circles are exchanged**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set
open FloerLinks.OneLine FloerLinks.Locality

noncomputable section

namespace FloerLinks.Interchange

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ₁ Γ₂ Γ' : PlaneWeb} {U U' : Set (ℝ × ℝ)}

open Classical in
/-- The move: half a storey up over the first disc and down over the second, as far as the planes,
and onto the lower plane elsewhere. -/
def exchangeMove (U U' : Set (ℝ × ℝ)) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if v.2 ≤ 0 ∨ 1 ≤ v.2 then v
  else if v.1 ∈ U then (v.1, min (v.2 + 1 / 2) 1)
  else if v.1 ∈ U' then (v.1, max (v.2 - 1 / 2) 0)
  else (v.1, 0)

/-- The move on the lower storey: over the first disc it goes up, elsewhere to the lower plane. -/
theorem exchangeMove_lowerHalf {w : (ℝ × ℝ) × ℝ} (hw : w.2 ∈ Icc (0 : ℝ) 1) :
    (w.2 = 0 → exchangeMove U U' (lowerHalf w) = (w.1, 0)) ∧
      (w.1 ∈ U → w.2 ≠ 0 → exchangeMove U U' (lowerHalf w) = upperHalf w) ∧
      (w.1 ∉ U → exchangeMove U U' (lowerHalf w) = (w.1, 0)) := by
  have hne : w.2 ≠ 0 → ¬ ((lowerHalf w).2 ≤ 0 ∨ 1 ≤ (lowerHalf w).2) := fun h => by
    have := hw.1.lt_of_ne h.symm
    simp only [lowerHalf, not_or, not_le]
    constructor <;> linarith [hw.2]
  have h0 : w.2 = 0 → exchangeMove U U' (lowerHalf w) = (w.1, 0) := fun h => by
    rw [exchangeMove, if_pos (Or.inl (by simp [lowerHalf, h]))]
    simp [lowerHalf, h]
  refine ⟨h0, fun hU h => ?_, fun hU => ?_⟩
  · rw [exchangeMove, if_neg (hne h), if_pos (show (lowerHalf w).1 ∈ U from hU)]
    simp only [lowerHalf, upperHalf]
    rw [min_eq_left (by linarith [hw.2])]
    exact Prod.ext rfl (by ring)
  · by_cases h : w.2 = 0
    · exact h0 h
    rw [exchangeMove, if_neg (hne h), if_neg (show (lowerHalf w).1 ∉ U from hU)]
    by_cases hU' : w.1 ∈ U'
    · rw [if_pos (show (lowerHalf w).1 ∈ U' from hU')]
      simp only [lowerHalf]
      rw [max_eq_right (by linarith [hw.2])]
    · rw [if_neg (show (lowerHalf w).1 ∉ U' from hU')]
      rfl

/-- The move on the upper storey: over the second disc it goes down, over the first to the upper
plane and elsewhere to one of the planes. -/
theorem exchangeMove_upperHalf {w : (ℝ × ℝ) × ℝ} (hw : w.2 ∈ Icc (0 : ℝ) 1) :
    (w.2 = 1 → exchangeMove U U' (upperHalf w) = (w.1, 1)) ∧
      (w.1 ∉ U → w.1 ∈ U' → w.2 ≠ 1 → exchangeMove U U' (upperHalf w) = lowerHalf w) ∧
      (w.1 ∉ U' → exchangeMove U U' (upperHalf w) = (w.1, 1) ∨
        w.1 ∉ U ∧ exchangeMove U U' (upperHalf w) = (w.1, 0)) := by
  have hne : w.2 ≠ 1 → ¬ ((upperHalf w).2 ≤ 0 ∨ 1 ≤ (upperHalf w).2) := fun h => by
    have := hw.2.lt_of_ne h
    simp only [upperHalf, not_or, not_le]
    constructor <;> linarith [hw.1]
  have h1 : w.2 = 1 → exchangeMove U U' (upperHalf w) = (w.1, 1) := fun h => by
    rw [exchangeMove, if_pos (Or.inr (by simp [upperHalf, h]))]
    simp [upperHalf, h]
  refine ⟨h1, fun hU hU' h => ?_, fun hU' => ?_⟩
  · rw [exchangeMove, if_neg (hne h), if_neg (show (upperHalf w).1 ∉ U from hU),
      if_pos (show (upperHalf w).1 ∈ U' from hU')]
    simp only [lowerHalf, upperHalf]
    rw [max_eq_left (by linarith [hw.1])]
    exact Prod.ext rfl (by ring)
  · by_cases h : w.2 = 1
    · exact Or.inl (h1 h)
    rw [exchangeMove, if_neg (hne h)]
    by_cases hU : w.1 ∈ U
    · refine Or.inl ?_
      rw [if_pos (show (upperHalf w).1 ∈ U from hU)]
      simp only [upperHalf]
      rw [min_eq_right (by linarith [hw.1])]
    · refine Or.inr ⟨hU, ?_⟩
      rw [if_neg (show (upperHalf w).1 ∉ U from hU), if_neg (show (upperHalf w).1 ∉ U' from hU')]
      rfl

/-- A point on a positive circle is in the slab. -/
theorem mem_Icc_of_positiveAt {A B : PlaneWeb} {X : FoamBetween A B} {x : Colouring N X.toFoam}
    {i j : Fin N} {w : (ℝ × ℝ) × ℝ} (hw : x.PositiveAt i j w) : w.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨s, -, -, e | e⟩ := hw <;> rw [← e]
  exacts [X.toSlab.height_mem s.1 s.2, X.toSlab.height_mem s.1 (s.2 + 1)]

/-- The plane points in the halves. -/
theorem halves_plane (p : ℝ × ℝ) : lowerHalf (p, 0) = (p, 0) ∧ lowerHalf (p, 1) = (p, 1 / 2) ∧
    upperHalf (p, 0) = (p, 1 / 2) ∧ upperHalf (p, 1) = (p, 1) := by
  simp [lowerHalf, upperHalf]

variable {T S : LocalTerm N} {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
  {V' : FoamBetween Γ Γ₂} {V : FoamBetween Γ₂ Γ'}

/-- Colourings of the two orders with the same ends and the same pigments on twins. -/
structure IsExchanged (U U' : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ₁) (W' : FoamBetween Γ₁ Γ')
    (V' : FoamBetween Γ Γ₂) (V : FoamBetween Γ₂ Γ')
    (c : Colouring N (W.toSlab.stack W'.toSlab).toFoam)
    (c' : Colouring N (V'.toSlab.stack V.toSlab).toFoam) : Prop where
  /-- The same pigments below. -/
  bottom : (V'.toSlab.stack V.toSlab).bottomPigments c' =
    (W.toSlab.stack W'.toSlab).bottomPigments c
  /-- The same pigments above. -/
  top : (V'.toSlab.stack V.toSlab).topPigments c' = (W.toSlab.stack W'.toSlab).topPigments c
  /-- The same pigments on the twins in the first disc. -/
  twin : IsTwinColouring U (W.toSlab.lowerColouring W'.toSlab c)
    (V'.toSlab.upperColouring V.toSlab c')
  /-- The same pigments on the twins in the second disc. -/
  twin' : IsTwinColouring U' (W.toSlab.upperColouring W'.toSlab c)
    (V'.toSlab.lowerColouring V.toSlab c')

variable {c : Colouring N (W.toSlab.stack W'.toSlab).toFoam}
  {c' : Colouring N (V'.toSlab.stack V.toSlab).toFoam}

/-- The orders may be exchanged. -/
theorem IsExchanged.symm (E : IsExchanged U U' W W' V' V c c') :
    IsExchanged U' U V' V W W' c' c :=
  ⟨E.bottom.symm, E.top.symm, E.twin'.symm, E.twin.symm⟩

/-- The ends of the storeys agree. -/
theorem IsExchanged.ends (E : IsExchanged U U' W W' V' V c c') :
    V'.bottomPigments (V'.toSlab.lowerColouring V.toSlab c') =
        W.bottomPigments (W.toSlab.lowerColouring W'.toSlab c) ∧
      V.topPigments (V'.toSlab.upperColouring V.toSlab c') =
        W'.topPigments (W.toSlab.upperColouring W'.toSlab c) ∧
      W.topPigments (W.toSlab.lowerColouring W'.toSlab c) =
        W'.bottomPigments (W.toSlab.upperColouring W'.toSlab c) ∧
      V'.topPigments (V'.toSlab.lowerColouring V.toSlab c') =
        V.bottomPigments (V'.toSlab.upperColouring V.toSlab c') := by
  have hb := E.bottom
  have ht := E.top
  rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack] at hb
  rw [SlabFoam.topPigments_stack, SlabFoam.topPigments_stack] at ht
  exact ⟨hb, ht, W.toSlab.topPigments_lowerColouring W'.toSlab c,
    V'.toSlab.topPigments_lowerColouring V.toSlab c'⟩

variable (h : IsSquare N U U' Γ Γ₁ Γ₂ Γ') (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V)
  (hW' : S.IsRealizedBy U' W') (hV' : S.IsRealizedBy U' V')
  (E : IsExchanged U U' W W' V' V c c') {i j : Fin N}

include h hW hV hW' hV' E

/-- Each piece is in two contexts. -/
theorem IsExchanged.contexts :
    IsContext U (W.bottomPigments (W.toSlab.lowerColouring W'.toSlab c))
        (W.topPigments (W.toSlab.lowerColouring W'.toSlab c))
        (V.bottomPigments (V'.toSlab.upperColouring V.toSlab c'))
        (V.topPigments (V'.toSlab.upperColouring V.toSlab c')) ∧
      IsContext U' (W'.bottomPigments (W.toSlab.upperColouring W'.toSlab c))
        (W'.topPigments (W.toSlab.upperColouring W'.toSlab c))
        (V'.bottomPigments (V'.toSlab.lowerColouring V.toSlab c'))
        (V'.topPigments (V'.toSlab.lowerColouring V.toSlab c')) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := E.ends
  obtain ⟨γ₂, C, C', huniq⟩ := h.exists_contexts hW hV hW' hV' _ _ e₃
  have e := huniq _ _ e₁ e₄ e₂
  rw [e, e₁, e₂, e₄, e]
  exact ⟨C, C'⟩

/-- The storeys of the first order have open arcs and run upright off their discs. -/
theorem IsExchanged.upright {w : (ℝ × ℝ) × ℝ} :
    ((W.toSlab.lowerColouring W'.toSlab c).PositiveAt i j w → w.1 ∉ U →
        (W.toSlab.lowerColouring W'.toSlab c).PositiveAt i j (w.1, 0) ∧
          (W.toSlab.lowerColouring W'.toSlab c).PositiveAt i j (w.1, 1) ∧
          (c.circleGraph i j).Reachable (lowerHalf w) (w.1, 0) ∧
          (c.circleGraph i j).Reachable (lowerHalf w) (w.1, 1 / 2)) ∧
      ((W.toSlab.upperColouring W'.toSlab c).PositiveAt i j w → w.1 ∉ U' →
        (W.toSlab.upperColouring W'.toSlab c).PositiveAt i j (w.1, 0) ∧
          (W.toSlab.upperColouring W'.toSlab c).PositiveAt i j (w.1, 1) ∧
          (c.circleGraph i j).Reachable (upperHalf w) (w.1, 1 / 2) ∧
          (c.circleGraph i j).Reachable (upperHalf w) (w.1, 1)) := by
  obtain ⟨C, C'⟩ := E.contexts h hW hV hW' hV'
  obtain ⟨q₀, q₁, q₂, q₃⟩ := halves_plane w.1
  refine ⟨fun hw hU => ?_, fun hw hU => ?_⟩
  · obtain ⟨a₀, a₁, r₀, r₁⟩ := exists_upright (C.looksAlike hW hV).walls h.strict C.arcs
      (SlabFoam.isOpenArcs_of_fillable (W := W.toSlab) C.fillable C.fillableTop) hw hU
    exact ⟨a₀, a₁, q₀ ▸ reachable_lowerHalf _ _ c r₀, q₁ ▸ reachable_lowerHalf _ _ c r₁⟩
  · obtain ⟨a₀, a₁, r₀, r₁⟩ := exists_upright (C'.looksAlike hW' hV').walls h.strict' C'.arcs
      (SlabFoam.isOpenArcs_of_fillable (W := W'.toSlab) C'.fillable C'.fillableTop) hw hU
    exact ⟨a₀, a₁, q₂ ▸ reachable_upperHalf _ _ c r₀, q₃ ▸ reachable_upperHalf _ _ c r₁⟩

/-- Over the first disc the move takes a positive point of the lower storey to its circle in the
other order, elsewhere to a positive point of the lower plane. -/
theorem IsExchanged.move_lower {w : (ℝ × ℝ) × ℝ}
    (hw : (W.toSlab.lowerColouring W'.toSlab c).PositiveAt i j w) :
    c'.PositiveAt i j (exchangeMove U U' (lowerHalf w)) ∧
      (w.1 ∈ U → (c'.circleGraph i j).Reachable (exchangeMove U U' (lowerHalf w))
        (upperHalf w)) := by
  obtain ⟨C, C'⟩ := E.contexts h hW hV hW' hV'
  obtain ⟨e₁, -, -, -⟩ := E.ends
  obtain ⟨m0, mU, mout⟩ := exchangeMove_lowerHalf (U := U) (U' := U') (mem_Icc_of_positiveAt hw)
  obtain ⟨q₀, q₁, q₂, q₃⟩ := halves_plane w.1
  have plane : (W.toSlab.lowerColouring W'.toSlab c).PositiveAt i j (w.1, 0) →
      c'.PositiveAt i j (w.1, 0) := fun hp => (positiveAt_stack_iff _ _ c').2 (Or.inl
    ⟨_, (positiveAt_bottom_iff V'.toSlab W.toSlab _ _ e₁ w.1).2 hp, q₀⟩)
  by_cases hU : w.1 ∈ U
  · by_cases h0 : w.2 = 0
    · have hw0 : w = (w.1, 0) := Prod.ext rfl h0
      rw [m0 h0]
      refine ⟨plane (hw0 ▸ hw), fun _ => ?_⟩
      obtain ⟨-, -, -, r⟩ := ((E.symm.upright h.symm hV' hW' hV hW (w := (w.1, 0))).1
        ((positiveAt_bottom_iff V'.toSlab W.toSlab _ _ e₁ w.1).2 (hw0 ▸ hw))
        (Set.disjoint_left.1 h.disjoint hU))
      rw [q₀] at r
      rw [hw0, q₂]
      exact r
    · rw [mU hU h0]
      exact ⟨(positiveAt_stack_iff _ _ c').2 (Or.inr
        ⟨w, positiveAt_of_twin C hW hV rfl rfl E.twin hw hU, rfl⟩),
        fun _ => SimpleGraph.Reachable.refl _⟩
  · rw [mout hU]
    exact ⟨plane ((E.upright h hW hV hW' hV').1 hw hU).1, fun h' => absurd h' hU⟩

/-- Over the second disc the move takes a positive point of the upper storey to its circle in the
other order, elsewhere to a positive point of a plane on the circle of the upper plane. -/
theorem IsExchanged.move_upper {w : (ℝ × ℝ) × ℝ}
    (hw : (W.toSlab.upperColouring W'.toSlab c).PositiveAt i j w) :
    c'.PositiveAt i j (exchangeMove U U' (upperHalf w)) ∧
      (w.1 ∈ U' → (c'.circleGraph i j).Reachable (exchangeMove U U' (upperHalf w))
        (lowerHalf w)) ∧
      (w.1 ∉ U' → (c'.circleGraph i j).Reachable (exchangeMove U U' (upperHalf w)) (w.1, 1)) := by
  obtain ⟨C, C'⟩ := E.contexts h hW hV hW' hV'
  obtain ⟨e₁, e₂, e₃, e₄⟩ := E.ends
  obtain ⟨m1, mU, mout⟩ := exchangeMove_upperHalf (U := U) (U' := U') (mem_Icc_of_positiveAt hw)
  obtain ⟨q₀, q₁, q₂, q₃⟩ := halves_plane w.1
  have plane : (W.toSlab.upperColouring W'.toSlab c).PositiveAt i j (w.1, 1) →
      (V'.toSlab.upperColouring V.toSlab c').PositiveAt i j (w.1, 1) :=
    (positiveAt_top_iff V.toSlab W'.toSlab _ _ e₂ w.1).2
  have inStack : (V'.toSlab.upperColouring V.toSlab c').PositiveAt i j (w.1, 1) →
      c'.PositiveAt i j (w.1, 1) := fun hp =>
    (positiveAt_stack_iff _ _ c').2 (Or.inr ⟨_, hp, q₃⟩)
  by_cases hU' : w.1 ∈ U'
  · have hU : w.1 ∉ U := Set.disjoint_right.1 h.disjoint hU'
    refine ⟨?_, fun _ => ?_, fun h' => absurd hU' h'⟩ <;> by_cases h1 : w.2 = 1
    · rw [m1 h1]
      exact inStack (plane ((Prod.ext rfl h1 : w = (w.1, 1)) ▸ hw))
    · rw [mU hU hU' h1]
      exact (positiveAt_stack_iff _ _ c').2 (Or.inl
        ⟨w, positiveAt_of_twin C' hW' hV' rfl rfl E.twin' hw hU', rfl⟩)
    · have hw1 : w = (w.1, 1) := Prod.ext rfl h1
      rw [m1 h1]
      obtain ⟨-, -, r, -⟩ := (E.symm.upright h.symm hV' hW' hV hW (w := (w.1, 1))).2
        (plane (hw1 ▸ hw)) hU
      rw [q₃] at r
      rw [hw1, q₁]
      exact r
    · rw [mU hU hU' h1]
  · obtain ⟨-, a₁, -, -⟩ := (E.upright h hW hV hW' hV').2 hw hU'
    rcases mout hU' with hm | ⟨hU, hm⟩ <;> rw [hm]
    · exact ⟨inStack (plane a₁), fun h' => absurd h' hU', fun _ => SimpleGraph.Reachable.refl _⟩
    · -- off both discs the circle runs from plane to plane
      obtain ⟨b₀, -, r, -⟩ := (E.symm.upright h.symm hV' hW' hV hW (w := (w.1, 1))).2
        (plane a₁) hU
      obtain ⟨d₀, -, k, -⟩ := (E.symm.upright h.symm hV' hW' hV hW (w := (w.1, 1))).1
        ((positiveAt_top_bottom_iff V'.toSlab V.toSlab _ _ e₄ w.1).2 b₀) hU'
      rw [q₃] at r
      rw [q₁] at k
      exact ⟨(positiveAt_stack_iff _ _ c').2 (Or.inl ⟨_, d₀, q₀⟩), fun h' => absurd h' hU',
        fun _ => k.symm.trans r.symm⟩

/-- The move keeps positive circles positive, and the other one undoes it along them. -/
theorem IsExchanged.back {v : (ℝ × ℝ) × ℝ} (hv : c.PositiveAt i j v) :
    c'.PositiveAt i j (exchangeMove U U' v) ∧
      (c.circleGraph i j).Reachable (exchangeMove U' U (exchangeMove U U' v)) v := by
  obtain ⟨C, C'⟩ := E.contexts h hW hV hW' hV'
  obtain ⟨e₁, e₂, e₃, e₄⟩ := E.ends
  have fix : ∀ (p : ℝ × ℝ) (z : ℝ), z = 0 ∨ z = 1 → exchangeMove U' U (p, z) = (p, z) :=
    fun p z hz => if_pos (hz.imp le_of_eq fun e => e.symm.le)
  rcases (positiveAt_stack_iff _ _ c).1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · refine ⟨(E.move_lower h hW hV hW' hV' hw).1, ?_⟩
    obtain ⟨m0, mU, mout⟩ :=
      exchangeMove_lowerHalf (U := U) (U' := U') (mem_Icc_of_positiveAt hw)
    by_cases hU : w.1 ∈ U
    · by_cases h0 : w.2 = 0
      · rw [m0 h0, fix _ _ (Or.inl rfl), show lowerHalf w = (w.1, 0) by simp [lowerHalf, h0]]
      · rw [mU hU h0]
        exact ((E.symm.move_upper h.symm hV' hW' hV hW
          (positiveAt_of_twin C hW hV rfl rfl E.twin hw hU)).2.1 hU)
    · rw [mout hU, fix _ _ (Or.inl rfl)]
      exact ((E.upright h hW hV hW' hV').1 hw hU).2.2.1.symm
  · refine ⟨(E.move_upper h hW hV hW' hV' hw).1, ?_⟩
    obtain ⟨m1, mU, mout⟩ :=
      exchangeMove_upperHalf (U := U) (U' := U') (mem_Icc_of_positiveAt hw)
    by_cases hU' : w.1 ∈ U'
    · by_cases h1 : w.2 = 1
      · rw [m1 h1, fix _ _ (Or.inr rfl), show upperHalf w = (w.1, 1) by simp [upperHalf, h1]]
      · rw [mU (Set.disjoint_right.1 h.disjoint hU') hU' h1]
        exact ((E.symm.move_lower h.symm hV' hW' hV hW
          (positiveAt_of_twin C' hW' hV' rfl rfl E.twin' hw hU')).2 hU')
    · obtain ⟨a₀, -, r₀, r₁⟩ := (E.upright h hW hV hW' hV').2 hw hU'
      rcases mout hU' with hm | ⟨hU, hm⟩
      · rw [hm, fix _ _ (Or.inr rfl)]
        exact r₁.symm
      · rw [hm, fix _ _ (Or.inl rfl)]
        obtain ⟨-, -, k, -⟩ := (E.upright h hW hV hW' hV' (w := (w.1, 1))).1
          ((positiveAt_top_bottom_iff W.toSlab W'.toSlab _ _ e₃ w.1).2 a₀) hU
        rw [(halves_plane w.1).2.1] at k
        exact k.symm.trans r₀.symm

/-- The move carries positive arcs to circles. -/
theorem IsExchanged.carry (x : c.PositiveSides i j) :
    (c'.circleGraph i j).Reachable
      (exchangeMove U U' (tail (W.toSlab.stack W'.toSlab).vertex x.1))
      (exchangeMove U U' (head (W.toSlab.stack W'.toSlab).vertex x.1)) := by
  obtain ⟨C, C'⟩ := E.contexts h hW hV hW' hV'
  obtain ⟨s, hs, hp⟩ := x
  rcases W.toSlab.stackSide_cases W'.toSlab s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨a, b⟩ := W.toSlab.circleSide_lowerSide W'.toSlab c i j u
    rw [show tail (W.toSlab.stack W'.toSlab).vertex _ = _ from W.toSlab.tail_lowerSide W'.toSlab u,
      show head (W.toSlab.stack W'.toSlab).vertex _ = _ from W.toSlab.head_lowerSide W'.toSlab u]
    obtain ⟨hiff, hup⟩ := head_mem_iff_tail_mem (C.looksAlike hW hV).walls h.strict C.arcs
      (W.toSlab.lowerColouring W'.toSlab c) ⟨u, a.1 hs, b.1 hp⟩
    have ht := E.move_lower h hW hV hW' hV'
      (w := tail W.vertex u) ⟨u, a.1 hs, b.1 hp, Or.inl rfl⟩
    have hh := E.move_lower h hW hV hW' hV'
      (w := head W.vertex u) ⟨u, a.1 hs, b.1 hp, Or.inr rfl⟩
    by_cases hU : (head W.vertex u).1 ∈ U
    · obtain ⟨z, z₁, z₂⟩ := C.exists_innerArc hW hV rfl rfl E.twin ⟨⟨u, a.1 hs, b.1 hp⟩, hU⟩
      have k := reachable_upperHalf _ _ c'
        (((V'.toSlab.upperColouring V.toSlab c').circleGraph_adj z.1.2.1).reachable)
      rw [show tail V.vertex z.1.1 = tail W.vertex u from z₂,
        show head V.vertex z.1.1 = head W.vertex u from z₁] at k
      exact ((ht.2 (hiff.1 hU)).trans k).trans (hh.2 hU).symm
    · rw [(exchangeMove_lowerHalf (U := U) (U' := U') (w := tail W.toSlab.vertex u)
          (W.toSlab.height_mem u.1 u.2)).2.2 fun q => hU (hiff.2 q),
        (exchangeMove_lowerHalf (U := U) (U' := U') (w := head W.toSlab.vertex u)
          (W.toSlab.height_mem u.1 (u.2 + 1))).2.2 hU,
        show (head W.toSlab.vertex u).1 = (tail W.toSlab.vertex u).1 from hup hU]
  · obtain ⟨a, b⟩ := W.toSlab.circleSide_upperSide W'.toSlab c i j u
    rw [show tail (W.toSlab.stack W'.toSlab).vertex _ = _ from W.toSlab.tail_upperSide W'.toSlab u,
      show head (W.toSlab.stack W'.toSlab).vertex _ = _ from W.toSlab.head_upperSide W'.toSlab u]
    obtain ⟨hiff, hup⟩ := head_mem_iff_tail_mem (C'.looksAlike hW' hV').walls h.strict' C'.arcs
      (W.toSlab.upperColouring W'.toSlab c) ⟨u, a.1 hs, b.1 hp⟩
    have ht := E.move_upper h hW hV hW' hV'
      (w := tail W'.vertex u) ⟨u, a.1 hs, b.1 hp, Or.inl rfl⟩
    have hh := E.move_upper h hW hV hW' hV'
      (w := head W'.vertex u) ⟨u, a.1 hs, b.1 hp, Or.inr rfl⟩
    by_cases hU : (head W'.vertex u).1 ∈ U'
    · obtain ⟨z, z₁, z₂⟩ :=
        C'.exists_innerArc hW' hV' rfl rfl E.twin' ⟨⟨u, a.1 hs, b.1 hp⟩, hU⟩
      have k := reachable_lowerHalf _ _ c'
        (((V'.toSlab.lowerColouring V.toSlab c').circleGraph_adj z.1.2.1).reachable)
      rw [show tail V'.vertex z.1.1 = tail W'.vertex u from z₂,
        show head V'.vertex z.1.1 = head W'.vertex u from z₁] at k
      exact ((ht.2.1 (hiff.1 hU)).trans k).trans (hh.2.1 hU).symm
    · have k := hh.2.2 hU
      rw [show (head W'.vertex u).1 = (tail W'.vertex u).1 from hup hU] at k
      exact (ht.2.2 fun q => hU (hiff.2 q)).trans k.symm

/-- **The circles are exchanged.** -/
theorem IsExchanged.isCircleExchange (i j : Fin N) :
    IsCircleExchange c c' i j (exchangeMove U U') (exchangeMove U' U) where
  fixes _ hv := if_pos hv
  fixes' _ hv := if_pos hv
  carry u hu := by
    obtain ⟨hth, hor | hor⟩ := hu
    · have k := E.carry h hW hV hW' hV' (i := j) (j := i)
        ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
      exact circleGraph_swap c' ▸ k
    · exact E.carry h hW hV hW' hV' (i := i) (j := j) ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
  carry' u hu := by
    obtain ⟨hth, hor | hor⟩ := hu
    · have k := E.symm.carry h.symm hV' hW' hV hW (i := j) (j := i)
        ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
      exact circleGraph_swap c ▸ k
    · exact E.symm.carry h.symm hV' hW' hV hW (i := i) (j := j)
        ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
  back _ hv := (E.back h hW hV hW' hV' hv).2
  back' _ hv := (E.symm.back h.symm hV' hW' hV hW hv).2
  positive _ hv := (E.back h hW hV hW' hV' hv).1
  positive' _ hv := (E.symm.back h.symm hV' hW' hV hW hv).1

end FloerLinks.Interchange

end
