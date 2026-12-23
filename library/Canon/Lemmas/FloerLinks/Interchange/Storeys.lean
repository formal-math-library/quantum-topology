/-
Positive circles in one storey and in a stack of two.
-/
import Canon.Lemmas.FloerLinks.Locality.Circles
import Canon.Lemmas.FloerLinks.Interchange.CircleMaps

/-!
# Positive circles in a storey

Off its disc a realised piece has upright positive circles only, which join the two planes.  The
points of the planes on positive circles depend on the coloured webs alone, so in a stack a
circle that leaves one storey at the middle level goes on in the other.

## Main results

* `FloerLinks.Interchange.exists_upright`: upright paths off the disc.
* `FloerLinks.Interchange.positiveAt_bottom_iff`, `FloerLinks.Interchange.positiveAt_top_iff`,
  `FloerLinks.Interchange.positiveAt_top_bottom_iff`: points of the planes.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set
open FloerLinks.OneLine FloerLinks.Locality

namespace FloerLinks.Interchange

set_option maxSynthPendingDepth 3

variable {N : ℕ} {A B A' B' : PlaneWeb} {i j : Fin N}

/-- A point on a positive circle is one where a positive arc starts or ends. -/
theorem positiveAt_iff {F : Foam ((ℝ × ℝ) × ℝ)} (x : Colouring N F) (p : ℝ × ℝ) (z : ℝ) :
    x.PositiveAt i j (p, z) ↔ p ∈ x.startsAt i j z ∨ p ∈ x.endsAt i j z := by
  constructor
  · rintro ⟨s, hs, hp, e | e⟩
    exacts [Or.inr ⟨⟨s, hs, hp⟩, e⟩, Or.inl ⟨⟨s, hs, hp⟩, e⟩]
  · rintro (⟨a, e⟩ | ⟨a, e⟩)
    exacts [⟨a.1, a.2.1, a.2.2, Or.inr e⟩, ⟨a.1, a.2.1, a.2.2, Or.inl e⟩]

/-- The circle graph of two pigments does not depend on their order. -/
theorem circleGraph_swap {α : Type} [DecidableEq α] {F : Foam α} (x : Colouring N F) :
    x.circleGraph j i = x.circleGraph i j := by
  unfold Colouring.circleGraph Colouring.IsCircleSide
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, or_comm]

/-- The points of the lower plane on positive circles depend on the coloured web alone. -/
theorem positiveAt_bottom_iff (F : SlabFoam A B) (F' : SlabFoam A B') (x : Colouring N F.toFoam)
    (x' : Colouring N F'.toFoam) (h : F.bottomPigments x = F'.bottomPigments x') (p : ℝ × ℝ) :
    x.PositiveAt i j (p, 0) ↔ x'.PositiveAt i j (p, 0) := by
  rw [positiveAt_iff, positiveAt_iff, (F.startsAt_endsAt_bottom x).1,
    (F.startsAt_endsAt_bottom x).2, (F'.startsAt_endsAt_bottom x').1,
    (F'.startsAt_endsAt_bottom x').2, h]

/-- The points of the upper plane on positive circles depend on the coloured web alone. -/
theorem positiveAt_top_iff (F : SlabFoam B A) (F' : SlabFoam B' A) (x : Colouring N F.toFoam)
    (x' : Colouring N F'.toFoam) (h : F.topPigments x = F'.topPigments x') (p : ℝ × ℝ) :
    x.PositiveAt i j (p, 1) ↔ x'.PositiveAt i j (p, 1) := by
  rw [positiveAt_iff, positiveAt_iff, (F.endsAt_startsAt_top x).1, (F.endsAt_startsAt_top x).2,
    (F'.endsAt_startsAt_top x').1, (F'.endsAt_startsAt_top x').2, h]

/-- The points of a common web on positive circles are the same below and above it. -/
theorem positiveAt_top_bottom_iff (F : SlabFoam B A) (G : SlabFoam A B') (x : Colouring N F.toFoam)
    (x' : Colouring N G.toFoam) (h : F.topPigments x = G.bottomPigments x') (p : ℝ × ℝ) :
    x.PositiveAt i j (p, 1) ↔ x'.PositiveAt i j (p, 0) := by
  rw [positiveAt_iff, positiveAt_iff, (F.endsAt_startsAt_top x).1, (F.endsAt_startsAt_top x).2,
    (G.startsAt_endsAt_bottom x').1, (G.startsAt_endsAt_bottom x').2, h, or_comm]

section Storey

variable {D : Set (ℝ × ℝ)} {X : FoamBetween A B} {x : Colouring N X.toFoam}

/-- **Off the disc** a positive circle runs upright between the two planes. -/
theorem exists_upright (hX : HasWalls D X) (hD : StrictConvex ℝ D) (hA : IsArcEnd D A)
    (ho : x.IsOpenArcs i j) {w : (ℝ × ℝ) × ℝ} (hw : x.PositiveAt i j w) (hwD : w.1 ∉ D) :
    x.PositiveAt i j (w.1, 0) ∧ x.PositiveAt i j (w.1, 1) ∧
      (x.circleGraph i j).Reachable w (w.1, 0) ∧ (x.circleGraph i j).Reachable w (w.1, 1) := by
  obtain ⟨s, hs, hp, hsw⟩ := hw
  obtain ⟨hiff, heq⟩ := head_mem_iff_tail_mem hX hD hA x ⟨s, hs, hp⟩
  have hoff : (head X.vertex s).1 ∉ D := by
    rcases hsw with e | e
    · exact fun h => hwD (e ▸ hiff.1 h)
    · exact fun h => hwD (e ▸ h)
  have hfst : (head X.vertex s).1 = w.1 := by
    rcases hsw with e | e
    exacts [(heq hoff).trans (congrArg Prod.fst e), congrArg Prod.fst e]
  have adj := (x.circleGraph_adj hs).reachable
  have join : ∀ {a b}, Relation.EqvGen (OuterStep D x i j) a b →
      (x.circleGraph i j).Reachable a b := fun {a b} hab => by
    induction hab with
    | rel a b h =>
      obtain ⟨e, e₁, e₂⟩ := h
      have k := (x.circleGraph_adj e.1.2.1).reachable
      exact e₁ ▸ e₂ ▸ k.symm
    | refl a => exact SimpleGraph.Reachable.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hws : (x.circleGraph i j).Reachable w (head X.vertex s) := by
    rcases hsw with e | e
    exacts [e ▸ adj, e ▸ SimpleGraph.Reachable.refl _]
  obtain ⟨p, z₀, z₁, -, hz, hst, hen, hhead, r₁, r₂⟩ := exists_path hX hD hA x ho
    ⟨⟨s, hs, hp⟩, hoff⟩
  obtain rfl : p = w.1 := hhead.symm.trans hfst
  have a₀ := (positiveAt_iff x w.1 z₀).2 (Or.inl hst)
  have a₁ := (positiveAt_iff x w.1 z₁).2 (Or.inr hen)
  have k₀ := hws.trans (join r₁)
  have k₁ := k₀.trans (join r₂)
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨a₀, a₁, k₀, k₁⟩, ⟨a₁, a₀, k₁, k₀⟩]

/-- Over the disc a positive circle passes through a point in every context. -/
theorem positiveAt_of_twin {X' : FoamBetween A' B'} {x' : Colouring N X'.toFoam}
    {α : Fin A.numEdges → Finset (Fin N)} {β : Fin B.numEdges → Finset (Fin N)}
    {α' : Fin A'.numEdges → Finset (Fin N)} {β' : Fin B'.numEdges → Finset (Fin N)}
    (C : IsContext D α β α' β') {T : LocalTerm N} (hX : T.IsRealizedBy D X)
    (hX' : T.IsRealizedBy D X') (hb : X.bottomPigments x = α) (hb' : X'.bottomPigments x' = α')
    (htw : IsTwinColouring D x x') {w : (ℝ × ℝ) × ℝ} (hw : x.PositiveAt i j w) (hwD : w.1 ∈ D) :
    x'.PositiveAt i j w := by
  obtain ⟨s, hs, hp, hsw⟩ := hw
  have L := C.looksAlike hX hX'
  have hin : (head X.vertex s).1 ∈ D := by
    rcases hsw with e | e
    · exact (head_mem_iff_tail_mem L.walls L.strict L.arcs x ⟨s, hs, hp⟩).1.2 (e.symm ▸ hwD)
    · exact e.symm ▸ hwD
  obtain ⟨a, e₁, e₂⟩ := C.exists_innerArc hX hX' hb hb' htw ⟨⟨s, hs, hp⟩, hin⟩
  exact ⟨a.1.1, a.1.2.1, a.1.2.2, hsw.imp e₂.trans e₁.trans⟩

end Storey

section Stack

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂)
  (c : Colouring N (F.stack G).toFoam)

/-- Circles of the lower storey are circles of the stack. -/
theorem reachable_lowerHalf {v w : (ℝ × ℝ) × ℝ}
    (hr : ((F.lowerColouring G c).circleGraph i j).Reachable v w) :
    (c.circleGraph i j).Reachable (lowerHalf v) (lowerHalf w) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail v w _ hadj ih =>
    obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
    have k := (c.circleGraph_adj ((F.circleSide_lowerSide G c i j u).1.2 hu)).reachable
    simp only [show tail (F.stack G).vertex (F.lowerSide G u) = _ from F.tail_lowerSide G u,
      show head (F.stack G).vertex (F.lowerSide G u) = _ from F.head_lowerSide G u] at k
    refine ih.trans ?_
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [k, k.symm]

/-- Circles of the upper storey are circles of the stack. -/
theorem reachable_upperHalf {v w : (ℝ × ℝ) × ℝ}
    (hr : ((F.upperColouring G c).circleGraph i j).Reachable v w) :
    (c.circleGraph i j).Reachable (upperHalf v) (upperHalf w) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail v w _ hadj ih =>
    obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
    have k := (c.circleGraph_adj ((F.circleSide_upperSide G c i j u).1.2 hu)).reachable
    simp only [show tail (F.stack G).vertex (F.upperSide G u) = _ from F.tail_upperSide G u,
      show head (F.stack G).vertex (F.upperSide G u) = _ from F.head_upperSide G u] at k
    refine ih.trans ?_
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [k, k.symm]

/-- The points on positive circles of a stack are those of the two storeys. -/
theorem positiveAt_stack_iff {v : (ℝ × ℝ) × ℝ} :
    c.PositiveAt i j v ↔
      (∃ w, (F.lowerColouring G c).PositiveAt i j w ∧ lowerHalf w = v) ∨
        ∃ w, (F.upperColouring G c).PositiveAt i j w ∧ upperHalf w = v := by
  constructor
  · rintro ⟨s, hs, hp, hsv⟩
    rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨a, b⟩ := F.circleSide_lowerSide G c i j u
      rcases hsv with e | e
      · exact Or.inl ⟨_, ⟨u, a.1 hs, b.1 hp, Or.inl rfl⟩, (F.tail_lowerSide G u).symm.trans e⟩
      · exact Or.inl ⟨_, ⟨u, a.1 hs, b.1 hp, Or.inr rfl⟩, (F.head_lowerSide G u).symm.trans e⟩
    · obtain ⟨a, b⟩ := F.circleSide_upperSide G c i j u
      rcases hsv with e | e
      · exact Or.inr ⟨_, ⟨u, a.1 hs, b.1 hp, Or.inl rfl⟩, (F.tail_upperSide G u).symm.trans e⟩
      · exact Or.inr ⟨_, ⟨u, a.1 hs, b.1 hp, Or.inr rfl⟩, (F.head_upperSide G u).symm.trans e⟩
  · rintro (⟨w, ⟨u, hu, hp, hw⟩, rfl⟩ | ⟨w, ⟨u, hu, hp, hw⟩, rfl⟩)
    · obtain ⟨a, b⟩ := F.circleSide_lowerSide G c i j u
      exact ⟨_, a.2 hu, b.2 hp, hw.imp (fun e => (F.tail_lowerSide G u).trans (congrArg _ e))
        fun e => (F.head_lowerSide G u).trans (congrArg _ e)⟩
    · obtain ⟨a, b⟩ := F.circleSide_upperSide G c i j u
      exact ⟨_, a.2 hu, b.2 hp, hw.imp (fun e => (F.tail_upperSide G u).trans (congrArg _ e))
        fun e => (F.head_upperSide G u).trans (congrArg _ e)⟩

end Stack

end FloerLinks.Interchange
