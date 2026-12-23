import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Split

/-!
# Arrangements without circles

Every circle of an arrangement of framed circles, arcs and squares can be cut into an arc that goes
on as itself.  This does not change the picture.

## Main definitions and results

* `Published2.Links.RibbonLevel.cutCircles`: the arrangement with all circles cut.
* `Published2.Links.RibbonLevel.isJoinable_cutCircles`,
  `Published2.Links.RibbonLevel.picture_cutCircles`: it is joinable and has the same picture.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonLevel

open Canon (TangleEnd)
open Canon.Skein (RibbonArrangement HasEndAs IsRegularBand framedPoints_univ)

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An arrangement with every circle cut into an arc. -/
def cutCircles (A : RibbonArrangement κ Coupon I M) : RibbonArrangement κ Coupon I M where
  Loop := Empty
  Arc := A.Loop ⊕ A.Arc
  Square := A.Square
  finite_loop := inferInstance
  finite_arc := inferInstance
  finite_square := inferInstance
  loop := Empty.elim
  arc := Sum.elim A.loop A.arc
  square := A.square
  loopColour := Empty.elim
  arcColour := Sum.elim A.loopColour A.arcColour
  label := A.label

variable [IsManifold I ∞ M] {A : RibbonArrangement κ Coupon I M}

/-- A circle that is cut goes on as itself. -/
theorem isJunction_cutCircles_inl (hA : A.IsJoinable) (i : A.Loop) :
    (cutCircles A).IsJunction (.inl i) (.inl i) := by
  refine ⟨A.loop i, fun x => x - 1, id, rfl,
    Eventually.of_forall fun u => contMDiffOn_univ.1 (hA.loop_regular i).smooth u,
    contDiff_id.sub contDiff_const, fun x => by simp, sub_self 1, contDiff_id, fun x => by simp,
    rfl, Eventually.of_forall fun x => ?_, .rfl⟩
  exact ((hA.loop_periodic i).sub_eq x).symm

/-- Arcs go on as each other as before. -/
theorem isJunction_cutCircles_inr {k l : A.Arc} (h : A.IsJunction k l) :
    (cutCircles A).IsJunction (.inr k) (.inr l) :=
  h.of_hasEndAs (.refl _ _) (.refl _ _) rfl rfl

omit [IsManifold I ∞ M] in
/-- Ends at places stay there. -/
theorem isAttached_cutCircles {k : A.Arc} {b : Fin 2} (h : A.IsAttached (k, b)) :
    (cutCircles A).IsAttached (.inr k, b) :=
  h

/-- **A joinable arrangement stays joinable** when its circles are cut. -/
theorem isJoinable_cutCircles (hA : A.IsJoinable) : (cutCircles A).IsJoinable where
  loop_regular i := i.elim
  loop_periodic i := i.elim
  loop_injective i := i.elim
  arc_regular k := by
    rcases k with i | k
    · exact (hA.loop_regular i).mono (subset_univ _) (uniqueDiffOn_Icc zero_lt_one)
    · exact hA.arc_regular k
  arc_meet k l s hs t ht h := by
    rcases k with i | k <;> rcases l with j | l
    · obtain ⟨rfl, m, hm⟩ := hA.loop_injective i j s t h
      have h1 : (m : ℝ) ≤ 1 := by linarith [hs.1, ht.2]
      have h2 : (-1 : ℝ) ≤ m := by linarith [hs.2, ht.1]
      have h1' : m ≤ 1 := by exact_mod_cast h1
      have h2' : -1 ≤ m := by exact_mod_cast h2
      have hj := isJunction_cutCircles_inl hA i
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by omega
      · exact .inl ⟨rfl, by simpa using hm.symm⟩
      · exact .inr (.inr ⟨by push_cast at hm; linarith [hs.1, ht.2],
          by push_cast at hm; linarith [hs.1, ht.2], hj⟩)
      · exact .inr (.inl ⟨by push_cast at hm; linarith [hs.2, ht.1],
          by push_cast at hm; linarith [hs.2, ht.1], hj⟩)
    · exact absurd h (hA.loop_ne_arc i l s t ht)
    · exact absurd h.symm (hA.loop_ne_arc j k t s hs)
    · rcases hA.arc_meet k l s hs t ht h with h | h | h
      exacts [.inl ⟨congrArg Sum.inr h.1, h.2⟩,
        .inr (.inl ⟨h.1, h.2.1, isJunction_cutCircles_inr h.2.2⟩),
        .inr (.inr ⟨h.1, h.2.1, isJunction_cutCircles_inr h.2.2⟩)]
  loop_ne_arc i := i.elim
  smooth_square := hA.smooth_square
  immersed_square := hA.immersed_square
  injOn_square := hA.injOn_square
  loop_notMem_square i := i.elim
  arc_notMem_square k t ht c := by
    rcases k with i | k
    · exact hA.loop_notMem_square i t c
    · exact hA.arc_notMem_square k t ht c
  end_notMem_square := fun ⟨k, b⟩ hq c => by
    rcases k with i | k
    · exact hA.loop_notMem_square i _ c
    · exact hA.end_notMem_square (k, b) hq c
  port_used x := by
    obtain ⟨⟨k, b⟩, hq⟩ := hA.port_used x
    exact ⟨(.inr k, b), hq⟩
  attached k b c p h := by
    rcases k with i | k
    · exact absurd ⟨_, (A.label c).portPoint_mem p, h.symm⟩ (hA.loop_notMem_square i _ c)
    · exact hA.attached k b c p h

/-- Ends that are at junctions stay there. -/
theorem isPairedIn_cutCircles (hA : A.IsJoinable) {S : Set M} (h : A.IsPairedIn S) :
    (cutCircles A).IsPairedIn S := by
  rintro (i | k)
  · exact ⟨fun _ _ => ⟨_, isJunction_cutCircles_inl hA i⟩,
      fun _ _ => ⟨_, isJunction_cutCircles_inl hA i⟩⟩
  · exact ⟨fun hn hm => ((h k).1 hn hm).elim fun l hl => ⟨_, isJunction_cutCircles_inr hl⟩,
      fun hn hm => ((h k).2 hn hm).elim fun l hl => ⟨_, isJunction_cutCircles_inr hl⟩⟩

/-- **The picture stays the same** when the circles of an arrangement are cut. -/
theorem picture_cutCircles (hA : A.IsJoinable) : (cutCircles A).picture = A.picture := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact i.elim
    · rcases i with i | k
      · exact .inl (mem_iUnion.2
          ⟨i, (framedPoints_univ (hA.loop_regular i) (hA.loop_periodic i)).symm ▸ hi⟩)
      · exact .inr (mem_iUnion.2 ⟨k, hi⟩)
  · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact .inr (mem_iUnion.2 ⟨.inl i,
        framedPoints_univ (c := A.loopColour i) (hA.loop_regular i) (hA.loop_periodic i) ▸ hi⟩)
    · exact .inr (mem_iUnion.2 ⟨.inr i, hi⟩)

end Published2.Links.RibbonLevel

end
