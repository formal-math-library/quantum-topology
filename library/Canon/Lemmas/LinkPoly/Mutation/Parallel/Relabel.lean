/-
Relabelled marked codes have one value.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Value

/-!
# Relabelled marked codes

A bijection of the crossings that keeps the darts' places, the arcs, the over strands, the
directions, the marks and the sides relabels a marked code; a relabelling of the inside changes
no value.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.Relabels`: relabellings that keep the places of the darts.

## Main statements

* `LinkPoly.Mutation.MarkedCode.Relabels.value_eq`: relabelled insides have one value.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T T' U : MarkedCode N}

/-- A bijection of the crossings of `T` and `T'` that keeps arcs, over strands, directions, marks
and sides, the darts keeping their places. -/
structure Relabels (T T' : MarkedCode N) (e : T.code.Crossing ≃ T'.code.Crossing) : Prop where
  /-- The circles without crossings are as many. -/
  loops : T.code.loops = T'.code.loops
  /-- Arcs go to arcs. -/
  edge : ∀ d, T'.code.edge (Prod.map e id d) = Prod.map e id (T.code.edge d)
  /-- Over strands go to over strands. -/
  isOver : ∀ d, T'.code.isOver (Prod.map e id d) = T.code.isOver d
  /-- Directions go to directions. -/
  out : ∀ d, T'.ori.out (Prod.map e id d) = T.ori.out d
  /-- Marks go to marks. -/
  mark : ∀ p, e (T.mark p) = T'.mark p
  /-- The sides are kept. -/
  inner : ∀ c, T'.inner (e c) = T.inner c

namespace Relabels

variable {e : T.code.Crossing ≃ T'.code.Crossing} (he : Relabels T T' e)

include he

/-- Marked crossings go to marked crossings. -/
theorem isMarked_iff (c : T.code.Crossing) : T'.IsMarked (e c) ↔ T.IsMarked c :=
  exists_congr fun p => by rw [← he.mark, e.apply_eq_iff_eq]

/-- The sides of the crossings are kept. -/
theorem onSide_iff (b : Bool) (c : T.code.Crossing) : T'.OnSide b (e c) ↔ T.OnSide b c := by
  rw [OnSide, OnSide, he.isMarked_iff, he.inner]

/-- The regions are kept. -/
theorem region (d : T.code.Dart) : T'.region (Prod.map e id d) = T.region d := by
  obtain ⟨c, i⟩ := d
  by_cases hc : T.IsMarked c
  · obtain ⟨p, rfl⟩ := hc
    rw [Prod.map_apply, he.mark, T'.region_mark, T.region_mark]
    rfl
  · rw [T.region_of_not_isMarked (d := (c, i)) hc, T'.region_of_not_isMarked
      (d := Prod.map e id (c, i)) (fun h => hc ((he.isMarked_iff c).1 h))]
    exact congrArg some (he.inner c)

/-- The directions at the marks are kept. -/
theorem dir (p : ZMod N) : T'.dir p = T.dir p := by
  show T'.ori.out (T'.mark p, 0) = T.ori.out (T.mark p, 0)
  rw [← he.out (T.mark p, 0), ← he.mark]
  rfl

/-- Relabelled insides match the same outsides. -/
theorem matches_iff : T'.Matches U ↔ T.Matches U :=
  forall_congr' fun p => by rw [he.dir]

/-- The inverse relabelling. -/
theorem symm : Relabels T' T e.symm where
  loops := he.loops.symm
  edge d := by
    have hd : ∀ x : T'.code.Dart, Prod.map e id (Prod.map e.symm id x) = x := fun x =>
      Prod.ext (e.apply_symm_apply _) rfl
    have := congrArg (Prod.map e.symm id) (he.edge (Prod.map e.symm id d))
    rw [hd] at this
    rw [this]
    exact Prod.ext (e.symm_apply_apply _).symm rfl
  isOver d := by
    rw [← he.isOver]
    exact congrArg T'.code.isOver (Prod.ext (e.apply_symm_apply _) rfl)
  out d := by
    rw [← he.out]
    exact congrArg T'.ori.out (Prod.ext (e.apply_symm_apply _) rfl)
  mark p := by rw [← he.mark, e.symm_apply_apply]
  inner c := by rw [← he.inner (e.symm c), e.apply_symm_apply]

/-- The crossings inside, relabelled, and the others. -/
def glueCrossing : GlueCrossing T U ≃ GlueCrossing T' U :=
  Equiv.sumCongr (e.subtypeEquiv fun c => (he.onSide_iff true c).symm) (Equiv.refl _)

/-- Gluing commutes with relabelling. -/
theorem isoCarrying_glue (h : T.Matches U) :
    PD.IsoCarrying (T.glue U h).code (T'.glue U (he.matches_iff.2 h)).code
      (T.glue U h).ori.out (T'.glue U (he.matches_iff.2 h)).ori.out := by
  let φ : GlueDart T U → GlueDart T' U :=
    Sum.map (fun d => ⟨Prod.map e id d.1, by rw [he.region]; exact d.2⟩) id
  have hE : ∀ d, glueEquiv T' U (relabel he.glueCrossing d.1, d.2) = φ (glueEquiv T U d) :=
    glueEquiv_relabel (T := T') (U := U) (T' := T) (U' := U) fun y i => by
      rcases y with x | p | x
      · rfl
      · by_cases hi : i = 2
        · subst hi
          simp [glueCrossing, φ, glueSplit]
        · simp [glueCrossing, φ, glueSplit, hi, Prod.map, he.mark]
      · rfl
  let E : Fin (Fintype.card (GlueCrossing T U)) ≃ Fin (Fintype.card (GlueCrossing T' U)) :=
    (glueNumber T U).trans (he.glueCrossing.trans (glueNumber T' U).symm)
  have hE' : ∀ y i, glueEquiv T' U (E y, i) = φ (glueEquiv T U (y, i)) := fun y i => hE (y, i)
  refine ⟨congrArg (· + U.code.loops) he.loops, E, fun _ => 0, fun y i => ?_, fun y i => ?_,
    fun y i => ?_⟩ <;> simp only [add_zero]
  · refine (glueEquiv T' U).injective ((glueEquiv_glueEdge _).trans ?_)
    refine ((congrArg (glueArc T' U) (hE' y i)).trans ?_).trans (hE' _ _).symm
    refine Eq.trans ?_ (congrArg φ (glueEquiv_glueEdge (y, i))).symm
    rcases glueEquiv T U (y, i) with d | d
    · exact congrArg Sum.inl (Subtype.ext (he.edge d.1))
    · rfl
  · show glueOver T' U (glueEquiv T' U (E y, i)) = glueOver T U (glueEquiv T U (y, i))
    refine (congrArg (glueOver T' U) (hE' y i)).trans ?_
    rcases glueEquiv T U (y, i) with d | d
    · exact he.isOver d.1
    · rfl
  · show glueOut T' U (glueEquiv T' U (E y, i)) = glueOut T U (glueEquiv T U (y, i))
    refine (congrArg (glueOut T' U) (hE' y i)).trans ?_
    rcases glueEquiv T U (y, i) with d | d
    · exact he.out d.1
    · rfl

/-- **Relabelled insides have one value.** -/
theorem value_eq {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}
    (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (U : MarkedCode N) :
    value a z δ T U = value a z δ T' U := by
  by_cases h : T.Matches U
  · rw [MarkedCode.value_eq h, MarkedCode.value_eq (he.matches_iff.2 h)]
    exact homflyValue_congr hδ (he.isoCarrying_glue h)
  · have h' : ¬ T'.Matches U := fun h' => h (he.matches_iff.1 h')
    have h0 : ∀ X : MarkedCode N, ¬ X.Matches U → value a z δ X U = 0 := fun X hX => dif_neg hX
    rw [h0 T h, h0 T' h']

end Relabels

end MarkedCode

end Mutation

end LinkPoly
