/-
The circles of a thin triple near the cross, as one property of marked circles.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.OldThin
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDegrees
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.SmallHeights

/-!
# Thin triples of circles on the torus

Two thin circles cross twice, and a third circle crosses each of them once.  The discs and triangles
on these circles, their classes and the degrees of the crossings are those that the triangle maps of
stabilised triples need.

## Main definitions

* `FurtherProofs.NeckTriangles.MarkedCircles.IsThinTriple`: the circles.

## Main results

* `FurtherProofs.NeckTriangles.MarkedCircles.IsThinTriple.triangles_eq`: the crossings with the
  third circle have one triangle with the upper crossing of the two others.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped ENNReal Real

noncomputable section

namespace FurtherProofs.NeckTriangles.MarkedCircles

/-- The circles are those of a thin triple, near the cross. -/
structure IsThinTriple (T : MarkedCircles) : Prop extends T.IsThin where
  /-- They are the circles of a thin triple. -/
  exists_eq : ∃ (h R : ℝ) (q : Fin 3 → ℂ) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R),
    T = thinCircles h0 h1 hq

namespace IsThinTriple

variable {T : MarkedCircles} (h : T.IsThinTriple)
include h

/-- The circles are near the cross. -/
theorem range_circle_subset (i : Fin 3) : range (T.circle i) ⊆ crossNbhd 1 :=
  (subset_iUnion _ i).trans (h.iUnion_subset.trans (crossNbhd_mono (by norm_num)))

/-- Their discs are simple. -/
theorem hasSimpleDiscs : T.HasSimpleDiscs := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact hasSimpleDiscs_thinCircles h0 h1 hq

/-- Their triangles are regular. -/
theorem hasRegularTriangles [Fact (1 ≤ (3 : ℝ≥0∞))] : T.HasRegularTriangles 3 := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact hasRegularTriangles_thinCircles h0 h1 hq (by norm_num) ENNReal.ofNat_ne_top

/-- They are near the cross. -/
theorem hasNearTriangles : T.HasNearTriangles := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact hasNearTriangles_thinCircles h0 h1 hq

/-- The classes of triangles of the models. -/
theorem hasOldTriangles : T.HasOldTriangles fun K => K + 1 := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact hasOldTriangles_thinCircles h0 h1 hq

/-- The classes of discs of the models. -/
theorem hasOldDiscs : T.HasOldDiscs fun K => K + 1 := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact hasOldDiscs_thinCircles h0 h1 hq

/-- The indices of discs. -/
theorem neg_one_le_discIndex (i j : Fin 3) (p q : AngleTorus) : -1 ≤ T.discIndex i j p q := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact neg_one_le_discIndex_thinCircles h0 h1 hq i j p _

/-- The index of a constant disc. -/
theorem discIndex_self (i j : Fin 3) (p : AngleTorus) : T.discIndex i j p p = 0 := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  simp only [thinCircles]
  split_ifs <;> simp

/-- The upper crossing of the two thin circles. -/
theorem crossing_mem :
    AngleTorus.proj (-(π / 2 : ℝ)) ∈ range (T.circle 0) ∩ range (T.circle 1) := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  have hc : thinHeight (-(π / 2)) = 0 :=
    thinHeight_eq_zero_iff.2 (by rw [Real.cos_neg, Real.cos_pi_div_two])
  refine ⟨⟨Circle.exp (-(π / 2)), Prod.ext ?_ ?_⟩, ⟨Circle.exp (-(π / 2)), ?_⟩⟩
  · show Circle.exp (-(π / 2)) = Circle.exp _
    simp
  · show (1 : Circle) = Circle.exp _
    simp
  · refine (thinLower_exp a _).trans (congrArg _ ?_)
    rw [hc]
    simp

/-- The third circle crosses the others once. -/
theorem crossing_eq {i : Fin 3} (hi : i ≠ 2) {q r : AngleTorus}
    (hq : q ∈ range (T.circle i) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle i) ∩ range (T.circle 2)) : q = r := by
  obtain ⟨a, R, q', h0, h1, hq', rfl⟩ := h.exists_eq
  have hh : |a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ((thinTriple_crossings h0.ne' hh).2.2 hq.1 hq.2).trans
      ((thinTriple_crossings h0.ne' hh).2.2 hr.1 hr.2).symm
  · exact ((thinTriple_crossings h0.ne' hh).2.1 hq.1 hq.2).trans
      ((thinTriple_crossings h0.ne' hh).2.1 hr.1 hr.2).symm

/-- The third circle has a crossing with each of the others. -/
theorem exists_crossing {i : Fin 3} (hi : i ≠ 2) : ∃ q ∈ range (T.circle i) ∩ range (T.circle 2),
    ∀ r ∈ range (T.circle i) ∩ range (T.circle 2), r = q := by
  suffices hne : (range (T.circle i) ∩ range (T.circle 2)).Nonempty from
    ⟨hne.some, hne.some_mem, fun r hr => h.crossing_eq hi hr hne.some_mem⟩
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ⟨_, ⟨1, rfl⟩, 1, rfl⟩
  · exact ⟨_, ⟨1, rfl⟩, _, rfl⟩

/-- **The crossings with the third circle** have one triangle with the upper crossing of the two
others, and its index is zero. -/
theorem triangles_eq {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)) :
    (T.triangles (AngleTorus.proj (-(π / 2 : ℝ))) q r).ncard = 1 ∧
      T.triangleIndex (AngleTorus.proj (-(π / 2 : ℝ))) q r = 0 := by
  obtain ⟨a, R, q', h0, h1, hq', rfl⟩ := h.exists_eq
  have hh : |a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [(thinTriple_crossings h0.ne' hh).2.1 hq.1 hq.2,
    (thinTriple_crossings h0.ne' hh).2.2 hr.1 hr.2]
  exact ncard_triangles_thinCircles h0 h1 hq'

/-- **The lower crossing of the two thin circles** has no triangles. -/
theorem triangles_eq_empty {p : AngleTorus} (hp : p ∈ range (T.circle 0) ∩ range (T.circle 1))
    (hne : p ≠ AngleTorus.proj (-(π / 2 : ℝ))) (q r : AngleTorus) : T.triangles p q r = ∅ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine not_nonempty_iff_eq_empty.1 fun hT => ?_
  have hi := h.hasRegularTriangles.index_eq_zero p q r hT
  obtain ⟨a, R, q', h0, h1, hq', rfl⟩ := h.exists_eq
  have hh : |a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  simp [thinCircles, ((thinTriple_crossings h0.ne' hh).1 hp.1 hp.2).resolve_left hne] at hi

/-- The crossings of two of the circles have degrees. -/
theorem exists_isCrossingDegree_of_lt {i j : Fin 3} (hij : i < j) :
    ∃ τ, T.IsCrossingDegree i j τ := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact ⟨_, isCrossingDegree_thinCircles h0 h1 hq hij⟩

/-- The degrees of the two crossings of the thin circles. -/
theorem exists_isCrossingDegree : ∃ τ, T.IsCrossingDegree 0 1 τ ∧
    ∀ q ∈ range (T.circle 0) ∩ range (T.circle 1), q ≠ AngleTorus.proj (-(π / 2 : ℝ)) →
      τ q = τ (AngleTorus.proj (-(π / 2 : ℝ))) - 1 ∧
        ∀ r ∈ range (T.circle 0) ∩ range (T.circle 1),
          r = AngleTorus.proj (-(π / 2 : ℝ)) ∨ r = q := by
  obtain ⟨a, R, q', h0, h1, hq', rfl⟩ := h.exists_eq
  have hh : |a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨_, isCrossingDegree_thinCircles h0 h1 hq' (by decide), fun q hq hne => ?_⟩
  obtain rfl := ((thinTriple_crossings h0.ne' hh).1 hq.1 hq.2).resolve_left hne
  refine ⟨?_, fun r hr => (thinTriple_crossings h0.ne' hh).1 hr.1 hr.2⟩
  rw [thinDegree, thinDegree, if_pos ⟨rfl, rfl, rfl⟩, if_neg fun h' => hne h'.2.2.symm]
  norm_num

end IsThinTriple

end FurtherProofs.NeckTriangles.MarkedCircles

end
