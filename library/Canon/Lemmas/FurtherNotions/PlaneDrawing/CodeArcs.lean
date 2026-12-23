import Canon.Lemmas.Diagram.Realization.FromDrawing
import Canon.Lemmas.FurtherNotions.PlaneDrawing.ArcContraction
import Mathlib.Data.List.GetD

/-!
# The arcs of a drawn code

A drawing of a code by straight segments (`Diagram.PD.IsDrawing`) is a system of arcs in the
plane: its curves are the half diagonals, which lead from a crossing to its four ends, and the
segments of the paths, where each path is used in one of its two directions.

## Main results

* `FurtherNotions.codeCurve`: the curves.
* `FurtherNotions.isArcSystem_codeCurve`: they are a system of arcs.
-/

open Set Diagram Diagram.PD

noncomputable section

namespace FurtherNotions

/-- A point of the real plane as a complex number. -/
def planePoint (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

/-- Different points of the plane are different complex numbers. -/
theorem planePoint_injective : Function.Injective planePoint := fun p q h => by
  rw [planePoint, planePoint, Complex.mk.injEq] at h
  exact Prod.ext h.1 h.2

/-- A segment is run through continuously. -/
theorem continuous_planePoint_segPoint (p q : ℝ × ℝ) :
    Continuous fun t => planePoint (segPoint p q t) := by
  have h1 : Continuous fun t : ℝ => (segPoint p q t).1 := by
    unfold segPoint
    fun_prop
  have h2 : Continuous fun t : ℝ => (segPoint p q t).2 := by
    unfold segPoint
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

variable {P : PD} {path : P.Dart → List (ℝ × ℝ)}

variable (path) in
/-- The curves of a drawing: for a dart `d` the half diagonal from the crossing of `d` to the end
of `d`, and for a dart `d` and a number `r` the segment number `r` of the path of `d`. -/
def codeCurve : P.Dart ⊕ P.Dart × ℕ → ℝ → ℂ
  | .inl d, t => planePoint (segPoint (path d).headI (path (P.opp d)).headI ((1 - t) / 2))
  | .inr (d, r), t => planePoint (segPoint ((path d).getD r 0) ((path d).getD (r + 1) 0) t)

variable (path) in
/-- The curves of a drawing in which only the paths of the darts of `T` are used. -/
def codeCurves (T : Set P.Dart) : Set (P.Dart ⊕ P.Dart × ℕ) :=
  range Sum.inl ∪ Sum.inr '' {x | x.1 ∈ T ∧ x.2 + 1 < (path x.1).length}

/-- The positions on a half diagonal. -/
theorem half_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **A drawing of a code is a system of arcs.** -/
theorem isArcSystem_codeCurve (h : P.IsDrawing path) {T : Set P.Dart}
    (hT : ∀ d ∈ T, P.edge d ∉ T) : IsArcSystem (codeCurves path T) (codeCurve path) where
  continuousOn := by
    rintro (d | ⟨d, r⟩) -
    · exact ((continuous_planePoint_segPoint _ _).comp (by fun_prop)).continuousOn
    · exact (continuous_planePoint_segPoint _ _).continuousOn
  inj := by
    have hmem : ∀ {x}, Sum.inr x ∈ codeCurves path T →
        x.1 ∈ T ∧ x.2 + 1 < (path x.1).length := by
      rintro x (⟨y, hy⟩ | ⟨y, hy, hyx⟩)
      · simp at hy
      · rw [← Sum.inr.inj hyx]
        exact hy
    rintro (d | ⟨d, r⟩) hi (e | ⟨e, r'⟩) hj s hs t ht hst
    · -- two half diagonals
      have heq := planePoint_injective hst
      have hs' : (1 - s) / 2 ∈ Icc (0 : ℝ) 1 := half_mem (Ioo_subset_Icc_self hs)
      have hend : ¬((1 - s) / 2 = 0 ∨ (1 - s) / 2 = 1) := by
        rintro (h0 | h0)
        · linarith [hs.2]
        · linarith [hs.1]
      have hc : e.1 = d.1 := by
        rcases h.diag_diag d e _ _ hs' (half_mem ht) heq with h1 | h1
        · exact h1
        · exact absurd h1.1 hend
      obtain ⟨c, i⟩ := d
      obtain ⟨c', j⟩ := e
      obtain rfl : c' = c := hc
      have key : ∀ i j : ZMod 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 3 := by decide
      rcases key i j with rfl | rfl | hij
      · have := segPoint_injective (h.headI_ne_opp (c', j)) heq
        exact ⟨rfl, by linarith⟩
      · have h4 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
        have hopp : P.opp (c', i + 2) = (c', i) := Prod.ext rfl (h4 i)
        rw [hopp] at heq
        change segPoint (path (c', i)).headI (path (c', i + 2)).headI _ =
          segPoint (path (c', i + 2)).headI (path (c', i)).headI _ at heq
        have hrev : ∀ (p q : ℝ × ℝ) (t : ℝ), segPoint p q t = segPoint q p (1 - t) := by
          intro p q t
          refine Prod.ext ?_ ?_ <;> simp only [segPoint] <;> ring
        rw [hrev (path (c', i + 2)).headI] at heq
        have := segPoint_injective (h.headI_ne_opp (c', i)) heq
        linarith [hs.1, ht.1]
      · have := (h.eq_half_of_diagonals c' i j hij heq).1
        linarith [hs.1]
    · -- a half diagonal and a segment
      have hr' : r' + 1 < (path e).length := (hmem hj).2
      have heq := planePoint_injective hst
      rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hr'),
        List.getD_eq_getElem _ _ hr'] at heq
      rcases (h.seg_diag e r' hr' d _ _ ht (half_mem (Ioo_subset_Icc_self hs)) heq.symm).2 with
        h0 | h0
      · linarith [hs.2]
      · linarith [hs.1]
    · -- a segment and a half diagonal
      have hr : r + 1 < (path d).length := (hmem hi).2
      have heq := planePoint_injective hst
      rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hr),
        List.getD_eq_getElem _ _ hr] at heq
      rcases (h.seg_diag d r hr e _ _ (Ioo_subset_Icc_self hs) (half_mem ht) heq).1 with h0 | h0
      · exact absurd h0 hs.1.ne'
      · exact absurd h0 hs.2.ne
    · -- two segments
      have hr : r + 1 < (path d).length := (hmem hi).2
      have hr' : r' + 1 < (path e).length := (hmem hj).2
      have heq := planePoint_injective hst
      rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hr),
        List.getD_eq_getElem _ _ hr,
        List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hr'),
        List.getD_eq_getElem _ _ hr'] at heq
      rcases h.seg_seg d e r r' hr hr' s t (Ioo_subset_Icc_self hs) ht heq with
        ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨h0 | h0, -⟩
      · exact ⟨rfl, segPoint_injective (h.getElem_ne_succ _ _ hr) heq⟩
      · exact absurd (hmem hj).1 (hT d (hmem hi).1)
      · exact absurd h0 hs.1.ne'
      · exact absurd h0 hs.2.ne

end FurtherNotions
