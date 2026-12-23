import Canon.Lemmas.Goeritz.TaitForms
import Canon.Published3.LinkDiagram.GoeritzMatrix

/-!
# The matrix of the white regions as a sum over the crossings

The matrix `Published3.LinkDiagram.unreducedGoeritzMatrix` of a checkerboard coloured diagram is the
Laplacian of the graph that has an edge between the two white corners of every crossing, with the
incidence number of the crossing as its weight.

## Main results

* `Published3.LinkDiagram.RegionLaplacian.apply_eq_sum`: the entries.
* `Published3.LinkDiagram.RegionLaplacian.dotProduct_mulVec`: the quadratic form.
* `Published3.LinkDiagram.RegionLaplacian.isPositiveEdge_iff`: the positive crossings.
-/

open Diagram Matrix

namespace Published3.LinkDiagram.RegionLaplacian

variable {D : PD} {χ : D.Dart → Bool}

/-- A white corner at the crossing `c`; the other one is opposite to it. -/
def whiteDart (χ : D.Dart → Bool) (c : D.Crossing) : ZMod 4 := if χ (c, 0) then 1 else 0

/-- The column of the crossing `c` in the incidence matrix of the graph of the white regions. -/
def ends (χ : D.Dart → Bool) (c : D.Crossing) (r : Region D) : ℤ :=
  (if regionAt D (c, whiteDart χ c) = r then 1 else 0) -
    if regionAt D (c, whiteDart χ c + 2) = r then 1 else 0

/-- A corner at a crossing is white if and only if it is one of the two of `whiteDart`. -/
theorem eq_false_iff (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing) (i : ZMod 4) :
    χ (c, i) = false ↔ i = whiteDart χ c ∨ i = whiteDart χ c + 2 := by
  have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → ∀ i, f i = false ↔
      i = (if f 0 then 1 else 0) ∨ i = (if f 0 then 1 else 0) + 2 := by decide
  exact key (fun k => χ (c, k)) (fun k => D.checkerboard_rot hχ.1 hχ.2 (c, k)) i

/-- A white region has a corner at `c` if and only if it is the region of a white corner there. -/
theorem exists_regionAt_iff (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing)
    (r : WhiteRegion D χ) : (∃ i, regionAt D (c, i) = r) ↔
      regionAt D (c, whiteDart χ c) = r ∨ regionAt D (c, whiteDart χ c + 2) = r := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩
  obtain ⟨d, hd, hr⟩ := r.2.resolve_right fun ⟨j, hj⟩ =>
    regionAt_ne_loopSide _ _ _ (hi.trans hj.symm)
  have h := CombinatorialMapB.eq_of_sameCycle hχ.1 (regionAt_eq_iff.1 (hi.trans hr.symm))
  rcases (eq_false_iff hχ c i).1 (h.trans hd) with rfl | rfl
  exacts [.inl hi, .inr hi]

/-- **The entries**: every crossing adds the product of its incidences with the two regions. -/
theorem apply_eq_sum (hχ : D.IsCheckerboardColouring χ) (r s : WhiteRegion D χ) :
    unreducedGoeritzMatrix D ⟨χ, hχ⟩ r s =
      ∑ c, incidenceNumber D ⟨χ, hχ⟩ c * (ends χ c r.1 * ends χ c s.1) := by
  have off (r s : WhiteRegion D χ) (hrs : r ≠ s) : sharedIncidence D ⟨χ, hχ⟩ r.1 s.1 =
      ∑ c, -(incidenceNumber D ⟨χ, hχ⟩ c * (ends χ c r.1 * ends χ c s.1)) := by
    rw [sharedIncidence, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [exists_regionAt_iff hχ, ends]
    have h : r.1 ≠ s.1 := fun h => hrs (Subtype.ext h)
    split_ifs <;> simp_all
  have total (c : D.Crossing) : ∑ t : WhiteRegion D χ, ends χ c t.1 = 0 := by
    have h (i : ZMod 4) (hi : χ (c, i) = false) :
        ∑ t : WhiteRegion D χ, (if regionAt D (c, i) = t.1 then (1 : ℤ) else 0) = 1 := by
      simp_rw [← Subtype.ext_iff (a1 := (⟨_, .inl ⟨_, hi, rfl⟩⟩ : WhiteRegion D χ))]
      simp
    simp only [ends, Finset.sum_sub_distrib]
    rw [h _ ((eq_false_iff hχ c _).2 (.inl rfl)), h _ ((eq_false_iff hχ c _).2 (.inr rfl)),
      sub_self]
  rw [unreducedGoeritzMatrix, of_apply]
  split_ifs with hrs
  · subst hrs
    rw [Finset.sum_congr rfl fun t ht => off r t (Finset.mem_filter.1 ht).2.symm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := Finset.add_sum_erase _ (fun t : WhiteRegion D χ => ends χ c t.1) (Finset.mem_univ r)
    rw [total] at h
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.filter_ne']
    linear_combination (-(incidenceNumber D ⟨χ, hχ⟩ c * ends χ c r.1)) * h
  · rw [off r s hrs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => neg_neg _

/-- The matrix is symmetric. -/
theorem isSymm (hχ : D.IsCheckerboardColouring χ) : (unreducedGoeritzMatrix D ⟨χ, hχ⟩).IsSymm := by
  ext r s
  simp only [transpose_apply, apply_eq_sum hχ, mul_comm (ends χ _ s.1)]

/-- **The quadratic form**: every crossing adds its incidence number times the square of the
difference of the values at its two white corners. -/
theorem dotProduct_mulVec (hχ : D.IsCheckerboardColouring χ) (x : Region D → ℝ) :
    (fun r : WhiteRegion D χ => x r.1) ⬝ᵥ
        ((unreducedGoeritzMatrix D ⟨χ, hχ⟩).map (Int.cast : ℤ → ℝ) *ᵥ fun r => x r.1) =
      ∑ c, (incidenceNumber D ⟨χ, hχ⟩ c : ℝ) * (x (regionAt D (c, whiteDart χ c)) -
        x (regionAt D (c, whiteDart χ c + 2))) ^ 2 := by
  have hsum (c : D.Crossing) :
      x (regionAt D (c, whiteDart χ c)) - x (regionAt D (c, whiteDart χ c + 2)) =
        ∑ r : WhiteRegion D χ, x r.1 * (ends χ c r.1 : ℝ) := by
    have h (i : ZMod 4) (hi : χ (c, i) = false) : x (regionAt D (c, i)) =
        ∑ t : WhiteRegion D χ, x t.1 * (if regionAt D (c, i) = t.1 then (1 : ℝ) else 0) := by
      simp_rw [← Subtype.ext_iff (a1 := (⟨_, .inl ⟨_, hi, rfl⟩⟩ : WhiteRegion D χ))]
      simp
    rw [h _ ((eq_false_iff hχ c _).2 (.inl rfl)), h _ ((eq_false_iff hχ c _).2 (.inr rfl)),
      ← Finset.sum_sub_distrib]
    simp [ends, mul_sub]
  simp only [hsum, sq, dotProduct, mulVec, map_apply, apply_eq_sum hχ,
    Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  push_cast
  ring

/-- A crossing is a positive edge if and only if its black corners are at the under darts. -/
theorem isPositiveEdge_iff (c : D.Crossing) :
    IsPositiveEdge D χ c ↔ ∀ i, χ (c, i) = true → D.isOver (c, i) = false := by
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  have key : ∀ i : ZMod 4, i - 1 ≠ i + 1 := by decide
  unfold PD.smooth
  cases D.isOver (c, i) <;> simp [key]

end Published3.LinkDiagram.RegionLaplacian
