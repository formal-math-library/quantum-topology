import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.BandModel
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Retail

/-!
# The model of a middle from either end

At an edge where two choices of tails differ, the band coordinates of the one are those of the
other seen from the other end, so the models of the middle differ by reversing the band.

## Main results

* `LatticeConjectures.PlaquetteCurves.bandModel_tail`: the models for two choices of tails.
-/

open CombinatorialMapB Set LatticeConjectures.Skein RibbonGraphB

noncomputable section

namespace LatticeConjectures

namespace Skein

/-- Reversing a band keeps the orientation. -/
theorem isPositiveMap_bandReverse : IsPositiveMap bandReverse bandDom := by
  have h : IsPositiveMap id bandDom :=
    ⟨contDiffOn_id, injOn_id _, fun p _ => by simp [det3]⟩
  exact h.comp_bandReverse

/-- Reversing keeps the middle of a band. -/
theorem bandReverse_mem_middleBox {q : ℝ × ℝ × ℝ} (hq : q ∈ middleBox) :
    bandReverse q ∈ middleBox := by
  obtain ⟨⟨ht, ht'⟩, ⟨hu, hu'⟩, hz⟩ := hq
  exact ⟨⟨by simp only [bandReverse]; linarith, by simp only [bandReverse]; linarith⟩,
    ⟨neg_lt_neg hu', neg_lt.1 hu⟩, hz⟩

/-- At the lowest level the band coordinates commute with reversing. -/
theorem bandPoint_bandReverse (q : ℝ × ℝ × ℝ) :
    bandPoint (5 / 8) (bandReverse q) = bandReverse (bandPoint (5 / 8) q) := by
  rw [bandPoint_low, bandPoint_low q]
  simp only [bandPoint, bandReverse]
  refine Prod.ext ?_ rfl
  ring

end Skein

namespace PlaquetteCurves

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {e : E} {tail tail' : E → D}

open scoped Classical in
/-- The band coordinates for two choices of tails. -/
theorem middlePoint_tail (htail : ∀ e, Γ.edge (tail e) = e) (htail' : ∀ e, Γ.edge (tail' e) = e)
    {a : L.Flag × stdSimplex ℝ (Fin 4)} (ha : L.IsEdgeMiddle e a) (δ : ℝ) :
    L.middlePoint tail' δ a =
      if tail' e = tail e then L.middlePoint tail δ a
      else bandReverse (L.middlePoint tail δ a) := by
  obtain ⟨he, -⟩ := ha
  subst he
  split_ifs with h
  · simp only [middlePoint, edgeCellPoint, h]
  · rw [middlePoint, middlePoint, ← bandPoint_bandReverse]
    congr 1
    set d := a.1.1.1.1
    rcases (Γ.edge_eq_iff d (tail (Γ.edge d))).1 (htail _).symm with ht | ht <;>
      rcases (Γ.edge_eq_iff d (tail' (Γ.edge d))).1 (htail' _).symm with ht' | ht'
    · exact absurd (ht'.trans ht.symm) h
    · simp only [edgeCellPoint, bandReverse, d, ht, ht', if_true, Γ.flip_ne, if_false]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring
    · simp only [edgeCellPoint, bandReverse, d, ht, ht', if_true, Γ.flip_ne, if_false]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring
    · exact absurd (ht'.trans ht.symm) h

open scoped Classical in
/-- **The models of the middle for two choices of tails** differ by reversing the band where the
tails differ. -/
theorem bandModel_tail (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) (htail : ∀ e, Γ.edge (tail e) = e)
    (htail' : ∀ e, Γ.edge (tail' e) = e) (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ middleBox) :
    L.bandModel hmid tail' e q =
      L.bandModel hmid tail e (if tail' e = tail e then q else bandReverse q) := by
  obtain ⟨a, ha, rfl⟩ := exists_middlePoint_eq hmid htail' 0 e hq
  have h : (if tail' e = tail e then L.middlePoint tail' 0 a
      else bandReverse (L.middlePoint tail' 0 a)) = L.middlePoint tail 0 a := by
    rw [middlePoint_tail htail htail' ha]
    split_ifs <;> simp [bandReverse_bandReverse]
  rw [h, bandModel_middlePoint hmid htail' ha, bandModel_middlePoint hmid htail ha]

end PlaquetteCurves

end LatticeConjectures
