/-
A diagram with the picture of the nice model is admissible.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceModelDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift

/-!
# Admissibility of the nice model

A periodic domain off the basepoints solves the corner equations of the model from a generator to
itself.  With no negative coefficient these force all coefficients to vanish: the two lenses of a
thin pair have opposite ones, and in the core the caps and squares at the corners of the bigons
cancel in turn.

## Main results

* `FloerAnalysis.NiceModel.eq_zero_of_periodic`: the equations.
* `FloerAnalysis.NiceModel.Realisation.isAdmissible`: admissibility.
-/

open Set HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.NiceModel

open _root_.FloerAnalysis _root_.FloerAnalysis.NiceModel

variable {ι : Type*} [DecidableEq ι]

/-- An assignment without negative values whose alternating sums vanish is zero. -/
theorem eq_zero_of_periodic {v : RegionName ι → ℤ} (h : ∀ c, alternating v c = 0)
    (hv : ∀ n, 0 ≤ v n) (n : RegionName ι) : v n = 0 := by
  obtain ⟨hc, ht⟩ := (cornerEquations_iff v ((true, true, true), fun _ => true)
    ((true, true, true), fun _ => true)).1 fun c => by rw [h c, sub_self]
  simp only [IsCoreDomain, sub_self, neg_zero, coeff] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  have n1 := hv (.inl .capA); have n2 := hv (.inl .capB); have n3 := hv (.inl .capK)
  have n4 := hv (.inl .stripA); have n5 := hv (.inl .stripK); have n6 := hv (.inl .upper)
  have n7 := hv (.inl .lower)
  rcases n with r | ⟨l, s⟩
  · cases r <;> omega
  · have e := ht l
    simp only [IsThinDomain, sub_self, coeff] at e
    have m1 := hv (.inr (l, true)); have m2 := hv (.inr (l, false))
    cases s <;> omega

/-- **A realisation of the nice model is admissible.** -/
theorem Realisation.isAdmissible {D : PointedDiagram} (R : Realisation D ι) :
    D.IsAdmissible := by
  intro φ hφ hpos p hp
  have hoff : (univ : Set D.Surface) \ (circleSet D.lower ∪ circleSet D.upper) =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [← compl_eq_univ_sdiff]; rfl
  rw [hoff] at hpos hp
  have hf : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ y ∈ connectedComponentIn
          (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, φ y = φ z :=
    fun z hz y hy => hφ.1 z (hoff.symm ▸ hz) y (hoff.symm ▸ hy)
  set v : RegionName ι → ℤ := fun n => regionValue φ (R.table.region n)
  have heq := R.table.eqOn_spread hf (fun w hw => hφ.2.1 w hw)
  have hv : ∀ n, 0 ≤ v n := fun n => by
    obtain ⟨q⟩ : Nonempty (R.table.region n) :=
      let ⟨e⟩ := R.table.disc n
      ⟨e.symm ⟨0, Metric.mem_ball_self one_pos⟩⟩
    rw [show v n = φ q from (RegionTable.apply_eq_regionValue hf (R.table.region_mem n) q.2).symm]
    exact hpos q (RegionTable.mem_offCurves (R.table.region_mem n) q.2)
  have halt : ∀ c, alternating v c = 0 := fun c => by
    have hchart := R.table.isCrossingChart c
    set q : ZMod 4 → D.Surface := quadrantPoint (CornerChart.onUniv (R.table.chart c))
    have hq : ∀ j, q j ∈ HeegaardFloer.cornerSet (CornerChart.onUniv (R.table.chart c)) j :=
      fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩
    have h := hφ.2.2 _ (R.table.crossing c).2 _ hchart q hq
    have hsum : ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) =
        φ (q 0) - φ (q 1) + φ (q 2) - φ (q 3) := by
      rw [show (∑ j : ZMod 4, (-1) ^ j.val * φ (q j)) = _ from
        Fin.sum_univ_four fun j : ZMod 4 => (-1) ^ j.val * φ (q j)]
      show (-1) ^ 0 * φ (q 0) + (-1) ^ 1 * φ (q 1) + (-1) ^ 2 * φ (q 2) + (-1) ^ 3 * φ (q 3) = _
      ring
    have hval : ∀ j, φ (q j) = R.table.quarterValue v c j := fun j => by
      rw [heq (quadrantPoint_mem_offCurves hchart j), R.table.spread_quadrantPoint]
    rw [hsum, hval, hval, hval, hval, (R.quarterValue_sums v c).1] at h
    exact h
  rw [heq hp, RegionTable.spread]
  split_ifs
  · exact eq_zero_of_periodic halt hv _
  · rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.NiceModel

end
