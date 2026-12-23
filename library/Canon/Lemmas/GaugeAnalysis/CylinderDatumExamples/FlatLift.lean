import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples

/-!
# The linking torus in the lift without monodromy

Off the first axis of space the product bundle has the lift with monodromy `-1` around the axis and
the one without. At the product connection the real part of the lifted holonomy around a torus that
links the axis is `-1` for the first and `1` for the second.

## Main results

* `GaugeAnalysis.CylinderExamples.eval_linkingDatum_flatLift`
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Quaternion
open Set InstantonWeb InstantonWeb.FlatModel FarTopology.Excision.CircleModel

/-- The complement of the axis is open. -/
theorem isOpen_offLine : IsOpen offLine := by
  have h (i : Fin 3) : Continuous fun p : Coord 3 => p i := PiLp.continuous_apply 2 _ i
  have h1 : IsClosed axis := (isClosed_eq (h 1) continuous_const).inter
    (isClosed_eq (h 2) continuous_const)
  simpa [offLine, ← compl_eq_univ_sdiff] using h1

/-- In the lift without monodromy the holonomy of the product connection around the linking circles
is trivial. -/
theorem isSpinHolonomy_flatLift_iff {y : Disc} (hy : -1 ≤ y 0) (v : ℍ[ℝ]) :
    IsSpinHolonomy (flatLift isOpen_offLine) (fun _ _ _ => 0) (fun t => linkingTorus t y)
      ((), offLine) (linkingTorus 0 y) v ↔ v = 1 := by
  have h0 : spinValue 0 = 0 := by ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK]
  constructor
  · rintro ⟨u, h1, h2, -, h3⟩
    obtain ⟨hc, hd⟩ := h3 0 (2 * Real.pi) _ _ rfl le_rfl le_rfl
      (contDiff_linkingCircle y).contDiffOn fun t _ =>
        ⟨⟨mem_univ _, by simpa using linkingTorus_notMem_axis t hy⟩, rfl⟩
    have := eq_of_deriv_eq_zero Real.two_pi_pos.le hc fun t ht => by simpa [h0] using hd t ht
    rw [linkingTorus_two_pi] at this
    exact h2.symm.trans (this.trans h1)
  · rintro rfl
    exact ⟨fun _ _ _ => 1, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => (one_mul (1 : ℍ[ℝ])).symm,
      fun a b j γ _ _ _ _ _ => ⟨continuousOn_const, fun t _ => by
        simpa [h0] using hasDerivAt_const t (1 : ℍ[ℝ])⟩⟩

/-- **The cylinder function of the linking torus at the product connection is `1` in the lift
without monodromy.** -/
theorem eval_linkingDatum_flatLift :
    linkingDatum.eval (flatLift isOpen_offLine) (fun _ _ _ => 0) = 1 := by
  refine eval_eq_of_value _ _ _ _ fun y hy => ?_
  have hy' := neg_one_le hy
  have hR := isHolonomy_windingConnection_iff 0 hy'
  rw [windingConnection_zero] at hR
  have e : ∀ v, linkingDatum.IsValue (flatLift isOpen_offLine) (fun _ _ _ => 0) y v ↔ v = 1 := by
    intro v
    constructor
    · rintro ⟨p, x, g, R, -, hm, hk, rfl⟩
      obtain ⟨rfl, -⟩ := hm ⟨(0 : Fin 1), rfl⟩
      obtain ⟨hx, -, hs, -⟩ := hk (0 : Fin 1)
      obtain rfl : x = linkingTorus 0 y := hx
      show (g (0 : Fin 1)).re = 1
      rw [(isSpinHolonomy_flatLift_iff hy' _).1 (hs rfl)]
      rfl
    · rintro rfl
      exact ⟨((), offLine), linkingTorus 0 y, fun _ => 1, fun _ => _, ⟨mem_univ _, isFree_empty _⟩,
        fun _ => ⟨rfl, mem_univ _, by simpa using linkingTorus_notMem_axis 0 hy'⟩, fun k => ⟨rfl,
          (hR _).2 rfl, fun _ => (isSpinHolonomy_flatLift_iff hy' _).2 rfl,
          fun h => Bool.noConfusion h⟩, rfl⟩
  have hu : ∃! v, linkingDatum.IsValue (flatLift isOpen_offLine) (fun _ _ _ => 0) y v :=
    ⟨_, (e _).2 rfl, fun v hv => (e v).1 hv⟩
  rw [CylinderDatum.value, dif_pos hu]
  exact (e _).1 hu.choose_spec.1

end GaugeAnalysis.CylinderExamples

end
