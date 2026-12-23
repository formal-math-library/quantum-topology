/-
The circle on which a label of a double torus has the value `-1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwistedRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.TorusLabels

/-!
# A fibre of a label of a double torus

A label of a double torus winds once round the lower torus and is constant on the upper one.  So it
has the value `-1` only on a circle of the lower torus, which it crosses with a derivative that is
not zero.

## Main results

* `FurtherProofs.PropertyP.IsTorusLabel.setOf_eq_neg_one`: the circle.
* `FurtherProofs.PropertyP.IsTorusLabel.exists_section`: near a point of it the label has a
  continuous section.
-/

open scoped ContDiff Manifold Topology
open Set Real Filter
open FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R]
  {up low : ℂ → R} {α : Fin 2 → R → Circle}

private theorem sectionAngle_zero (y : ℝ) : sectionAngle ⟨0, y⟩ = turns y := by
  simp [sectionAngle, smoothTransition.one_of_one_le]

private theorem turns_half : turns (1 / 2) = 1 / 2 := by
  rw [turns_eq (q := 1) (by norm_num) (by norm_num)]
  norm_num [smoothTransition_half]

/-- The number of turns has an inverse near the middle. -/
private theorem exists_turns_eq : ∃ u : ℝ → ℝ, u 0 = 1 / 2 ∧ ∀ᶠ v in 𝓝 0, ContinuousAt u v ∧
    turns (u v) = 1 / 2 + v := by
  obtain ⟨a, ha, h⟩ := exists_hasDerivAt_sectionAngle 0
  simp only [sectionAngle_zero] at h
  have h1 := ((contDiff_turns.contDiffAt (x := 1 / 2)).hasStrictDerivAt' h
    (by simp)).hasStrictFDerivAt_equiv ha
  let e := h1.toOpenPartialHomeomorph turns
  have h2 : (1 / 2 : ℝ) ∈ e.source := h1.mem_toOpenPartialHomeomorph_source
  have h3 : Tendsto (fun v : ℝ => 1 / 2 + v) (𝓝 0) (𝓝 (1 / 2)) :=
    (by fun_prop : Continuous fun v : ℝ => 1 / 2 + v).tendsto' _ _ (add_zero _)
  refine ⟨fun v => e.symm (1 / 2 + v),
    (congrArg e.symm ((add_zero _).trans turns_half.symm)).trans (e.left_inv h2), ?_⟩
  filter_upwards [h3.eventually (e.open_target.mem_nhds (turns_half ▸ e.map_source h2))] with v hv
  exact ⟨(e.continuousAt_symm hv).comp (by fun_prop), e.right_inv hv⟩

/-- **The circle** on which a label of a double torus has the value `-1`. -/
theorem IsTorusLabel.setOf_eq_neg_one (hα : IsTorusLabel (𝓡 2) up low α)
    (h : IsDoubleTorus (𝓡 2) up low) : {x | α 1 x = -1} = range fun t : ℝ => low ⟨t, 1 / 2⟩ := by
  refine Subset.antisymm (fun x (hx : α 1 x = -1) => ?_) (range_subset_iff.2 fun t => ?_)
  · rcases h.exists_productSheet_eq_or 1 (1, x) with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · obtain rfl : up y.2 = x := congrArg Prod.snd e
      rw [hα.apply_up 1 _ hy] at hx
      exact absurd hx.symm neg_one_ne_one_circle
    · obtain rfl : low y.2 = x := congrArg Prod.snd e
      rw [hα.apply_low 1 _ hy, ← exp_two_pi_mul_half] at hx
      obtain ⟨k, hk⟩ := (exp_two_pi_mul_eq_iff _ _).1 hx
      obtain ⟨n, hn⟩ := exists_im_eq_of_sectionAngle (z := ⟨0, y.2.im⟩) (k := k + 1) (by
        rw [sectionAngle_zero]
        push_cast
        linarith [show turns y.2.im = 1 / 2 + k from hk])
      refine ⟨y.2.re, (h.isHoledTorus_low.add_eq (mk_half_mem_holedPlane _).2 0 n).symm.trans
        (congrArg low (Complex.ext (by simp) ?_))⟩
      simp [show y.2.im = n + 1 / 2 from hn, add_comm]
  · refine (hα.apply_low 1 _ (mk_half_mem_holedPlane t).2).trans ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, turns_half, exp_two_pi_mul_half]

/-- The label turns round the circle near its value `-1`. -/
theorem IsTorusLabel.exists_section (hα : IsTorusLabel (𝓡 2) up low α)
    (h : IsDoubleTorus (𝓡 2) up low) (t : ℝ) : ∃ s : ℝ → R, s 0 = low ⟨t, 1 / 2⟩ ∧
      ∀ᶠ v in 𝓝 0, ContinuousAt s v ∧ α 1 (s v) = -Circle.exp (2 * π * v) := by
  obtain ⟨u, hu, hu'⟩ := exists_turns_eq
  have h1 {v : ℝ} (hv : ContinuousAt u v) : ContinuousAt (fun v => (⟨t, u v⟩ : ℂ)) v :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (continuousAt_const.prodMk hv)
  have h2 : ∀ᶠ v in 𝓝 0, (⟨t, u v⟩ : ℂ) ∈ holedPlane := (h1 hu'.self_of_nhds.1).eventually
    (isOpen_holedPlane.mem_nhds (by simpa only [hu] using (mk_half_mem_holedPlane t).2))
  refine ⟨fun v => low ⟨t, u v⟩, congrArg (fun r => low ⟨t, r⟩) hu, ?_⟩
  filter_upwards [hu', h2] with v hv hv'
  refine ⟨ContinuousAt.comp (g := low) (f := fun v => (⟨t, u v⟩ : ℂ))
    (h.isHoledTorus_low.isLocalDiffeomorphAt _ hv').contMDiffAt.continuousAt (h1 hv.1),
    (hα.apply_low 1 _ hv').trans ?_⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hv.2, mul_add, Circle.exp_add,
    exp_two_pi_mul_half, neg_one_mul]

end FurtherProofs.PropertyP
