/-
The two maps of a double torus to the circle which belong to the lower torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LowerTwist

/-!
# Maps of a double torus to the circle

The two coordinates of the lower torus give maps of the double torus to the circle which are one on
the upper torus off squares about the holes.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusLabel up low α`: the two maps.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.exists_isTorusLabel`: existence.
* `FurtherProofs.PropertyP.IsDoubleTorus.exists_isTorusAngle`: angles of maps to the circle.
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points of the holed plane near the holes lie in the rings. -/
theorem mem_widePlane_or {z : ℂ} (hz : z ∈ holedPlane) :
    z ∈ widePlane ∨ ∃ w ∈ gluingRing, ∃ m n : ℤ, z = w + ⟨m, n⟩ := by
  by_cases hz' : z ∈ widePlane
  · exact Or.inl hz'
  simp only [widePlane, mem_ofPred_eq, not_forall, not_or, not_lt] at hz'
  obtain ⟨m, n, h6, h7⟩ := hz'
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, w + ⟨m, n⟩ = z := ⟨z - ⟨m, n⟩, sub_add_cancel _ _⟩
  rw [Complex.add_re, add_sub_cancel_right] at h6
  rw [Complex.add_im, add_sub_cancel_right] at h7
  have h10 := lt_max_of_mem_holedPlane (mem_holedPlane_of_add hz)
  have h11 := max_le h6 h7
  have h13 := le_max_left |w.re| |w.im|
  have h14 := le_max_right |w.re| |w.im|
  refine Or.inr ⟨w, ⟨h10, ?_⟩, m, n, rfl⟩
  rw [Complex.normSq_apply, ← sq, ← sq, ← sq_abs w.re, ← sq_abs w.im]
  nlinarith [abs_nonneg w.re, abs_nonneg w.im]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R}

variable (I) in
/-- The maps `α` of the surface to the circle wind once round the two directions of the lower torus,
and are one on the upper torus off squares about the holes. -/
structure IsTorusLabel (up low : ℂ → R) (α : Fin 2 → R → Circle) : Prop where
  contMDiff (i : Fin 2) : ContMDiff I (𝓡 1) ∞ (α i)
  apply_up (i : Fin 2) (z : ℂ) : z ∈ widePlane → α i (up z) = 1
  apply_low (i : Fin 2) (z : ℂ) : z ∈ holedPlane →
    α i (low z) = Circle.exp (2 * π * turns (![z.re, z.im] i))

/-- A map to the circle with an angle on the lower torus has angles. -/
theorem IsDoubleTorus.exists_isTorusAngle (h : IsDoubleTorus I up low) {c : R → Circle}
    {γ : ℂ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hc : ∀ z ∈ holedPlane, c (low z) = Circle.exp (2 * π * γ z))
    (hc' : ∀ z ∈ widePlane, c (up z) = 1) (hγ1 : ∀ z (m n : ℤ), γ (z + ⟨m, n⟩) = γ z + n)
    (hγ0 : ∀ w ∈ gluingRing, 1 / 5 < max |w.re| |w.im| → γ (ringInversion w) = 0) :
    ∃ α, IsTorusAngle up low c α γ := by
  have hl := h.isHoledTorus_low
  have hu := h.isHoledTorus_up
  have h0 : ∀ w ∈ gluingRing, ∀ w' ∈ gluingRing, low w = low w' → w = w' := fun w hw w' hw' h1 => by
    obtain ⟨m, n, rfl⟩ := (hl.eq_iff w w' (gluingRing_subset_holedPlane hw)
      (gluingRing_subset_holedPlane hw')).1 h1
    have h2 := max_lt_iff.1 (max_lt_of_mem_gluingRing hw)
    have h3 := max_lt_iff.1 (max_lt_of_mem_gluingRing hw')
    have h4 : ∀ {x : ℝ} {k : ℤ}, |x| < 1 / 2 → |x + k| < 1 / 2 → k = 0 := fun {x k} h4 h5 => by
      rw [abs_lt] at h4 h5
      have h6 : (-1 : ℝ) < k := by linarith [h4.2, h5.1]
      have h7 : (k : ℝ) < 1 := by linarith [h4.1, h5.2]
      have h8 : -1 < k := by exact_mod_cast h6
      have h9 : k < 1 := by exact_mod_cast h7
      omega
    rw [h4 h2.1 h3.1, h4 h2.2 h3.2]
    simp [Complex.ext_iff]
  obtain ⟨A, h1, h2, h3⟩ := exists_descend (K := 𝓘(ℝ, ℝ)) isOpen_gluingRing
    (fun w hw => hl.isLocalDiffeomorphAt w (gluingRing_subset_holedPlane hw)) (F := γ)
    hγ.contMDiff.contMDiffOn (fun w hw w' hw' h1 => congrArg γ (h0 w hw w' hw' h1)) fun _ => 0
  have h4 : ∀ w ∈ gluingRing, A (up w) = γ (ringInversion w) := fun w hw => by
    rw [h.up_eq hw, h1 _ (ringInversion_mem hw)]
  have h5 : ∀ z ∈ widePlane, A (up z) = 0 := fun z hz => by
    by_cases hz' : up z ∈ low '' gluingRing
    · obtain ⟨w', hw', h5⟩ := hz'
      obtain ⟨w, hw, m, n, m', n', rfl, -⟩ := (h.eq_iff z w' (widePlane_subset hz)
        (gluingRing_subset_holedPlane hw')).1 h5.symm
      rw [hu.add_eq (gluingRing_subset_holedPlane hw), h4 w hw]
      exact hγ0 w hw (by simpa using hz m n)
    · exact h2 _ hz'
  refine ⟨fun z => A (up z), fun z hz => ?_, hγ.continuous.continuousOn, fun z hz => ?_, hc,
    fun z m n hz => by rw [hu.add_eq hz], fun z m n _ => hγ1 z m n, h4⟩
  · obtain hz' | ⟨w, hw, m, n, rfl⟩ := mem_widePlane_or hz
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [isOpen_widePlane.mem_nhds hz'] with z' hz' using (h5 z' hz').symm
    · refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := A) ?_
        (hu.isLocalDiffeomorphAt _ hz).contMDiffAt.continuousAt)
      rw [hu.add_eq (gluingRing_subset_holedPlane hw), h.up_eq hw]
      exact (h3 _ (ringInversion_mem hw)).continuousAt
  · obtain hz' | ⟨w, hw, m, n, rfl⟩ := mem_widePlane_or hz
    · rw [hc' z hz', h5 z hz', mul_zero, Circle.exp_zero]
    · rw [hu.add_eq (gluingRing_subset_holedPlane hw), h4 w hw, h.up_eq hw,
        hc _ (gluingRing_subset_holedPlane (ringInversion_mem hw))]

/-- The inverses of the points off squares about the holes. -/
theorem turns_ringInversion {w : ℂ} (hw : w ∈ gluingRing) (hw' : 1 / 5 < max |w.re| |w.im|)
    (i : Fin 2) : turns (![(ringInversion w).re, (ringInversion w).im] i) = 0 := by
  obtain ⟨h1, h2⟩ := abs_ringInversion_le hw hw'
  refine turns_eq_zero ?_
  fin_cases i
  exacts [h1, h2]

/-- **The maps of the lower torus.** -/
theorem IsDoubleTorus.exists_isTorusLabel (h : IsDoubleTorus I up low) :
    ∃ α, IsTorusLabel I up low α := by
  have key : ∀ i : Fin 2, ∃ c : R → Circle, ContMDiff I (𝓡 1) ∞ c ∧
      (∀ z ∈ widePlane, c (up z) = 1) ∧
      ∀ z ∈ holedPlane, c (low z) = Circle.exp (2 * π * turns (![z.re, z.im] i)) := fun i => by
    have h0 : ContDiff ℝ ∞ fun z : ℂ => ![z.re, z.im] i := by
      fin_cases i
      exacts [Complex.reCLM.contDiff, Complex.imCLM.contDiff]
    refine h.exists_map contMDiffOn_const (fun _ _ _ _ => rfl) (contMDiff_circleExp.comp
      (contDiff_const.mul (contDiff_turns.comp h0)).contMDiff).contMDiffOn (fun z _ m n => ?_)
      fun w hw hw' => ?_
    · have h4 : ![(z + ⟨m, n⟩ : ℂ).re, (z + ⟨m, n⟩ : ℂ).im] i =
          ![z.re, z.im] i + (![m, n] i : ℤ) := by
        fin_cases i <;> simp
      show Circle.exp (2 * π * turns _) = _
      rw [h4, turns_add_int, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
    · show 1 = Circle.exp (2 * π * turns _)
      rw [turns_ringInversion hw hw', mul_zero, Circle.exp_zero]
  choose c h1 h2 h3 using key
  exact ⟨c, h1, h2, h3⟩

end FurtherProofs.PropertyP
