/-
Isomorphisms of marked surfaces carry the loops around marked points to such loops.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Meridians

/-!
# Images of the loops around marked points

An isomorphism of marked surfaces preserves the orientation and the signs of the marked points.  So
it carries the element `μ_γ` of a path `γ` to the element of its image.

## Main results

* `MarkedSurface.IsoOnto.isMeridian_map`: the image of `μ_γ` is `μ_fγ`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT.MarkedSurface.IsoOnto

variable {X : Type*} [TopologicalSpace X] {x : X} {M N : MarkedSurface X x} {U : Set N.M}
  (f : M.IsoOnto N U)
  {p : M.Point} {a : M.marks} {r r' : ℝ}

/-- The derivative of the map at a marked point, in the charts there. -/
def deriv (a : M.marks) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 2) (𝓡 2) f.toFun a

theorem det_deriv_ne_zero (a : M.marks) : (f.deriv a).det ≠ 0 :=
  right_ne_zero_of_mul (f.isPreserving a).ne'

theorem sign_det_mul_spinSign (a : M.marks) :
    (SignType.sign (f.deriv a).det : ℝ) * spinSign a = spinSign (f.mark a) := by
  have h : 0 < (((M.orientation.sign a * N.orientation.sign (f.toFun a) : ℤˣ) : ℤ) : ℝ) *
    (f.deriv a).det := f.isPreserving a
  have h' : (SignType.sign (f.deriv a).det : ℝ) * ((M.orientation.sign a : ℤ) : ℝ) =
      ((N.orientation.sign (f.toFun a) : ℤ) : ℝ) := by
    rcases Int.units_eq_one_or (M.orientation.sign a) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (N.orientation.sign (f.toFun a)) with h₂ | h₂ <;>
      rw [h₁, h₂] at h ⊢ <;> simp at h <;> simp [h]
  rw [spinSign, mul_left_comm, h', spinSign]
  exact congrArg (fun s => (if s then (-1 : ℝ) else 1) * _) (f.sign_eq a).symm

/-- The map in the charts at a marked point and its image. -/
def chartMap (a : M.marks) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  extChartAt (𝓡 2) (f.mark a : N.M) (f.toFun ((extChartAt (𝓡 2) (a : M.M)).symm y))

theorem hasFDerivAt_chartMap (a : M.marks) :
    HasFDerivAt (f.chartMap a) (f.deriv a) (extChartAt (𝓡 2) (a : M.M) a) := by
  have h : HasFDerivWithinAt (f.chartMap a) (f.deriv a) (range (𝓡 2))
      (extChartAt (𝓡 2) (a : M.M) a) :=
    (f.isLocalDiffeomorph.mdifferentiable (by simp) (a : M.M)).hasMFDerivAt.2
  rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h

theorem chartMap_apply {m : M.M} (hm : m ∈ (extChartAt (𝓡 2) (a : M.M)).source) :
    f.chartMap a (extChartAt (𝓡 2) (a : M.M) m) =
      extChartAt (𝓡 2) (f.mark a : N.M) (f.toFun m) := by
  rw [chartMap, (extChartAt (𝓡 2) (a : M.M)).left_inv hm]

/-- From a point close to a marked point, the image of the loop around it is homotopic to the loop
around its image. -/
theorem eventually_map_spin (hr : IsSmall a r) (hr' : IsSmall (f.mark a) r') (γ : M.Arrival p a) :
    ∀ᶠ t in 𝓝[<] 1, ∃ (h : γ.IsLate r t) (h' : (f.arrival γ).IsLate r' t),
      ((spin hr (b := ⟨γ.1 t, γ.2.1 t h.1⟩) (h.2 t le_rfl h.1)).map f.offMarks.continuous).Homotopic
        (spin hr' (b := ⟨(f.arrival γ).1 t, (f.arrival γ).2.1 t h.1⟩) (h'.2 t le_rfl h'.1)) := by
  let c := extChartAt (𝓡 2) (a : M.M)
  let c' := extChartAt (𝓡 2) (f.mark a : N.M)
  have hy : f.chartMap a (c a) = c' (f.mark a) := f.chartMap_apply (mem_extChartAt_source _)
  have hw : Tendsto (fun t => c (γ.1 t)) (𝓝[<] 1) (𝓝[≠] (c a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuousAt_extChartAt (a : M.M)).tendsto.mono_left
      inf_le_left).comp γ.2.2, ?_⟩
    filter_upwards [γ.eventually_isLate hr] with t ht h
    have := (ht.2 t le_rfl ht.1).2.1
    rw [show extChartAt (𝓡 2) (a : M.M) (γ.1 t) = c a from h, sub_self, norm_zero] at this
    exact lt_irrefl _ this
  have hU : f.chartMap a (c a) ∈ Metric.ball (c' (f.mark a)) r' := by
    rw [hy]
    exact Metric.mem_ball_self hr'.1
  have hV : ∀ᶠ w in 𝓝 (c a), ∀ θ, f.toFun (c.symm (c a + rot θ (w - c a))) ∈ c'.source := by
    have h : (fun y => f.toFun (c.symm y)) ⁻¹' c'.source ∈ 𝓝 (c a) := by
      have h₀ : ContinuousAt (fun y => f.toFun (c.symm y)) (c a) :=
        f.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
          (continuousAt_extChartAt_symm (a : M.M))
      refine h₀.preimage_mem_nhds ?_
      rw [c.left_inv (mem_extChartAt_source _)]
      exact extChartAt_source_mem_nhds (f.mark a : N.M)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 h
    filter_upwards [Metric.ball_mem_nhds _ hδ] with w hw θ
    refine h ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_rot, ← mem_ball_iff_norm]
    exact hw
  filter_upwards [γ.eventually_isLate hr, (f.arrival γ).eventually_isLate hr',
    hw (mem_nhdsWithin_of_mem_nhds hV),
    hw (eventually_lineMap_ne (f.hasFDerivAt_chartMap a) (f.det_deriv_ne_zero a)),
    hw (mem_nhdsWithin_of_mem_nhds (eventually_lineMap_mem
      (f.hasFDerivAt_chartMap a).continuousAt (Metric.isOpen_ball.mem_nhds hU)))]
    with t h h' h₀ h₁ h₂
  refine ⟨h, h', ?_⟩
  have hm := h.2 t le_rfl h.1
  have hm' := h'.2 t le_rfl h'.1
  let w := c (γ.1 t)
  have hw' : f.chartMap a w = c' (f.toFun (γ.1 t)) := f.chartMap_apply hm.1
  let y : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := fun z =>
    AffineMap.lineMap (f.chartMap a (c a + rot (spinSign a * (2 * Real.pi * z.2)) (w - c a)))
      (f.chartMap a (c a) + rot (SignType.sign (f.deriv a).det * (spinSign a *
        (2 * Real.pi * z.2))) (f.chartMap a w - f.chartMap a (c a))) (z.1 : ℝ)
  have hyp : ∀ z, c'.symm (y z) ∈ punctured (f.mark a) r' := fun z => by
    have := symm_mem_punctured hr' (w := y z - c' (f.mark a)) ⟨?_, ?_⟩
    · rwa [add_sub_cancel] at this
    · exact norm_pos_iff.2 (sub_ne_zero.2 (hy ▸ h₁ _ _ z.1.2))
    · exact mem_ball_iff_norm.1 (h₂ _ _ _ z.1.2)
  have hc : ∀ s : unitInterval, c a + rot (spinSign a * (2 * Real.pi * s)) (w - c a) ∈ c.target :=
    fun s => (hr.2 _ (by rw [mem_ball_iff_norm, add_sub_cancel_left, norm_rot]; exact hm.2.2)).1
  have hyc : Continuous y := by
    have hA : Continuous fun s : unitInterval => c.symm
        (c a + rot (spinSign a * (2 * Real.pi * s)) (w - c a)) :=
      (continuousOn_extChartAt_symm (a : M.M)).comp_continuous (continuous_const.add
        (continuous_rot.comp (f := fun s : unitInterval =>
          (spinSign a * (2 * Real.pi * s), w - c a)) (by fun_prop))) hc
    have hB := (continuousOn_extChartAt (f.mark a : N.M)).comp_continuous
      (f.isLocalDiffeomorph.contMDiff.continuous.comp hA) fun s => h₀ _
    have hC := continuous_rot.comp (f := fun s : unitInterval =>
      ((SignType.sign (f.deriv a).det : ℝ) * (spinSign a * (2 * Real.pi * s)),
        f.chartMap a w - f.chartMap a (c a))) (by fun_prop)
    exact Continuous.lineMap (hB.comp continuous_snd)
      (continuous_const.add (hC.comp continuous_snd)) (by fun_prop)
  have hyA : ∀ s, c'.symm (y (0, s)) =
      f.toFun (turn (a : M.M) (γ.1 t) (spinSign a * (2 * Real.pi * s))) := fun s => by
    simp only [y, Set.Icc.coe_zero, AffineMap.lineMap_apply_zero]
    exact c'.left_inv (h₀ _)
  have hyB : ∀ s, c'.symm (y (1, s)) = turn (f.mark a : N.M) ((f.arrival γ).1 t)
      (spinSign (f.mark a) * (2 * Real.pi * s)) := fun s => by
    simp only [y, Set.Icc.coe_one, AffineMap.lineMap_apply_one]
    rw [← mul_assoc, f.sign_det_mul_spinSign, hw', hy]
    rfl
  have hcos : ∀ s : unitInterval, s = 0 ∨ s = 1 → Real.cos (2 * Real.pi * s) = 1 := by
    rintro _ (rfl | rfl) <;> simp
  refine ⟨⟨⟨⟨fun z => ⟨c'.symm (y z), punctured_subset hr' (hyp z)⟩, ?_⟩, fun s => ?_, fun s => ?_⟩,
    fun t' s hs => ?_⟩⟩
  · exact ((continuousOn_extChartAt_symm (f.mark a : N.M)).comp_continuous hyc fun z =>
      (hr'.2 _ (h₂ _ _ _ z.1.2)).1).subtype_mk _
  · exact Subtype.ext (hyA s)
  · exact Subtype.ext (hyB s)
  · have h₃ := rot_of_cos_eq_one ((cos_spinSign_mul a _).trans (hcos s hs)) (w - c a)
    have h₄ := rot_of_cos_eq_one ((cos_spinSign_mul (f.mark a) _).trans (hcos s hs))
      (f.chartMap a w - f.chartMap a (c a))
    rw [← f.sign_det_mul_spinSign, mul_assoc] at h₄
    have h₅ : y (t', s) = y (0, s) := by
      simp only [y, h₃, h₄, add_sub_cancel, AffineMap.lineMap_same_apply]
    exact Subtype.ext ((congrArg c'.symm h₅).trans (hyA s))

/-- An isomorphism of marked surfaces carries the element `μ_γ` of a path `γ` to that of its
image. -/
theorem isMeridian_map {γ : M.Arrival p a} {μ : M.Loop p} (h : γ.IsMeridian μ) :
    (f.arrival γ).IsMeridian (f.loop μ) := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  obtain ⟨r, hr⟩ := exists_isSmall a
  obtain ⟨r', hr'⟩ := exists_isSmall (f.mark a)
  obtain ⟨t, ht, ht', H⟩ := (f.eventually_map_spin hr hr' γ).exists
  rw [h.eq_around hr ht]
  refine (congrArg _ ?_).mp ((f.arrival γ).isMeridian_around hr' ht')
  refine Path.Homotopic.Quotient.eq.2 ?_
  have h₁ := (Path.Homotopic.refl ((γ.cut t ht.1).map f.offMarks.continuous)).hcomp H.symm
  have h₂ := h₁.hcomp (.refl ((γ.cut t ht.1).map f.offMarks.continuous).symm)
  rwa [← Path.map_trans, Path.map_symm, ← Path.map_trans] at h₂

theorem meridian_track (γ : M.Track p a) : (f.track γ).meridian = f.loop γ.meridian := by
  induction γ using Quot.ind with | mk γ =>
  exact Track.isMeridian_iff.1 (f.isMeridian_map (Track.isMeridian_iff (γ := γ).2 rfl))

end FurtherTheory.GraphHQFT.MarkedSurface.IsoOnto
