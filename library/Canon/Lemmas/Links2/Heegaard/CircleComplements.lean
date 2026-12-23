/-
The complements of circles in the torus.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles

/-!
# The complements of circles in the torus

The torus of two angles stays connected without a meridian and without a longitude.  The projection
of the unit circle of the plane is a smoothly embedded circle that cuts off a disc.

## Main results

* `Published2.Heegaard.isConnected_compl_meridian`
* `Published2.Heegaard.isConnected_compl_longitude`
* `Published2.Heegaard.isSmoothEmbedding_smallCircle`
* `Published2.Heegaard.not_isPreconnected_compl_smallCircle`
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis.TorusCircles

namespace Published2.Heegaard

/-- A set is connected when each of its components contains the same point. -/
theorem isConnected_of_mem_component {X : Type*} [TopologicalSpace X] {A : Set X} {w : X}
    (hw : w ∈ A) (h : ∀ p ∈ A, w ∈ connectedComponentIn A p) : IsConnected A :=
  ⟨⟨w, hw⟩, isPreconnected_of_forall w fun p hp => ⟨_, connectedComponentIn_subset _ _, h p hp,
    mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩⟩

/-- Opposite points of the circle are different. -/
theorem neg_ne_self (c : Circle) : -c ≠ c := fun h =>
  Circle.coe_ne_zero c (by
    have h1 : -(c : ℂ) = c := congrArg (Subtype.val : Circle → ℂ) h
    linear_combination -h1 / 2)

/-- The torus without a meridian is connected. -/
theorem isConnected_compl_meridian (c : Circle) :
    IsConnected (⋃ i, range (meridianCurve c i))ᶜ :=
  isConnected_of_mem_component (w := AngleTorus.mk 1 (-c))
    (fun h => neg_ne_self c (mem_meridian.1 h))
    fun _ hp => mem_compl_meridian (neg_ne_self c) fun h => hp (mem_meridian.2 h)

/-- The torus without a longitude is connected. -/
theorem isConnected_compl_longitude (c : Circle) :
    IsConnected (⋃ i, range (longitudeCurve c i))ᶜ :=
  isConnected_of_mem_component (w := AngleTorus.mk (-c) 1)
    (fun h => neg_ne_self c (mem_longitude.1 h))
    fun _ hp => mem_compl_longitude (neg_ne_self c) fun h => hp (mem_longitude.2 h)

/-- The unit circle of the plane, projected to the torus. -/
noncomputable def smallCircle (_ : Fin 1) (z : Circle) : AngleTorus := AngleTorus.proj z

/-- The real and the imaginary part of a point of the unit disc are angles of size at most one. -/
theorem re_im_mem {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    z.re ∈ Icc (-1 : ℝ) 1 ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff] at hz
  exact ⟨abs_le.1 ((Complex.abs_re_le_norm z).trans hz),
    abs_le.1 ((Complex.abs_im_le_norm z).trans hz)⟩

/-- The projection is injective on the closed unit disc. -/
theorem injOn_proj : InjOn AngleTorus.proj (Metric.closedBall 0 1) := fun z hz w hw h => by
  have h1 : (1 : ℝ) - -1 < 2 * π := by linarith [Real.two_le_pi]
  exact Complex.ext
    (Circle.exp_injOn_Icc h1 (re_im_mem hz).1 (re_im_mem hw).1 (congrArg Prod.fst h))
    (Circle.exp_injOn_Icc h1 (re_im_mem hz).2 (re_im_mem hw).2 (congrArg Prod.snd h))

/-- The velocity of the small circle. -/
theorem velocity_smallCircle (i : Fin 1) (s : Circle) :
    velocity (smallCircle i) s = s * Complex.I := by
  refine AngleTorus.deriv_chartAt_of_eq_proj (φ := fun θ : ℝ => s * Complex.exp (θ * Complex.I))
    (fun θ => by simp [smallCircle, Circle.coe_exp]) ?_
  simpa using (((Complex.hasDerivAt_exp _).comp _
    ((hasDerivAt_id _).mul_const Complex.I)).comp_ofReal (z := (0 : ℝ))).const_mul (s : ℂ)

/-- The small circle is smoothly embedded. -/
theorem isSmoothEmbedding_smallCircle (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (smallCircle i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun z w h => Circle.ext (injOn_proj (by simp [Circle.norm_coe]) (by simp [Circle.norm_coe]) h))
    (AngleTorus.contMDiff_of_eq_proj (c := smallCircle i)
      (φ := fun θ : ℝ => Complex.exp (θ * Complex.I))
      (fun θ => by simp [smallCircle, Circle.coe_exp])
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
    fun s => by
      show velocity (smallCircle i) s ≠ 0
      rw [velocity_smallCircle]
      exact mul_ne_zero (Circle.coe_ne_zero s) Complex.I_ne_zero

/-- The disc misses the longitude through `-1`. -/
theorem proj_fst_ne {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    (AngleTorus.proj z).1 ≠ Circle.exp π := fun h => by
  have h1 := (re_im_mem hz).1
  have h2 := Circle.exp_injOn_Icc (a := -1) (b := π) (by linarith [Real.two_le_pi])
    ⟨h1.1, by linarith [h1.2, Real.two_le_pi]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h
  linarith [h1.2, Real.two_le_pi]

/-- The centre of the disc lies off the small circle. -/
theorem proj_zero_notMem : AngleTorus.proj 0 ∉ ⋃ i, range (smallCircle i) := fun h => by
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
  exact Circle.coe_ne_zero z (injOn_proj (by simp [Circle.norm_coe]) (by simp) hz)

/-- The small circle separates the torus. -/
theorem not_isPreconnected_compl_smallCircle :
    ¬ IsPreconnected (⋃ i, range (smallCircle i))ᶜ := by
  intro h
  have hA : IsOpen (AngleTorus.proj '' Metric.ball 0 1) := by
    have h1 : AngleTorus.proj '' Metric.ball 0 1 =
        (AngleTorus.chart (AngleTorus.mk 1 1)).symm '' Metric.ball 0 1 := by
      refine image_congr fun z _ => ?_
      rw [AngleTorus.chart_symm_eq_proj]
      simp [AngleTorus.mk]
    rw [h1]
    refine OpenPartialHomeomorph.isOpen_image_symm_of_subset_target _ Metric.isOpen_ball
      fun z hz => ?_
    obtain ⟨h2, h3⟩ := re_im_mem (Metric.ball_subset_closedBall hz)
    have hπ : Icc (-1 : ℝ) 1 ⊆ Ioo (-π) π :=
      Icc_subset_Ioo (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
    exact ⟨hπ h2, hπ h3⟩
  have hB : IsOpen (AngleTorus.proj '' Metric.closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image AngleTorus.continuous_proj).isClosed.isOpen_compl
  have hsub : (⋃ i, range (smallCircle i))ᶜ ⊆
      AngleTorus.proj '' Metric.ball 0 1 ∪ (AngleTorus.proj '' Metric.closedBall 0 1)ᶜ := by
    refine fun x hx => or_iff_not_imp_right.2 fun h0 => ?_
    obtain ⟨z, hz, rfl⟩ := not_not.1 h0
    exact ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 =>
      hx (mem_iUnion.2 ⟨0, ⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩)), rfl⟩
  have hπ : AngleTorus.proj π ∉ AngleTorus.proj '' Metric.closedBall 0 1 := by
    rintro ⟨z, hz, h1⟩
    exact proj_fst_ne hz ((congrArg Prod.fst h1).trans (by simp [AngleTorus.proj, AngleTorus.mk]))
  have hπ' : AngleTorus.proj π ∈ (⋃ i, range (smallCircle i))ᶜ := fun h1 => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h1
    exact hπ ⟨z, by simp [Circle.norm_coe], hz⟩
  obtain ⟨x, -, hx, hx'⟩ := h _ _ hA hB hsub ⟨_, proj_zero_notMem, 0, by simp, rfl⟩ ⟨_, hπ', hπ⟩
  exact hx' (image_mono Metric.ball_subset_closedBall hx)

end Published2.Heegaard
