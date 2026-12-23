/-
The boundary of a disc with one positive puncture on the unit conormal lift of a knot.
-/
import Canon.Lemmas.KnotContact.WeightUnique

/-!
# The boundary of a disc on the unit conormal lift

The boundary of a punctured disc gives piecewise continuous paths of points of the unit conormal
lift.  At a negative puncture the path goes from the end of the chord to its beginning, and at
infinity from its beginning to its end.

## Main definitions

* `KnotContact.ConeDisc.boundaryPoint`: the points of the lift.

## Main results

* `KnotContact.ConeDisc.continuousAt_boundaryPoint`: the path is continuous off the punctures.
* `KnotContact.ConeDisc.tendsto_boundaryPoint_left`: the limits at the punctures.
-/

open Filter Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- At an end of the boundary of a disc the unit covectors tend to an end of the chord. -/
theorem IsAsymptoticTo.tendsto_boundary {u : ℂ → Phase} {x σ τ : ℝ} {c : ReebChord K}
    (h : IsAsymptoticTo u x σ c) {F : Filter ℝ}
    (hF : ∀ R, ∀ᶠ s : ℝ in F, s ≠ x ∧ Complex.arg (s - x) = τ ∧ R ≤ σ * Real.log |s - x|) :
    Tendsto (fun s : ℝ ↦ ((u s).1, direction (u s))) F
      (𝓝 (reebFlow (τ / Real.pi * c.length) c.start)) := by
  have hz {s : ℝ} (hs : s ≠ x) : 0 ≤ ((s : ℂ) - x).im ∧ (s : ℂ) - x ≠ 0 ∧
      ‖(s : ℂ) - x‖ = |s - x| := by
    refine ⟨by simp, sub_ne_zero.2 fun e ↦ hs (Complex.ofReal_injective e), ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine Tendsto.prodMk_nhds ?_ ((tendsto_direction h (F := F.map (↑)) fun R ↦ ?_).comp
    tendsto_map)
  · obtain ⟨a, -, hd⟩ := h
    obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (g := fun s : ℝ ↦ C * Real.exp (-δ * (σ * Real.log |s - x|))) ?_ ?_)
    · filter_upwards [hF R] with s ⟨h₁, h₂, h₃⟩
      obtain ⟨h₄, h₅, h₆⟩ := hz h₁
      obtain ⟨hm, he, hre⟩ := exists_log_near h₄ h₅
      rw [h₆] at hre
      have := hC _ hm (by rwa [hre])
      rw [norm_iteratedFDerivWithin_zero, Prod.norm_def, he, add_sub_cancel, hre] at this
      refine le_trans (le_of_eq ?_) ((le_max_left _ _).trans this)
      simp [chordCylinder, Complex.log_im, h₂]
    · have ht : Tendsto (fun s : ℝ ↦ σ * Real.log |s - x|) F atTop :=
        tendsto_atTop.2 fun R ↦ (hF R).mono fun s hs ↦ hs.2.2
      simpa using ((Real.tendsto_exp_atBot.comp
        (ht.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)
  · refine eventually_map.2 ((hF R).mono fun s ⟨h₁, _, h₃⟩ ↦ ?_)
    obtain ⟨h₄, h₅, h₆⟩ := hz h₁
    exact ⟨h₄, sub_ne_zero.1 h₅, by rwa [h₆]⟩

/-- The flow for no time. -/
private theorem reebFlow_zero (x : Phase) : reebFlow 0 x = x := by
  simp [reebFlow]

/-- Near a point the logarithm of the distance is very negative. -/
private theorem eventually_le_neg_log (x R : ℝ) :
    ∀ᶠ s in 𝓝 x, s ≠ x → R ≤ -1 * Real.log |s - x| := by
  filter_upwards [ball_mem_nhds x (Real.exp_pos (-R))] with s hs h
  have := Real.log_lt_log (abs_pos.2 (sub_ne_zero.2 h)) hs
  rw [Real.log_exp] at this
  linarith

namespace ConeDisc

variable (D : ConeDisc K J)

/-- The point of the unit conormal lift on the ray of a boundary point of a disc. -/
def boundaryPoint (s : ℝ) : Phase :=
  ((D.toFun s).1, direction (D.toFun s))

/-- The boundary points are on the lift. -/
theorem boundaryPoint_mem {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) :
    D.boundaryPoint s ∈ unitConormal K := by
  obtain ⟨h, t, ht, ht'⟩ := D.boundary s hs
  refine ⟨t, ht, by simp [boundaryPoint, direction, norm_smul, h], ?_⟩
  simp [boundaryPoint, direction, real_inner_smul_left, ht']

/-- They depend continuously on the parameter. -/
theorem continuousAt_boundaryPoint {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) :
    ContinuousAt D.boundaryPoint s := by
  have hmem {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i e ↦ ht i (Complex.ofReal_injective e)⟩
  have hc : ContinuousAt (fun t : ℝ ↦ D.toFun t) s :=
    (D.contDiffOn _ (hmem hs)).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Complex.continuous_ofReal.continuousAt, (eventually_all.2 fun i ↦
        isOpen_compl_singleton.mem_nhds (hs i)).mono fun _ ht ↦ hmem ht⟩)
  exact hc.fst.prodMk ((hc.snd.norm.inv₀ (norm_ne_zero_iff.2 (D.fibre_ne_zero _ (hmem hs)))).smul
    hc.snd)

/-- Just before infinity the boundary is at the beginning of the positive chord. -/
theorem tendsto_boundaryPoint_atTop : Tendsto D.boundaryPoint atTop (𝓝 D.positive.start) := by
  have h := D.asymptotic_positive.tendsto_boundary (F := atTop) (τ := 0) fun R ↦ by
    filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop R]
      with s hs hs'
    refine ⟨hs.ne', ?_, by simpa using hs'⟩
    simpa using Complex.arg_ofReal_of_nonneg hs.le
  rwa [zero_div, zero_mul, reebFlow_zero] at h

/-- Just after infinity it is at the end of the positive chord. -/
theorem tendsto_boundaryPoint_atBot : Tendsto D.boundaryPoint atBot (𝓝 D.positive.finish) := by
  have h := D.asymptotic_positive.tendsto_boundary (F := atBot) (τ := Real.pi) fun R ↦ by
    filter_upwards [eventually_lt_atBot 0,
      (Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop).eventually_ge_atTop R] with s hs hs'
    refine ⟨hs.ne, ?_, by simpa [abs_of_neg hs] using hs'⟩
    simpa using Complex.arg_ofReal_of_neg hs
  rwa [div_self Real.pi_ne_zero, one_mul] at h

/-- Just after a negative puncture it is at the beginning of the chord. -/
theorem tendsto_boundaryPoint_right (i : Fin D.arity) :
    Tendsto D.boundaryPoint (𝓝[>] D.puncture i) (𝓝 (D.negative i).start) := by
  have h := (D.asymptotic_negative i).tendsto_boundary (F := 𝓝[>] D.puncture i) (τ := 0)
    fun R ↦ by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (eventually_le_neg_log (D.puncture i) R)] with s (hs : D.puncture i < s) hs'
      refine ⟨hs.ne', ?_, hs' hs.ne'⟩
      simpa using Complex.arg_ofReal_of_nonneg (sub_pos.2 hs).le
  rwa [zero_div, zero_mul, reebFlow_zero] at h

/-- Just before a negative puncture it is at the end of the chord. -/
theorem tendsto_boundaryPoint_left (i : Fin D.arity) :
    Tendsto D.boundaryPoint (𝓝[<] D.puncture i) (𝓝 (D.negative i).finish) := by
  have h := (D.asymptotic_negative i).tendsto_boundary (F := 𝓝[<] D.puncture i) (τ := Real.pi)
    fun R ↦ by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (eventually_le_neg_log (D.puncture i) R)] with s (hs : s < D.puncture i) hs'
      refine ⟨hs.ne, ?_, hs' hs.ne⟩
      simpa using Complex.arg_ofReal_of_neg (sub_neg.2 hs)
  rwa [div_self Real.pi_ne_zero, one_mul] at h

end ConeDisc

end KnotContact
