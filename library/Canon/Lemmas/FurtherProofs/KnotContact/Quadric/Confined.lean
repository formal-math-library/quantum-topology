/-
Holomorphic discs stay in the ball of their boundary.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Barrier
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Convex
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Discs are confined to a ball

Let the balls larger than a given one be convex for an almost complex structure.  If the boundary of
a punctured disc and the cylinders at its ends lie over the ball, then so does the disc: otherwise
the distance from the origin has a maximum inside, and the disc is constant by the maximum
principle.

## Main results

* `KnotContact.IsDisc.norm_fst_le`: the statement for all discs.
* `KnotContact.LinkDisc.norm_fst_le`: discs on the link stay in a ball outside which the structure
  is standard.
* `KnotContact.LinkDisc.norm_fst_le_of_quadricStructure`: for the structures between that of the
  quadric and the standard one every ball that contains the link will do.
-/

open Set Filter Topology HolomorphicCurve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- Near an end a map is in every ball that is larger than one that contains the cylinder. -/
theorem IsAsymptoticToCylinder.exists_norm_fst_lt {u U : ℂ → Phase} {x σ ρ ρ' : ℝ}
    (h : IsAsymptoticToCylinder u x σ U) (hU : ∀ w ∈ endStrip, ‖(U w).1‖ ≤ ρ) (hρ : ρ < ρ') :
    ∃ R : ℝ, ∀ z ∈ upperHalf, z ≠ x → R ≤ σ * Real.log ‖z - x‖ → ‖(u z).1‖ < ρ' := by
  obtain ⟨a, -, hg⟩ := h
  obtain ⟨δ, hδ, C, R, hC⟩ := hg 0
  simp only [norm_iteratedFDerivWithin_zero] at hC
  have h0 : Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds (sub_pos.2 hρ)))
  refine ⟨max R R', fun z hz hzx hR => ?_⟩
  have h1 : Complex.log (z - x) ∈ endStrip := by
    refine ⟨?_, Complex.log_im_le_pi _⟩
    have : 0 ≤ z.im := hz
    rw [Complex.log_im, Complex.arg_nonneg_iff]
    simpa using this
  have h2 : x + Complex.exp (Complex.log (z - x)) = z := by
    rw [Complex.exp_log (sub_ne_zero.2 hzx)]
    ring
  have h3 := hC _ h1 (by rw [Complex.log_re]; exact (le_max_left _ _).trans hR)
  rw [h2, Complex.log_re] at h3
  have h4 := (norm_fst_le _).trans h3
  have h5 := hR' _ ((le_max_right _ _).trans hR)
  have h6 := hU _ h1
  have h7 := norm_sub_norm_le (u z).1 (U (Complex.log (z - x))).1
  linarith

/-- The maximum of `‖q‖` is attained if it is larger than on the boundary and at the ends. -/
theorem IsDisc.exists_max {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {n : ℕ} {x : Fin n → ℝ}
    {u top : ℂ → Phase} {ends : Fin n → ℂ → Phase} {ρ : ℝ} (D : IsDisc L J x u top ends)
    (hL : ∀ y ∈ L, ‖y.1‖ ≤ ρ) (htop : ∀ w ∈ endStrip, ‖(top w).1‖ ≤ ρ)
    (hends : ∀ i, ∀ w ∈ endStrip, ‖(ends i w).1‖ ≤ ρ) {z₁ : ℂ} (hz₁ : z₁ ∈ puncturedHalf x)
    (h : ρ < ‖(u z₁).1‖) :
    ∃ z₀ : ℂ, 0 < z₀.im ∧ ρ < ‖(u z₀).1‖ ∧ ∀ z ∈ puncturedHalf x, ‖(u z).1‖ ≤ ‖(u z₀).1‖ := by
  obtain ⟨R, hR⟩ := D.asymptotic_top.exists_norm_fst_lt htop h
  choose r hr using fun i => (D.asymptotic i).exists_norm_fst_lt (hends i) h
  set A : Set ℂ := {z | 0 ≤ z.im} ∩ Metric.closedBall 0 (Real.exp R) ∩
    ⋂ i, {z | Real.exp (-r i) ≤ ‖z - x i‖} with hA
  have hAc : IsCompact A := by
    refine ((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const
      Complex.continuous_im)).inter_right (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    fun_prop
  have hAx : A ⊆ puncturedHalf x := fun z hz => ⟨hz.1.1, fun i e => by
    have := mem_iInter.1 hz.2 i
    rw [e] at this
    simp [Real.exp_pos _ |>.not_ge] at this⟩
  have hout : ∀ z ∈ puncturedHalf x, z ∉ A → ‖(u z).1‖ < ‖(u z₁).1‖ := fun z hz hzA => by
    by_cases h1 : ‖z‖ ≤ Real.exp R
    · obtain ⟨i, hi⟩ : ∃ i, ‖z - x i‖ < Real.exp (-r i) := by
        by_contra! h2
        exact hzA ⟨⟨hz.1, mem_closedBall_zero_iff.2 h1⟩, mem_iInter.2 h2⟩
      have h2 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (sub_ne_zero.2 (hz.2 i)))).2 hi
      exact hr i z hz.1 (hz.2 i) (by linarith)
    · have h2 : z ≠ (0 : ℝ) := fun e => h1 (by simp [e, Real.exp_nonneg])
      refine hR z hz.1 h2 ?_
      rw [one_mul, Complex.ofReal_zero, sub_zero, Real.le_log_iff_exp_le (by simpa using h2)]
      exact (not_le.1 h1).le
  have hz₁A : z₁ ∈ A := by
    by_contra h1
    exact (hout z₁ hz₁ h1).false
  obtain ⟨z₀, hz₀, hmax⟩ := hAc.exists_isMaxOn ⟨z₁, hz₁A⟩
    ((continuous_fst.norm).comp_continuousOn (D.contDiffOn.continuousOn.mono hAx))
  have h1 : ‖(u z₁).1‖ ≤ ‖(u z₀).1‖ := hmax hz₁A
  refine ⟨z₀, ?_, h.trans_le h1, fun z hz => ?_⟩
  · refine lt_of_le_of_ne hz₀.1.1 fun e => ?_
    have e1 : z₀ = (z₀.re : ℂ) := Complex.ext rfl e.symm
    have h2 := hL _ (D.boundary z₀.re fun i hi => (hAx hz₀).2 i (by rw [e1, hi]))
    rw [← e1] at h2
    linarith
  · by_cases hzA : z ∈ A
    · exact hmax hzA
    · exact (hout z hz hzA).le.trans h1

/-- **Discs stay in the ball of their boundary** if larger balls are convex. -/
theorem IsDisc.norm_fst_le {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {n : ℕ} {x : Fin n → ℝ}
    {u top : ℂ → Phase} {ends : Fin n → ℂ → Phase} {ρ : ℝ} (D : IsDisc L J x u top ends)
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hJJ : ∀ x : Phase, x.2 ≠ 0 → ∀ v, J x (J x v) = -v)
    (hL : ∀ y ∈ L, ‖y.1‖ ≤ ρ)
    (hc : ∀ y : Phase, y.2 ≠ 0 → ρ < ‖y.1‖ → IsConvexAt J (fun y => ‖y.1‖ ^ 2) y)
    (htop : ∀ w ∈ endStrip, ‖(top w).1‖ ≤ ρ) (hends : ∀ i, ∀ w ∈ endStrip, ‖(ends i w).1‖ ≤ ρ) :
    ∀ z ∈ puncturedHalf x, ‖(u z).1‖ ≤ ρ := by
  intro z₁ hz₁
  by_contra! h
  obtain ⟨z₀, hz₀, h0, hmax⟩ := D.exists_max hL htop hends hz₁ h
  set Ω : Set ℂ := {z | 0 < z.im} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩx : Ω ⊆ puncturedHalf x := fun z hz => ⟨le_of_lt hz, fun i e => by simp [hΩ, e] at hz⟩
  have hu : IsHolomorphicOn J u Ω := ⟨D.contDiffOn.mono hΩx, fun z hz => by
    have h1 : upperHalf ∈ 𝓝 z := mem_of_superset (hΩo.mem_nhds hz) fun w hw => (hΩx hw).1
    simpa only [fderivWithin_of_mem_nhds h1] using D.holomorphic z (hΩx hz)⟩
  have hloc : ∀ z ∈ Ω, ‖(u z).1‖ = ‖(u z₀).1‖ → ∀ᶠ w in 𝓝 z, u w = u z := fun z hz e => by
    refine hu.eventually_eq_of_isConvexAt (f := fun y => ‖y.1‖ ^ 2) (U := {x : Phase | x.2 ≠ 0}) hΩo
      (isOpen_ne.preimage continuous_snd) (fun w hw => D.fibre_ne_zero w (hΩx hw)) hJ hJJ
      (contDiff_fst.norm_sq ℝ).contDiffOn hz (hc _ (D.fibre_ne_zero z (hΩx hz)) (by rwa [e])) ?_
    intro w hw
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax w (hΩx hw)) 2
  have hsub : Ω ⊆ interior (Ω ∩ {z | u z = u z₀}) := by
    have hmem : ∀ z ∈ Ω, u z = u z₀ → z ∈ interior (Ω ∩ {z | u z = u z₀}) := fun z hz e =>
      mem_interior_iff_mem_nhds.2 <| inter_mem (hΩo.mem_nhds hz) <|
        (hloc z hz (by rw [e])).mono fun w hw => hw.trans e
    refine (convex_halfSpace_im_gt 0).isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨z₀, hz₀, hmem z₀ hz₀ rfl⟩ fun z hz => hmem z hz.2 ?_
    exact EqOn.of_subset_closure (g := fun _ => u z₀) (fun w hw => (interior_subset hw).2)
      (hu.1.continuousOn.mono inter_subset_right) continuousOn_const
      (subset_inter subset_closure fun w hw => (interior_subset hw).1) inter_subset_left hz
  have hall : EqOn u (fun _ => u z₀) (puncturedHalf x) := by
    refine EqOn.of_subset_closure (fun w hw => (interior_subset (hsub hw)).2)
      D.contDiffOn.continuousOn continuousOn_const hΩx fun z hz => ?_
    rw [hΩ, Complex.closure_setOfPred_lt_im]
    exact hz.1
  obtain ⟨s, hs⟩ := (finite_range x).infinite_compl.nonempty
  have hsx : ∀ i, s ≠ x i := fun i e => hs ⟨i, e.symm⟩
  refine (hL _ (D.boundary s hsx)).not_gt ?_
  rwa [hall ⟨by simp, fun i => by exact_mod_cast hsx i⟩]

/-- The cylinders over chords lie over the balls that contain the link. -/
theorem LinkChord.norm_fst_cylinder_le {K : SpaceKnot} {p : Space} {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R)
    (hp : ‖p‖ ≤ R) (c : LinkChord K p) (b : Bool) {w : ℂ} (hw : w ∈ endStrip) :
    ‖(c.cylinder b w).1‖ ≤ R := by
  have h0 : ∀ y ∈ unitConormal K ∪ unitFibre p, y.1 ∈ Metric.closedBall (0 : Space) R := by
    rintro y (⟨s, hs, -⟩ | ⟨h, -⟩) <;> rw [mem_closedBall_zero_iff]
    exacts [hs ▸ hK s, h ▸ hp]
  obtain ⟨t, ht, h1⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
      (c.cylinder b w).1 = (1 - t) • c.start.1 + t • (reebFlow c.length c.start).1 := by
    have hπ := Real.pi_pos
    refine ⟨(bif b then Real.pi * Complex.I - w else w).im / Real.pi, ?_, ?_⟩
    · rw [mem_Icc, le_div_iff₀ hπ, div_le_iff₀ hπ]
      cases b <;> simp <;> constructor <;> linarith [hw.1, hw.2]
    · simp only [LinkChord.cylinder, flowCylinder, reebFlow]
      module
  rw [h1]
  exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : Space) R (h0 _ c.start_mem)
    (h0 _ c.finish_mem) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _))

/-- Discs on the link stay in a ball that contains it if larger balls are convex. -/
theorem LinkDisc.norm_fst_le_of_isConvexAt {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R)
    (hp : ‖p‖ ≤ R)
    (hc : ∀ y : Phase, y.2 ≠ 0 → R < ‖y.1‖ → IsConvexAt J (fun y => ‖y.1‖ ^ 2) y) :
    ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ ≤ R := by
  refine D.isDisc.norm_fst_le D.cylindrical.contDiffOn D.cylindrical.apply_apply ?_ hc
    (fun w hw => D.top.norm_fst_cylinder_le hK hp _ hw)
    fun i w hw => (D.chord i).norm_fst_cylinder_le hK hp _ hw
  rintro y (⟨-, s, hs, -⟩ | ⟨h, -⟩)
  exacts [hs ▸ hK s, h ▸ hp]

/-- Discs on the link stay in a ball outside which the structure is standard. -/
theorem LinkDisc.norm_fst_le {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R) (hp : ‖p‖ ≤ R)
    (hJ : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v, J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) :
    ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ ≤ R := by
  refine D.norm_fst_le_of_isConvexAt hK hp fun y hy hR =>
    (isConvexAt_quadricStructure (k := fun _ => 0) contDiff_const (by simp)
      hy).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hy,
    (isOpen_lt continuous_const continuous_fst.norm).mem_nhds hR] with x hx hxR
  refine ContinuousLinearMap.ext fun v => ?_
  rw [hJ x hx hxR, quadricStructure_apply_of_eq_zero hx rfl]

/-- Discs on the link for the structures between that of the quadric and the standard one stay in
every ball that contains the link. -/
theorem LinkDisc.norm_fst_le_of_quadricStructure {K : SpaceKnot} {p : Space} {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (h : ∀ r, k r ∈ Icc (0 : ℝ) 1)
    (D : LinkDisc K p (quadricStructure fun q => k (‖q‖ ^ 2))) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R)
    (hp : ‖p‖ ≤ R) : ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ ≤ R :=
  D.norm_fst_le_of_isConvexAt hK hp fun _ hy _ => isConvexAt_quadricStructure hk h hy

end KnotContact

end
