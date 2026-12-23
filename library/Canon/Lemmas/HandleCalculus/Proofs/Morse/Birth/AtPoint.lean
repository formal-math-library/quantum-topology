/-
A birth inserted near a regular point of a Morse function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Move
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Births at regular points, in dimension `n + 1`

Near a regular point a function is, up to a constant, the first coordinate of a chart.  Read
through the coordinates `flatCoord` and rescaled it is the regular model of a birth, so a birth of
any two adjacent indices can be inserted in any neighbourhood of the point.

## Main results

* `HandleCalculus.exists_chart_apply_zero_eq`: the first coordinate of a chart;
* `HandleCalculus.exists_isBirth_of_not_isCriticalPoint`: the birth at a regular point.
-/

noncomputable section

open Set Filter Function Metric Canon
open HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] {G : M → ℝ}
  {x : M}

/-- Near a regular point a smooth function is its value there plus the first coordinate of a
chart centred at the point. -/
theorem exists_chart_apply_zero_eq (hG : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G)
    (hx : ¬IsCriticalPoint (𝓡 (n + 1)) G x) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M, x ∈ e.source ∧ e x = 0 ∧
      ∀ z ∈ e.source, G z = G x + e z 0 := by
  set c := chartAt (Space n) x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxc : x ∈ c.source := mem_chart_source _ x
  set g : Space n → ℝ := G ∘ c.symm
  have hg : ContDiffOn ℝ ∞ g c.target := (hG.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas hc)).contDiffOn
  set p := c x
  have hp : p ∈ c.target := c.map_source hxc
  set L := fderiv ℝ g p
  have hL : L ≠ 0 := fun h0 => hx <| by
    rw [isCriticalPoint_iff_fderiv_extend_eq_zero hc hxc BoundarylessManifold.isInteriorPoint
      (hG.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt]
    simpa [g, L, p] using h0
  obtain ⟨i, hi⟩ : ∃ i, L (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra! h
    refine hL (ContinuousLinearMap.ext fun v => ?_)
    rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v, map_sum]
    simp [h]
  -- the function and all coordinates but one
  set F : Space n → Space n := fun y =>
    WithLp.toLp 2 (Fin.cons (g y - g p) fun k => y (i.succAbove k) - p (i.succAbove k))
  have hF : ContDiffOn ℝ ∞ F c.target := by
    refine contDiffOn_euclidean.2 fun l => ?_
    refine Fin.cases ?_ (fun k => ?_) l
    · simpa [F] using hg.sub contDiffOn_const
    · simp only [F, Fin.cons_succ]
      fun_prop
  let A₀ : Space n →L[ℝ] Space n :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (Fin.cons L fun k => EuclideanSpace.proj (i.succAbove k)))
  have hA₀ : ∀ v, A₀ v = WithLp.toLp 2 (Fin.cons (L v) fun k => v (i.succAbove k)) := fun v => by
    ext l
    refine Fin.cases ?_ (fun k => ?_) l <;> simp [A₀]
  have hinj : Injective A₀ := by
    refine (injective_iff_map_eq_zero A₀).2 fun v hv => ?_
    rw [hA₀] at hv
    have h0 : L v = 0 := by simpa using congrArg (fun w : Space n => w 0) hv
    have hk : ∀ k, v (i.succAbove k) = 0 := fun k => by
      simpa using congrArg (fun w : Space n => w k.succ) hv
    have hv' : v = v i • EuclideanSpace.single i (1 : ℝ) := by
      ext l
      rcases eq_or_ne l i with rfl | hl
      · simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
        simp [hk k, Fin.succAbove_ne]
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hi] at h0
    rw [hv', h0, zero_smul]
  let A : Space n ≃L[ℝ] Space n :=
    (LinearEquiv.ofInjectiveEndo A₀.toLinearMap hinj).toContinuousLinearEquiv
  have hgd : DifferentiableAt ℝ g p :=
    (hg.contDiffAt (c.open_target.mem_nhds hp)).differentiableAt (by simp)
  have hA : HasFDerivAt F (A : Space n →L[ℝ] Space n) p := by
    have h : HasFDerivAt F A₀ p := by
      refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun l => hasFDerivWithinAt_univ.2 ?_)
      refine Fin.cases ?_ (fun k => ?_) l
      · refine ((hgd.hasFDerivAt.sub_const (g p)).congr_fderiv ?_).congr_of_eventuallyEq ?_
        · ext v; simp [hA₀, L]
        · exact .of_forall fun y => by simp [F]
      · refine (((EuclideanSpace.proj (i.succAbove k) : Space n →L[ℝ] ℝ).hasFDerivAt.sub_const
          (p (i.succAbove k))).congr_fderiv ?_).congr_of_eventuallyEq ?_
        · ext v; simp [hA₀]
        · exact .of_forall fun y => by simp [F]
    exact h
  obtain ⟨Γ, hpΓ, hΓV, hΓF, hΓ, hΓs⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn c.open_target hp hF hA
  refine ⟨c.trans Γ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
    ⟨hxc, hpΓ⟩, ?_, fun z hz => ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.2 hΓ).comp
      ((contMDiffOn_of_mem_maximalAtlas hc).mono fun z hz => hz.1) fun z hz => hz.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      ((contMDiffOn_iff_contDiffOn.2 hΓs).mono fun z hz => hz.1) fun z hz => hz.2
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hΓF]
    ext l
    refine Fin.cases ?_ (fun k => ?_) l <;> simp [F, p]
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hΓF]
    simp [F, g, p, c.left_inv hz.1, c.left_inv hxc]

variable [T2Space M]

/-- **A birth of any two adjacent indices is inserted near a regular point.** -/
theorem exists_isBirth_of_not_isCriticalPoint (hG : IsMorseFunction (𝓡 (n + 1)) G)
    (hx : ¬IsCriticalPoint (𝓡 (n + 1)) G x) {V : Set M} (hV : V ∈ 𝓝 x) {j : ℕ} (hj : j ≤ n) :
    ∃ (a : ℝ) (ψ : OpenPartialHomeomorph M (Space n)) (G' : M → ℝ),
      IsBirth G G' j a (G x) ψ ∧ IsMorseFunction (𝓡 (n + 1)) G' ∧ ψ.source ⊆ V ∧
        x ∈ ψ.source := by
  obtain ⟨e₀, he₀, hxe₀, he0, hGe₀⟩ := exists_chart_apply_zero_eq hG.1 hx
  set e := e₀.restr (interior V)
  have hes : e.source = e₀.source ∩ interior V := e₀.restr_source' _ isOpen_interior
  have he : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
    restr_mem_maximalAtlas _ he₀ isOpen_interior
  have hxe : x ∈ e.source := hes ▸ ⟨hxe₀, mem_interior_iff_mem_nhds.2 hV⟩
  have h0t : (0 : Space n) ∈ e.target := he0 ▸ e.map_source hxe
  set S := flatCoord (n := n) (morseSign j) with hS
  -- a small scale
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ closedBall (0 : Space n) 128, r • S y ∈ e.target :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun r y => r • S y ∈ e.target) fun y _ => by
      have hcont : Continuous fun w : ℝ × Space n => w.1 • S w.2 := by fun_prop
      refine (hcont.tendsto (0, y)).eventually (?_ : e.target ∈ 𝓝 ((0 : ℝ) • S y))
      rw [zero_smul]
      exact e.open_target.mem_nhds h0t
  obtain ⟨r, hr, hr0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hr0 : 0 < r := hr0
  -- the coordinates of the regular model
  let T : Space n ≃ₜ Space n := (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne')).trans S.symm
  have hT : ∀ y, T y = S.symm (r⁻¹ • y) := fun y => rfl
  have hTs : ∀ y, T.symm y = r • S y := fun y => by simp [T, Homeomorph.smulOfNeZero, Units.smul_def]
  set ψ := e.transHomeomorph T
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M := by
    refine transHomeomorph_mem_maximalAtlas_of_contDiff he T ?_ ?_
    · exact (contDiff_flatCoord_symm (morseSign j)).comp (contDiff_id.const_smul r⁻¹)
    · rw [show ⇑T.symm = fun y => r • S y from funext hTs]
      exact (contDiff_flatCoord (morseSign j)).const_smul r
  have hsrc : ψ.source = e.source := rfl
  have hball : closedBall 0 128 ⊆ ψ.target := fun y hy => by
    show T.symm y ∈ e.target
    rw [hTs]
    exact hr y hy
  have hflat : ∀ z ∈ e.source, G z = r * flat (morseSign j) (ψ z) + G x := fun z hz => by
    rw [show ψ z = S.symm (r⁻¹ • e z) from rfl, ← flatCoord_apply_zero (s := morseSign j), ← hS,
      S.apply_symm_apply, hGe₀ z (hes ▸ hz).1]
    simp [hr0.ne', e, add_comm]
  -- the function with the birth
  set G' : M → ℝ := fun z => G z + ψ.source.indicator
    (fun z => r * (height (morseSign j) 0 (ψ z) - flat (morseSign j) (ψ z))) z
  have hb : IsBirth G G' j r (G x) ψ := by
    refine ⟨hj, hr0, hψ, hball, fun z hz => hflat z hz, fun z hz => ?_, fun z hz => by
      simp [G', hz]⟩
    simp only [G', indicator_of_mem hz, hflat z (hsrc ▸ hz)]
    ring
  have hsmooth : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G' := by
    refine hG.1.add ((contMDiff_indicator_chart hψ
      (X := fun q => r * (height (morseSign j) 0 q.2 - flat (morseSign j) q.2)) ?_
      (isCompact_closedBall (0 : Space n) 46)
      ((closedBall_subset_closedBall (by norm_num)).trans hball) fun _ y _ hy => ?_).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id))
    · have := contDiff_height (morseSign (n := n) j) 0
      have := contDiff_flat (morseSign (n := n) j)
      exact ContDiff.contDiffOn (by fun_prop)
    · have h46 : 46 < ‖y‖ := by simpa using hy
      rw [height_zero_eq_flat _ (by nlinarith), sub_self, mul_zero]
  refine ⟨r, ψ, G', hb, ?_, ?_, hxe⟩
  · exact isMorseFunction_of_height (morseSign_sq j) hr0.ne' hψ hsmooth hG
      (fun z hz => hb.eq_height z hz) fun z hz => hb.eventuallyEq_of_notMem hz
  · rw [hsrc, hes]
    exact inter_subset_right.trans interior_subset

end HandleCalculus

end
