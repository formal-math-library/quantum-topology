/-
The depth of a cusp in horospherical coordinates.
-/
import Canon.Lemmas.Hyperbolic.Horospherical
import Canon.Lemmas.Hyperbolic.PinchedFilling.CuspCompact
import Canon.Lemmas.Hyperbolic.PinchedFilling.CuspDepth

/-!
# The depth of a cusp in horospherical coordinates

Let `S` be a complete hyperbolic structure on `X` and `C` a cusp chart of `S`. The depth
`C.depth` is a function on `X`; read in the horospherical coordinates `(r, x, y)` of `H³`, in which
the hyperbolic metric is `dr² + e^{2r} (dx² + dy²)`, it is of class `C¹` and its differential has
norm at most `1`. The same holds for the sum of the depths of finitely many pairwise disjoint
cusps, and the sublevel sets of such a sum are compact on the complement of the remaining cusps.
These are the hypotheses on the function `β` of `Riemannian.ParamAtlas.admits` and of
`Riemannian.IsComplete.of_lipschitz_proper`.

* `Hyperbolic.Horospherical.abs_fderiv_comp_log_t_le`: a `C¹` function with derivative bounded by
  `1` of the logarithm of the height, transported by an isometry of `H³`, has differential of norm
  at most `1`.
* `Hyperbolic.CompleteStructure.CuspChart.eventually_depth_proj`: near every point of `H³` the
  depth is zero or the depth profile of the logarithm of the height in a coordinate of the cusp.
* `Hyperbolic.CompleteStructure.CuspChart.contDiff_depth_proj_horo`,
  `Hyperbolic.CompleteStructure.CuspChart.abs_fderiv_depth_proj_horo_le`: regularity and the bound
  for one cusp.
* `Hyperbolic.CompleteStructure.contDiff_sum_depth_proj_horo`,
  `Hyperbolic.CompleteStructure.abs_fderiv_sum_depth_proj_horo_le`: the same for a finite sum.
* `Hyperbolic.CompleteStructure.isCompact_setOf_sum_depth_le`: properness.
-/

open Metric Set Topology
open scoped ContDiff

noncomputable section

namespace Hyperbolic

open Riemannian UpperHalfSpace

namespace Horospherical

/-- The square of the radial component of a vector is at most its square length in the metric
`dr² + e^{2r} (dx² + dy²)`. -/
theorem sq_apply_zero_le_warpedMetric (y w : E3) :
    w 0 ^ 2 ≤ warpedMetric Real.exp Real.exp y w w := by
  rw [warpedMetric_apply]
  nlinarith [mul_nonneg (sq_nonneg (Real.exp (y 0))) (mul_self_nonneg (w 1)),
    mul_nonneg (sq_nonneg (Real.exp (y 0))) (mul_self_nonneg (w 2))]

/-- The logarithm of the height of the image of a point under an isometry, in horospherical
coordinates. -/
theorem log_t_isometry_horo_symm (ψ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (y : E3) :
    Real.log (ψ (horo.symm y)).t = -(horo (ψ (horo.symm y)) 0) := by
  rw [horo_apply]
  simp

/-- A `C¹` function of the logarithm of the height, transported by an isometry of `H³`, is `C¹` in
horospherical coordinates. -/
theorem contDiff_comp_log_t {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (ψ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ContDiff ℝ 1 fun y : E3 => f (Real.log (ψ (horo.symm y)).t) := by
  have hT : ContDiff ℝ 1 fun y : E3 => horo (ψ (horo.symm y)) :=
    (contDiff_horo_isometry ψ).of_le (by simp)
  have e : (fun y : E3 => f (Real.log (ψ (horo.symm y)).t)) =
      fun y : E3 => f (-(coord 0 (horo (ψ (horo.symm y))))) := by
    funext y
    rw [log_t_isometry_horo_symm, coord_apply]
  rw [e]
  exact hf.comp ((coord 0).contDiff.comp hT).neg

/-- A `C¹` function of the logarithm of the height with derivative bounded by `1`, transported by
an isometry of `H³`, has differential of norm at most `1` for the metric
`dr² + e^{2r} (dx² + dy²)` of horospherical coordinates. -/
theorem abs_fderiv_comp_log_t_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf' : ∀ s, |deriv f s| ≤ 1)
    (ψ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (y v : E3) :
    |fderiv ℝ (fun y : E3 => f (Real.log (ψ (horo.symm y)).t)) y v| ≤
      √(warpedMetric Real.exp Real.exp y v v) := by
  obtain ⟨T, hT⟩ : ∃ T : E3 → E3, T = fun z : E3 => horo (ψ (horo.symm z)) := ⟨_, rfl⟩
  have hTd : HasFDerivAt T (fderiv ℝ T y) y := by
    have h := contDiff_horo_isometry ψ
    rw [← hT] at h
    exact (h.differentiable (by simp) y).hasFDerivAt
  have hfd : HasDerivAt f (deriv f (-(T y 0))) (-(T y 0)) :=
    (hf.differentiable (by simp) _).hasDerivAt
  have e : (fun y : E3 => f (Real.log (ψ (horo.symm y)).t)) = fun y : E3 => f (-(coord 0 (T y))) := by
    funext y
    rw [log_t_isometry_horo_symm, coord_apply, hT]
  have h1 : HasFDerivAt (fun y : E3 => -(coord 0 (T y))) (-((coord 0).comp (fderiv ℝ T y))) y :=
    ((coord 0).hasFDerivAt.comp y hTd).neg
  have h2 : HasFDerivAt (fun y : E3 => f (-(coord 0 (T y))))
      (deriv f (-(T y 0)) • -((coord 0).comp (fderiv ℝ T y))) y := hfd.comp_hasFDerivAt y h1
  rw [e, h2.fderiv]
  have hm := warpedMetric_horo_isometry ψ y v v
  rw [← hT] at hm
  have hsq := sq_apply_zero_le_warpedMetric (T y) (fderiv ℝ T y v)
  have hTy : horo (ψ (horo.symm y)) = T y := by rw [hT]
  rw [hTy] at hm
  rw [hm] at hsq
  refine Real.abs_le_sqrt ?_
  have h3 : (deriv f (-(T y 0)) • -((coord 0).comp (fderiv ℝ T y))) v =
      -(deriv f (-(T y 0)) * (fderiv ℝ T y v) 0) := by
    simp
  rw [h3, neg_sq, mul_pow]
  have h4 : deriv f (-(T y 0)) ^ 2 ≤ 1 := by
    have := hf' (-(T y 0))
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  calc deriv f (-(T y 0)) ^ 2 * (fderiv ℝ T y v) 0 ^ 2 ≤ 1 * (fderiv ℝ T y v) 0 ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = (fderiv ℝ T y v) 0 ^ 2 := one_mul _
    _ ≤ _ := hsq

end Horospherical

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

open Horospherical

/-- Above a point of the open cusp, the depth is, near the point, the depth profile of the
logarithm of the height in a coordinate obtained from the coordinate of the cusp by an element
of the group. -/
theorem CuspChart.exists_eventually_depth_proj_eq (C : S.CuspChart) {P₀ : UpperHalfSpace}
    (h : S.proj P₀ ∈ C.E '' {q | 1 < (q.2.2 : ℝ)}) :
    ∃ ψ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ᶠ P in 𝓝 P₀, C.depth (S.proj P) = depthProfile (Real.log (ψ P).t - 1 / 2) := by
  obtain ⟨q, hq, hqe⟩ := h
  obtain ⟨Q₀, hQ₀, hE⟩ := C.exists_proj_eq_apply q
  rw [hqe] at hE
  obtain ⟨γ, hγ, hγP⟩ := S.proj_eq_iff_exists_mem.1 hE
  refine ⟨(γ * moebius C.g)⁻¹, ?_⟩
  have hψ0 : ((γ * moebius C.g)⁻¹ P₀).t = q.2.2 := by
    rw [← hγP, ← hQ₀]
    exact congrArg UpperHalfSpace.t ((γ * moebius C.g).symm_apply_apply Q₀)
  have hcont : Continuous fun P : UpperHalfSpace => ((γ * moebius C.g)⁻¹ P).t :=
    (continuous_snd.comp continuous_coords).comp (γ * moebius C.g)⁻¹.continuous
  have hev : ∀ᶠ P in 𝓝 P₀, 1 < ((γ * moebius C.g)⁻¹ P).t :=
    hcont.continuousAt.eventually (lt_mem_nhds (by
      show 1 < ((γ * moebius C.g)⁻¹ P₀).t
      rw [hψ0]
      exact hq))
  filter_upwards [hev] with P hP
  have hPP : γ (C.g • ((γ * moebius C.g)⁻¹ P)) = P := (γ * moebius C.g).apply_symm_apply P
  have := C.depth_proj hγ hP.le
  rw [hPP] at this
  exact this

/-- Away from the part of the cusp above height `e^{1/2}`, the depth vanishes near the point. -/
theorem CuspChart.eventually_depth_eq_zero (C : S.CuspChart) {x₀ : X}
    (h : x₀ ∉ C.E '' {q | Real.exp (1 / 2) ≤ (q.2.2 : ℝ)}) :
    ∀ᶠ x in 𝓝 x₀, C.depth x = 0 := by
  have hcl : IsClosed (C.E '' {q | Real.exp (1 / 2) ≤ (q.2.2 : ℝ)}) :=
    C.isClosedEmbedding.isClosedMap _
      (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  filter_upwards [hcl.isOpen_compl.mem_nhds h] with x hx
  refine C.depth_of_notMem fun hmem => hx ?_
  obtain ⟨q, hq, rfl⟩ := hmem
  exact ⟨q, le_of_lt (show Real.exp (1 / 2) < (q.2.2 : ℝ) from hq), rfl⟩

/-- Near every point of `H³` the depth of a cusp is either zero or the depth profile of the
logarithm of the height in a coordinate of the cusp. -/
theorem CuspChart.eventually_depth_proj (C : S.CuspChart) (P₀ : UpperHalfSpace) :
    (∀ᶠ P in 𝓝 P₀, C.depth (S.proj P) = 0) ∨
      ∃ ψ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        ∀ᶠ P in 𝓝 P₀, C.depth (S.proj P) = depthProfile (Real.log (ψ P).t - 1 / 2) := by
  by_cases h : S.proj P₀ ∈ C.E '' {q | 1 < (q.2.2 : ℝ)}
  · exact Or.inr (C.exists_eventually_depth_proj_eq h)
  · refine Or.inl (S.proj_continuous.continuousAt.eventually (C.eventually_depth_eq_zero ?_))
    rintro ⟨q, hq, hqe⟩
    exact h ⟨q, lt_of_lt_of_le (Real.one_lt_exp_iff.2 (by norm_num))
      (show Real.exp (1 / 2) ≤ (q.2.2 : ℝ) from hq), hqe⟩

/-- The function `s ↦ depthProfile (s - 1 / 2)` is continuously differentiable. -/
theorem contDiff_depthProfile_sub : ContDiff ℝ 1 fun s : ℝ => depthProfile (s - 1 / 2) :=
  contDiff_depthProfile.comp (contDiff_id.sub contDiff_const)

/-- The derivative of the function `s ↦ depthProfile (s - 1 / 2)` has absolute value at most `1`. -/
theorem abs_deriv_depthProfile_sub_le (s : ℝ) :
    |deriv (fun s : ℝ => depthProfile (s - 1 / 2)) s| ≤ 1 := by
  have h : HasDerivAt (fun s : ℝ => depthProfile (s - 1 / 2)) (deriv depthProfile (s - 1 / 2)) s := by
    have h1 : HasDerivAt depthProfile (deriv depthProfile (s - 1 / 2)) (s - 1 / 2) :=
      (contDiff_depthProfile.differentiable (by simp) _).hasDerivAt
    have h2 := h1.comp s ((hasDerivAt_id s).sub_const (1 / 2))
    rw [mul_one] at h2
    exact h2
  rw [h.deriv]
  exact abs_deriv_depthProfile_le _

/-- The depth of a cusp, read in horospherical coordinates of `H³`, is of class `C¹`. -/
theorem CuspChart.contDiff_depth_proj_horo (C : S.CuspChart) :
    ContDiff ℝ 1 fun y : E3 => C.depth (S.proj (horo.symm y)) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  rcases C.eventually_depth_proj (horo.symm y₀) with h | ⟨ψ, h⟩
  · have h' : (fun y : E3 => C.depth (S.proj (horo.symm y))) =ᶠ[𝓝 y₀] fun _ => (0 : ℝ) :=
      horo.symm.continuous.continuousAt.eventually h
    exact contDiffAt_const.congr_of_eventuallyEq h'
  · have h' : (fun y : E3 => C.depth (S.proj (horo.symm y))) =ᶠ[𝓝 y₀]
        fun y : E3 => depthProfile (Real.log (ψ (horo.symm y)).t - 1 / 2) :=
      horo.symm.continuous.continuousAt.eventually h
    exact (contDiff_comp_log_t contDiff_depthProfile_sub ψ).contDiffAt.congr_of_eventuallyEq h'

/-- The differential of the depth of a cusp, read in horospherical coordinates of `H³`, has norm
at most `1` for the hyperbolic metric `dr² + e^{2r} (dx² + dy²)`. -/
theorem CuspChart.abs_fderiv_depth_proj_horo_le (C : S.CuspChart) (y v : E3) :
    |fderiv ℝ (fun y : E3 => C.depth (S.proj (horo.symm y))) y v| ≤
      √(warpedMetric Real.exp Real.exp y v v) := by
  rcases C.eventually_depth_proj (horo.symm y) with h | ⟨ψ, h⟩
  · have h' : (fun y : E3 => C.depth (S.proj (horo.symm y))) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      horo.symm.continuous.continuousAt.eventually h
    rw [h'.fderiv_eq]
    simp
  · have h' : (fun y : E3 => C.depth (S.proj (horo.symm y))) =ᶠ[𝓝 y]
        fun y : E3 => depthProfile (Real.log (ψ (horo.symm y)).t - 1 / 2) :=
      horo.symm.continuous.continuousAt.eventually h
    rw [h'.fderiv_eq]
    exact abs_fderiv_comp_log_t_le contDiff_depthProfile_sub abs_deriv_depthProfile_sub_le ψ y v

/-- The depth of a cusp is non-negative. -/
theorem CuspChart.depth_nonneg (C : S.CuspChart) (x : X) : 0 ≤ C.depth x := by
  unfold CuspChart.depth
  split_ifs
  · exact depthProfile_nonneg _
  · exact le_rfl

/-- The depth is greater than `c` above the height `e^{c + 3/2}` of the cusp. -/
theorem CuspChart.lt_depth_of_mem (C : S.CuspChart) {c : ℝ} {x : X}
    (hx : x ∈ C.E '' {q | Real.exp (c + 3 / 2) < (q.2.2 : ℝ)}) : c < C.depth x := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [C.depth_apply]
  have h1 : c + 3 / 2 < Real.log (q.2.2 : ℝ) :=
    (Real.lt_log_iff_exp_lt (lt_of_lt_of_le one_pos q.2.2.2)).2 hq
  have h2 := sub_one_le_depthProfile (Real.log (q.2.2 : ℝ) - 1 / 2)
  linarith

/-- The points of depth at most `c` lie outside the part of the cusp above the height
`e^{c + 3/2}`. -/
theorem CuspChart.notMem_of_depth_le (C : S.CuspChart) {c : ℝ} {x : X} (hx : C.depth x ≤ c) :
    x ∉ C.E '' {q | Real.exp (c + 3 / 2) < (q.2.2 : ℝ)} :=
  fun h => absurd (C.lt_depth_of_mem h) (not_lt.2 hx)

/-- Near every point, the sum of the depths of finitely many pairwise disjoint cusps is zero or
the depth of one of them. -/
theorem eventually_sum_depth_eq {ι : Type*} (s : Finset ι) (C : ι → S.CuspChart)
    (hC : (s : Set ι).PairwiseDisjoint fun i => range (C i).E) (x₀ : X) :
    (∀ᶠ x in 𝓝 x₀, ∑ i ∈ s, (C i).depth x = 0) ∨
      ∃ i ∈ s, ∀ᶠ x in 𝓝 x₀, ∑ j ∈ s, (C j).depth x = (C i).depth x := by
  have hout : ∀ j, x₀ ∉ range (C j).E → ∀ᶠ x in 𝓝 x₀, (C j).depth x = 0 := fun j hj =>
    (C j).eventually_depth_eq_zero fun ⟨q, _, hq⟩ => hj ⟨q, hq⟩
  by_cases h : ∃ i ∈ s, x₀ ∈ range (C i).E
  · obtain ⟨i, hi, hx⟩ := h
    refine Or.inr ⟨i, hi, ?_⟩
    have hall : ∀ᶠ x in 𝓝 x₀, ∀ j ∈ s, j ≠ i → (C j).depth x = 0 := by
      rw [Filter.eventually_all_finset]
      intro j hj
      by_cases hji : j = i
      · exact Filter.Eventually.of_forall fun x h => absurd hji h
      · have hd : x₀ ∉ range (C j).E := fun hxj =>
          Set.disjoint_left.1 (hC (Finset.mem_coe.2 hj) (Finset.mem_coe.2 hi) hji) hxj hx
        filter_upwards [hout j hd] with x hx0 _
        exact hx0
    filter_upwards [hall] with x hx0
    exact Finset.sum_eq_single_of_mem i hi fun j hj hji => hx0 j hj hji
  · refine Or.inl ?_
    have hall : ∀ᶠ x in 𝓝 x₀, ∀ j ∈ s, (C j).depth x = 0 := by
      rw [Filter.eventually_all_finset]
      exact fun j hj => hout j fun hxj => h ⟨j, hj, hxj⟩
    filter_upwards [hall] with x hx0
    exact Finset.sum_eq_zero hx0

/-- The sum of the depths of finitely many cusps, read in horospherical coordinates of `H³`, is of
class `C¹`. -/
theorem contDiff_sum_depth_proj_horo {ι : Type*} (s : Finset ι) (C : ι → S.CuspChart) :
    ContDiff ℝ 1 fun y : E3 => ∑ i ∈ s, (C i).depth (S.proj (horo.symm y)) :=
  ContDiff.sum fun i _ => (C i).contDiff_depth_proj_horo

/-- The differential of the sum of the depths of finitely many pairwise disjoint cusps, read in
horospherical coordinates of `H³`, has norm at most `1` for the hyperbolic metric
`dr² + e^{2r} (dx² + dy²)`. -/
theorem abs_fderiv_sum_depth_proj_horo_le {ι : Type*} (s : Finset ι) (C : ι → S.CuspChart)
    (hC : (s : Set ι).PairwiseDisjoint fun i => range (C i).E) (y v : E3) :
    |fderiv ℝ (fun y : E3 => ∑ i ∈ s, (C i).depth (S.proj (horo.symm y))) y v| ≤
      √(warpedMetric Real.exp Real.exp y v v) := by
  have hcont : ContinuousAt (fun y : E3 => S.proj (horo.symm y)) y :=
    (S.proj_continuous.comp horo.symm.continuous).continuousAt
  rcases eventually_sum_depth_eq s C hC (S.proj (horo.symm y)) with h | ⟨i, -, h⟩
  · have h' : (fun y : E3 => ∑ i ∈ s, (C i).depth (S.proj (horo.symm y))) =ᶠ[𝓝 y]
        fun _ => (0 : ℝ) := hcont.eventually h
    rw [h'.fderiv_eq]
    simp
  · have h' : (fun y : E3 => ∑ i ∈ s, (C i).depth (S.proj (horo.symm y))) =ᶠ[𝓝 y]
        fun y : E3 => (C i).depth (S.proj (horo.symm y)) := hcont.eventually h
    rw [h'.fderiv_eq]
    exact (C i).abs_fderiv_depth_proj_horo_le y v

/-- **Properness of the depth.** If the translates of a compact set and of the horoballs of
finitely many cusps cover `H³`, then the set of the points that lie below the height `a` in some
of the cusps and have total depth at most `c` in the others is compact. -/
theorem isCompact_setOf_sum_depth_le (S : CompleteStructure X) {ι : Type*} [Finite ι]
    (C : ι → S.CuspChart) (g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hC : ∀ (i : ι) (I : Set ℝ), (C i).E '' {x | (x.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}))
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcover : ∀ P, ∃ γ ∈ S.Γ, γ P ∈ K ∪ ⋃ i, horoball (g i))
    (s : Finset ι) {a : ℝ} (ha : 1 ≤ a) (c : ℝ) :
    IsCompact {x : X | (∀ i, i ∉ s → x ∉ (C i).E '' {q | a < (q.2.2 : ℝ)}) ∧
      ∑ i ∈ s, (C i).depth x ≤ c} := by
  have hbig := S.isCompact_setOf_forall_notMem_image C g hC hK hcover
    (c := max a (Real.exp (c + 3 / 2))) (ha.trans (le_max_left _ _))
  refine hbig.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : X | ∀ i, i ∉ s → x ∉ (C i).E '' {q | a < (q.2.2 : ℝ)}} := by
      have : {x : X | ∀ i, i ∉ s → x ∉ (C i).E '' {q | a < (q.2.2 : ℝ)}} =
          ⋂ i, ⋂ (_ : i ∉ s), ((C i).E '' {q | a < (q.2.2 : ℝ)})ᶜ := by
        ext x
        simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        (S.isOpen_image_setOf_lt (C i) (g i) (hC i) ha).isClosed_compl
    have h2 : IsClosed {x : X | ∑ i ∈ s, (C i).depth x ≤ c} :=
      isClosed_le (continuous_finsetSum s fun i _ => (C i).continuous_depth) continuous_const
    exact h1.inter h2
  · rintro x ⟨hx1, hx2⟩ i ⟨q, hq, rfl⟩
    have hq' : max a (Real.exp (c + 3 / 2)) < (q.2.2 : ℝ) := hq
    by_cases hi : i ∈ s
    · have hle : (C i).depth ((C i).E q) ≤ c :=
        (Finset.single_le_sum (f := fun j => (C j).depth ((C i).E q))
          (fun j _ => (C j).depth_nonneg _) hi).trans hx2
      exact (C i).notMem_of_depth_le hle ⟨q, lt_of_le_of_lt (le_max_right _ _) hq', rfl⟩
    · exact hx1 i hi ⟨q, lt_of_le_of_lt (le_max_left _ _) hq', rfl⟩

end CompleteStructure

end Hyperbolic
