/-
Division of functions by the normal coordinate of a chart.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Gauge.NahmPole.OrientedChange

/-!
# Division by the normal coordinate

A function that is smooth up to `y = 0` and vanishes there is `y` times a function that is smooth up
to `y = 0`.  So the normal coordinates of two charts differ by a positive function that is smooth up
to the boundary.

## Main results

* `KapustinWitten.exists_contDiffOn_eq_mul`: division by `y`.
* `KapustinWitten.exists_contDiffOn_normal_eq_mul`: the quotient of two normal coordinates.
-/

open Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace KapustinWitten

/-- **Division by the normal coordinate.**  A function that is smooth on a relatively open part of
`0 ≤ y` and vanishes where `y = 0` is `y` times a smooth function. -/
theorem exists_contDiffOn_eq_mul {f : Coord → ℝ} {U : Set Coord} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (U ∩ {z | 0 ≤ z 3})) (h0 : ∀ z ∈ U, z 3 = 0 → f z = 0) :
    ∃ q : Coord → ℝ, ContDiffOn ℝ ∞ q (U ∩ {z | 0 ≤ z 3}) ∧
      ∀ z ∈ U ∩ {z | 0 ≤ z 3}, f z = z 3 * q z := by
  classical
  set O := U ∩ {z : Coord | 0 ≤ z 3} with hO
  have hu : UniqueDiffOn ℝ O := by
    rw [hO, inter_comm]
    refine UniqueDiffOn.inter (uniqueDiffOn_convex (convex_halfSpace_ge (LinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0) ⟨fun _ => 1, interior_maximal
        (fun z (hz : z ∈ {z : Coord | 0 < z 3}) => show 0 ≤ z 3 from le_of_lt hz)
        (isOpen_lt continuous_const (continuous_apply 3)) (one_pos : (0 : ℝ) < 1)⟩) hU
  let p : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  refine ⟨fun w => if w 3 = 0 then fderivWithin ℝ f O w (Pi.single 3 1) else (w 3)⁻¹ * f w,
    fun z hz => ?_, fun z hz => ?_⟩
  · rcases (show 0 ≤ z 3 from hz.2).eq_or_lt with h3 | h3
    · obtain ⟨g, V, hV, hzV, hg, hgf⟩ :=
        SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds p (e := Pi.single 3 1)
          (by simp [p]) (a := 0) (f := f) (U := U) hf (hU.mem_nhds hz.1)
      obtain ⟨k, hk, hgk⟩ := DefiningQuotient.exists_contDiffAt_mul (f := fun w : Coord => w 3)
        (hV.inter hU) ⟨hzV, hz.1⟩ (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
        (hg.mono inter_subset_left) h3.symm (fun h => by
          have := congrArg (fun L : Coord →L[ℝ] ℝ => L (Pi.single 3 1)) h
          rw [show fderiv ℝ (fun w : Coord => w 3) z = p from p.hasFDerivAt.fderiv] at this
          simp [p] at this)
        fun w hw hw0 => by rw [hgf w hw.1 (by simp [p, hw0]), h0 w hw.2 hw0]
      have key : ∀ᶠ w in 𝓝 z, w ∈ O →
          (if w 3 = 0 then fderivWithin ℝ f O w (Pi.single 3 1) else (w 3)⁻¹ * f w) = k w := by
        filter_upwards [hgk.eventually_nhds, (hk.of_le (m := 1) (by simp)).eventually (by simp),
          hV.mem_nhds hzV] with w hw hkw hwV hwO
        split_ifs with hw0
        · have e : f =ᶠ[𝓝[O] w] fun x => k x * x 3 := by
            filter_upwards [nhdsWithin_le_nhds hw, self_mem_nhdsWithin,
              nhdsWithin_le_nhds (hV.mem_nhds hwV)] with x hx hxO hxV
            rw [← hx, hgf x hxV hxO.2]
          have hd : HasFDerivWithinAt (fun x : Coord => k x * x 3) (k w • p + w 3 • fderiv ℝ k w)
              O w :=
            ((hkw.differentiableAt (by simp)).hasFDerivAt.mul p.hasFDerivAt).hasFDerivWithinAt
          rw [(hd.congr_of_eventuallyEq e (e.self_of_nhdsWithin hwO)).fderivWithin (hu w hwO)]
          simp [p, hw0]
        · rw [← hgf w hwV hwO.2, hw.self_of_nhds]
          field_simp
      exact hk.contDiffWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 key)
        (key.self_of_nhds hz)
    · have hd : ContDiffWithinAt ℝ ∞ (fun w : Coord => (w 3)⁻¹ * f w) O z :=
        ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.inv h3.ne').contDiffWithinAt.mul (hf z hz)
      refine hd.congr_of_eventuallyEq ?_ (if_neg h3.ne')
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
        (continuous_apply (3 : Fin 4))).mem_nhds h3)] with w (hw : 0 < w 3)
      exact if_neg hw.ne'
  · by_cases h3 : z 3 = 0
    · rw [h3, zero_mul, h0 z hz.1 h3]
    · simp only [if_neg h3]
      field_simp

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The normal coordinate of one chart is that of another times a positive smooth function. -/
theorem exists_contDiffOn_normal_eq_mul (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hs : ψ.source ⊆ φ.source) :
    ∃ q : Coord → ℝ, ContDiffOn ℝ ∞ q (domain ψ) ∧
      ∀ z ∈ domain ψ, coords φ (param ψ z) 3 = z 3 * q z ∧ 0 < q z := by
  have hO : domain ψ ∩ param ψ ⁻¹' φ.source = domain ψ :=
    inter_eq_left.2 fun z hz => hs (param_mem_source hz)
  have hT := contDiffOn_coords_param hψ hφ
  rw [hO] at hT
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq ψ
  obtain ⟨q, hq, hqe⟩ := exists_contDiffOn_eq_mul (f := fun z => coords φ (param ψ z) 3) hU
    (hUe ▸ contDiffOn_pi.1 hT 3) fun z hz h3 => by
      have hzd : z ∈ domain ψ := hUe ▸ ⟨hz, h3.ge⟩
      have hzφ := hs (param_mem_source hzd)
      exact le_antisymm (not_lt.1 fun h => ((coords_param_pos_iff hψ hφ hzd hzφ).1 h).ne' h3)
        (nonneg_of_mem_domain (coords_mem_domain hzφ))
  rw [← hUe] at hq hqe
  refine ⟨q, hq, fun z hz => ⟨hqe z hz, ?_⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z (hUe ▸ hz).1
  let c : ℝ → Coord := fun s => z + Pi.single 3 s
  have hc : Continuous c :=
    continuous_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3).continuous
  have hcd : ∀ s ∈ Icc 0 (ε / 2), c s ∈ domain ψ := fun s hs' => by
    rw [hUe]
    refine ⟨hball ?_, ?_⟩
    · simp only [c, Metric.mem_ball, dist_self_add_left, Pi.norm_single, Real.norm_eq_abs,
        abs_of_nonneg hs'.1]
      linarith [hs'.2]
    · simpa [c] using add_nonneg (nonneg_of_mem_domain hz) hs'.1
  obtain ⟨m, C, hm, -, hmC⟩ := exists_mul_le_coords_le_mul hψ hφ
    (isCompact_Icc.image hc) (image_subset_iff.2 fun s hs' => hO.symm ▸ hcd s hs')
  have hlim : Tendsto (fun s => q (c s)) (𝓝[>] 0) (𝓝 (q z)) := by
    have h0 : c 0 = z := by simp [c]
    rw [← h0]
    refine (hq.continuousOn (c 0) (h0 ▸ hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [Ioc_mem_nhdsGT (half_pos hε)] with s hs'
    exact hcd s ⟨hs'.1.le, hs'.2⟩
  refine hm.trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [Ioc_mem_nhdsGT (half_pos hε)] with s hs'
  have hs'' : s ∈ Icc 0 (ε / 2) := ⟨hs'.1.le, hs'.2⟩
  have h3 : 0 < c s 3 := by simpa [c] using add_pos_of_nonneg_of_pos (nonneg_of_mem_domain hz) hs'.1
  have h1 := (hmC _ (mem_image_of_mem c hs'')).1
  rw [hqe _ (hcd s hs''), mul_comm] at h1
  exact le_of_mul_le_mul_left h1 h3

end KapustinWitten

end
