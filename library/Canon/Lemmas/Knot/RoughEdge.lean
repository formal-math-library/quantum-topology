/-
A disc in space that is smooth inside and only once differentiable at its edge.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Knot.PlaneDisc
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A disc with a rough edge

The graph of `(1 - r²)^(3/2)` over the closed unit disc of the plane is a disc in `ℝ³` bounded by
the unit circle.  It is smooth off the circle, and a shear of class `C¹` lays it flat.  No smooth
chart at the point `(1, 0, 0)` does: the first coordinate of such a chart would make `|s|`
differentiable at `0`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

namespace RoughEdge

/-- The height `(1 - x₀² - x₁²)^(3/2)` of the disc. -/
def height (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 - x 0 ^ 2 - x 1 ^ 2) ^ (3 / 2 : ℝ)

/-- The graph of the height over the closed unit disc. -/
def disc : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = height x ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}

theorem contDiff_height : ContDiff ℝ 1 height :=
  (Real.contDiff_rpow_const_of_le (n := 1) (by norm_num)).comp (by fun_prop)

theorem height_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (h : x 0 ^ 2 + x 1 ^ 2 = 1) :
    height x = 0 := by
  rw [height, show 1 - x 0 ^ 2 - x 1 ^ 2 = 0 by linarith, Real.zero_rpow (by norm_num)]

/-- The shear that lays the disc flat in the plane `x₂ = 0`. -/
def shear : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, x 1, x 2 - height x]
  invFun y := !₂[y 0, y 1, y 2 + height y]
  left_inv x := by ext i; fin_cases i <;> simp [height]
  right_inv y := by ext i; fin_cases i <;> simp [height]
  continuous_toFun := by have := contDiff_height.continuous; fun_prop
  continuous_invFun := by have := contDiff_height.continuous; fun_prop

theorem shear_mem_iff {x : EuclideanSpace ℝ (Fin 3)} :
    shear x ∈ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ↔ x ∈ disc :=
  and_congr_left fun _ => sub_eq_zero

/-- The disc is a closed disc, a surface of genus zero with one boundary circle. -/
theorem isOfType_disc : Surface.IsOfType disc 0 1 0 := by
  refine isOfType_planeDisc.of_homeomorph ((shear.image _).trans (Homeomorph.setCongr ?_)).symm
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact shear_mem_iff.2 hx
  · exact fun hy => ⟨shear.symm y, shear_mem_iff.1 (by rwa [shear.apply_symm_apply]),
      shear.apply_symm_apply y⟩

/-- Off its edge the disc is a smooth surface. -/
theorem exists_chart_of_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ^ 2 + p 1 ^ 2 < 1) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ disc) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 2 - height x)
      {x | x 0 ^ 2 + x 1 ^ 2 < 1} := fun x hx => by
    have hx' : 1 - x 0 ^ 2 - x 1 ^ 2 ≠ 0 := by
      have : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
      linarith
    have h1 : ContDiffAt ℝ ∞ height x := (Real.contDiffAt_rpow_const_of_ne hx').comp x
      (f := fun x : EuclideanSpace ℝ (Fin 3) => 1 - x 0 ^ 2 - x 1 ^ 2) (by fun_prop)
    exact (ContDiffAt.sub (by fun_prop) h1).contDiffWithinAt
  refine Manifold.exists_chart_image_levelSet hU hp (contMDiffOn_iff_contDiffOn.2 hf) ?_ ?_
  · rw [mfderiv_eq_fderiv]
    intro h0
    have h1 := ((hf.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add p) (by simp)
    rw [h0] at h2
    have h3 : HasDerivAt (fun s : ℝ => s + (p 2 - height p)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).add_const _
    refine one_ne_zero (h3.unique ((h2.congr_deriv (g' := 0) rfl).congr_of_eventuallyEq
      (.of_forall fun s => ?_)))
    simp [height, add_comm, add_sub_assoc]
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_left_iff]
    exact fun hx => ⟨fun h => sub_eq_zero.2 h.1, fun h => ⟨sub_eq_zero.1 h, hx.le⟩⟩

/-- At a point of its edge the disc is a surface with boundary of class `C¹`. -/
theorem exists_chart_edge {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Knot.unknot.carrier) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) 1 (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ disc) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ Knot.unknot.carrier) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  have hp' := mem_carrier_unknot_iff.1 hp
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := exists_chart_image_of_eq_disc
    (F := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}) (C := {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0})
    isOpen_univ (Set.mem_univ (shear p)) (hp'.1.trans_ne one_ne_zero) rfl rfl
  have himage : ∀ {S T : Set (EuclideanSpace ℝ (Fin 3))}, (∀ x, shear x ∈ T ↔ x ∈ S) →
      (fun x => φ (shear x)) '' (shear ⁻¹' φ.source ∩ S) = φ '' (φ.source ∩ T) := by
    intro S T h
    rw [← Set.image_image φ shear, ← shear.image_preimage (φ.source ∩ T)]
    congr 2
    ext x
    exact and_congr_right fun _ => (h x).symm
  refine ⟨shear.transOpenPartialHomeomorph φ, ?_, hpφ, (himage fun x => shear_mem_iff).trans hF,
    (himage fun x => ?_).trans hC⟩
  · have hh := contDiff_height
    have h1 : ContDiff ℝ 1 shear := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [shear] <;> fun_prop
    have h2 : ContDiff ℝ 1 shear.symm := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [shear] <;> fun_prop
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hφ ⊢
    exact ⟨(hφ.1.of_le (by simp)).comp h1.contMDiff.contMDiffOn subset_rfl,
      h2.contMDiff.comp_contMDiffOn (hφ.2.of_le (by simp))⟩
  · rw [mem_carrier_unknot_iff]
    refine and_congr_right fun h => ?_
    change x 2 - height x = 0 ↔ _
    rw [height_eq_zero (x := x) h, sub_zero]

/-- No smooth chart at the point `(1, 0, 0)` lays the disc flat. -/
theorem not_exists_flattening :
    ¬ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)),
      EuclideanSpace.single 0 1 ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ disc → φ y 0 = 0 := by
  rintro ⟨φ, hφ, hp, hF⟩
  obtain ⟨hs, ht⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn φ).1 hφ
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  -- the first coordinate of the chart, a function with nonzero derivative
  set ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => φ y 0
  have hψ : ContDiffOn ℝ ∞ ψ φ.source :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 hs)
  have hd : ∀ y ∈ φ.source, HasFDerivAt ψ (fderiv ℝ ψ y) y := fun y hy =>
    (((hψ.differentiableOn (by simp)) y hy).differentiableAt
      (φ.open_source.mem_nhds hy)).hasFDerivAt
  have hne : fderiv ℝ ψ (e 0) ≠ 0 := by
    have hφ' : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨hs.mdifferentiableOn (by simp), ht.mdifferentiableOn (by simp)⟩
    obtain ⟨v, hv⟩ := hφ'.mfderiv_surjective hp (e 0)
    have h1 := (hφ'.mdifferentiableAt hp).differentiableAt.hasFDerivAt
    have h2 := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (e 0) h1).unique (hd (e 0) hp)
    intro h
    rw [h] at h2
    rw [mfderiv_eq_fderiv] at hv
    have h3 : e 0 0 = 0 := (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hv).symm.trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h2)
    simp [e] at h3
  -- two curves of the disc: its rim, and a radius continued by its mirror image
  have hr : ∀ s : ℝ, s ^ 2 < 1 →
      HasDerivAt (fun s : ℝ => √(1 - s ^ 2)) (-(2 * s) / (2 * √(1 - s ^ 2))) s := fun s hs => by
    have h1 := ((hasDerivAt_pow 2 s).const_sub 1).sqrt (by linarith)
    simpa using h1
  set b : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => √(1 - s ^ 2) • e 0 + s • e 1
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => √(1 - s ^ 2) • e 0 + (s * (s * |s|)) • e 2
  have hb : HasDerivAt b (e 1) 0 := by
    have h1 := ((hr 0 (by norm_num)).smul_const (e 0)).add ((hasDerivAt_id (0 : ℝ)).smul_const (e 1))
    exact h1.congr_deriv (by simp)
  have hc : ∀ s : ℝ, s ^ 2 < 1 →
      HasDerivAt c ((-(2 * s) / (2 * √(1 - s ^ 2))) • e 0 + (3 * (s * |s|)) • e 2) s := fun s hs => by
    have h1 := ((hr s hs).smul_const (e 0)).add
      (((hasDerivAt_id s).mul (Real.hasDerivAt_mul_abs s)).smul_const (e 2))
    exact h1.congr_deriv (by simp; ring_nf)
  have hb0 : b 0 = e 0 := by simp [b]
  have hc0 : c 0 = e 0 := by simp [c]
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, s ^ 2 < 1 :=
    (continuous_pow 2).continuousAt.eventually_lt_const (by norm_num)
  have hbdisc : ∀ s : ℝ, s ^ 2 < 1 → b s ∈ disc := fun s hs => by
    have h : b s 0 ^ 2 + b s 1 ^ 2 = 1 := by
      simp [b, e, Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by linarith)]
    exact ⟨by rw [height_eq_zero h]; simp [b, e], h.le⟩
  have hcdisc : ∀ s : ℝ, s ^ 2 < 1 → c s ∈ disc := fun s hs => by
    have h : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨?_, by simp [c, e, h, sq_nonneg]⟩
    have h2 : (s ^ 2) ^ (3 / 2 : ℝ) = |s| ^ 3 := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s)]
      norm_num
    have h3 : height (c s) = (s ^ 2) ^ (3 / 2 : ℝ) := by simp [height, c, e, h]
    rw [h3, h2, pow_succ, sq_abs]
    simp [c, e]
    ring
  have hψ0 : ∀ y ∈ φ.source, y ∈ disc → ψ y = 0 := hF
  have hbs : ∀ᶠ s in 𝓝 (0 : ℝ), b s ∈ φ.source :=
    hb.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (hb0.symm ▸ hp))
  have hc' := hc 0 (by norm_num)
  have hcs : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ φ.source :=
    hc'.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (hc0.symm ▸ hp))
  have hD : ∀ v, DifferentiableAt ℝ (fun s => fderiv ℝ ψ (c s) v) 0 := fun v => by
    have h1 : DifferentiableAt ℝ (fderiv ℝ ψ) (c 0) :=
      ((hψ.fderiv_of_isOpen φ.open_source
        (WithTop.coe_le_coe.2 le_top : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞)).differentiableOn
          one_ne_zero _ (hc0.symm ▸ hp)).differentiableAt
        (φ.open_source.mem_nhds (hc0.symm ▸ hp))
    exact (h1.comp (0 : ℝ) hc'.differentiableAt).clm_apply (differentiableAt_const v)
  have hr0 := (hr 0 (by norm_num)).differentiableAt
  -- the derivative of `ψ` along the radius vanishes
  have hrel : (fun s => fderiv ℝ ψ (c s) (e 0)) =ᶠ[𝓝 0]
      fun s => |s| * (3 * √(1 - s ^ 2) * fderiv ℝ ψ (c s) (e 2)) := by
    refine ((hD (e 0)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (continuous_abs.continuousAt.mul
        ((hr0.continuousAt.const_mul 3).mul (hD (e 2)).continuousAt))).1 ?_
    filter_upwards [self_mem_nhdsWithin,
      (hcs.and h1).eventually_nhds.filter_mono nhdsWithin_le_nhds] with s hs0 hs
    have h2 := (hd (c s) hs.self_of_nhds.1).comp_hasDerivAt s (hc s hs.self_of_nhds.2)
    have h3 : HasDerivAt (ψ ∘ c) 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (hs.mono fun u hu => hψ0 _ hu.1 (hcdisc u hu.2))
    have h4 : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by linarith [hs.self_of_nhds.2])
    have h5 := h2.unique h3
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h5
    field_simp at h5
    refine mul_left_cancel₀ (show s ≠ 0 from hs0) ?_
    change s * fderiv ℝ ψ (c s) (e 0) = s * (|s| * (3 * √(1 - s ^ 2) * fderiv ℝ ψ (c s) (e 2)))
    linear_combination -h5
  -- at `(1, 0, 0)` only the last partial derivative is nonzero
  have h2 : fderiv ℝ ψ (e 0) (e 2) ≠ 0 := by
    intro h22
    have h00 : fderiv ℝ ψ (e 0) (e 0) = 0 := by simpa [hc0] using hrel.self_of_nhds
    have h11 : fderiv ℝ ψ (e 0) (e 1) = 0 := by
      refine ((hd _ hp).comp_hasDerivAt_of_eq (0 : ℝ) hb hb0.symm).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hbs, h1] with s hs hs' using hψ0 _ hs (hbdisc s hs')
    refine hne (ContinuousLinearMap.ext fun v => ?_)
    have hv : v = ∑ i, v i • e i := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three, e]
    rw [hv, map_sum]
    simp [Fin.sum_univ_three, h00, h11, h22]
  -- so `|s|` would be differentiable at `0`
  have h3 : 3 * √(1 - (0 : ℝ) ^ 2) * fderiv ℝ ψ (c 0) (e 2) ≠ 0 := by simpa [hc0] using h2
  have h4 := (hr0.const_mul 3).mul (hD (e 2))
  refine not_differentiableAt_abs_zero (((hD (e 0)).mul (h4.inv h3)).congr_of_eventuallyEq ?_)
  filter_upwards [hrel, h4.continuousAt.eventually_ne h3] with s h5 h6
  exact (eq_mul_inv_iff_mul_eq₀ h6).2 h5.symm

end RoughEdge

end Knot
