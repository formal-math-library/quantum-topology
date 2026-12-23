/-
The derivative of the path of transports in the connection.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoForm

/-!
# The derivative of the transport

The transport `h` of a connection of class `H^s` is the fixed point of `h ↦ 1 + ∫₀ᵗ h b`.
Differentiating this identity in `b` gives the derivative `(∫₀ᵗ h α h⁻¹) h` of the path in the
direction `α`.

## Main results

* `LoopGauge.transportPath_eq_one_add`: the integral equation.
* `LoopGauge.fderiv_transportPath_incl`: the derivative.
-/

open Filter Function Topology Set MeasureTheory SobolevCircle QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))

omit [FiniteDimensional ℝ A] in
/-- The extension of a primitive has the extension of the path as derivative inside the
interval. -/
theorem hasDerivAt_pathPrimitive (f : C(Icc (0 : ℝ) 1, A)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (IccExtend zero_le_one (pathPrimitive f)) (IccExtend zero_le_one f t) t := by
  have hc := f.continuous.Icc_extend' (h := zero_le_one)
  refine (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hr), pathPrimitive_apply]

include hu h𝔤

omit [TopologicalSpace G] [CompactSpace G] in
/-- **The integral equation** of the transport. -/
theorem transportPath_eq_one_add (hs : 1 / 2 < s) (b : Vec 𝔤 s) :
    transportPath hs (Vec.incl (sub_le_self s zero_le_one) b) =
      1 + pathPrimitive (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b) *
        pathVals hs (Vec.map 𝔤.subtypeL b)) := by
  refine ContinuousMap.ext fun t => ?_
  set bA := Vec.map 𝔤.subtypeL b
  have hd := hasDerivAt_transport_incl (T := 1) hs bA (map_star_subtype hu h𝔤 b)
  have hc : Continuous fun u : ℝ =>
      transport 1 hs (Vec.incl (sub_le_self s zero_le_one) bA) u *
        Vec.vals hs bA (u : AddCircle (1 : ℝ)) :=
    (continuous_transport hs _).mul ((map_continuous _).comp (AddCircle.continuous_mk' 1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable 0 t)
  rw [transport_zero, eq_sub_iff_add_eq'] at h
  simp only [transportPath_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
    pathPrimitive_apply, ← Vec.incl_map]
  refine h.symm.trans (congrArg (1 + ·) (intervalIntegral.integral_congr fun u hu' => ?_))
  rw [uIcc_of_le t.2.1] at hu'
  rw [IccExtend_of_mem _ _ ⟨hu'.1, hu'.2.trans t.2.2⟩]
  simp [bA, Vec.incl_map]

include hι hinj

/-- **The derivative of the transport** at a connection of class `H^s`. -/
theorem fderiv_transportPath_incl (hs : 1 / 2 < s) (b α : Vec 𝔤 s) :
    fderiv ℝ (transportPath hs) (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) α) =
      pathPrimitive (pathConj (transportPath hs (Vec.incl (sub_le_self s zero_le_one) b))
          (pathVals hs (Vec.map 𝔤.subtypeL α))) *
        transportPath hs (Vec.incl (sub_le_self s zero_le_one) b) := by
  set i : Vec 𝔤 s →L[ℝ] Vec 𝔤 (s - 1) := Vec.incl (sub_le_self s zero_le_one)
  set P : Vec 𝔤 s →L[ℝ] C(Icc (0 : ℝ) 1, A) := (pathVals hs).comp (Vec.map 𝔤.subtypeL)
  set h := transportPath hs (i b)
  set D := fderiv ℝ (transportPath hs) (i b) (i α)
  have hF : HasFDerivAt (fun b => transportPath hs (i b))
      ((fderiv ℝ (transportPath hs) (i b)).comp i) b :=
    (((contDiff_transportPath hι hinj hu h𝔤 hs).differentiable (by simp) (i b)).hasFDerivAt).comp b
      i.hasFDerivAt
  have hG : HasFDerivAt (fun b => 1 + pathPrimitive (transportPath hs (i b) * P b)) _ b :=
    (pathPrimitive.hasFDerivAt.comp b (hF.mul' P.hasFDerivAt)).const_add 1
  have hDeq : D = pathPrimitive (h * P α + D * P b) := by
    have e := congrArg (fun L : Vec 𝔤 s →L[ℝ] C(Icc (0 : ℝ) 1, A) => L α)
      (hF.unique (hG.congr_of_eventuallyEq (Eventually.of_forall fun c =>
        transportPath_eq_one_add hu h𝔤 hs c)))
    simpa [ContinuousLinearMap.comp_apply] using e
  set f := h * P α + D * P b
  set H : ℝ → A := transport 1 hs (Vec.incl (sub_le_self s zero_le_one) (Vec.map 𝔤.subtypeL b))
  have hHh : ∀ u ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one h u = H u := fun u hu' => by
    rw [IccExtend_of_mem _ _ hu']
    simp [h, i, H, Vec.incl_map]
  have hHd := hasDerivAt_transport_incl (T := 1) hs (Vec.map 𝔤.subtypeL b)
    (map_star_subtype hu h𝔤 b)
  have hHs : ∀ u, star (H u) * H u = 1 := fun u =>
    (Unitary.mem_iff.1 (transport_mem_unitary hs _ u)).1
  have hbs : ∀ u : ℝ, star (Vec.vals hs (Vec.map 𝔤.subtypeL b) (u : AddCircle (1 : ℝ))) =
      -Vec.vals hs (Vec.map 𝔤.subtypeL b) (u : AddCircle (1 : ℝ)) := fun u => by
    simpa using star_eq_neg_of_mem hu h𝔤 (Vec.vals (T := 1) hs b _).2
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one D t * star (H t) =
      ∫ u in (0 : ℝ)..t, IccExtend zero_le_one (pathConj h (P α)) u := fun t ht => by
    have hd : ∀ u ∈ Ioo (0 : ℝ) t,
        HasDerivAt (fun r => IccExtend zero_le_one D r * star (H r))
          (IccExtend zero_le_one (pathConj h (P α)) u) u := fun u hu' => by
      have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu'.1, hu'.2.trans_le ht.2⟩
      have h1 : HasDerivAt (IccExtend zero_le_one D) (IccExtend zero_le_one f u) u := by
        rw [hDeq]
        exact hasDerivAt_pathPrimitive f hu1
      refine (h1.mul (hHd u).star).congr_deriv ?_
      rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hu1), IccExtend_of_mem _ _
        (Ioo_subset_Icc_self hu1), IccExtend_of_mem _ _ (Ioo_subset_Icc_self hu1)]
      have e := hHh u (Ioo_subset_Icc_self hu1)
      rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hu1)] at e
      simp only [f, P, e, hbs, ContinuousMap.add_apply, ContinuousMap.mul_apply, pathConj_apply,
        ContinuousLinearMap.comp_apply, pathVals_apply, star_mul, neg_mul, mul_neg, add_mul,
        mul_assoc, H]
      abel
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((D.continuous.Icc_extend'.mul (continuous_transport hs _).star).continuousOn) hd
      ((ContinuousMap.continuous _).Icc_extend'.intervalIntegrable _ _)]
    have h0 : D 0 = 0 := by
      rw [hDeq, pathPrimitive_apply]
      simp
    simp [h0, H]
  refine ContinuousMap.ext fun t => ?_
  have hk := congrArg (· * H t) (hkey t t.2)
  simp only [mul_assoc, hHs, mul_one, IccExtend_val] at hk
  rw [ContinuousMap.mul_apply, pathPrimitive_apply, hk]
  exact congrArg _ (by simp [h, i, H, Vec.incl_map])

end LoopGauge
