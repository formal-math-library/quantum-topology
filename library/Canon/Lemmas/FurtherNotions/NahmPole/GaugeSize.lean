/-
The size of a gauge transformation in the coordinates of a chart.
-/
import Canon.Lemmas.Gauge.NahmPole.OrientedChange
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeTransformation

/-!
# The size of a gauge transformation

The distance of a gauge transformation from the identity and `y` times its first derivatives are
measured together in a chart and a member of the cover.  On compact sets the sizes in two charts and
two members are comparable, up to the boundary.

## Main definitions

* `FurtherNotions.NahmPole.gaugeSize`: the size in a chart and a member of the cover.
* `FurtherNotions.NahmPole.IsTrivialAt`: the size tends to zero at a point.

## Main results

* `FurtherNotions.NahmPole.exists_gaugeSize_le`: sizes in two charts are comparable.
* `FurtherNotions.NahmPole.isTrivialAt_of_chart`: one chart decides whether the size tends to zero.
* `FurtherNotions.NahmPole.IsTrivialAt.product`, `FurtherNotions.NahmPole.IsTrivialAt.inverse`: products and
  inverses.
-/

open Set Filter Gauge KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The size of a function with values in an algebra: its distance from one and `y` times its first
derivatives. -/
def edgeSize (f : Coord → 𝔸) (z : Coord) : ℝ :=
  ‖f z - 1‖ + z 3 * ∑ μ, ‖fderiv ℝ f z (Pi.single μ 1)‖

/-- The size of a gauge transformation in the coordinates of a chart. -/
def gaugeSize (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) : Coord → ℝ :=
  edgeSize (readIn φ (h.toFun i i))

/-- Sizes are not negative. -/
theorem edgeSize_nonneg (f : Coord → 𝔸) {z : Coord} (hz : 0 ≤ z 3) : 0 ≤ edgeSize f z :=
  add_nonneg (norm_nonneg _) (mul_nonneg hz (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- Functions that agree near a point have the same size there. -/
theorem edgeSize_congr {f g : Coord → 𝔸} {z : Coord} (hf : f =ᶠ[𝓝 z] g) :
    edgeSize f z = edgeSize g z := by
  rw [edgeSize, hf.fderiv_eq, hf.eq_of_nhds, edgeSize]

/-- A function that is one near a point has size zero there. -/
theorem edgeSize_eq_zero {f : Coord → 𝔸} {z : Coord} (hf : f =ᶠ[𝓝 z] fun _ => 1) :
    edgeSize f z = 0 := by
  rw [edgeSize_congr hf]
  simp [edgeSize]

/-- The derivative along a vector is bounded by those along the coordinate vectors. -/
theorem norm_apply_le_sum (L : Coord →L[ℝ] 𝔸) (v : Coord) :
    ‖L v‖ ≤ ‖v‖ * ∑ μ, ‖L (Pi.single μ 1)‖ := by
  have hv : v = ∑ μ, v μ • (Pi.single μ 1 : Coord) := by
    simpa using (pi_eq_sum_univ' v)
  conv_lhs => rw [hv, map_sum]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [map_smul]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm v μ) (norm_nonneg _))

/-- Conjugated functions of new coordinates have comparable sizes. -/
theorem edgeSize_conj_le {p q f : Coord → 𝔸} {τ : Coord → Coord} {z : Coord} {B D J c Y : ℝ}
    (hp : DifferentiableAt ℝ p z) (hq : DifferentiableAt ℝ q z) (hτ : DifferentiableAt ℝ τ z)
    (hf : DifferentiableAt ℝ f (τ z)) (hpq : ∀ᶠ w in 𝓝 z, p w * q w = 1)
    (hB : ‖p z‖ ≤ B ∧ ‖q z‖ ≤ B)
    (hD : ∀ μ, ‖fderiv ℝ p z (Pi.single μ 1)‖ ≤ D ∧ ‖fderiv ℝ q z (Pi.single μ 1)‖ ≤ D)
    (hJ : ∀ μ, ‖fderiv ℝ τ z (Pi.single μ 1)‖ ≤ J) (hz : 0 ≤ z 3) (hz' : 0 ≤ τ z 3) (hc0 : 0 ≤ c)
    (hc : z 3 ≤ c * τ z 3) (hY : z 3 ≤ Y) :
    edgeSize (fun w => p w * f (τ w) * q w) z ≤
      (B * B + 8 * (B * D * Y) + 4 * (B * B * J * c)) * edgeSize f (τ z) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB.1
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0).1
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ 0)
  have hY0 : 0 ≤ Y := hz.trans hY
  set a := f (τ z) - 1
  set s := ∑ ν, ‖fderiv ℝ f (τ z) (Pi.single ν 1)‖
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun ν _ => norm_nonneg _
  have hev : (fun w => p w * f (τ w) * q w) =ᶠ[𝓝 z] fun w => p w * (f (τ w) - 1) * q w + 1 :=
    hpq.mono fun w hw => by
      show p w * f (τ w) * q w = p w * (f (τ w) - 1) * q w + 1
      rw [mul_sub, mul_one, sub_mul, hw, sub_add_cancel]
  have hfτ : DifferentiableAt ℝ (fun w => f (τ w) - 1) z := (hf.comp z hτ).sub_const 1
  have h1 : ‖p z * f (τ z) * q z - 1‖ ≤ B * B * ‖a‖ := by
    rw [show p z * f (τ z) * q z - 1 = p z * a * q z from sub_eq_of_eq_add hev.eq_of_nhds]
    calc _ ≤ ‖p z‖ * ‖a‖ * ‖q z‖ := norm_mul₃_le
      _ ≤ B * ‖a‖ * B := by gcongr; exacts [hB.1, hB.2]
      _ = _ := by ring
  have h2 : ∀ μ, ‖fderiv ℝ (fun w => p w * f (τ w) * q w) z (Pi.single μ 1)‖ ≤
      2 * (B * D) * ‖a‖ + B * B * J * s := fun μ => by
    have hd : fderiv ℝ (fun w => p w * f (τ w) * q w) z (Pi.single μ 1) =
        p z * a * fderiv ℝ q z (Pi.single μ 1) +
          (p z * fderiv ℝ f (τ z) (fderiv ℝ τ z (Pi.single μ 1)) * q z +
            fderiv ℝ p z (Pi.single μ 1) * a * q z) := by
      rw [hev.fderiv_eq, fderiv_add_const, fderiv_fun_mul' (hp.fun_mul hfτ) hq,
        fderiv_fun_mul' hp hfτ, fderiv_sub_const, show (fun w => f (τ w)) = f ∘ τ from rfl,
        fderiv_comp z hf hτ]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_mul, ContinuousLinearMap.comp_apply, a]
    have h3 : ‖fderiv ℝ f (τ z) (fderiv ℝ τ z (Pi.single μ 1))‖ ≤ J * s :=
      (norm_apply_le_sum _ _).trans (mul_le_mul_of_nonneg_right (hJ μ) hs0)
    rw [hd]
    calc _ ≤ ‖p z‖ * ‖a‖ * ‖fderiv ℝ q z (Pi.single μ 1)‖ +
          (‖p z‖ * ‖fderiv ℝ f (τ z) (fderiv ℝ τ z (Pi.single μ 1))‖ * ‖q z‖ +
            ‖fderiv ℝ p z (Pi.single μ 1)‖ * ‖a‖ * ‖q z‖) :=
          (norm_add_le _ _).trans (add_le_add norm_mul₃_le
            ((norm_add_le _ _).trans (add_le_add norm_mul₃_le norm_mul₃_le)))
      _ ≤ B * ‖a‖ * D + (B * (J * s) * B + D * ‖a‖ * B) := by
          gcongr
          exacts [hB.1, (hD μ).2, hB.1, hB.2, (hD μ).1, hB.2]
      _ = _ := by ring
  have h4 : z 3 * ∑ μ, ‖fderiv ℝ (fun w => p w * f (τ w) * q w) z (Pi.single μ 1)‖ ≤
      8 * (B * D * Y) * ‖a‖ + 4 * (B * B * J * c) * (τ z 3 * s) := by
    calc _ ≤ z 3 * ∑ _μ : Fin 4, (2 * (B * D) * ‖a‖ + B * B * J * s) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => h2 μ) hz
      _ = 8 * (B * D * z 3) * ‖a‖ + 4 * (B * B * J * z 3) * s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 8 * (B * D * Y) * ‖a‖ + 4 * (B * B * J * (c * τ z 3)) * s := by gcongr
      _ = _ := by ring
  have h5 : 0 ≤ τ z 3 * s := mul_nonneg hz' hs0
  show _ + _ ≤ _ * (‖a‖ + τ z 3 * s)
  have h6 : 0 ≤ ‖a‖ := norm_nonneg a
  have h7 : 0 ≤ B * D * Y := by positivity
  have h8 : 0 ≤ B * B * J * c := by positivity
  nlinarith [mul_nonneg h7 h5, mul_nonneg h8 h6, mul_nonneg (mul_nonneg hB0 hB0) h5]

/-- A function that is smooth on a set with unique derivatives is bounded with its first derivatives
on the compact subsets. -/
theorem exists_norm_fderiv_single_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coord → E} {O K : Set Coord} (hf : ContDiffOn ℝ ∞ f O) (hO : UniqueDiffOn ℝ O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ K, O ∈ 𝓝 z → ‖f z‖ ≤ B ∧ ∀ μ, ‖fderiv ℝ f z (Pi.single μ 1)‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKO)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin hO (by simp)).mono hKO)
  refine ⟨|B₀| + |B₁|, by positivity, fun z hz hzO => ⟨(hB₀ z hz).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))), fun μ => ?_⟩⟩
  rw [← fderivWithin_of_mem_nhds hzO]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]
  exact (hB₁ z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

/-- Conjugation by fixed smooth functions changes sizes by a bounded factor on compact sets. -/
theorem exists_edgeSize_conj_le {u v : Coord → 𝔸} {O K : Set Coord} (hu : ContDiffOn ℝ ∞ u O)
    (hv : ContDiffOn ℝ ∞ v O) (huv : ∀ z ∈ O, u z * v z = 1) (hO : UniqueDiffOn ℝ O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C, 0 < C ∧ ∀ f : Coord → 𝔸, ∀ z ∈ K, O ∈ 𝓝 z → 0 ≤ z 3 → DifferentiableAt ℝ f z →
      edgeSize (fun w => u w * f w * v w) z ≤ C * edgeSize f z := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_fderiv_single_le hu hO hK hKO
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_fderiv_single_le hv hO hK hKO
  obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn (continuous_apply 3).continuousOn
  set B := B₁ + B₂
  refine ⟨B * B + 8 * (B * B * |Y|) + 4 * (B * B * 1 * 1) + 1, by positivity,
    fun f z hz hn hpos hf => ?_⟩
  have hd : ∀ {p : Coord → 𝔸}, ContDiffOn ℝ ∞ p O → DifferentiableAt ℝ p z := fun hp =>
    (hp.contDiffAt hn).differentiableAt (by simp)
  have key := edgeSize_conj_le (τ := id) (J := 1) (c := 1) (hd hu) (hd hv) differentiableAt_id hf
    (mem_of_superset hn huv) ⟨(hB₁ z hz hn).1.trans (le_add_of_nonneg_right hB₂0),
      (hB₂ z hz hn).1.trans (le_add_of_nonneg_left hB₁0)⟩
    (fun μ => ⟨((hB₁ z hz hn).2 μ).trans (le_add_of_nonneg_right hB₂0),
      ((hB₂ z hz hn).2 μ).trans (le_add_of_nonneg_left hB₁0)⟩)
    (fun μ => by
      rw [fderiv_id, ContinuousLinearMap.id_apply, Pi.norm_single, norm_one]) hpos hpos one_pos.le
    (one_mul _).ge
    (((le_abs_self _).trans (hY z hz)).trans (le_abs_self Y))
  exact key.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
    (edgeSize_nonneg f hpos))

/-- **Sizes in two charts are comparable** on compact sets of coordinates. -/
theorem exists_gaugeSize_le [CompleteSpace 𝔸] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (i j : P.ι) {K : Set Coord} (hK : IsCompact K)
    (hKs : K ⊆ domain φ ∩ param φ ⁻¹' (ψ.source ∩ (P.baseSet i ∩ P.baseSet j))) :
    ∃ C, 0 ≤ C ∧ ∀ h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ, ∀ z ∈ K, 0 < z 3 →
      gaugeSize φ i h z ≤ C * gaugeSize ψ j h (coords ψ (param φ z)) := by
  set O := domain φ ∩ param φ ⁻¹' (ψ.source ∩ (P.baseSet i ∩ P.baseSet j)) with hO
  have hV : IsOpen (ψ.source ∩ (P.baseSet i ∩ P.baseSet j)) :=
    ψ.open_source.inter ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j))
  have hOu : UniqueDiffOn ℝ O := fun z hz => (uniqueDiffWithinAt_inter'
    (((contMDiffOn_param hφ).continuousOn z hz.1).preimage_mem_nhdsWithin
      (hV.mem_nhds hz.2))).2 (uniqueDiffOn_domain φ z hz.1)
  have hOn : ∀ z ∈ O, 0 < z 3 → O ∈ 𝓝 z := fun z hz hpos => by
    have hd : domain φ ∈ 𝓝 z :=
      mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz.1, hpos⟩) inter_subset_left
    exact inter_mem hd (((contMDiffOn_param hφ).continuousOn.continuousAt hd).preimage_mem_nhds
      (hV.mem_nhds hz.2))
  have hp := (contDiffOn_transition_param (P := P) hφ i j).mono (t := O) fun z hz => ⟨hz.1, hz.2.2⟩
  have hq := (contDiffOn_transition_param (P := P) hφ j i).mono (t := O)
    fun z hz => ⟨hz.1, hz.2.2.symm⟩
  have hτ := (contDiffOn_coords_param hφ hψ).mono (t := O) fun z hz => ⟨hz.1, hz.2.1⟩
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_fderiv_single_le hp hOu hK hKs
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_fderiv_single_le hq hOu hK hKs
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_fderiv_single_le hτ hOu hK hKs
  obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn (continuous_apply 3).continuousOn
  obtain ⟨c, _, hc, -, hcK⟩ := exists_mul_le_coords_le_mul hφ hψ hK
    (hKs.trans fun z hz => ⟨hz.1, hz.2.1⟩)
  set B := B₁ + B₂
  refine ⟨B * B + 8 * (B * B * |Y|) + 4 * (B * B * J * c⁻¹), by positivity, fun h z hz hpos => ?_⟩
  have hzO := hKs hz
  have hn := hOn z hzO hpos
  have hpos' := (coords_param_pos_iff hφ hψ hzO.1 hzO.2.1).2 hpos
  have hf : DifferentiableAt ℝ (readIn ψ (h.toFun j j)) (coords ψ (param φ z)) :=
    (readIn_toFun h hψ (coords_mem_domain hzO.2.1) hpos'
      (by rw [param_coords hzO.2.1]; exact hzO.2.2.2)).1.1.differentiableAt (by simp)
  have hev : readIn φ (h.toFun i i) =ᶠ[𝓝 z] fun w => P.transition i j (param φ w) *
      readIn ψ (h.toFun j j) ((coords ψ ∘ param φ) w) * P.transition j i (param φ w) := by
    filter_upwards [hn, (isOpen_domain_inter_pos φ).mem_nhds ⟨hzO.1, hpos⟩] with w hw hw'
    have hw3 := (coords_param_pos_iff hφ hψ hw.1 hw.2.1).2 hw'.2
    have hx := (transition_mul_toFun (Q := interiorBundle P) h i j
      (x := ⟨param φ w, (param_mem_interior_iff hφ hw.1).2 hw'.2⟩) hw.2.2).1
    have he : readIn ψ (h.toFun j j) (coords ψ (param φ w)) =
        h.toFun j j ⟨param φ w, (param_mem_interior_iff hφ hw.1).2 hw'.2⟩ := by
      rw [readIn_apply hψ (coords_mem_domain hw.2.1) hw3]
      exact congrArg _ (Subtype.ext (param_coords hw.2.1))
    rw [Function.comp_apply, he, readIn_apply hφ hw.1 hw'.2]
    refine Eq.trans ?_ (congrArg (· * P.transition j i (param φ w)) hx.symm)
    exact ((mul_assoc _ _ _).trans ((congrArg _ (transition_inverse i j hw.2.2)).trans
      (mul_one _))).symm
  have key := edgeSize_conj_le ((hp.contDiffAt hn).differentiableAt (by simp))
    ((hq.contDiffAt hn).differentiableAt (by simp))
    ((hτ.contDiffAt hn).differentiableAt (by simp)) hf
    (mem_of_superset hn fun w hw => transition_inverse i j hw.2.2)
    ⟨(hB₁ z hz hn).1.trans (le_add_of_nonneg_right hB₂0),
      (hB₂ z hz hn).1.trans (le_add_of_nonneg_left hB₁0)⟩
    (fun μ => ⟨((hB₁ z hz hn).2 μ).trans (le_add_of_nonneg_right hB₂0),
      ((hB₂ z hz hn).2 μ).trans (le_add_of_nonneg_left hB₁0)⟩)
    (hJ z hz hn).2 hpos.le hpos'.le (inv_nonneg.2 hc.le)
    ((le_inv_mul_iff₀ hc).2 (hcK z hz).1) (((le_abs_self _).trans (hY z hz)).trans (le_abs_self Y))
  exact (edgeSize_congr hev).trans_le key

/-- The gauge transformation `h` is the identity at the point `x` of the boundary: near `x` it tends
to the identity and `y dh` to zero. -/
def IsTrivialAt (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (x : W) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, x ∈ φ.source → ∀ i, x ∈ P.baseSet i →
    Tendsto (fun y : interiorOpens W => gaugeSize φ i h (coords φ y))
      (comap Subtype.val (𝓝 x)) (𝓝 0)

/-- **One chart decides** whether a gauge transformation is the identity at a point. -/
theorem isTrivialAt_of_chart [CompleteSpace 𝔸] {j : P.ι} {x : W}
    {h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hxψ : x ∈ ψ.source) (hj : x ∈ P.baseSet j)
    (hx : Tendsto (fun y : interiorOpens W => gaugeSize ψ j h (coords ψ y))
      (comap Subtype.val (𝓝 x)) (𝓝 0)) : IsTrivialAt h x := by
  intro φ hφ hxφ i hi
  have := (𝓡∂ 4).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) W
  obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset (φ.open_source.inter
    (ψ.open_source.inter ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)))) ⟨hxφ, hxψ, hi, hj⟩
  obtain ⟨C, hC0, hC⟩ := exists_gaugeSize_le hφ hψ i j
    (hK.image_of_continuousOn ((contMDiffOn_coords hφ).continuousOn.mono fun y hy => (hKs hy).1))
    (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨coords_mem_domain (hKs hy).1, ?_⟩
      rw [mem_preimage, param_coords (hKs hy).1]
      exact (hKs hy).2)
  have h0 := hx.const_mul C
  rw [mul_zero] at h0
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ)] with y hy
    exact edgeSize_nonneg _ (nonneg_of_mem_domain (coords_mem_domain hy))
  · filter_upwards [preimage_mem_comap (mem_interior_iff_mem_nhds.1 hxK)] with y hy
    have h1 := hC h _ (mem_image_of_mem _ hy) ((param_mem_interior_iff hφ
      (coords_mem_domain (hKs hy).1)).1 (by rw [param_coords (hKs hy).1]; exact y.2))
    rwa [param_coords (hKs hy).1] at h1

/-- The values and the derivatives of a gauge transformation in a chart. -/
theorem readIn_coords [CompleteSpace 𝔸] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι}
    (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) {y : interiorOpens W}
    (hy : (y : W) ∈ φ.source) (hi : (y : W) ∈ P.baseSet i) :
    0 < coords φ y 3 ∧ readIn φ (h.toFun i i) (coords φ y) = h.toFun i i y ∧
      ∀ μ, fderiv ℝ (readIn φ (h.toFun i i)) (coords φ y) (Pi.single μ 1) =
        mvfderiv (𝓡∂ 4) (h.toFun i i) y (frame φ (coords φ y) μ) := by
  have hd := coords_mem_domain hy
  have hpos : 0 < coords φ y 3 :=
    (param_mem_interior_iff hφ hd).1 (by rw [param_coords hy]; exact y.2)
  have he : (⟨param φ (coords φ y), (param_mem_interior_iff hφ hd).2 hpos⟩ : interiorOpens W) = y :=
    Subtype.ext (param_coords hy)
  refine ⟨hpos, (readIn_apply hφ hd hpos _).trans (congrArg _ he), fun μ => ?_⟩
  have hm := (contMDiffAt_toFun h (i := i) (x := ⟨param φ (coords φ y),
    (param_mem_interior_iff hφ hd).2 hpos⟩) (by rw [he]; exact hi)).1.mdifferentiableAt (by simp)
  refine (fderiv_readIn hφ hd hpos hm μ).trans ?_
  exact congrArg (fun y' : interiorOpens W => (mvfderiv (𝓡∂ 4) (h.toFun i i) y' :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] 𝔸) (frame φ (coords φ y) μ)) he

/-- Gauge transformations that agree over an open set have the same size there. -/
theorem gaugeSize_congr {h h' : (interiorBundle P).IsomorphismOn (interiorBundle P) univ}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} {V : Set W} (hV : IsOpen V)
    (he : ∀ x ∈ (interiorBundle P).baseSet i, (x : W) ∈ V → h.toFun i i x = h'.toFun i i x)
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) (hi : param φ z ∈ P.baseSet i)
    (hzV : param φ z ∈ V) : gaugeSize φ i h z = gaugeSize φ i h' z := by
  have hn : domain φ ∩ {w | 0 < w 3} ∈ 𝓝 z := (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩
  refine edgeSize_congr ?_
  filter_upwards [hn, ((contMDiffOn_param hφ).continuousOn.continuousAt
    (mem_of_superset hn inter_subset_left)).preimage_mem_nhds
      (((P.isOpen_baseSet i).inter hV).mem_nhds ⟨hi, hzV⟩)] with w hw hw'
  rw [readIn_apply hφ hw.1 hw.2, readIn_apply hφ hw.1 hw.2]
  exact he _ hw'.1 hw'.2

/-- A gauge transformation that is the identity off a closed set has size zero there. -/
theorem gaugeSize_eq_zero {h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} {M : Set W} (hM : IsClosed M)
    (h1 : ∀ x ∈ (interiorBundle P).baseSet i, (x : W) ∉ M → h.toFun i i x = 1) {z : Coord}
    (hz : z ∈ domain φ) (hpos : 0 < z 3) (hi : param φ z ∈ P.baseSet i) (hzM : param φ z ∉ M) :
    gaugeSize φ i h z = 0 := by
  have hn : domain φ ∩ {w | 0 < w 3} ∈ 𝓝 z := (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩
  refine edgeSize_eq_zero ?_
  filter_upwards [hn, ((contMDiffOn_param hφ).continuousOn.continuousAt
    (mem_of_superset hn inter_subset_left)).preimage_mem_nhds
      (((P.isOpen_baseSet i).inter hM.isOpen_compl).mem_nhds ⟨hi, hzM⟩)] with w hw hw'
  rw [readIn_apply hφ hw.1 hw.2]
  exact h1 _ hw'.1 hw'.2

/-- A gauge transformation is the identity at `x` when it tends to the identity there and `y dh` to
zero. -/
theorem isTrivialAt_iff [CompleteSpace 𝔸] {x : W}
    {h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ} :
    IsTrivialAt h x ↔ ∀ i, x ∈ P.baseSet i →
      Tendsto (h.toFun i i) (comap Subtype.val (𝓝 x)) (𝓝 1) ∧
      ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, x ∈ φ.source → ∀ μ,
        Tendsto (fun y : interiorOpens W =>
            coords φ y 3 • mvfderiv (𝓡∂ 4) (h.toFun i i) y (frame φ (coords φ y) μ))
          (comap Subtype.val (𝓝 x)) (𝓝 0) := by
  have hev : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, x ∈ φ.source → ∀ i, x ∈ P.baseSet i →
      ∀ᶠ y : interiorOpens W in comap Subtype.val (𝓝 x), gaugeSize φ i h (coords φ y) =
        ‖h.toFun i i y - 1‖ +
          ∑ μ, ‖coords φ y 3 • mvfderiv (𝓡∂ 4) (h.toFun i i) y (frame φ (coords φ y) μ)‖ :=
    fun φ hφ hx i hi => by
      filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hx),
        preimage_mem_comap ((P.isOpen_baseSet i).mem_nhds hi)] with y hy hyi
      obtain ⟨hpos, h1, h2⟩ := readIn_coords hφ h hy hyi
      simp only [gaugeSize, edgeSize, h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
        Finset.mul_sum]
  constructor
  · intro hx i hi
    have hb : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, x ∈ φ.source →
        Tendsto (fun y : interiorOpens W => ‖h.toFun i i y - 1‖ +
          ∑ μ, ‖coords φ y 3 • mvfderiv (𝓡∂ 4) (h.toFun i i) y (frame φ (coords φ y) μ)‖)
          (comap Subtype.val (𝓝 x)) (𝓝 0) := fun φ hφ hxφ =>
      (hx φ hφ hxφ i hi).congr' (hev φ hφ hxφ i hi)
    refine ⟨tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun y => ?_) (hb (chartAt _ x)
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x))), fun φ hφ hxφ μ =>
        squeeze_zero_norm (fun y => ?_) (hb φ hφ hxφ)⟩
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun μ _ => norm_nonneg _)
    · exact (Finset.single_le_sum (f := fun μ => ‖coords φ y 3 •
        mvfderiv (𝓡∂ 4) (h.toFun i i) y (frame φ (coords φ y) μ)‖) (fun μ _ => norm_nonneg _)
        (Finset.mem_univ μ)).trans (le_add_of_nonneg_left (norm_nonneg _))
  · intro hx φ hφ hxφ i hi
    have h1 := (tendsto_sub_nhds_zero_iff.2 (hx i hi).1).norm
    have h2 := tendsto_finsetSum Finset.univ fun μ _ => ((hx i hi).2 φ hφ hxφ μ).norm
    have h3 := h1.add h2
    simp only [norm_zero, Finset.sum_const_zero, add_zero] at h3
    exact h3.congr' ((hev φ hφ hxφ i hi).mono fun _ h => h.symm)

/-- The size of a product. -/
theorem edgeSize_mul_le {f g : Coord → 𝔸} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hz : 0 ≤ z 3) :
    edgeSize (fun w => f w * g w) z ≤
      edgeSize f z * (‖(1 : 𝔸)‖ + edgeSize g z) + (‖(1 : 𝔸)‖ + edgeSize f z) * edgeSize g z := by
  have hb : ∀ k : Coord → 𝔸, ‖k z‖ ≤ ‖(1 : 𝔸)‖ + ‖k z - 1‖ := fun k => by
    simpa using norm_add_le (1 : 𝔸) (k z - 1)
  have h0 : ∀ k : Coord → 𝔸, 0 ≤ ∑ μ, ‖fderiv ℝ k z (Pi.single μ 1)‖ := fun k =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖f z * g z - 1‖ ≤ ‖f z - 1‖ * ‖g z‖ + ‖g z - 1‖ := by
    rw [show f z * g z - 1 = (f z - 1) * g z + (g z - 1) by noncomm_ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
  have h2 : ∑ μ, ‖fderiv ℝ (fun w => f w * g w) z (Pi.single μ 1)‖ ≤
      ‖f z‖ * ∑ μ, ‖fderiv ℝ g z (Pi.single μ 1)‖ +
        (∑ μ, ‖fderiv ℝ f z (Pi.single μ 1)‖) * ‖g z‖ := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [fderiv_fun_mul' hf hg]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h3 : ‖g z - 1‖ ≤ ‖(1 : 𝔸)‖ * ‖g z - 1‖ := by simpa using norm_mul_le (1 : 𝔸) (g z - 1)
  have h4 := mul_nonneg hz (h0 f)
  have h5 := mul_nonneg hz (h0 g)
  have h6 := norm_nonneg (f z - 1)
  have h7 := norm_nonneg (g z - 1)
  calc edgeSize (fun w => f w * g w) z
      ≤ ‖f z - 1‖ * (‖(1 : 𝔸)‖ + ‖g z - 1‖) + ‖(1 : 𝔸)‖ * ‖g z - 1‖ +
        ((‖(1 : 𝔸)‖ + ‖f z - 1‖) * (z 3 * ∑ μ, ‖fderiv ℝ g z (Pi.single μ 1)‖) +
          z 3 * (∑ μ, ‖fderiv ℝ f z (Pi.single μ 1)‖) * (‖(1 : 𝔸)‖ + ‖g z - 1‖)) := by
        refine add_le_add (h1.trans (add_le_add ?_ h3)) ((mul_le_mul_of_nonneg_left h2 hz).trans ?_)
        · exact mul_le_mul_of_nonneg_left (hb g) h6
        · rw [mul_add, ← mul_assoc (z 3) _ ‖g z‖, mul_left_comm]
          exact add_le_add (mul_le_mul_of_nonneg_right (hb f) h5)
            (mul_le_mul_of_nonneg_left (hb g) h4)
    _ ≤ _ := by
        rw [edgeSize, edgeSize]
        nlinarith [mul_nonneg h4 h5, mul_nonneg h4 h7, mul_nonneg h6 h7, mul_nonneg h6 h5]

/-- A product of gauge transformations that are the identity at a point is so. -/
theorem IsTrivialAt.product [CompleteSpace 𝔸] {x : W}
    {h h' : (interiorBundle P).IsomorphismOn (interiorBundle P) univ} (hh : IsTrivialAt h x)
    (hh' : IsTrivialAt h' x) : IsTrivialAt (product h h') x := by
  intro φ hφ hxφ i hi
  have h1 := hh φ hφ hxφ i hi
  have h2 := hh' φ hφ hxφ i hi
  have h3 := (h1.mul (h2.const_add ‖(1 : 𝔸)‖)).add ((h1.const_add ‖(1 : 𝔸)‖).mul h2)
  rw [zero_mul, mul_zero, add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3 <;>
  filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ),
    preimage_mem_comap ((P.isOpen_baseSet i).mem_nhds hi)] with y hy hyi
  · exact edgeSize_nonneg _ (nonneg_of_mem_domain (coords_mem_domain hy))
  · have hd := coords_mem_domain hy
    have hpos := (readIn_coords hφ h hy hyi).1
    have hp : param φ (coords φ y) ∈ P.baseSet i := by rwa [param_coords hy]
    have he : readIn φ ((NahmPole.product h h').toFun i i) =
        fun w => readIn φ (h.toFun i i) w * readIn φ (h'.toFun i i) w := funext fun w => by
      unfold readIn
      split_ifs
      · rfl
      · rw [mul_one]
    rw [gaugeSize, he]
    exact edgeSize_mul_le ((readIn_toFun h hφ hd hpos hp).1.1.differentiableAt (by simp))
      ((readIn_toFun h' hφ hd hpos hp).1.1.differentiableAt (by simp)) hpos.le

/-- The size of the inverse. -/
theorem edgeSize_inverse_le [CompleteSpace 𝔸] {f : Coord → 𝔸} {z : Coord}
    (hf : DifferentiableAt ℝ f z) (hu : IsUnit (f z)) (hz : 0 ≤ z 3) :
    edgeSize (fun w => Ring.inverse (f w)) z ≤
      (‖Ring.inverse (f z)‖ + ‖Ring.inverse (f z)‖ * ‖Ring.inverse (f z)‖) * edgeSize f z := by
  set b := Ring.inverse (f z)
  have h1 : ‖b - 1‖ ≤ ‖b‖ * ‖f z - 1‖ := by
    rw [norm_sub_rev, show 1 - b = b * (f z - 1) by
      rw [mul_sub, mul_one, Ring.inverse_mul_cancel _ hu]]
    exact norm_mul_le _ _
  have h2 : ∀ μ, ‖fderiv ℝ (fun w => Ring.inverse (f w)) z (Pi.single μ 1)‖ ≤
      ‖b‖ * ‖b‖ * ‖fderiv ℝ f z (Pi.single μ 1)‖ := fun μ => by
    obtain ⟨u, hu'⟩ := hu
    have hi : HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ 𝔸 ↑u⁻¹ ↑u⁻¹) (f z) := hu' ▸ hasFDerivAt_ringInverse u
    have hb : (↑u⁻¹ : 𝔸) = b := by rw [← Ring.inverse_unit, hu']
    rw [show fderiv ℝ (fun w => Ring.inverse (f w)) z = _ from
      (hi.comp z hf.hasFDerivAt).fderiv, hb]
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, norm_neg,
      ContinuousLinearMap.mulLeftRight_apply]
    exact norm_mul₃_le.trans (le_of_eq (by ring))
  have h3 : z 3 * ∑ μ, ‖fderiv ℝ (fun w => Ring.inverse (f w)) z (Pi.single μ 1)‖ ≤
      ‖b‖ * ‖b‖ * (z 3 * ∑ μ, ‖fderiv ℝ f z (Pi.single μ 1)‖) := by
    rw [mul_left_comm, Finset.mul_sum (a := ‖b‖ * ‖b‖)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => h2 μ) hz
  have h4 : 0 ≤ z 3 * ∑ μ, ‖fderiv ℝ f z (Pi.single μ 1)‖ :=
    mul_nonneg hz (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine (add_le_add h1 h3).trans ?_
  rw [edgeSize]
  nlinarith [mul_nonneg (norm_nonneg b) h4,
    mul_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg b)) (norm_nonneg (f z - 1))]

/-- The inverse of a gauge transformation that is the identity at a point is so. -/
theorem IsTrivialAt.inverse [CompleteSpace 𝔸] {x : W}
    {h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ} (hh : IsTrivialAt h x) :
    IsTrivialAt (inverse h) x := by
  intro φ hφ hxφ i hi
  have hc : ContinuousAt Ring.inverse ((1 : 𝔸ˣ) : 𝔸) := NormedRing.inverse_continuousAt 1
  have h1 := (hc.tendsto.comp (isTrivialAt_iff.1 hh i hi).1).norm
  rw [Units.val_one, Ring.inverse_one] at h1
  have h3 := (h1.add (h1.mul h1)).mul (hh φ hφ hxφ i hi)
  rw [mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3 <;>
  filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ),
    preimage_mem_comap ((P.isOpen_baseSet i).mem_nhds hi)] with y hy hyi
  · exact edgeSize_nonneg _ (nonneg_of_mem_domain (coords_mem_domain hy))
  · have hd := coords_mem_domain hy
    obtain ⟨hpos, hr, -⟩ := readIn_coords hφ h hy hyi
    have hp : param φ (coords φ y) ∈ P.baseSet i := by rwa [param_coords hy]
    have hev : readIn φ ((NahmPole.inverse h).toFun i i) =ᶠ[𝓝 (coords φ y)]
        fun w => Ring.inverse (readIn φ (h.toFun i i) w) := by
      have hn : domain φ ∩ {w | 0 < w 3} ∈ 𝓝 (coords φ y) :=
        (isOpen_domain_inter_pos φ).mem_nhds ⟨hd, hpos⟩
      filter_upwards [hn, ((contMDiffOn_param hφ).continuousOn.continuousAt
        (mem_of_superset hn inter_subset_left)).preimage_mem_nhds
          ((P.isOpen_baseSet i).mem_nhds hp)] with w hw hwi
      rw [readIn_apply hφ hw.1 hw.2, readIn_apply hφ hw.1 hw.2]
      exact inverse_toFun (Q := interiorBundle P) h hwi
    have hu : IsUnit (readIn φ (h.toFun i i) (coords φ y)) := by
      rw [hr]
      exact h.isUnit i i y ⟨⟨hyi, hyi⟩, mem_univ y⟩
    have h4 := edgeSize_inverse_le
      ((readIn_toFun h hφ hd hpos hp).1.1.differentiableAt (by simp)) hu hpos.le
    rw [hr] at h4
    exact (edgeSize_congr hev).trans_le h4

end FurtherNotions.NahmPole

end
