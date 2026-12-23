/-
Fields with a Nahm pole times the normal coordinate, up to the boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.Components
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ExtendFrom

/-!
# Fields with a Nahm pole, times `y`

For fields with a Nahm pole, `y A` and `y Φ` extend continuously to `y = 0` in every chart of the
maximal atlas and every trivialisation over it, not only in the product charts and gauges of the
boundary condition: the quotient of the normal coordinates of two charts extends by the normal
derivative of one of them, and the gauge and the transition functions are smooth up to the boundary.
-/

open Set Filter
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- A `C¹` function on a relatively open part of the half-space that vanishes where `y = 0` has, at
a boundary point, the normal derivative as the limit of its quotient by `y`. -/
theorem tendsto_div_normal {f : Coord → ℝ} {O : Set Coord} {p : Coord}
    (hO : O ∈ 𝓝[{z : Coord | 0 ≤ z 3}] p) (hp : p 3 = 0) (hu : UniqueDiffOn ℝ O)
    (hf : ContDiffOn ℝ 1 f O) (h0 : ∀ z ∈ O, z 3 = 0 → f z = 0) :
    Tendsto (fun z => f z / z 3) (𝓝[{z : Coord | 0 < z 3}] p)
      (𝓝 (fderivWithin ℝ f O p (Pi.single 3 1))) := by
  set L := fderivWithin ℝ f O p with hL
  have hpO : p ∈ O := mem_of_mem_nhdsWithin (by simp [hp] : p ∈ {z : Coord | 0 ≤ z 3}) hO
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro e he
  have hc := (hf.continuousOn_fderivWithin hu le_rfl p hpO)
  obtain ⟨d₁, hd₁, hd₁'⟩ := Metric.continuousWithinAt_iff.1 hc (e / 2) (half_pos he)
  obtain ⟨d₂, hd₂, hd₂'⟩ := Metric.mem_nhdsWithin_iff.1 hO
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun z hz hzd => ?_⟩
  set s := Metric.ball p (min d₁ d₂) ∩ {z : Coord | 0 ≤ z 3} with hs
  have hsO : s ⊆ O := fun w hw =>
    hd₂' ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
  have hconv : Convex ℝ s := (convex_ball p _).inter
    (convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0)
  have hz' : 0 < z 3 := hz
  set z₀ : Coord := Function.update z 3 0 with hz₀
  have hzs : z ∈ s := ⟨hzd, show 0 ≤ z 3 from hz'.le⟩
  have hz₀s : z₀ ∈ s := by
    refine ⟨Metric.mem_ball.2 (lt_of_le_of_lt ?_ hzd), by simp [hz₀]⟩
    refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
    rcases eq_or_ne k 3 with rfl | hk
    · simp [hz₀, hp]
    · simpa [hz₀, hk] using dist_le_pi_dist z p k
  have hsub : z - z₀ = z 3 • (Pi.single 3 1 : Coord) := by
    funext k
    rcases eq_or_ne k 3 with rfl | hk
    · simp [hz₀]
    · simp [hz₀, hk]
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderivWithin ℝ f O) (φ := L) (C := e / 2) (s := s)
    (fun w hw => (((hf w (hsO hw)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt).mono hsO)
    (fun w hw => by
      rw [← dist_eq_norm]
      exact (hd₁' (hsO hw) (lt_of_lt_of_le hw.1 (min_le_left _ _))).le) hconv hz₀s hzs
  rw [h0 z₀ (hsO hz₀s) (by simp [hz₀]), sub_zero, hsub, map_smul, norm_smul, Pi.norm_single,
    smul_eq_mul, norm_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz'] at key
  rw [dist_eq_norm, Real.norm_eq_abs,
    show f z / z 3 - L (Pi.single 3 1) = (f z - z 3 * L (Pi.single 3 1)) / z 3 by field_simp,
    abs_div, abs_of_pos hz', div_lt_iff₀ hz']
  nlinarith

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The quotient of the normal coordinates of two charts has a limit at a boundary point, the normal
derivative of the one in the other. -/
theorem tendsto_div_coords (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {p : Coord} (hp : p ∈ domain ψ) (hp0 : p 3 = 0)
    (hpφ : param ψ p ∈ φ.source) :
    Tendsto (fun w => coords φ (param ψ w) 3 / w 3) (𝓝[{w : Coord | 0 < w 3}] p)
      (𝓝 (fderivWithin ℝ (coords φ ∘ param ψ) (domain ψ ∩ param ψ ⁻¹' φ.source) p
        (Pi.single 3 1) 3)) := by
  have hu := uniqueDiffOn_overlap hψ φ
  have hT := contDiffOn_coords_param hψ hφ
  rw [show fderivWithin ℝ (coords φ ∘ param ψ) (domain ψ ∩ param ψ ⁻¹' φ.source) p
      (Pi.single 3 1) 3 = fderivWithin ℝ (fun w => coords φ (param ψ w) 3)
        (domain ψ ∩ param ψ ⁻¹' φ.source) p (Pi.single 3 1) from
    (DFunLike.congr_fun (fderivWithin_apply (((hT p ⟨hp, hpφ⟩).differentiableWithinAt (by simp)))
      (hu p ⟨hp, hpφ⟩) 3) _).symm]
  refine tendsto_div_normal ?_ hp0 hu ?_ ?_
  · obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq ψ
    have h1 : 𝓝[domain ψ] p = 𝓝[{z : Coord | 0 ≤ z 3}] p := by
      rw [hUe, inter_comm]
      exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hUe ▸ hp).1))
    exact h1 ▸ overlap_mem_nhdsWithin hψ hp hpφ
  · exact (contDiffOn_pi.1 hT 3).of_le (by simp)
  · intro w hw hw0
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain (coords_mem_domain hw.2))
    exact absurd ((coords_param_pos_iff hψ hφ hw.1 hw.2).1 h) hw0.not_gt

theorem exists_tendsto_div_coords (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {p : Coord} (hp : p ∈ domain ψ) (hp0 : p 3 = 0)
    (hpφ : param ψ p ∈ φ.source) :
    ∃ l, Tendsto (fun w => coords φ (param ψ w) 3 / w 3) (𝓝[{w : Coord | 0 < w 3}] p) (𝓝 l) :=
  ⟨_, tendsto_div_coords hφ hψ hp hp0 hpφ⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- In the chart and gauge of the boundary condition `y A → 0` and `y Φ` has a limit. -/
theorem tendsto_smul_connectionIn_higgsIn {t : Fin 3 → 𝔸}
    {F : Fields P} {i : P.ι} {u v : Coord → 𝔸}
    {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hu : ContDiffOn ℝ ∞ u (domain φ)) (hv : ContDiffOn ℝ ∞ v (domain φ))
    (hunit : ∀ z ∈ domain φ, u z * v z = 1)
    (he : ∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ))
    (hbound : ∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
      ‖v z * F.connectionIn φ i z μ * u z +
          v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤ C * z 3 ^ (ε - 1) ∧
      ‖v z * F.higgsIn φ i z μ * u z -
          (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) μ‖ ≤
        C * z 3 ^ (ε - 1))
    {p : Coord} (hp : p ∈ domain φ) (hp0 : p 3 = 0) (μ : Fin 4) :
    Tendsto (fun z => z 3 • F.connectionIn φ i z μ) (𝓝[domain φ ∩ {z | 0 < z 3}] p) (𝓝 0) ∧
      Tendsto (fun z => z 3 • F.higgsIn φ i z μ) (𝓝[domain φ ∩ {z | 0 < z 3}] p)
        (𝓝 (u p * (Fin.snoc (fun b => ∑ a, e (Fin.init p) a b • t a) 0 : Fin 4 → 𝔸) μ * v p)) := by
  set l := 𝓝[domain φ ∩ {z : Coord | 0 < z 3}] p
  have hl : l ≤ 𝓝[domain φ] p := nhdsWithin_mono _ inter_subset_left
  have hy : Tendsto (fun z : Coord => z 3) l (𝓝 0) :=
    hp0 ▸ ((continuous_apply 3).tendsto p).mono_left nhdsWithin_le_nhds
  have hbnd : ∀ R : Coord → 𝔸,
      (∀ z ∈ domain φ ∩ {z | 0 < z 3}, ‖R z‖ ≤ C * z 3 ^ (ε - 1)) →
        Tendsto (fun z => z 3 • R z) l (𝓝 0) := by
    intro R hR
    refine squeeze_zero_norm' (a := fun z => C * z 3 ^ ε) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz3 : 0 < z 3 := hz.2
      calc ‖z 3 • R z‖ = z 3 * ‖R z‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz3]
        _ ≤ z 3 * (C * z 3 ^ (ε - 1)) := mul_le_mul_of_nonneg_left (hR z hz) hz3.le
        _ = C * z 3 ^ ε := by rw [Real.rpow_sub_one hz3.ne']; field_simp
    · simpa [Real.zero_rpow hε.ne'] using (hy.rpow_const (Or.inr hε.le)).const_mul C
  have htu := ((hu p hp).continuousWithinAt).tendsto.mono_left hl
  have htv := ((hv p hp).continuousWithinAt).tendsto.mono_left hl
  constructor
  · have h1 := (htu.mul (hbnd _ fun z hz => (hbound z hz.1 hz.2 μ).1)).mul htv
    have h2 := (hy.smul ((((hu.continuousOn_fderivWithin (uniqueDiffOn_domain φ)
      (by simp)).clm_apply (continuousOn_const (c := (Pi.single μ 1 : Coord)))) p
      hp).tendsto.mono_left hl)).mul htv
    have h3 := h1.sub h2
    simp only [mul_zero, zero_mul, zero_smul, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [fderivWithin_of_mem_nhds
      (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds hz) inter_subset_left)]
    simp only [smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
      hunit z hz.1, one_mul, add_sub_cancel_right]
    simp only [mul_assoc, hunit z hz.1, mul_one]
  · have hei : ∀ a b, ContinuousWithinAt (fun z => e (Fin.init z) a b) (domain φ) p := fun a b =>
      ((he a b).continuousOn _ (mem_image_of_mem _ hp)).comp
        (continuous_pi fun k : Fin 3 => continuous_apply k.castSucc).continuousWithinAt
        (mapsTo_image _ _)
    have hs : Tendsto (fun z => (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 :
        Fin 4 → 𝔸) μ) l (𝓝 ((Fin.snoc (fun b => ∑ a, e (Fin.init p) a b • t a) 0 :
        Fin 4 → 𝔸) μ)) := by
      induction μ using Fin.lastCases with
      | last => simp [Fin.snoc, tendsto_const_nhds]
      | cast b =>
        simp only [Fin.snoc_castSucc]
        exact tendsto_finsetSum _ fun a _ =>
          ((hei a b).tendsto.mono_left hl).smul_const (t a)
    have h1 := (htu.mul ((hbnd _ fun z hz => (hbound z hz.1 hz.2 μ).2).add hs)).mul htv
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [smul_sub, smul_inv_smul₀ (ne_of_gt hz.2), sub_add_cancel]
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hunit z hz.1, one_mul]
    simp only [mul_assoc, hunit z hz.1, mul_one]

/-- Limits of `y A` and `y Φ` at a boundary point in one chart and trivialisation give those in
another. -/
theorem tendsto_smul_change {F : Fields P} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i j : P.ι} (hi : φ.source ⊆ P.baseSet i)
    (hj : ψ.source ⊆ P.baseSet j) {z₀ : Coord} (hz₀ : z₀ ∈ domain φ) (h0 : z₀ 3 = 0)
    (hxψ : param φ z₀ ∈ ψ.source) {r : ℝ}
    (hr : Tendsto (fun w => coords φ (param ψ w) 3 / w 3)
      (𝓝[{w : Coord | 0 < w 3}] (coords ψ (param φ z₀))) (𝓝 r)) {A Φ : Fin 4 → 𝔸}
    (hAΦ : ∀ ν, Tendsto (fun w => w 3 • F.connectionIn ψ j w ν)
          (𝓝[domain ψ ∩ {w | 0 < w 3}] (coords ψ (param φ z₀))) (𝓝 (A ν)) ∧
        Tendsto (fun w => w 3 • F.higgsIn ψ j w ν)
          (𝓝[domain ψ ∩ {w | 0 < w 3}] (coords ψ (param φ z₀))) (𝓝 (Φ ν))) (μ : Fin 4) :
    let J := fun ν => fderivWithin ℝ (coords ψ ∘ param φ) (domain φ ∩ param φ ⁻¹' ψ.source) z₀
      (Pi.single μ 1) ν
    Tendsto (fun z => z 3 • F.connectionIn φ i z μ) (𝓝[domain φ ∩ {z | 0 < z 3}] z₀)
        (𝓝 (P.transition i j (param φ z₀) * (∑ ν, J ν • r • A ν) *
          P.transition j i (param φ z₀))) ∧
      Tendsto (fun z => z 3 • F.higgsIn φ i z μ) (𝓝[domain φ ∩ {z | 0 < z 3}] z₀)
        (𝓝 (P.transition i j (param φ z₀) * (∑ ν, J ν • r • Φ ν) *
          P.transition j i (param φ z₀))) := by
  intro J
  set l := 𝓝[domain φ ∩ {z : Coord | 0 < z 3}] z₀
  set O := domain φ ∩ param φ ⁻¹' ψ.source
  set T := coords ψ ∘ param φ with hTdef
  set p := coords ψ (param φ z₀)
  have hlφ : l ≤ 𝓝[domain φ] z₀ := nhdsWithin_mono _ inter_subset_left
  have hev : ∀ᶠ z in l, z ∈ O ∧ 0 < z 3 :=
    Eventually.and (hlφ (overlap_mem_nhdsWithin hφ hz₀ hxψ) : ∀ᶠ z in l, z ∈ O)
      (mem_of_superset self_mem_nhdsWithin fun z hz => hz.2)
  have hlO : l ≤ 𝓝[O] z₀ := le_inf inf_le_left (le_principal_iff.2 (hev.mono fun z hz => hz.1))
  have hTt : Tendsto T l (𝓝[domain ψ ∩ {w : Coord | 0 < w 3}] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun z hz => ⟨coords_mem_domain hz.1.2,
      (coords_param_pos_iff hφ hψ hz.1.1 hz.1.2).2 hz.2⟩⟩
    exact ((contDiffOn_coords_param hφ hψ).continuousOn z₀ ⟨hz₀, hxψ⟩).tendsto.mono_left hlO
  have hy : Tendsto (fun z : Coord => z 3) l (𝓝 0) :=
    h0 ▸ ((continuous_apply 3).tendsto z₀).mono_left nhdsWithin_le_nhds
  have hT := (contDiffOn_coords_param hφ hψ).continuousOn_fderivWithin (uniqueDiffOn_overlap hφ ψ)
    (by simp)
  have hJ : ∀ ν, Tendsto (fun z => fderivWithin ℝ T O z (Pi.single μ 1) ν) l (𝓝 (J ν)) := fun ν =>
    (((continuous_apply ν).comp_continuousOn (hT.clm_apply continuousOn_const)) z₀
      ⟨hz₀, hxψ⟩).tendsto.mono_left hlO
  have hlg : ∀ a b : P.ι, param φ z₀ ∈ P.baseSet a ∩ P.baseSet b →
      l ≤ 𝓝[domain φ ∩ param φ ⁻¹' (P.baseSet a ∩ P.baseSet b)] z₀ := fun a b hab =>
    le_inf inf_le_left <| le_principal_iff.2 <| hlφ <| inter_mem self_mem_nhdsWithin <|
      ((contMDiffOn_param hφ).continuousOn z₀ hz₀).preimage_mem_nhdsWithin
        (((P.isOpen_baseSet a).inter (P.isOpen_baseSet b)).mem_nhds hab)
  have hi₀ : param φ z₀ ∈ P.baseSet i := hi (param_mem_source hz₀)
  have hj₀ : param φ z₀ ∈ P.baseSet j := hj hxψ
  have hg : ∀ a b : P.ι, param φ z₀ ∈ P.baseSet a ∩ P.baseSet b →
      Tendsto (fun z => P.transition a b (param φ z)) l (𝓝 (P.transition a b (param φ z₀))) :=
    fun a b hab => (((contDiffOn_transition_param hφ a b).continuousOn) z₀
      ⟨hz₀, hab⟩).tendsto.mono_left (hlg a b hab)
  have hsum : ∀ (f : Coord → Fin 4 → 𝔸) (L : Fin 4 → 𝔸), (∀ ν, Tendsto (fun w => w 3 • f w ν)
      (𝓝[domain ψ ∩ {w : Coord | 0 < w 3}] p) (𝓝 (L ν))) →
      Tendsto (fun z => z 3 • ∑ ν, fderivWithin ℝ T O z (Pi.single μ 1) ν • f (T z) ν)
        l (𝓝 (∑ ν, J ν • r • L ν)) := by
    intro f L hL
    refine (tendsto_finsetSum _ fun ν _ => (hJ ν).smul
        (((hr.mono_left (nhdsWithin_mono _ inter_subset_right)).comp hTt).smul
          ((hL ν).comp hTt))).congr' ?_
    filter_upwards [hev] with z hz
    have hT3 : T z 3 ≠ 0 := ((coords_param_pos_iff hφ hψ hz.1.1 hz.1.2).2 hz.2).ne'
    have hback : coords φ (param ψ (T z)) = z := by
      rw [hTdef, Function.comp_apply, param_coords hz.1.2, coords_param hz.1.1]
    simp only [Function.comp_apply, hback, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ hT3, mul_comm]
  constructor
  · have hL := hsum (F.connectionIn ψ j) A fun ν => (hAΦ ν).1
    have hd := (((contDiffOn_transition_param (P := P) hφ j i).continuousOn_fderivWithin
      (fun z hz => (uniqueDiffWithinAt_inter' (((contMDiffOn_param hφ).continuousOn z
        hz.1).preimage_mem_nhdsWithin (((P.isOpen_baseSet j).inter (P.isOpen_baseSet i)).mem_nhds
          hz.2))).2 (uniqueDiffOn_domain φ z hz.1)) (by simp)).clm_apply
      (continuousOn_const (c := (Pi.single μ 1 : Coord))) z₀ ⟨hz₀, hj₀, hi₀⟩).tendsto.mono_left
        (hlg j i ⟨hj₀, hi₀⟩)
    have h := (((hg i j ⟨hi₀, hj₀⟩).mul hL).mul (hg j i ⟨hj₀, hi₀⟩)).add
      (hy.smul ((hg i j ⟨hi₀, hj₀⟩).mul hd))
    rw [zero_smul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hev] with z hz
    have hc : F.connectionIn φ j z μ = ∑ ν, fderivWithin ℝ T O z (Pi.single μ 1) ν •
        F.connectionIn ψ j (T z) ν := component_eq_sum _ hφ hψ hz.1.1 hz.2 hz.1.2 μ
    rw [connectionIn_change F hφ hz.1.1 hz.2 (hi (param_mem_source hz.1.1)) (hj hz.1.2) μ, hc,
      smul_add]
    simp only [mul_smul_comm, smul_mul_assoc]
  · have hL := hsum (F.higgsIn ψ j) Φ fun ν => (hAΦ ν).2
    refine (((hg i j ⟨hi₀, hj₀⟩).mul hL).mul (hg j i ⟨hj₀, hi₀⟩)).congr' ?_
    filter_upwards [hev] with z hz
    have hc : F.higgsIn φ j z μ = ∑ ν, fderivWithin ℝ T O z (Pi.single μ 1) ν •
        F.higgsIn ψ j (T z) ν := component_eq_sum _ hφ hψ hz.1.1 hz.2 hz.1.2 μ
    rw [higgsIn_change F hφ hz.1.1 hz.2 (hi (param_mem_source hz.1.1)) (hj hz.1.2) μ, hc,
      ← smul_mul_assoc, ← mul_smul_comm]

/-- **Fields with a Nahm pole times `y` have limits at the boundary** in every chart of the
maximal atlas and every trivialisation over it. -/
theorem exists_tendsto_smul_connectionIn_higgsIn {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}
    (hpole : IsNahmPole g o t F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) {z₀ : Coord} (hz₀ : z₀ ∈ domain φ) (h0 : z₀ 3 = 0) (μ : Fin 4) :
    (∃ L, Tendsto (fun z => z 3 • F.connectionIn φ i z μ)
        (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 L)) ∧
      ∃ L, Tendsto (fun z => z 3 • F.higgsIn φ i z μ)
        (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 L) := by
  have hbd : param φ z₀ ∈ (𝓡∂ 4).boundary W := by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, param_mem_interior_iff hφ hz₀, h0]
    exact lt_irrefl 0
  obtain ⟨-, ε, hε, -, hx⟩ := hpole
  obtain ⟨ψ, j, u, v, e, C, ⟨hxψ, hψo, -, hj⟩, ⟨hu, hv, huv⟩, ⟨he, -⟩, hbound, -⟩ := hx _ hbd
  have hψ := hψo.1
  have hpdom : coords ψ (param φ z₀) ∈ domain ψ := coords_mem_domain hxψ
  have hp0 : coords ψ (param φ z₀) 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hpdom)
    exact lt_irrefl (0 : ℝ) (h0 ▸ (coords_param_pos_iff hφ hψ hz₀ hxψ).1 h)
  obtain ⟨h1, h2⟩ := tendsto_smul_change hφ hψ hi hj hz₀ h0 hxψ (tendsto_div_coords hφ hψ hpdom hp0
      (by rw [param_coords hxψ]; exact param_mem_source hz₀))
    (tendsto_smul_connectionIn_higgsIn (t := t) (F := F) (i := j) hε hu hv
      (fun z hz => (huv z hz).2.2.1) he hbound hpdom hp0) μ
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- **`y A` and `y Φ` extend continuously to the boundary.** -/
theorem exists_continuousOn_eq_smul {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}
    (hpole : IsNahmPole g o t F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) :
    ∃ A Φ : Coord → Fin 4 → 𝔸, ContinuousOn A (domain φ) ∧ ContinuousOn Φ (domain φ) ∧
      ∀ z ∈ domain φ, 0 < z 3 →
        A z = z 3 • F.connectionIn φ i z ∧ Φ z = z 3 • F.higgsIn φ i z := by
  set B := domain φ ∩ {z : Coord | 0 < z 3} with hB
  have hcl : domain φ ⊆ closure B := by
    intro z hz
    rcases (nonneg_of_mem_domain hz).lt_or_eq with h | h
    · exact subset_closure ⟨hz, h⟩
    · obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
      have hc : Tendsto (fun s : ℝ => z + s • (Pi.single 3 1 : Coord)) (𝓝[>] 0) (𝓝 z) := by
        have hc : Continuous fun s : ℝ => s • (Pi.single 3 1 : Coord) :=
          continuous_id.smul continuous_const
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa using (hc.const_add z).tendsto (0 : ℝ)
      refine mem_closure_of_tendsto hc ?_
      filter_upwards [hc.eventually (hU.mem_nhds (hUe ▸ hz).1), self_mem_nhdsWithin] with s hs hs0
      have hs3 : 0 < (z + s • (Pi.single 3 1 : Coord)) 3 := by simpa [← h] using hs0
      exact ⟨hUe ▸ ⟨hs, le_of_lt hs3⟩, hs3⟩
  have hpos : ∀ z ∈ B, ∀ μ, ContinuousAt (fun w => w 3 • F.connectionIn φ i w μ) z ∧
      ContinuousAt (fun w => w 3 • F.higgsIn φ i w μ) z := fun z hz μ =>
    ⟨(continuous_apply 3).continuousAt.smul
        (continuousAt_connectionIn_higgsIn F hφ hi hz.1 hz.2 μ).1,
      (continuous_apply 3).continuousAt.smul
        (continuousAt_connectionIn_higgsIn F hφ hi hz.1 hz.2 μ).2⟩
  have hlim : ∀ z ∈ domain φ, ∀ μ,
      (∃ L, Tendsto (fun w => w 3 • F.connectionIn φ i w μ) (𝓝[B] z) (𝓝 L)) ∧
        ∃ L, Tendsto (fun w => w 3 • F.higgsIn φ i w μ) (𝓝[B] z) (𝓝 L) := by
    intro z hz μ
    rcases (nonneg_of_mem_domain hz).lt_or_eq with h | h
    · exact ⟨⟨_, (hpos z ⟨hz, h⟩ μ).1.tendsto.mono_left nhdsWithin_le_nhds⟩,
        ⟨_, (hpos z ⟨hz, h⟩ μ).2.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
    · exact exists_tendsto_smul_connectionIn_higgsIn hpole hφ hi hz h.symm μ
  refine ⟨fun z μ => extendFrom B (fun w => w 3 • F.connectionIn φ i w μ) z,
    fun z μ => extendFrom B (fun w => w 3 • F.higgsIn φ i w μ) z,
    continuousOn_pi.2 fun μ => continuousOn_extendFrom hcl fun z hz => (hlim z hz μ).1,
    continuousOn_pi.2 fun μ => continuousOn_extendFrom hcl fun z hz => (hlim z hz μ).2,
    fun z hz h => ⟨funext fun μ => ?_, funext fun μ => ?_⟩⟩
  · exact extendFrom_extends (fun w hw => (hpos w hw μ).1.continuousWithinAt) z ⟨hz, h⟩
  · exact extendFrom_extends (fun w hw => (hpos w hw μ).2.continuousWithinAt) z ⟨hz, h⟩

end KapustinWitten

end
