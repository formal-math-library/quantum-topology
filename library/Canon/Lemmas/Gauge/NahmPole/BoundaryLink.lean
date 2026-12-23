/-
Links in the boundary of a compact four-manifold are embedded circles.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Links in the boundary as embedded circles

A link in the boundary of a four-manifold is defined by charts in which a component is an axis.
Such a chart gives a regular arc, so that on a compact manifold a component is the image of a
knot.  Conversely the coordinates of the boundary can be changed so that a given regular curve in
it becomes the axis, and new coordinates of the boundary belong to a chart of the manifold.

## Main results

* `KapustinWitten.isBoundaryLink_iff_exists_link`: the links in the boundary of a compact
  four-manifold are the images of the smooth links that lie in it.
* `KapustinWitten.exists_isStraightAlong_range`: a circle in the boundary has straightening charts.
* `KapustinWitten.exists_coords_eq_snoc`: new coordinates of the boundary belong to a chart.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {K : Set W}

/-- A set with a straightening chart is near a point of it a regular arc. -/
theorem IsStraightAlong.exists_arc (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (h : IsStraightAlong φ K) {y : W} (hy : y ∈ φ.source) (hyK : y ∈ K) :
    ∃ (U : Set W) (γ : ℝ → W), IsOpen U ∧ y ∈ U ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) γ t ≠ 0) ∧ InjOn γ (Icc (-1) 1) ∧
        γ '' Ioo (-1) 1 = K ∩ U := by
  have hax : ∀ x ∈ φ.source, x ∈ K ↔ coords φ x = Pi.single 0 (coords φ x 0) := fun x hx => by
    rw [h x hx, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp
  obtain ⟨O, hO, hOφ⟩ := exists_isOpen_domain_eq φ
  set s := coords φ y 0
  let l : ℝ →L[ℝ] Coord := ContinuousLinearMap.single ℝ (fun _ => ℝ) 0
  have hs : s ∈ l ⁻¹' O := by
    have h1 := coords_mem_domain hy
    rw [hOφ, (hax y hy).1 hyK] at h1
    exact h1.1
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage l.continuous) s hs
  let a : ℝ → ℝ := fun t => s + δ / 2 * Real.arctan t
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hda : ∀ t, HasDerivAt a (δ / 2 * (1 / (1 + t ^ 2))) t := fun t =>
    ((Real.hasDerivAt_arctan t).const_mul _).const_add s
  have hdom : ∀ t, l (a t) ∈ domain φ := fun t => by
    rw [hOφ]
    refine ⟨hb ?_, by simp [l]⟩
    have h1 : |Real.arctan t| < 2 := abs_lt.2 ⟨by
      linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four], by
      linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith
  have hco : ∀ t, coords φ (param φ (l (a t))) = l (a t) := fun t => coords_param (hdom t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ fun t => param φ (l (a t)) :=
    (contMDiffOn_param hφ).comp_contMDiff (l.contDiff.comp ha).contMDiff hdom
  refine ⟨φ.source ∩ coords φ ⁻¹' {z | |z 0 - s| < δ / 2 * Real.arctan 1},
    fun t => param φ (l (a t)), (contMDiffOn_coords hφ).continuousOn.isOpen_inter_preimage
      φ.open_source (isOpen_lt (by fun_prop) continuous_const), ⟨hy, ?_⟩, hγ, fun t _ h0 => ?_,
    ?_, ?_⟩
  · simpa [s] using mul_pos (half_pos hδ) (Real.arctan_pos.2 one_pos)
  · have h1 := ((contMDiffOn_coords hφ).contMDiffAt (φ.open_source.mem_nhds (param_mem_source
      (hdom t)))).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp t
        (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h0, ContinuousLinearMap.comp_zero] at h1
    have h2 : HasFDerivAt (fun t => l (a t)) (0 : ℝ →L[ℝ] Coord) t :=
      h1.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun t => (hco t).symm)
    have h3 := congrArg (fun f : ℝ →L[ℝ] Coord => f 1 0)
      (h2.unique (l.hasFDerivAt.comp t (hda t).hasFDerivAt))
    have h4 : 0 < δ / 2 * (1 / (1 + t ^ 2)) := by positivity
    exact h4.ne (by simpa [l] using h3)
  · intro t _ t' _ htt
    have h1 := congrArg (fun x => coords φ x 0) htt
    simp only [hco] at h1
    have h2 : s + δ / 2 * Real.arctan t = s + δ / 2 * Real.arctan t' := by simpa [l, a] using h1
    exact Real.arctan_injective (mul_left_cancel₀ (half_pos hδ).ne' (add_left_cancel h2))
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hx := param_mem_source (hdom t)
      refine ⟨(hax _ hx).2 (by rw [hco]; simp [l]), hx, ?_⟩
      have h1 : |Real.arctan t| < Real.arctan 1 := abs_lt.2 ⟨by
        rw [← Real.arctan_neg]; exact Real.arctan_strictMono ht.1, Real.arctan_strictMono ht.2⟩
      rw [mem_preimage, hco, mem_ofPred_eq]
      simpa [l, a, abs_mul, abs_of_pos (half_pos hδ)] using mul_lt_mul_of_pos_left h1 (half_pos hδ)
    · rintro ⟨hxK, hx, hx'⟩
      set v := (coords φ x 0 - s) / (δ / 2) with hv
      have hv' : |v| < Real.arctan 1 := by
        rw [hv, abs_div, abs_of_pos (half_pos hδ), div_lt_iff₀' (half_pos hδ)]
        exact hx'
      obtain ⟨hv1, hv2⟩ := abs_lt.1 hv'
      have h1 := Real.arctan_lt_pi_div_two 1
      have h2 : Real.arctan (Real.tan v) = v := Real.arctan_tan (by linarith) (by linarith)
      refine ⟨Real.tan v, ⟨?_, ?_⟩, ?_⟩
      · rwa [← Real.arctan_strictMono.lt_iff_lt, h2, Real.arctan_neg]
      · rwa [← Real.arctan_strictMono.lt_iff_lt, h2]
      · have h3 : a (Real.tan v) = coords φ x 0 := by
          change s + δ / 2 * Real.arctan (Real.tan v) = _
          rw [h2, mul_div_cancel₀ _ (half_pos hδ).ne', add_sub_cancel]
        dsimp only
        rw [h3]
        exact (congrArg _ ((hax x hx).1 hxK).symm).trans (param_coords hx)

/-- A change of the coordinates of the boundary that keeps the normal one is smooth. -/
theorem contDiffOn_snoc_comp_init {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)}
    (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun z : Coord => (Fin.snoc (f (Fin.init z)) (z 3) : Coord))
      {z | Fin.init z ∈ S} := by
  have h1 : ContDiff ℝ ∞ fun z : Coord => (Fin.init z : Fin 3 → ℝ) :=
    contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.castSucc
  have h2 := hf.comp h1.contDiffOn fun z (hz : z ∈ {z : Coord | Fin.init z ∈ S}) => hz
  refine contDiffOn_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  | cast i => simpa only [Fin.snoc_castSucc, Function.comp_apply] using contDiffOn_pi.1 h2 i

/-- **New coordinates of the boundary belong to a chart with the same normal coordinate.** -/
theorem exists_coords_eq_snoc [IsManifold (𝓡∂ 4) ∞ W] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (F : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)) (hF : ContDiffOn ℝ ∞ F F.source)
    (hF' : ContDiffOn ℝ ∞ F.symm F.target) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
      ψ.source = φ.source ∩ {x | Fin.init (coords φ x) ∈ F.source} ∧
        ∀ x, coords ψ x = Fin.snoc (F (Fin.init (coords φ x))) (coords φ x 3) := by
  let A : Coord → Coord := fun z => Fin.snoc (F (Fin.init z)) (z 3)
  let B : Coord → Coord := fun z => Fin.snoc (F.symm (Fin.init z)) (z 3)
  have hA : ContDiffOn ℝ ∞ A {z | Fin.init z ∈ F.source} := contDiffOn_snoc_comp_init hF
  have hB : ContDiffOn ℝ ∞ B {z | Fin.init z ∈ F.target} := contDiffOn_snoc_comp_init hF'
  have hA3 : ∀ z, A z 3 = z 3 := fun z => Fin.snoc_last _ _
  have hB3 : ∀ z, B z 3 = z 3 := fun z => Fin.snoc_last _ _
  have hAi : ∀ z, Fin.init (A z) = F (Fin.init z) := fun z => Fin.init_snoc _ _
  have hBi : ∀ z, Fin.init (B z) = F.symm (Fin.init z) := fun z => Fin.init_snoc _ _
  have hBA : ∀ z : Coord, Fin.init z ∈ F.source → B (A z) = z := fun z hz => by
    change Fin.snoc (F.symm (Fin.init (A z))) (A z 3) = z
    rw [hAi, hA3, F.left_inv hz]
    exact Fin.snoc_init_self z
  have hAB : ∀ z : Coord, Fin.init z ∈ F.target → A (B z) = z := fun z hz => by
    change Fin.snoc (F (Fin.init (B z))) (B z 3) = z
    rw [hBi, hB3, F.right_inv hz]
    exact Fin.snoc_init_self z
  have hφ3 : ∀ x, 0 ≤ coords φ x 3 := fun x => by
    rw [← reorder_apply_zero (coords φ x), coords, ContinuousLinearEquiv.apply_symm_apply]
    exact (φ x).2
  have hφA : ∀ x, 0 ≤ A (coords φ x) 3 := fun x => (hφ3 x).trans_eq (hA3 _).symm
  have hc : ∀ x, coords HalfSpace.chart (param HalfSpace.chart (A (coords φ x))) = A (coords φ x) :=
    fun x => coords_param (HalfSpace.mem_domain_chart.2 (hφA x))
  obtain ⟨O, hO, hOφ⟩ := exists_isOpen_domain_eq φ
  have hco := contMDiffOn_coords hφ
  have hco' := contMDiffOn_coords HalfSpace.chart_mem_maximalAtlas
  have hpa := contMDiffOn_param hφ
  have hpa' := contMDiffOn_param HalfSpace.chart_mem_maximalAtlas
  have hinit : Continuous fun z : Coord => (Fin.init z : Fin 3 → ℝ) := by
    unfold Fin.init; fun_prop
  have h1 : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x => param HalfSpace.chart (A (coords φ x)))
      (φ.source ∩ {x | Fin.init (coords φ x) ∈ F.source}) :=
    hpa'.comp (hA.contMDiffOn.comp (hco.mono inter_subset_left) fun x hx => hx.2)
      fun x _ => HalfSpace.mem_domain_chart.2 (hφA x)
  have h2 : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (fun q => param φ (B (coords HalfSpace.chart q)))
      {q | Fin.init (coords HalfSpace.chart q) ∈ F.target ∧
        B (coords HalfSpace.chart q) ∈ domain φ} :=
    hpa.comp (hB.contMDiffOn.comp (hco'.mono fun q _ => HalfSpace.mem_source_chart q)
      fun q hq => hq.1) fun q hq => hq.2
  let ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) :=
    { toFun := fun x => param HalfSpace.chart (A (coords φ x))
      invFun := fun q => param φ (B (coords HalfSpace.chart q))
      source := φ.source ∩ {x | Fin.init (coords φ x) ∈ F.source}
      target := {q | Fin.init (coords HalfSpace.chart q) ∈ F.target ∧
        B (coords HalfSpace.chart q) ∈ domain φ}
      map_source' := fun x hx => by
        refine ⟨?_, ?_⟩
        · rw [hc, hAi]
          exact F.map_source hx.2
        · rw [hc, hBA _ hx.2]
          exact coords_mem_domain hx.1
      map_target' := fun q hq => by
        refine ⟨param_mem_source hq.2, ?_⟩
        rw [mem_ofPred_eq, coords_param hq.2, hBi]
        exact F.map_target hq.1
      left_inv' := fun x hx => by
        rw [hc, hBA _ hx.2, param_coords hx.1]
      right_inv' := fun q hq => by
        rw [coords_param hq.2, hAB _ hq.1, param_coords (HalfSpace.mem_source_chart q)]
      open_source := hco.continuousOn.isOpen_inter_preimage φ.open_source
        (F.open_source.preimage hinit)
      open_target := by
        have h3 : Continuous (coords HalfSpace.chart) :=
          reorder.symm.continuous.comp (𝓡∂ 4).continuous
        convert (hB.continuousOn.isOpen_inter_preimage (F.open_target.preimage hinit) hO).preimage
          h3 using 1
        ext q
        refine and_congr_right fun _ => ?_
        rw [hOφ]
        exact and_iff_left ((HalfSpace.mem_domain_chart.1 (coords_mem_domain
          (HalfSpace.mem_source_chart q))).trans_eq (hB3 _).symm)
      continuousOn_toFun := h1.continuousOn
      continuousOn_invFun := h2.continuousOn }
  exact ⟨ψ, ψ.mem_maximalAtlas_of_contMDiffOn h1 h2, rfl, fun x => hc x⟩

/-- **A circle in the boundary has straightening charts.** -/
theorem exists_isStraightAlong_range [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {n : ℕ}
    (L : Knot.Link (𝓡∂ 4) W n) (i : Fin n) (hb : range (L i) ⊆ (𝓡∂ 4).boundary W) (t₀ : ℝ) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
      L i t₀ ∈ φ.source ∧ IsStraightAlong φ (range (L i)) := by
  set φ := chartAt (EuclideanHalfSpace 4) (L i t₀)
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W := IsManifold.chart_mem_maximalAtlas _
  set U : Set ℝ := L i ⁻¹' φ.source
  have hU : IsOpen U := φ.open_source.preimage (L.contMDiff i).continuous
  have ht₀ : t₀ ∈ U := mem_chart_source _ _
  have hC : ContDiffOn ℝ ∞ (fun t => coords φ (L i t)) U :=
    ((contMDiffOn_coords hφ).comp (L.contMDiff i).contMDiffOn fun t ht => ht).contDiffOn
  have h3 : ∀ t ∈ U, coords φ (L i t) 3 = 0 := fun t ht => by
    have h1 := param_mem_interior_iff hφ (coords_mem_domain ht)
    rw [param_coords ht, ← not_iff_not, ← mem_compl_iff, ModelWithCorners.compl_interior] at h1
    exact le_antisymm (not_lt.1 (h1.1 (hb (mem_range_self t))))
      (nonneg_of_mem_domain (coords_mem_domain ht))
  set c : ℝ → Fin 3 → ℝ := fun t => Fin.init (coords φ (L i t))
  have hc : ContDiffOn ℝ ∞ c U := contDiffOn_pi.2 fun a => contDiffOn_pi.1 hC a.castSucc
  have hne : fderiv ℝ c t₀ 1 ≠ 0 := fun h0 => by
    have h1 : HasFDerivAt c (0 : ℝ →L[ℝ] Fin 3 → ℝ) t₀ := by
      have h2 := ((hc.contDiffAt (hU.mem_nhds ht₀)).differentiableAt (by simp)).hasFDerivAt
      rwa [show fderiv ℝ c t₀ = 0 from ContinuousLinearMap.ext_ring h0] at h2
    have h2 : HasFDerivAt (fun t => coords φ (L i t)) (0 : ℝ →L[ℝ] Coord) t₀ := by
      refine hasFDerivAt_pi'.2 fun μ => ?_
      rw [ContinuousLinearMap.comp_zero]
      refine Fin.lastCases ?_ (fun a => ?_) μ
      · exact (hasFDerivAt_const (0 : ℝ) t₀).congr_of_eventuallyEq
          (eventually_of_mem (hU.mem_nhds ht₀) h3)
      · exact hasFDerivAt_pi'.1 h1 a
    have hU' : U ⊆ (fun t => coords φ (L i t)) ⁻¹' domain φ := fun t ht => coords_mem_domain ht
    have h4 := (((contMDiffOn_param hφ _ (hU' ht₀)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp t₀ h2.hasMFDerivAt.hasMFDerivWithinAt hU').hasMFDerivAt
        (hU.mem_nhds ht₀)
    refine L.mfderiv_ne_zero i t₀ ((h4.congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds ht₀)
      fun t ht => (param_coords ht).symm)).mfderiv.trans (ContinuousLinearMap.comp_zero _))
  have hinj : Function.Injective (fderiv ℝ c t₀) := (injective_iff_map_eq_zero _).2 fun s hs => by
    rw [← mul_one s, ← smul_eq_mul, map_smul, smul_eq_zero] at hs
    exact hs.resolve_right hne
  obtain ⟨q, -, l, Θ, V, hV, htV, hVU, hΘ, hΘ', hΘV⟩ :=
    Manifold.exists_straightening (by simp) hU ht₀ hc hinj
  obtain ⟨Λ, hΛ⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := l (1, 0)) (y := (Pi.single 0 1 : Fin 3 → ℝ)) (by simp) (by simp)
  obtain ⟨ψ, hψ, hψs, hψc⟩ := exists_coords_eq_snoc hφ (Θ.transHomeomorph Λ.toHomeomorph)
    (Λ.contDiff.comp_contDiffOn hΘ) (hΘ'.comp Λ.symm.contDiff.contDiffOn fun z hz => hz)
  have hLψ : ∀ t ∈ V, L i t ∈ ψ.source ∧ coords ψ (L i t) = Pi.single 0 t := fun t ht => by
    obtain ⟨h5, h6⟩ := hΘV t ht
    refine ⟨hψs ▸ ⟨hVU ht, h5⟩, ?_⟩
    have h7 : Λ (Θ (c t)) = Pi.single 0 t := by
      rw [h6, show ((t, 0) : ℝ × q) = t • (1, 0) by simp, map_smul, map_smul, hΛ]
      simp [← Pi.single_smul]
    rw [hψc, h3 t (hVU ht)]
    refine (congrArg (fun v : Fin 3 → ℝ => (Fin.snoc v 0 : Coord)) h7).trans ?_
    ext μ
    fin_cases μ <;> rfl
  set C : Set W := L i '' (Icc (t₀ - Real.pi) (t₀ - Real.pi + 2 * Real.pi) \ V)
  have hCc : IsClosed C := ((isCompact_Icc.diff hV).image (L.contMDiff i).continuous).isClosed
  have hN : IsOpen (ψ.source ∩ (coords ψ ⁻¹' {z | z 0 ∈ V}) ∩ Cᶜ) :=
    ((contMDiffOn_coords hψ).continuousOn.isOpen_inter_preimage ψ.open_source
      (hV.preimage (continuous_apply 0))).inter hCc.isOpen_compl
  refine ⟨ψ.restr _, restr_mem_maximalAtlas _ hψ hN, ?_, fun y hy => ?_⟩
  · obtain ⟨h5, h6⟩ := hLψ t₀ htV
    rw [ψ.restr_source' _ hN]
    refine ⟨h5, ⟨h5, ?_⟩, ?_⟩
    · rw [mem_preimage, h6]
      simpa using htV
    · rintro ⟨s, ⟨hs, hsV⟩, he⟩
      obtain ⟨-, k, hk⟩ := L.injective he
      have hk' : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk, abs_le]
        constructor <;> linarith [hs.1, hs.2]
      have hk1 : |k| < 1 := by
        have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        exact_mod_cast this
      rw [Int.abs_lt_one_iff.1 hk1, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      exact hsV (hk ▸ htV)
  · rw [ψ.restr_source' _ hN] at hy
    obtain ⟨-, ⟨hyψ, hyV⟩, hyC⟩ := hy
    change _ ↔ coords ψ y 1 = 0 ∧ coords ψ y 2 = 0 ∧ coords ψ y 3 = 0
    constructor
    · intro h
      rw [← (L.periodic i).image_Icc Real.two_pi_pos (t₀ - Real.pi)] at h
      obtain ⟨s, hs, rfl⟩ := h
      have hsV : s ∈ V := by
        by_contra h
        exact hyC ⟨s, ⟨hs, h⟩, rfl⟩
      rw [(hLψ s hsV).2]
      simp
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h5, h6⟩ := hLψ _ hyV
      refine ⟨_, (param_coords h5).symm.trans (Eq.trans ?_ (param_coords hyψ))⟩
      rw [h6]
      congr 1
      ext μ
      fin_cases μ <;> simp [h1, h2, h3]

/-- **The links in the boundary of a compact four-manifold are the embedded circles in it**: the
sets `K j` are the components of a link in the boundary if and only if they are the images of the
components of a smooth link that lies in the boundary. -/
theorem isBoundaryLink_iff_exists_link [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W]
    {k : ℕ} {K : Fin k → Set W} :
    IsBoundaryLink K ↔
      ∃ L : Knot.Link (𝓡∂ 4) W k, (∀ j, range (L j) = K j) ∧ L.carrier ⊆ (𝓡∂ 4).boundary W := by
  constructor
  · rintro ⟨hd, h⟩
    have hK : ∀ j, ∃ L : Knot.Link (𝓡∂ 4) W 1, L.carrier = K j := fun j => by
      obtain ⟨hc, hconn, -, hs⟩ := h j
      refine BranchedCover.IsSmoothCurves.exists_knot ⟨hc.isCompact, fun y hy => ?_⟩ hconn
      obtain ⟨φ, hφ, hyφ, hφK⟩ := hs y hy
      exact hφK.exists_arc hφ hyφ hy
    choose L hL using hK
    have hr : ∀ j, range (L j 0) = K j := fun j =>
      (iSup_unique (f := fun i => range (L j i))).symm.trans (hL j)
    refine ⟨{ toFun := fun j => L j 0
              contMDiff' := fun j => (L j).contMDiff 0
              periodic' := fun j => (L j).periodic 0
              mfderiv_ne_zero' := fun j => (L j).mfderiv_ne_zero 0
              injective' := fun i j s t he => ?_ }, hr, iUnion_subset fun j => (hr j).trans_subset
                (h j).2.2.1⟩
    obtain rfl : i = j := by
      by_contra hij
      exact (hd hij).le_bot ⟨hr i ▸ mem_range_self s, hr j ▸ he ▸ mem_range_self t⟩
    exact ⟨rfl, ((L i).injective he).2⟩
  · rintro ⟨L, hL, hb⟩
    obtain rfl := funext hL
    have hb' : ∀ j, range (L j) ⊆ (𝓡∂ 4).boundary W := fun j => (subset_iUnion _ j).trans hb
    refine ⟨fun i j hij => disjoint_left.2 ?_, fun j => ⟨?_, L.isConnected_range j, hb' j, ?_⟩⟩
    · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (L.injective ht).1.symm
    · exact (L.isCompact_range j).isClosed
    · rintro _ ⟨t, rfl⟩
      exact exists_isStraightAlong_range L j (hb' j) t

end KapustinWitten
