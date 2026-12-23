/-
Two surfaces with one edge in a common chart.
-/
import Canon.Lemmas.Knot.GordonLitherland.TangentCone
import Canon.Lemmas.Knot.SeifertLevelSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Two surfaces leaving an edge in different directions

If a surface `F` with edge curve `C` and a surface `S = {α = 0, 0 ≤ β}` with the same edge leave
the edge at a point in directions that are neither equal nor opposite, some chart at that point
makes them two perpendicular half-planes.

## Main results

* `Knot.GordonLitherland.eventually_sign_iff`: on a coordinate plane a function vanishing on the
  axis has the sign of the transverse coordinate.
* `Knot.GordonLitherland.exists_chart_halfPlanes`: the common chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot.GordonLitherland

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {χ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- **The sign of a function on a coordinate plane.**  Let a smooth function `w` vanish where the
first two coordinates of a chart vanish, and let it increase along a vector of the plane on which
the second coordinate increases.  Near the point, on the plane where the first coordinate
vanishes, `w` has the sign of the second coordinate. -/
theorem eventually_sign_iff (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {U : Set E3}
    (hU : IsOpen U) {w : E3 → ℝ} (hw : ContDiffOn ℝ ∞ w U) {p : E3} (hp : p ∈ χ.source)
    (hpU : p ∈ U) (hp0 : χ p 0 = 0) (hp1 : χ p 1 = 0)
    (hzero : ∀ q ∈ χ.source ∩ U, χ q 0 = 0 → χ q 1 = 0 → w q = 0)
    {b : E3} (hb0 : fderiv ℝ χ p b 0 = 0) (hb1 : 0 < fderiv ℝ χ p b 1)
    (hwb : 0 < fderiv ℝ w p b) :
    ∀ᶠ q in 𝓝 p, χ q 0 = 0 → (0 ≤ w q ↔ 0 ≤ χ q 1) ∧ (w q = 0 ↔ χ q 1 = 0) := by
  set O : Set E3 := χ.target ∩ χ.symm ⁻¹' U with hO
  have hOo : IsOpen O := χ.isOpen_inter_preimage_symm hU
  have hcO : χ p ∈ O := ⟨χ.map_source hp, by rwa [mem_preimage, χ.left_inv hp]⟩
  set h : E3 → ℝ := fun y => w (χ.symm y) with hh
  have hhs : ContDiffOn ℝ ∞ h O := by
    have hs := contMDiffOn_symm_of_mem_maximalAtlas hχ
    rw [contMDiffOn_iff_contDiffOn] at hs
    exact hw.comp (hs.mono inter_subset_left) fun y hy => hy.2
  have hzero' : ∀ y ∈ O, y 0 = 0 → y 1 = 0 → h y = 0 := fun y hy h0 h1 =>
    hzero _ ⟨χ.map_target hy.1, hy.2⟩ (by rwa [χ.right_inv hy.1]) (by rwa [χ.right_inv hy.1])
  have hd : ∀ y ∈ O, HasFDerivAt h (fderiv ℝ h y) y := fun y hy =>
    ((hhs.differentiableOn (by simp)).differentiableAt (hOo.mem_nhds hy)).hasFDerivAt
  set e₁ : E3 := EuclideanSpace.single 1 1 with he₁
  set e₂ : E3 := EuclideanSpace.single 2 1 with he₂
  have hder2 : fderiv ℝ h (χ p) e₂ = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => h (χ p + s • e₂)) (fderiv ℝ h (χ p) e₂) 0 :=
      (hd _ hcO).comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add (χ p)) (by simp)
    have hev : (fun s : ℝ => h (χ p + s • e₂)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have : Tendsto (fun s : ℝ => χ p + s • e₂) (𝓝 0) (𝓝 (χ p)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp)
      filter_upwards [this.eventually (hOo.mem_nhds hcO)] with s hs
      exact hzero' _ hs (by simp [he₂, hp0]) (by simp [he₂, hp1])
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hder1 : 0 < fderiv ℝ h (χ p) e₁ := by
    have hcomp : fderiv ℝ w p b = fderiv ℝ h (χ p) (fderiv ℝ χ p b) := by
      have h1 : HasFDerivAt (fun q => h (χ q)) ((fderiv ℝ h (χ p)).comp (fderiv ℝ χ p)) p :=
        (hd _ hcO).comp p (differentiableAt_chart hχ hp).hasFDerivAt
      have h2 : HasFDerivAt w ((fderiv ℝ h (χ p)).comp (fderiv ℝ χ p)) p :=
        h1.congr_of_eventuallyEq (by
          filter_upwards [χ.open_source.mem_nhds hp] with q hq
          simp [hh, χ.left_inv hq])
      rw [h2.fderiv]
      rfl
    have hz : fderiv ℝ χ p b = fderiv ℝ χ p b 1 • e₁ + fderiv ℝ χ p b 2 • e₂ := by
      ext i
      fin_cases i <;> simp [he₁, he₂, hb0]
    rw [hcomp, hz, map_add, map_smul, map_smul, hder2, smul_zero, add_zero, smul_eq_mul] at hwb
    exact (mul_pos_iff_of_pos_left hb1).1 hwb
  have hev : ∀ᶠ y in 𝓝 (χ p), y ∈ O ∧ 0 < fderiv ℝ h y e₁ := by
    refine Filter.Eventually.and (hOo.mem_nhds hcO) ?_
    exact (((hhs.continuousOn_fderiv_of_isOpen hOo (by simp)).clm_apply
      continuousOn_const).continuousAt (hOo.mem_nhds hcO)).eventually (eventually_gt_nhds hder1)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [χ.open_source.mem_nhds hp,
    (χ.continuousAt hp).eventually (Metric.ball_mem_nhds _ hr)] with q hq hqb hq0
  set y := χ q with hy
  set y' : E3 := y - y 1 • e₁ with hy'
  have hy'b : y' ∈ Metric.ball (χ p) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    replace hqb : ‖y - χ p‖ < r := by rwa [← dist_eq_norm]
    refine lt_of_le_of_lt ?_ hqb
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    fin_cases i <;> simp [hy', he₁, hp1]
    positivity
  set g : ℝ → ℝ := fun s => h (y' + s • e₁) with hg
  set D : Set ℝ := (fun s : ℝ => y' + s • e₁) ⁻¹' Metric.ball (χ p) r with hD
  have hDo : IsOpen D := Metric.isOpen_ball.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have hDc : Convex ℝ D := (convex_ball (χ p) r).affine_preimage
    (AffineMap.const ℝ ℝ y' + (LinearMap.toSpanSingleton ℝ E3 e₁).toAffineMap)
  have hgd : ∀ s ∈ D, HasDerivAt g (fderiv ℝ h (y' + s • e₁) e₁) s := fun s hs => by
    have hl : HasDerivAt (fun t : ℝ => y' + t • e₁) e₁ s := by
      simpa using ((hasDerivAt_id s).smul_const e₁).const_add y'
    simpa [hg, Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => y' + t • e₁) (l := h) s
        (hd _ (hball _ hs).1) hl
  have hmono : StrictMonoOn g D := strictMonoOn_of_deriv_pos hDc
    (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
    (fun s hs => by
      rw [(hgd s (interior_subset hs)).deriv]
      exact (hball _ (interior_subset (s := D) hs)).2)
  have h0D : (0 : ℝ) ∈ D := by simpa [hD] using hy'b
  have h1D : y 1 ∈ D := by simpa [hD, hy'] using hqb
  have hg0 : g 0 = 0 := by
    have := hzero' y' ((hball _ hy'b).1) (by simp [hy', he₁, hq0]) (by simp [hy', he₁])
    simpa [hg] using this
  have hg1 : g (y 1) = w q := by simp [hg, hy', hh, hy, χ.left_inv hq]
  refine ⟨?_, ?_⟩
  · rw [← hg1]
    simpa only [hg0] using hmono.le_iff_le h0D h1D
  · rw [← hg1]
    simpa only [hg0] using hmono.injOn.eq_iff h1D h0D

/-- **Two perpendicular half-planes.**  Let `F` be a surface with edge `C` at `p` and let `S` be
given near `p` by `α = 0`, `0 ≤ β`, with edge `α = β = 0`.  If `α` is not constant along a vector
`a` pointing into `F` and `β` is not constant along a vector `b` on which `α` is, some chart at
`p` makes `F` and `S` perpendicular half-planes with the edge `C`. -/
theorem exists_chart_halfPlanes {F S C U : Set E3} (hU : IsOpen U) {p : E3} (hpU : p ∈ U)
    (hFe : IsSurfaceWithEdgeAt F C p) (hpC : p ∈ C) {α β : E3 → ℝ} (hα : ContDiffOn ℝ ∞ α U)
    (hβ : ContDiffOn ℝ ∞ β U) (hS : S ∩ U = {x | α x = 0 ∧ 0 ≤ β x} ∩ U)
    (hC : C ∩ U = {x | α x = 0 ∧ β x = 0} ∩ U) {a b : E3} (ha : a ∈ posTangentConeAt F p)
    (haα : fderiv ℝ α p a ≠ 0) (hbα : fderiv ℝ α p b = 0) (hbβ : fderiv ℝ β p b ≠ 0) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3,
      p ∈ ψ.source ∧ ψ '' (ψ.source ∩ F) = ψ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} ∧
      ψ '' (ψ.source ∩ S) = ψ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} ∧
      ψ '' (ψ.source ∩ C) = ψ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0} := by
  obtain ⟨φ, hφ, hp, hFc, hCc⟩ := hFe
  have hFiff : ∀ q ∈ φ.source, (q ∈ F ↔ φ q 0 = 0 ∧ 0 ≤ φ q 1) := fun q hq =>
    ⟨fun h => (hFc ▸ mem_image_of_mem φ (show q ∈ φ.source ∩ F from ⟨hq, h⟩) :
      φ q ∈ φ.target ∩ _).2, fun h => by
      obtain ⟨q', ⟨hq', hF'⟩, he⟩ : φ q ∈ φ '' (φ.source ∩ F) := hFc ▸ ⟨φ.map_source hq, h⟩
      rwa [← φ.injOn hq' hq he]⟩
  have hCiff : ∀ q ∈ φ.source, (q ∈ C ↔ φ q 0 = 0 ∧ φ q 1 = 0) := fun q hq =>
    ⟨fun h => (hCc ▸ mem_image_of_mem φ (show q ∈ φ.source ∩ C from ⟨hq, h⟩) :
      φ q ∈ φ.target ∩ _).2, fun h => by
      obtain ⟨q', ⟨hq', hC'⟩, he⟩ : φ q ∈ φ '' (φ.source ∩ C) := hCc ▸ ⟨φ.map_source hq, h⟩
      rwa [← φ.injOn hq' hq he]⟩
  have hCαβ : ∀ q ∈ U, (q ∈ C ↔ α q = 0 ∧ β q = 0) := fun q hq => by
    have := Set.ext_iff.1 hC q
    simpa [hq] using this
  have hSαβ : ∀ q ∈ U, (q ∈ S ↔ α q = 0 ∧ 0 ≤ β q) := fun q hq => by
    have := Set.ext_iff.1 hS q
    simpa [hq] using this
  obtain ⟨hp0, hp1⟩ := (hCiff p hp).1 hpC
  obtain ⟨hpα, hpβ⟩ := (hCαβ p hpU).1 hpC
  obtain ⟨ha0, ha1⟩ := (mem_posTangentConeAt_iff_of_edgeChart hφ hFc hp
    ((hFiff p hp).2 ⟨hp0, hp1.ge⟩) hp1).1 ha
  -- the velocity of the edge
  set τ : E3 := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 2 1) with hτ
  have hτf : fderiv ℝ φ p τ = EuclideanSpace.single 2 1 := fderiv_chart_comp_symm hφ hp _
  have hzero : ∀ f : E3 → ℝ, ContDiffOn ℝ ∞ f U → (∀ q ∈ C ∩ U, f q = 0) →
      fderiv ℝ f p τ = 0 := by
    intro f hf hf0
    have hc : HasDerivAt (fun s : ℝ => φ.symm (φ p + s • EuclideanSpace.single 2 1)) τ 0 :=
      (differentiableAt_chart_symm hφ (φ.map_source hp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (φ p)) (by simp)
    have h1 : HasDerivAt (fun s : ℝ => f (φ.symm (φ p + s • EuclideanSpace.single 2 1)))
        (fderiv ℝ f p τ) 0 :=
      ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpU)
        ).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp [φ.left_inv hp])
    have hev : (fun s : ℝ => f (φ.symm (φ p + s • EuclideanSpace.single 2 1))) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      have ht : Tendsto (fun s : ℝ => φ p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (𝓝 0)
          (𝓝 (φ p)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp)
      have hc' : Tendsto (fun s : ℝ => φ.symm (φ p + s • EuclideanSpace.single 2 1)) (𝓝 0)
          (𝓝 p) := by
        have := hc.continuousAt.tendsto
        simpa [φ.left_inv hp] using this
      filter_upwards [ht.eventually (φ.open_target.mem_nhds (φ.map_source hp)),
        hc'.eventually (hU.mem_nhds hpU)] with s hs hs'
      exact hf0 _ ⟨(hCiff _ (φ.map_target hs)).2
        ⟨by simp [φ.right_inv hs, hp0], by simp [φ.right_inv hs, hp1]⟩, hs'⟩
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hατ : fderiv ℝ α p τ = 0 := hzero α hα fun q hq => ((hCαβ q hq.2).1 hq.1).1
  have ha1' : 0 < fderiv ℝ φ p a 1 := by
    refine ha1.lt_of_ne fun h => haα ?_
    have : fderiv ℝ φ p a = fderiv ℝ φ p a 2 • fderiv ℝ φ p τ := by
      rw [hτf]
      ext i
      fin_cases i <;> simp [ha0, ← h]
    rw [← map_smul] at this
    have h2 := congrArg (fderiv ℝ φ.symm (φ p)) this
    rw [fderiv_chart_symm_comp hφ hp, fderiv_chart_symm_comp hφ hp] at h2
    rw [h2, map_smul, hατ, smul_zero]
  have hb0 : fderiv ℝ φ p b 0 ≠ 0 := fun h => by
    -- `b` would be a combination of `a` and the velocity of the edge
    set r := fderiv ℝ φ p b 1 / fderiv ℝ φ p a 1 with hr
    set s := fderiv ℝ φ p b 2 - r * fderiv ℝ φ p a 2 with hs
    have hexp : fderiv ℝ φ p b = fderiv ℝ φ p (r • a + s • τ) := by
      rw [map_add, map_smul, map_smul, hτf]
      ext i
      fin_cases i <;> simp [ha0, h, hr, hs, ha1'.ne']
    have h2 := congrArg (fderiv ℝ φ.symm (φ p)) hexp
    rw [fderiv_chart_symm_comp hφ hp, fderiv_chart_symm_comp hφ hp] at h2
    have hr0 : r = 0 := by
      rw [h2, map_add, map_smul, map_smul, hατ, smul_zero, add_zero, smul_eq_mul] at hbα
      exact (mul_eq_zero.1 hbα).resolve_right haα
    rw [h2, hr0, zero_smul, zero_add, map_smul,
      hzero β hβ (fun q hq => ((hCαβ q hq.2).1 hq.1).2), smul_zero] at hbβ
    exact hbβ rfl
  -- the new coordinates
  set U₁ : Set E3 := φ.source ∩ U with hU₁
  have hU₁o : IsOpen U₁ := φ.open_source.inter hU
  set c₀ : ℝ := fderiv ℝ β p b / fderiv ℝ φ p b 0 with hc₀
  set c₁ : ℝ := (fderiv ℝ α p a)⁻¹ with hc₁
  set f : E3 → ℝ := fun q => c₀ * φ q 0 with hf
  set g : E3 → ℝ := fun q => c₁ * α q with hg
  have hφs : ContDiffOn ℝ ∞ φ φ.source := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  have hφ0 : ContDiffOn ℝ ∞ (fun q => φ q 0) φ.source :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hφs
  have hfs : ContDiffOn ℝ ∞ f U₁ := contDiffOn_const.mul (hφ0.mono inter_subset_left)
  have hgs : ContDiffOn ℝ ∞ g U₁ := contDiffOn_const.mul (hα.mono inter_subset_right)
  have hfd : ∀ x, fderiv ℝ f p x = c₀ * fderiv ℝ φ p x 0 := fun x => by
    have h0 : HasFDerivAt f (c₀ • ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).comp
        (fderiv ℝ φ p))) p :=
      (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).comp p
        (differentiableAt_chart hφ hp).hasFDerivAt).const_mul c₀
    rw [h0.fderiv]
    simp
  have hgd : ∀ x, fderiv ℝ g p x = c₁ * fderiv ℝ α p x := fun x => by
    rw [hg, fderiv_const_mul ((hα.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hpU))]
    rfl
  have hfb : fderiv ℝ f p b ≠ 0 := by
    rw [hfd]
    exact mul_ne_zero (div_ne_zero hbβ hb0) hb0
  have hfa : fderiv ℝ f p a = 0 := by rw [hfd, ha0, mul_zero]
  have hga : fderiv ℝ g p a = 1 := by rw [hgd, hc₁, inv_mul_cancel₀ haα]
  have hga' : fderiv ℝ g p a ≠ 0 := ne_of_eq_of_ne hga one_ne_zero
  have hgb : fderiv ℝ g p b = 0 := by rw [hgd, hbα, mul_zero]
  have hβb : fderiv ℝ (fun q => fderiv ℝ β p b * β q) p b =
      fderiv ℝ β p b * fderiv ℝ β p b := by
    rw [fderiv_const_mul ((hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpU))]
    rfl
  have hβb' : fderiv ℝ (fun q => fderiv ℝ β p b * β q) p b ≠ 0 := by
    rw [hβb]
    exact mul_ne_zero hbβ hbβ
  obtain ⟨ψ, hψ, hpψ, hψU, hψc⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv (U := U₁) hU₁o
    (p := p) ⟨hp, hpU⟩ (contMDiffOn_iff_contDiffOn.2 hfs) (contMDiffOn_iff_contDiffOn.2 hgs)
    (v := b) (w := a) (by rw [mfderiv_eq_fderiv]; exact hfb)
    (by rw [mfderiv_eq_fderiv]; exact hfa)
    (by rw [mfderiv_eq_fderiv]; exact hga')
  have hc₀0 : c₀ ≠ 0 := div_ne_zero hbβ hb0
  have hc₁0 : c₁ ≠ 0 := inv_ne_zero haα
  -- the signs
  have hsF : ∀ᶠ q in 𝓝 p, φ q 0 = 0 → (0 ≤ g q ↔ 0 ≤ φ q 1) ∧ (g q = 0 ↔ φ q 1 = 0) :=
    eventually_sign_iff hφ hU₁o hgs hp ⟨hp, hpU⟩ hp0 hp1
      (fun q hq h0 h1 => by
        simp [hg, ((hCαβ q hq.2.2).1 ((hCiff q hq.1).2 ⟨h0, h1⟩)).1])
      ha0 ha1' (by rw [hga]; exact one_pos)
  have hsS : ∀ᶠ q in 𝓝 p, g q = 0 → (0 ≤ f q ↔ 0 ≤ β q) ∧ (f q = 0 ↔ β q = 0) := by
    obtain ⟨χ, hχ, hpχ, hχU, hχc⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv (U := U₁) hU₁o
      (p := p) ⟨hp, hpU⟩ (contMDiffOn_iff_contDiffOn.2 hgs)
      (contMDiffOn_iff_contDiffOn.2 ((contDiffOn_const (c := fderiv ℝ β p b)).mul
        (hβ.mono inter_subset_right)))
      (v := a) (w := b) (by rw [mfderiv_eq_fderiv]; exact hga')
      (by rw [mfderiv_eq_fderiv]; exact hgb)
      (by rw [mfderiv_eq_fderiv]; exact hβb')
    have hd : ∀ (k : Fin 3) (G : E3 → ℝ), (∀ q ∈ χ.source, χ q k = G q) →
        ∀ x, fderiv ℝ χ p x k = fderiv ℝ G p x := fun k G hG x => by
      have h0 : HasFDerivAt G ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (fderiv ℝ χ p)) p :=
        (((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt).comp p
          (differentiableAt_chart hχ hpχ).hasFDerivAt).congr_of_eventuallyEq (by
            filter_upwards [χ.open_source.mem_nhds hpχ] with q hq
            simp [← hG q hq])
      rw [h0.fderiv]
      rfl
    have hbb : 0 < fderiv ℝ β p b * fderiv ℝ β p b := mul_self_pos.2 hbβ
    have key := eventually_sign_iff hχ hU₁o
      (w := fun q => fderiv ℝ β p b * f q) (contDiffOn_const.mul hfs) hpχ ⟨hp, hpU⟩
      (by rw [(hχc p hpχ).1]; simp [hg, hpα]) (by rw [(hχc p hpχ).2]; simp [hpβ])
      (fun q hq h0 h1 => by
        rw [(hχc q hq.1).1] at h0
        rw [(hχc q hq.1).2] at h1
        have hqC : q ∈ C := (hCαβ q hq.2.2).2
          ⟨(mul_eq_zero.1 h0).resolve_left hc₁0, (mul_eq_zero.1 h1).resolve_left hbβ⟩
        simp [hf, ((hCiff q hq.2.1).1 hqC).1])
      (b := b)
      (by rw [hd 0 g fun q hq => (hχc q hq).1, hgb])
      (by rw [hd 1 _ fun q hq => (hχc q hq).2, hβb]; exact hbb)
      (by
        rw [fderiv_const_mul ((hfs.differentiableOn (by simp)).differentiableAt
          (hU₁o.mem_nhds ⟨hp, hpU⟩))]
        show 0 < fderiv ℝ β p b * fderiv ℝ f p b
        rwa [hfd, hc₀, div_mul_cancel₀ _ hb0])
    filter_upwards [key, χ.open_source.mem_nhds hpχ] with q hq hqs hq0
    have := hq (by rw [(hχc q hqs).1]; exact hq0)
    rw [(hχc q hqs).2] at this
    refine ⟨?_, by simpa [hbβ] using this.2⟩
    rcases lt_or_gt_of_ne hbβ with hneg | hpos
    · have hflip : ∀ x : ℝ, 0 ≤ fderiv ℝ β p b * x ↔ x ≤ 0 := fun x =>
        ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have h1 := this.1
      have h2 := this.2
      rw [hflip, hflip] at h1
      simp only [mul_eq_zero, hbβ, false_or] at h2
      constructor <;> intro h
      · rcases eq_or_lt_of_le h with h' | h'
        · rw [h2.1 h'.symm]
        · exact le_of_not_ge fun h'' => (h1.2 h'').not_gt h'
      · rcases eq_or_lt_of_le h with h' | h'
        · rw [h2.2 h'.symm]
        · exact le_of_not_ge fun h'' => (h1.1 h'').not_gt h'
    · simpa [mul_nonneg_iff_of_pos_left hpos] using this.1
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 (hsF.and hsS)
  refine ⟨ψ.restr V, ?_, ⟨hpψ, by rwa [hVo.interior_eq]⟩, ?_⟩
  · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hψ hVo
  have himg : ∀ (T : Set E3) (H : Set E3), (∀ q ∈ ψ.source ∩ V, (q ∈ T ↔ ψ q ∈ H)) →
      (ψ.restr V) '' ((ψ.restr V).source ∩ T) = (ψ.restr V).target ∩ H := by
    intro T H hTH
    set χ := ψ.restr V
    have hsrc : ∀ q ∈ χ.source, q ∈ ψ.source ∩ V := fun q hq => ⟨hq.1, interior_subset hq.2⟩
    apply Subset.antisymm
    · rintro _ ⟨q, ⟨hq, hqT⟩, rfl⟩
      exact ⟨χ.map_source hq, (hTH q (hsrc q hq)).1 hqT⟩
    · rintro y ⟨hy, hyH⟩
      refine ⟨χ.symm y, ⟨χ.map_target hy, (hTH _ (hsrc _ (χ.map_target hy))).2 ?_⟩,
        χ.right_inv hy⟩
      have := χ.right_inv hy
      rwa [show ψ (χ.symm y) = y from this]
  have hcoord : ∀ q ∈ ψ.source, ψ q 0 = c₀ * φ q 0 ∧ ψ q 1 = g q := hψc
  refine ⟨himg _ _ fun q hq => ?_, himg _ _ fun q hq => ?_, himg _ _ fun q hq => ?_⟩
  all_goals
    obtain ⟨hqφ, hqU⟩ := hψU hq.1
    obtain ⟨h0, h1⟩ := hcoord q hq.1
    obtain ⟨hF', hS'⟩ := hV q hq.2
    simp only [mem_ofPred_eq, h0, h1]
  · rw [hFiff q hqφ, mul_eq_zero]
    constructor
    · exact fun h => ⟨Or.inr h.1, (hF' h.1).1.2 h.2⟩
    · exact fun h => ⟨h.1.resolve_left hc₀0, (hF' (h.1.resolve_left hc₀0)).1.1 h.2⟩
  · rw [hSαβ q hqU]
    constructor
    · intro h
      have hg0 : g q = 0 := by simp [hg, h.1]
      exact ⟨hg0, (hS' hg0).1.2 h.2⟩
    · exact fun h => ⟨(mul_eq_zero.1 h.1).resolve_left hc₁0, (hS' h.1).1.1 h.2⟩
  · rw [hCiff q hqφ, mul_eq_zero]
    constructor
    · exact fun h => ⟨Or.inr h.1, (hF' h.1).2.2 h.2⟩
    · exact fun h => ⟨h.1.resolve_left hc₀0, (hF' (h.1.resolve_left hc₀0)).2.1 h.2⟩

end Knot.GordonLitherland
