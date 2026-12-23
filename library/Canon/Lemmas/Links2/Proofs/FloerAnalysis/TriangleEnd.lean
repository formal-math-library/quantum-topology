/-
The ends of a family over the triangle are strip-like ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndCoordinates
import Canon.Lemmas.Links2.HalfStrip
import Canon.Published2.StripLikeEnd
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The ends of a family over the triangle

The proofs about holomorphic triangles read a family of almost complex structures over the triangle
in a coordinate of each of the three ends.  In such a coordinate far points with the same `s` have
the same abscissa in the standard coordinate of the end.  A holomorphic coordinate with this
property is affine in the standard one, so it is a strip-like end in the official sense, and the
family is asymptotic to the path of the vertex.

## Main results

* `Published2.Links.TriangleEnd.exists_isStripLikeEnd`: the coordinate is a strip-like end.
* `Published2.Links.TriangleEnd.isAsymptoticTo`: the family is asymptotic to the path of the vertex.
* `Published2.Links.TriangleEnd.isTriangleEnd_iff`: which strip-like ends and which families are the
  ends of the proofs.
-/

open Complex Set Filter Topology HeegaardFloer Published2.StripLikeEnd
open FloerAnalysis hiding halfStrip
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.TriangleEnd

/-- A holomorphic function on a connected open set whose real part depends, near one point, on the
real part of the variable alone is an affine function with a real coefficient. -/
theorem exists_eqOn_affine {F : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hF : DifferentiableOn ℂ F Ω) {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) {g : ℝ → ℝ}
    (hg : ∀ᶠ w in 𝓝 w₀, (F w).re = g w.re) :
    ∃ (k : ℝ) (c : ℂ), EqOn F (fun w => k * w + c) Ω := by
  have ha := (hF.analyticOnNhd hΩ).deriv
  have him : ∀ᶠ w in 𝓝 w₀, (deriv F w).im = 0 := by
    filter_upwards [hg.eventually_nhds, hΩ.mem_nhds hw₀] with w hw hwΩ
    have hline : HasDerivAt (fun t : ℝ => w + t * I) I 0 := by
      simpa using! ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add w
    have h1 : HasDerivAt (fun t : ℝ => F (w + t * I)) (deriv F w * I) 0 := by
      have h := (hF.differentiableAt (hΩ.mem_nhds hwΩ)).hasDerivAt
      rw [show w = w + ((0 : ℝ) : ℂ) * I by simp] at h
      simpa using! h.comp (0 : ℝ) hline
    have h2 := (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
    have h3 : (reCLM ∘ fun t : ℝ => F (w + t * I)) =ᶠ[𝓝 0] fun _ => g w.re := by
      have hcont : Tendsto (fun t : ℝ => w + t * I) (𝓝 0) (𝓝 w) := by
        simpa using hline.continuousAt.tendsto
      filter_upwards [hcont.eventually hw] with t ht
      simpa using ht
    have h := h2.unique ((hasDerivAt_const (0 : ℝ) (g w.re)).congr_of_eventuallyEq h3)
    simpa using h
  rcases (ha w₀ hw₀).eventually_constant_or_nhds_le_map_nhds with h | h
  · have hd : EqOn (deriv F) (fun _ => deriv F w₀) Ω :=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hw₀ h
    have hr : deriv F w₀ = ((deriv F w₀).re : ℂ) :=
      Complex.ext rfl (by simpa using him.self_of_nhds)
    refine ⟨(deriv F w₀).re, F w₀ - (deriv F w₀).re * w₀, ?_⟩
    refine hΩ.eqOn_of_deriv_eq hc hF (by fun_prop) (fun w hw => ?_) hw₀ (by simp)
    rw [hd hw, hr]
    simp
  · exfalso
    have h1 : {z : ℂ | z.im = 0} ∈ 𝓝 (deriv F w₀) := h him
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
    have h2 : deriv F w₀ + (ε / 2 : ℝ) * I ∈ Metric.ball (deriv F w₀) ε := by
      simp [abs_of_pos hε, hε]
    have h3 := hb h2
    simp [him.self_of_nhds, hε.ne'] at h3

/-- On the closed strip without the origin the coordinate at the puncture is the restriction of a
function that is holomorphic at every point, also on the edges. -/
theorem exists_cornerMap_extension : ∃ C : ℂ → ℂ, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → z ≠ 0 →
    DifferentiableAt ℂ C z ∧ C z = cornerMap 0 z := by
  refine ⟨fun z => 1 + I / π * (log (-I * (cornerExp 0 z - 1)) + π / 2 * I), fun z hz hne => ?_⟩
  have him : 0 ≤ (cornerExp 0 z - 1).im := by simpa using im_cornerExp_nonneg (c := 0) hz
  have h0 : cornerExp 0 z - 1 ≠ 0 := fun h => hne (by
    simpa using (cornerSize_eq_zero_iff (c := 0) hz).1 (by simp [cornerSize, h]))
  have hs : -I * (cornerExp 0 z - 1) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases him.lt_or_eq with h | h
    · exact Or.inl (by simpa using h)
    · refine Or.inr fun h1 => h0 (Complex.ext ?_ h.symm)
      simp at h1 ⊢
      linarith
  refine ⟨?_, ?_⟩
  · have hE : DifferentiableAt ℂ (fun z => -I * (cornerExp 0 z - 1)) z := by
      simp only [cornerExp]
      fun_prop
    exact (((hE.clog hs).add_const _).const_mul _).const_add _
  · simp only [cornerMap]
    rw [← log_eq_log_neg_I_mul him h0]

/-- The half strip is convex. -/
theorem convex_halfStrip (σ : ℤˣ) : Convex ℝ (halfStrip σ) :=
  ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
    ((convex_Ici (0 : ℝ)).linear_preimage ((((σ : ℤ) : ℝ)) • imLm))

/-- The points off the edges are interior points of the half strip. -/
theorem mem_interior_halfStrip {σ : ℤˣ} {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1)
    (h : 0 < ((σ : ℤ) : ℝ) * z.im) : z ∈ interior (halfStrip σ) :=
  mem_interior.2 ⟨{z | z.re ∈ Ioo (0 : ℝ) 1 ∧ 0 < ((σ : ℤ) : ℝ) * z.im}, fun _ hz =>
    ⟨Ioo_subset_Icc_self hz.1, hz.2.le⟩, (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_im)), hz, h⟩

/-- The half strip has interior points at every height. -/
theorem exists_mem_interior_halfStrip (σ : ℤˣ) (R : ℝ) :
    ∃ z ∈ interior (halfStrip σ), R < ((σ : ℤ) : ℝ) * z.im := by
  have h : ((σ : ℤ) : ℝ) * (⟨1 / 2, ((σ : ℤ) : ℝ) * (|R| + 1)⟩ : ℂ).im = |R| + 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine ⟨⟨1 / 2, ((σ : ℤ) : ℝ) * (|R| + 1)⟩, mem_interior_halfStrip (by norm_num) ?_, ?_⟩
  · rw [h]
    positivity
  · rw [h]
    linarith [le_abs_self R]

/-- Every point of the half strip is a limit of interior points. -/
theorem subset_closure_interior_halfStrip (σ : ℤˣ) :
    halfStrip σ ⊆ closure (interior (halfStrip σ)) := by
  rw [(convex_halfStrip σ).closure_interior_eq_closure_of_nonempty_interior
    ((exists_mem_interior_halfStrip σ 0).imp fun _ h => h.1)]
  exact subset_closure

/-- The boundary of the disc without the three vertices. -/
theorem mem_frontier_puncturedTriangle_iff {z : ℂ} :
    z ∈ frontier puncturedTriangle ↔ ‖z‖ = 1 := by
  refine HalfStrip.mem_frontier_disk_iff fun w hw => ?_
  rcases hw with rfl | rfl | rfl <;> simp

/-- A holomorphic coordinate `f` from the half strip to the strip without the origin that keeps the
edges, and that is affine in a further coordinate `C` of the strip which keeps the edges too, is a
strip-like end at the vertex to which it tends. -/
theorem isStripLikeEnd_of_affine {f C : ℂ → ℂ} {σ : ℤˣ} {k : ℝ} {c ζ : ℂ} (hk : k ≠ 0)
    (hζ : ζ ∈ ({-I, -1, I} : Set ℂ)) (hd : ∀ w ∈ halfStrip σ, DifferentiableAt ℂ f w)
    (hmem : ∀ w ∈ halfStrip σ, (f w).re ∈ Icc (0 : ℝ) 1 ∧ f w ≠ 0)
    (hedge : ∀ w ∈ halfStrip σ, w.re = 0 ∨ w.re = 1 → (f w).re = 0 ∨ (f w).re = 1)
    (hC : ∀ w ∈ halfStrip σ, (f w).re = 0 ∨ (f w).re = 1 → (C (f w)).re = 0 ∨ (C (f w)).re = 1)
    (hF : ∀ w ∈ halfStrip σ, C (f w) = k * w + c)
    (hlim : Tendsto (fun w => stripMap (f w))
      (comap (fun z => ((σ : ℤ) : ℝ) * z.im) atTop ⊓ 𝓟 (halfStrip σ)) (𝓝 ζ)) :
    IsStripLikeEnd σ puncturedTriangle ζ (fun w => stripMap (f w)) := by
  have hre : ∀ w ∈ halfStrip σ, (C (f w)).re = k * w.re + c.re := fun w hw => by simp [hF w hw]
  have h0 : (0 : ℂ) ∈ halfStrip σ := by simp [halfStrip]
  have h1 : (1 : ℂ) ∈ halfStrip σ := by simp [halfStrip]
  have e0 := hC 0 h0 (hedge 0 h0 (Or.inl rfl))
  have e1 := hC 1 h1 (hedge 1 h1 (Or.inr rfl))
  rw [hre 0 h0, zero_re, mul_zero, zero_add] at e0
  rw [hre 1 h1, one_re, mul_one] at e1
  have hmaps : ∀ w ∈ halfStrip σ, stripMap (f w) ∈ puncturedTriangle := fun w hw => by
    have h : trianglePoint ((f w).re, (f w).im) = stripMap (f w) := by
      simp [trianglePoint, re_add_im]
    rw [← h]
    refine trianglePoint_mem ⟨⟨(hmem w hw).1, trivial⟩, fun h0 => (hmem w hw).2 ?_⟩
    have h1 := mem_singleton_iff.1 h0
    exact Complex.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  refine ⟨fun h => h.2 hζ, fun w hw => ?_, fun w hw w' hw' h => ?_, hmaps, fun w hw => ?_, hlim⟩
  · have h1 := (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero (hmem w hw).1.1
      (hmem w hw).1.2)).differentiableAt.comp w (hd w hw)
    exact h1.mdifferentiableAt.mdifferentiableWithinAt
  · have h1 : f w = f w' := HalfStrip.injOn_stripMap (S := {z | z.re ∈ Icc (0 : ℝ) 1})
      (fun z hz => hz) (hmem w hw).1 (hmem w' hw').1 h
    have h2 := (hF w hw).symm.trans ((congrArg C h1).trans (hF w' hw'))
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hk) (add_right_cancel h2)
  · rw [mem_frontier_puncturedTriangle_iff, HalfStrip.norm_stripMap_eq_one_iff (hmem w hw).1]
    refine ⟨fun h => ?_, hedge w hw⟩
    have h2 := hC w hw h
    rw [hre w hw] at h2
    have hw1 := hw.1
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
    · exact absurd (by linarith) hk
    · have : k = 1 := by linarith
      subst this
      rcases h2 with h2 | h2
      · left; linarith
      · right; linarith
    · have : k = -1 := by linarith
      subst this
      rcases h2 with h2 | h2
      · right; linarith
      · left; linarith
    · exact absurd (by linarith) hk

/-- A coordinate of derivative different from zero whose composition with `C` has, near one interior
point, a real part that depends on `s` alone, is affine in `C` on the whole half strip. -/
theorem exists_affine {f f' C : ℂ → ℂ} {σ : ℤˣ}
    (hd : ∀ w ∈ halfStrip σ, HasDerivAt f (f' w) w ∧ f' w ≠ 0)
    (hC : ∀ w ∈ halfStrip σ, DifferentiableAt ℂ C (f w)) {D : ℂ → ℂ}
    (hD : ∀ w ∈ halfStrip σ, D (C (f w)) = f w) {w₀ : ℂ} (hw₀ : w₀ ∈ interior (halfStrip σ))
    {g : ℝ → ℝ} (hg : ∀ᶠ w in 𝓝 w₀, (C (f w)).re = g w.re) :
    ∃ (k : ℝ) (c : ℂ), k ≠ 0 ∧ ∀ w ∈ halfStrip σ, C (f w) = k * w + c := by
  have hF : ∀ w ∈ halfStrip σ, DifferentiableAt ℂ (fun w => C (f w)) w := fun w hw =>
    (hC w hw).comp w (hd w hw).1.differentiableAt
  obtain ⟨k, c, h⟩ := exists_eqOn_affine isOpen_interior
    (convex_halfStrip σ).interior.isPreconnected
    (fun w hw => (hF w (interior_subset hw)).differentiableWithinAt) hw₀ hg
  have hall : EqOn (fun w => C (f w)) (fun w => k * w + c) (halfStrip σ) :=
    h.of_subset_closure (fun w hw => (hF w hw).continuousAt.continuousWithinAt)
      (by fun_prop) interior_subset (subset_closure_interior_halfStrip σ)
  refine ⟨k, c, fun hk => ?_, hall⟩
  have hw := interior_subset hw₀
  have he : f =ᶠ[𝓝 w₀] fun _ => D c := by
    filter_upwards [isOpen_interior.mem_nhds hw₀] with w hw
    have h1 := hall (interior_subset hw)
    simp only [hk, ofReal_zero, zero_mul, zero_add] at h1
    rw [← hD w (interior_subset hw), h1]
  exact (hd w₀ hw).2 ((hd w₀ hw).1.unique ((hasDerivAt_const w₀ (D c)).congr_of_eventuallyEq he))

/-- At the lower end of the strip its image in the disc tends to `-i`. -/
theorem tendsto_stripMap_atBot : Tendsto stripMap (comap im atBot) (𝓝 (-I)) := by
  have h : Tendsto (fun z : ℂ => 1 - z) (comap im atBot) (comap im atTop) := by
    rw [tendsto_comap_iff]
    refine (tendsto_neg_atBot_atTop.comp tendsto_comap).congr fun z => ?_
    simp
  refine (HalfStrip.tendsto_stripMap.comp h).neg.congr fun z => ?_
  simp [HalfStrip.stripMap_one_sub]

/-- The height of an affine coordinate, read along the half strip. -/
theorem im_affine (σ : ℤˣ) (k : ℝ) (c w : ℂ) :
    (k * w + c).im = k * ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * w.im) + c.im := by
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  simp only [add_im, im_ofReal_mul]
  linear_combination (-k * w.im) * hσ

variable {f f' : ℂ → ℂ} {σ : ℤˣ}

/-- A coordinate that keeps the edges, and in which the abscissa is near one interior point a
function of that of the half strip, is affine and a strip-like end at one of the two ends of the
strip. -/
theorem exists_isStripLikeEnd_of_re (hd : ∀ w ∈ halfStrip σ, HasDerivAt f (f' w) w ∧ f' w ≠ 0)
    (hmem : ∀ w ∈ halfStrip σ, (f w).re ∈ Icc (0 : ℝ) 1 ∧ f w ≠ 0)
    (hedge : ∀ w ∈ halfStrip σ, w.re = 0 ∨ w.re = 1 → (f w).re = 0 ∨ (f w).re = 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ interior (halfStrip σ)) {g : ℝ → ℝ}
    (hA : ∀ᶠ w in 𝓝 w₀, (f w).re = g w.re) :
    ∃ ζ ∈ ({-I, -1, I} : Set ℂ),
      IsStripLikeEnd σ puncturedTriangle ζ (fun w => stripMap (f w)) ∧
        ∃ (k : ℝ) (c : ℂ), ∀ w ∈ halfStrip σ, f w = k * w + c := by
  obtain ⟨k, c, hk, h⟩ := exists_affine (C := id) (D := id) hd (fun _ _ => differentiableAt_id)
    (fun _ _ => rfl) hw₀ hA
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
  have hl : Tendsto (fun w : ℂ => ((σ : ℤ) : ℝ) * w.im)
      (comap (fun z : ℂ => ((σ : ℤ) : ℝ) * z.im) atTop ⊓ 𝓟 (halfStrip σ)) atTop :=
    tendsto_comap.mono_left inf_le_left
  have him : ∀ᶠ w in comap (fun z : ℂ => ((σ : ℤ) : ℝ) * z.im) atTop ⊓ 𝓟 (halfStrip σ),
      k * ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * w.im) + c.im = (f w).im := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [← im_affine, ← h w hw, id]
  rcases lt_or_gt_of_ne (mul_ne_zero hk hσ) with hs | hs
  · refine ⟨-I, by simp, isStripLikeEnd_of_affine (C := id) hk (by simp)
      (fun w hw => (hd w hw).1.differentiableAt) hmem hedge (fun _ _ => id) h
      (tendsto_stripMap_atBot.comp (tendsto_comap_iff.2 (Tendsto.congr' him ?_))), k, c, h⟩
    exact tendsto_atBot_add_const_right _ _ (hl.const_mul_atTop_of_neg hs)
  · refine ⟨I, by simp, isStripLikeEnd_of_affine (C := id) hk (by simp)
      (fun w hw => (hd w hw).1.differentiableAt) hmem hedge (fun _ _ => id) h
      (HalfStrip.tendsto_stripMap.comp (tendsto_comap_iff.2 (Tendsto.congr' him ?_))), k, c, h⟩
    exact tendsto_atTop_add_const_right _ _ (hl.const_mul_atTop hs)

/-- A coordinate that keeps the edges and goes arbitrarily far out into the end at the puncture,
where the abscissa at the puncture is a function of that of the half strip, is affine in the
coordinate at the puncture and a strip-like end at the vertex `-1`. -/
theorem isStripLikeEnd_of_corner {T : ℝ} (hd : ∀ w ∈ halfStrip σ, HasDerivAt f (f' w) w ∧ f' w ≠ 0)
    (hmem : ∀ w ∈ halfStrip σ, (f w).re ∈ Icc (0 : ℝ) 1 ∧ f w ≠ 0)
    (hedge : ∀ w ∈ halfStrip σ, w.re = 0 ∨ w.re = 1 → (f w).re = 0 ∨ (f w).re = 1)
    (hB : ∀ R : ℝ, ∃ w ∈ halfStrip σ, ∃ w' ∈ halfStrip σ,
      R ≤ ((σ : ℤ) : ℝ) * w.im ∧ w.re = w'.re ∧ (f w).re ≠ (f w').re)
    (hE : ∀ w ∈ halfStrip σ, ∀ w' ∈ halfStrip σ, w.re = w'.re → (f w).re ≠ (f w').re →
      (cornerMap 0 (f w)).im ≤ -T ∧ (cornerMap 0 (f w)).re = (cornerMap 0 (f w')).re) :
    IsStripLikeEnd σ puncturedTriangle (-1) (fun w => stripMap (f w)) ∧
      ∃ (k : ℝ) (c : ℂ), ∀ w ∈ halfStrip σ, cornerMap 0 (f w) = k * w + c := by
  obtain ⟨C, hC⟩ := exists_cornerMap_extension
  have hCf : ∀ w ∈ halfStrip σ, C (f w) = cornerMap 0 (f w) := fun w hw =>
    (hC _ (hmem w hw).1 (hmem w hw).2).2
  have hpair : ∀ w ∈ halfStrip σ, ((f w).re, (f w).im) ∈ triangleStrip := fun w hw =>
    ⟨⟨(hmem w hw).1, trivial⟩, fun h0 => (hmem w hw).2 (Complex.ext
      (congrArg Prod.fst (mem_singleton_iff.1 h0)) (congrArg Prod.snd (mem_singleton_iff.1 h0)))⟩
  obtain ⟨w, hw, w', hw', -, he, hne⟩ := hB 0
  set v : ℂ → ℂ := fun z => z.re + w'.im * I with hv
  have hvmem : ∀ z ∈ halfStrip σ, v z ∈ halfStrip σ := fun z hz =>
    ⟨by simpa [hv] using hz.1, by simpa [hv] using hw'.2⟩
  have hcont : ∀ z ∈ halfStrip σ, (f z).re ≠ (f (v z)).re →
      ∀ᶠ y in 𝓝 z, (f y).re ≠ (f (v y)).re := fun z hz =>
    (ContinuousAt.ne_iff_eventually_ne
      (continuous_re.continuousAt.comp (hd z hz).1.continuousAt)
      (continuous_re.continuousAt.comp (ContinuousAt.comp (f := v)
        (hd _ (hvmem z hz)).1.continuousAt (by simp only [hv]; fun_prop)))).1
  have hvw : v w = w' := Complex.ext (by simp [hv, he]) (by simp [hv])
  obtain ⟨w₁, hw₁, hne₁⟩ := ((mem_closure_iff_frequently.1
    (subset_closure_interior_halfStrip σ hw)).and_eventually
      (hcont w hw (by rwa [hvw]))).exists
  obtain ⟨k, c, hk, h⟩ := exists_affine (C := C) (D := cornerInv 0) hd
    (fun w hw => (hC _ (hmem w hw).1 (hmem w hw).2).1) (fun w hw => by
      have h1 := congrArg equivRealProdCLM.symm (cornerInv_cornerCoord (hpair w hw))
      rw [hCf w hw]
      simpa [holoMap, cornerCoord, equivRealProdCLM_symm_apply, re_add_im] using h1) hw₁
    (g := fun s => (cornerMap 0 (f (v s))).re) (by
      filter_upwards [isOpen_interior.mem_nhds hw₁, hcont w₁ (interior_subset hw₁) hne₁]
        with y hy hney
      have hy' := interior_subset hy
      rw [hCf y hy', (hE y hy' (v y) (hvmem y hy') (by simp [hv]) hney).2]
      simp [hv])
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
  have hs : k * ((σ : ℤ) : ℝ) < 0 := by
    by_contra! hs
    have hpos := lt_of_le_of_ne hs (mul_ne_zero hk hσ).symm
    obtain ⟨y, hy, y', hy', hR, he', hne'⟩ := hB ((-T - c.im) / (k * ((σ : ℤ) : ℝ)) + 1)
    have h1 := (hE y hy y' hy' he' hne').1
    rw [← hCf y hy, h y hy, im_affine] at h1
    have h2 := mul_le_mul_of_nonneg_left hR hs
    rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one] at h2
    linarith
  refine ⟨isStripLikeEnd_of_affine (C := C) hk (by simp)
    (fun w hw => (hd w hw).1.differentiableAt) hmem hedge
    (fun w hw h => hCf w hw ▸ re_cornerMap_eq_zero_or_one h) h ?_,
    k, c, fun w hw => hCf w hw ▸ h w hw⟩
  have hl : Tendsto (fun w : ℂ => k * ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * w.im) + c.im)
      (comap (fun z : ℂ => ((σ : ℤ) : ℝ) * z.im) atTop ⊓ 𝓟 (halfStrip σ)) atBot :=
    tendsto_atBot_add_const_right _ _
      ((tendsto_comap.mono_left inf_le_left).const_mul_atTop_of_neg hs)
  have hp : Tendsto (fun w => ((f w).re, (f w).im))
      (comap (fun z : ℂ => ((σ : ℤ) : ℝ) * z.im) atTop ⊓ 𝓟 (halfStrip σ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, -, hR⟩ := exists_corner_small hε
    filter_upwards [hl.eventually_lt_atBot (-R), mem_inf_of_right (mem_principal_self _)]
      with w hlt hw
    rw [dist_zero_right]
    refine hR _ (hpair w hw) ?_
    rw [← im_affine, ← h w hw, hCf w hw] at hlt
    simpa [cornerCoord, holoMap, equivRealProdCLM_symm_apply, re_add_im] using hlt
  have h2 := (continuousAt_trianglePoint (q := 0) (by simp)).tendsto.comp hp
  simpa [Function.comp_def, trianglePoint, re_add_im, stripMap_zero_eq] using h2

variable {α : Type*} {J : ℂ → α} {Je : ℝ → α} {T : ℝ} {l : Filter ℝ} {U : Set ℝ}
  {W : ℝ × ℝ → ℝ × ℝ} {κ : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ}

/-- The coordinate of an end, started at a later time `r`, as a function of complex numbers. -/
theorem hasDerivAt_coordinate (h : IsTriangleEnd J Je T l U W κ θ) {r : ℝ} {w : ℂ}
    (hw : w.re ∈ Icc (0 : ℝ) 1) (hU : w.im + r ∈ U) :
    HasDerivAt (fun w : ℂ => ((W (w.re, w.im + r)).1 + (W (w.re, w.im + r)).2 * I : ℂ))
      (κ (w.re, w.im + r)) w := by
  have h1 := (h.hasFDerivAt (w.re, w.im + r) ⟨hw, hU⟩).1
  have h2 : HasFDerivAt (fun w : ℂ => (w.re, w.im + r)) (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) w := by
    refine (equivRealProdCLM.hasFDerivAt.add_const (0, r)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    simp [equivRealProdCLM_apply]
  have h3 := equivRealProdCLM.symm.hasFDerivAt.comp w (h1.comp w h2)
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ
    (h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)) ?_)
  · simp [equivRealProdCLM_symm_apply]
  · refine ContinuousLinearMap.ext fun v => Complex.ext ?_ ?_ <;>
      simp [equivRealProdCLM_symm_apply]

/-- **The family of an end of the triangle is asymptotic to the path of its vertex.**  Let `J` be a
family over the triangle with the coordinate `W` of an end in the sense of the proofs, in which time
runs to `∞` if `σ = 1` and to `-∞` if `σ = -1`.  If the path `Je` of this end is continuous on
`[0, 1]`, then `J` is asymptotic to it in the official sense, from whatever time `r` one starts. -/
theorem isAsymptoticTo [TopologicalSpace α] (h : IsTriangleEnd J Je T l U W κ θ)
    (hl : l = atTop ∧ σ = 1 ∨ l = atBot ∧ σ = -1) (hJ : ContinuousOn Je (Icc 0 1)) (r : ℝ) :
    IsAsymptoticTo σ (fun z => trianglePoint (W (z.re, z.im + r))) J Je := by
  intro s hs
  have ht : Tendsto (fun t : ℝ => ((σ : ℤ) : ℝ) * t + r) atTop l := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using tendsto_atTop_add_const_right _ r tendsto_id
    · simpa using tendsto_atBot_add_const_right _ r tendsto_neg_atTop_atBot
  have hq : Tendsto (fun p : ℝ × ℝ => (p.1, ((σ : ℤ) : ℝ) * p.2 + r))
      (𝓝[Icc 0 1] s ×ˢ atTop) (𝓝[Icc 0 1] s ×ˢ l) := tendsto_id.prodMap ht
  have hmem : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1] s ×ˢ l, q ∈ Icc (0 : ℝ) 1 ×ˢ U :=
    prod_mem_prod self_mem_nhdsWithin h.mem
  have hθ : Tendsto θ (𝓝[Icc 0 1] s ×ˢ l) (𝓝[Icc 0 1] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun q hq => (h.family q hq).2⟩
    have h1 := (h.tendsto s hs).1.add (tendsto_fst.mono_right nhdsWithin_le_nhds)
    simpa using h1
  refine (((hJ s hs).tendsto.comp hθ).comp hq).congr' ?_
  filter_upwards [hq.eventually hmem] with p hp
  simpa using (h.family _ hp).1.symm

/-- **The ends of a family over the triangle are strip-like ends.**  Let `W` be the coordinate of an
end in the sense of the proofs, and let time run through the set `U` from `r` on, towards `∞` if
`σ = 1` and towards `-∞` if `σ = -1`.  From this time on `W` is an official strip-like end of the
disc without the vertices `-i`, `-1` and `i`, at one of these three points.  It is a special one:
`W` is an affine function in the coordinate of the strip, or in the coordinate `cornerCoord` at the
vertex `-1`. -/
theorem exists_isStripLikeEnd (h : IsTriangleEnd J Je T l U W κ θ) {r : ℝ}
    (hr : ∀ t, 0 ≤ ((σ : ℤ) : ℝ) * t → t + r ∈ U) :
    ∃ ζ ∈ ({-I, -1, I} : Set ℂ),
      IsStripLikeEnd σ puncturedTriangle ζ (fun z => trianglePoint (W (z.re, z.im + r))) ∧
      ∃ k a b : ℝ,
        (∀ z ∈ halfStrip σ, W (z.re, z.im + r) = (k * z.re + a, k * z.im + b)) ∨
        ∀ z ∈ halfStrip σ, cornerCoord (W (z.re, z.im + r)) = (k * z.re + a, k * z.im + b) := by
  set f : ℂ → ℂ := fun w => (W (w.re, w.im + r)).1 + (W (w.re, w.im + r)).2 * I with hf
  have hre : ∀ w, (f w).re = (W (w.re, w.im + r)).1 := fun w => by simp [hf]
  have hU : ∀ w ∈ halfStrip σ, w.im + r ∈ U := fun w hw => hr _ hw.2
  have hd : ∀ w ∈ halfStrip σ, HasDerivAt f (κ (w.re, w.im + r)) w ∧ κ (w.re, w.im + r) ≠ 0 :=
    fun w hw => ⟨hasDerivAt_coordinate h hw.1 (hU w hw),
      (h.hasFDerivAt (w.re, _) ⟨hw.1, hU w hw⟩).2⟩
  have hmem : ∀ w ∈ halfStrip σ, (f w).re ∈ Icc (0 : ℝ) 1 ∧ f w ≠ 0 := fun w hw => by
    have h1 := (h.point (w.re, _) ⟨hw.1, hU w hw⟩).1
    refine ⟨hre w ▸ h1.1.1, fun h0 => h1.2 (Prod.ext ?_ ?_)⟩
    · simpa [hf] using congrArg re h0
    · simpa [hf] using congrArg im h0
  have hedge : ∀ w ∈ halfStrip σ, w.re = 0 ∨ w.re = 1 → (f w).re = 0 ∨ (f w).re = 1 :=
    fun w hw he => hre w ▸ (h.point (w.re, _) ⟨hw.1, hU w hw⟩).2 he
  by_cases hA : ∃ R : ℝ, ∀ w ∈ halfStrip σ, ∀ w' ∈ halfStrip σ, R ≤ ((σ : ℤ) : ℝ) * w.im →
      w.re = w'.re → (f w).re = (f w').re
  · obtain ⟨R, hA⟩ := hA
    obtain ⟨w₀, hw₀, hR⟩ := exists_mem_interior_halfStrip σ R
    obtain ⟨ζ, hζ, hend, k, c, hkc⟩ := exists_isStripLikeEnd_of_re hd hmem hedge hw₀
      (g := fun s => (f s).re) (by
        filter_upwards [isOpen_interior.mem_nhds hw₀,
          (isOpen_lt continuous_const (continuous_const.mul continuous_im)).mem_nhds hR]
          with w hw h2
        exact hA w (interior_subset hw) w.re ⟨by simpa using (interior_subset hw).1, by simp⟩ h2.le
          (by simp))
    refine ⟨ζ, hζ, hend, k, c.re, c.im, Or.inl fun z hz => Prod.ext ?_ ?_⟩
    · simpa [hf] using congrArg re (hkc z hz)
    · simpa [hf] using congrArg im (hkc z hz)
  · push Not at hA
    have hc : ∀ z, cornerCoord (W (z.re, z.im + r)) =
        ((cornerMap 0 (f z)).re, (cornerMap 0 (f z)).im) := fun z => by
      simp [cornerCoord, holoMap, equivRealProdCLM_symm_apply, equivRealProdCLM_apply, hf]
    obtain ⟨hend, k, c, hkc⟩ := isStripLikeEnd_of_corner (T := T) hd hmem hedge hA
      fun w hw w' hw' he hne => by
        rcases h.endEquiv w.re hw.1 _ (hU w hw) _ (hU w' hw') with h1 | h1 | ⟨h1, -, h2⟩
        · exact absurd (by rw [hre, hre, ← he]; exact h1.2.2) hne
        · exact absurd (by rw [hre, hre, ← he]; exact h1.2.2) hne
        · rw [hc] at h1 h2
          rw [he, hc] at h2
          exact ⟨h1, h2⟩
    refine ⟨-1, by simp, hend, k, c.re, c.im, Or.inr fun z hz => ?_⟩
    rw [hc, hkc z hz]
    simp

/-- The time set of an end contains all times from some time on. -/
theorem exists_forall_mem (hl : l = atTop ∧ σ = 1 ∨ l = atBot ∧ σ = -1) (hU : U ∈ l) :
    ∃ r, ∀ t, 0 ≤ ((σ : ℤ) : ℝ) * t → t + r ∈ U := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a, ha⟩ := mem_atTop_sets.1 hU
    exact ⟨a, fun t ht => ha _ (by simpa using ht)⟩
  · obtain ⟨a, ha⟩ := mem_atBot_sets.1 hU
    exact ⟨a, fun t ht => ha _ (by simpa using ht)⟩

/-- **The strip-like ends that are ends of the proofs.**  The map `W` is the coordinate of an end in
the sense of the proofs exactly when it is an official strip-like end at one of the three vertices,
from every time `r` after which all times lie in `U`, and has these further properties: it is smooth
up to the edges with the derivative `κ`; the points with one abscissa `s` have one abscissa in the
standard coordinate of the end and lie beyond `T`; and the family is the path `Je` at the abscissa
`θ`, which is asymptotic to `s` together with its derivative.  Official strip-like ends may have any
holomorphic coordinate, and official families only tend to the path. -/
theorem isTriangleEnd_iff (hl : l = atTop ∧ σ = 1 ∨ l = atBot ∧ σ = -1) :
    IsTriangleEnd J Je T l U W κ θ ↔ (IsOpen U ∧ U ∈ l) ∧
      (∀ r, (∀ t, 0 ≤ ((σ : ℤ) : ℝ) * t → t + r ∈ U) → ∃ ζ ∈ ({-I, -1, I} : Set ℂ),
        IsStripLikeEnd σ puncturedTriangle ζ fun z => trianglePoint (W (z.re, z.im + r))) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, W w ∈ triangleStrip ∧ HasFDerivAt W (planeMul (κ w)) w ∧ κ w ≠ 0) ∧
      (ContDiffOn ℝ ∞ W (Icc (0 : ℝ) 1 ×ˢ U) ∧ ContDiffOn ℝ ∞ κ (Icc (0 : ℝ) 1 ×ˢ U)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, EndEquiv T (W (s, t)) (W (s, t'))) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, J (trianglePoint (W w)) = Je (θ w) ∧ θ w ∈ Icc (0 : ℝ) 1 ∧
        DifferentiableWithinAt ℝ (fun w => θ w - w.1) strip w) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun w => θ w - w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
        Tendsto (fderivWithin ℝ (fun w => θ w - w.1) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) := by
  constructor
  · intro h
    exact ⟨⟨h.isOpen, h.mem⟩, fun r hr => (exists_isStripLikeEnd h hr).imp fun ζ h => ⟨h.1, h.2.1⟩,
      fun w hw => ⟨(h.point w hw).1, h.hasFDerivAt w hw⟩, h.contDiffOn, h.endEquiv,
      fun w hw => ⟨(h.family w hw).1, (h.family w hw).2, h.differentiable w hw⟩, h.tendsto⟩
  · rintro ⟨⟨hU, hUl⟩, hend, hW, hs, hE, hJ, hθ⟩
    obtain ⟨r, hr⟩ := exists_forall_mem hl hUl
    obtain ⟨ζ, -, hζ⟩ := hend r hr
    refine ⟨hU, hUl, fun w hw => ⟨(hW w hw).1, fun he => ?_⟩, fun w hw => (hW w hw).2, hs, hE,
      fun w hw => ⟨(hJ w hw).1, (hJ w hw).2.1⟩, fun w hw => (hJ w hw).2.2, hθ⟩
    have hrU : r ∈ U := by simpa using hr 0 (by simp)
    have h1 : (W (w.1, r)).1 = 0 ∨ (W (w.1, r)).1 = 1 := by
      have h2 := (hζ.mem_frontier_iff w.1 ⟨by simpa using hw.1, by simp⟩).2 (by simpa using he)
      rw [mem_frontier_puncturedTriangle_iff] at h2
      simpa [trianglePoint] using (HalfStrip.norm_stripMap_eq_one_iff (by
        simpa using (hW (w.1, r) ⟨hw.1, hrU⟩).1.1.1)).1 h2
    rcases hE w.1 hw.1 w.2 hw.2 r hrU with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
    · rwa [← e] at h1
    · rwa [← e] at h1
    · have h3 := re_cornerMap_eq_zero_or_one (c := 0) (z := equivRealProdCLM.symm (W (w.1, r)))
        (by simpa [equivRealProdCLM_symm_apply] using h1)
      have h4 : (cornerCoord (W w)).1 = 0 ∨ (cornerCoord (W w)).1 = 1 := by
        rw [show cornerCoord (W w) = _ from rfl, e]
        exact h3
      have h5 := congrArg Prod.fst (cornerInv_cornerCoord (hW w hw).1)
      have h6 := (re_cornerInv (c := 0) (w := equivRealProdCLM.symm (cornerCoord (W w)))
        (by simpa [equivRealProdCLM_symm_apply] using cornerCoord_fst_mem (hW w hw).1)).2
          (by simpa [equivRealProdCLM_symm_apply] using h4)
      rw [← h5]
      simpa [holoMap, equivRealProdCLM_apply] using h6

end Published2.Links.TriangleEnd
