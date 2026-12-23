/-
Stability of regular fibres without local maxima.
-/
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FibreMaximum

/-!
# Small changes of holomorphic functions

A strictly plurisubharmonic function has no local maximum on the fibre of a holomorphic function
through a regular point.  The second order test that shows it is stable: it also holds for nearby
points and for the function changed by a small multiple of any smooth function.

## Main results

* `FurtherProofs.ContactClass.eventually_not_isLocalMaxOn_fibre`: the second order test on the
  fibres of a family of functions is an open condition.
* `FurtherProofs.ContactClass.eventually_regular_add_mul`: the same on a complex surface, for
  small multiples of a smooth function.
* `FurtherProofs.ContactClass.eventually_surjective_mfderiv`: nondegenerate critical points of
  holomorphic functions are isolated.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3

namespace FurtherProofs.ContactClass

section Family

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The derivative of a function on a product in the second variable. -/
theorem fderiv_prodMk_right {G : P × E → ℂ} {q : P × E} (hG : DifferentiableAt ℝ G q) :
    fderiv ℝ (fun y => G (q.1, y)) q.2 = (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P E) :=
  (hG.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv

/-- The second derivative of a function on a product in the second variable. -/
theorem fderiv_fderiv_prodMk_right {G : P × E → ℂ} {q : P × E} (hG : ContDiffAt ℝ 2 G q) (v w : E) :
    fderiv ℝ (fderiv ℝ fun y => G (q.1, y)) q.2 v w = fderiv ℝ (fderiv ℝ G) q (0, v) (0, w) := by
  let R := (ContinuousLinearMap.compL ℝ E (P × E) ℂ).flip (ContinuousLinearMap.inr ℝ P E)
  have h : fderiv ℝ (fun y => G (q.1, y)) =ᶠ[𝓝 q.2] R ∘ fderiv ℝ G ∘ fun y => (q.1, y) := by
    have : Tendsto (fun y => (q.1, y)) (𝓝 q.2) (𝓝 q) := by
      simpa using (Continuous.prodMk_right q.1).tendsto q.2
    filter_upwards [this.eventually (hG.eventually (by simp))] with y hy
    exact fderiv_prodMk_right (q := (q.1, y)) (hy.differentiableAt (by simp))
  have h2 : DifferentiableAt ℝ (fderiv ℝ G) q :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [h.fderiv_eq, (R.hasFDerivAt.comp q.2
    (h2.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2))).fderiv]
  simp [R]

/-- **The second order test on fibres is stable.**  If two vectors tangent to a regular fibre of
one function of a family have second derivatives along the fibre which cancel, and those of `r`
have a positive sum, `r` has no local maximum on the fibres of the nearby functions through the
nearby points. -/
theorem eventually_not_isLocalMaxOn_fibre [FiniteDimensional ℝ E] {r : E → ℝ} {G : P × E → ℂ}
    {q₀ : P × E} (hr : ContDiffAt ℝ 2 r q₀.2) (hG : ContDiffAt ℝ 2 G q₀)
    (hsurj : Function.Surjective (fderiv ℝ (fun y => G (q₀.1, y)) q₀.2)) {a b : E}
    (ha : fderiv ℝ (fun y => G (q₀.1, y)) q₀.2 a = 0)
    (hb : fderiv ℝ (fun y => G (q₀.1, y)) q₀.2 b = 0)
    (hab : fderiv ℝ (fderiv ℝ fun y => G (q₀.1, y)) q₀.2 a a +
      fderiv ℝ (fderiv ℝ fun y => G (q₀.1, y)) q₀.2 b b = 0)
    (hpos : 0 < fderiv ℝ (fderiv ℝ r) q₀.2 a a + fderiv ℝ (fderiv ℝ r) q₀.2 b b) :
    ∀ᶠ q in 𝓝 q₀, Function.Surjective (fderiv ℝ (fun y => G (q.1, y)) q.2) ∧
      ¬IsLocalMaxOn r ((fun y => G (q.1, y)) ⁻¹' {G q}) q.2 := by
  have hG1 : ContDiffAt ℝ 1 (fderiv ℝ G) q₀ := hG.fderiv_right (by norm_num)
  have hG2 : ContinuousAt (fderiv ℝ (fderiv ℝ G)) q₀ :=
    (hG1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hr1 : ContDiffAt ℝ 1 (fderiv ℝ r) q₀.2 := hr.fderiv_right (by norm_num)
  have hr2 : ContinuousAt (fderiv ℝ (fderiv ℝ r)) q₀.2 :=
    (hr1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hsnd : ContinuousAt (Prod.snd : P × E → E) q₀ := continuousAt_snd
  simp only [fderiv_prodMk_right (hG.differentiableAt (by simp)), fderiv_fderiv_prodMk_right hG]
    at hsurj ha hb hab
  -- a right inverse `T` of the derivative `D` along the second variable, near `q₀`
  let D : P × E → E →L[ℝ] ℂ := fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P E)
  obtain ⟨S, hS⟩ := (D q₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  let T : P × E → ℂ →L[ℝ] E := fun q => S.comp (Ring.inverse ((D q).comp S))
  have hD : ContinuousAt D q₀ := hG1.continuousAt.clm_comp continuousAt_const
  have hDS : ContinuousAt (fun q => (D q).comp S) q₀ := hD.clm_comp continuousAt_const
  have hone : (D q₀).comp S = ((1 : (ℂ →L[ℝ] ℂ)ˣ) : ℂ →L[ℝ] ℂ) := hS
  have hT : ContinuousAt T q₀ := by
    refine continuousAt_const.clm_comp (ContinuousAt.comp (g := Ring.inverse) ?_ hDS)
    rw [hone]
    exact NormedRing.inverse_continuousAt 1
  have hunit : ∀ᶠ q in 𝓝 q₀, IsUnit ((D q).comp S) :=
    hDS.eventually (p := fun A => IsUnit A) (Units.isOpen.mem_nhds ⟨1, hone.symm⟩)
  -- the part `A v` of a vector `v` that is tangent to the fibre
  let A : E → P × E → E := fun v q => v - T q (D q v)
  have hA : ∀ v, ContinuousAt (A v) q₀ := fun v =>
    continuousAt_const.sub (hT.clm_apply (hD.clm_apply continuousAt_const))
  have hlt : ∀ᶠ q in 𝓝 q₀, fderiv ℝ r q.2 (T q (fderiv ℝ (fderiv ℝ G) q (0, A a q) (0, A a q) +
      fderiv ℝ (fderiv ℝ G) q (0, A b q) (0, A b q))) <
      fderiv ℝ (fderiv ℝ r) q.2 (A a q) (A a q) + fderiv ℝ (fderiv ℝ r) q.2 (A b q) (A b q) := by
    have hA0 : A a q₀ = a := by simp only [A, D, ha, map_zero, sub_zero]
    have hB0 : A b q₀ = b := by simp only [A, D, hb, map_zero, sub_zero]
    have hz : ∀ v, ContinuousAt (fun q => ((0 : P), A v q)) q₀ := fun v =>
      continuousAt_const.prodMk (hA v)
    refine ContinuousAt.eventually_lt ((hr1.continuousAt.comp hsnd).clm_apply (hT.clm_apply
      (((hG2.clm_apply (hz a)).clm_apply (hz a)).add ((hG2.clm_apply (hz b)).clm_apply (hz b)))))
      ((((hr2.comp hsnd).clm_apply (hA a)).clm_apply (hA a)).add
        (((hr2.comp hsnd).clm_apply (hA b)).clm_apply (hA b))) ?_
    simpa only [hA0, hB0, hab, map_zero] using hpos
  filter_upwards [hG.eventually (by simp), hsnd.eventually (hr.eventually (by simp)), hunit, hlt]
    with q hGq hrq hu hl
  have hDT : ∀ w, D q (T q w) = w := fun w => congr($(Ring.mul_inverse_cancel _ hu) w)
  have hs : fderiv ℝ (fun y => G (q.1, y)) q.2 = D q :=
    fderiv_prodMk_right (hGq.differentiableAt (by simp))
  have hsq : Function.Surjective (fderiv ℝ (fun y => G (q.1, y)) q.2) := fun w =>
    ⟨T q w, by rw [hs]; exact hDT w⟩
  refine ⟨hsq, not_isLocalMaxOn_fibre (a := A a q) (b := A b q) hrq
    (hGq.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)) hsq (by rw [hs]; simp [A, hDT])
    (by rw [hs]; simp [A, hDT]) fun m hm => ?_⟩
  rw [fderiv_fderiv_prodMk_right hGq, fderiv_fderiv_prodMk_right hGq]
  convert hl using 1
  rw [hm, hs]
  simp [hDT]

end Family

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- A smooth function is a submersion at a point if and only if it is one in a chart. -/
theorem surjective_fderiv_chart_iff {g : V → ℂ} (hg : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ g) {x y : V}
    (hy : y ∈ (chartAt (ℂ × ℂ) x).source) :
    Function.Surjective (fderiv ℝ (g ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x y)) ↔
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) g y) := by
  set φ := chartAt (ℂ × ℂ) x
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ V := IsManifold.chart_mem_maximalAtlas x
  have hsymm := contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hy)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := mfderiv_comp (φ y) (φ.left_inv hy ▸ (hg.contMDiffAt (x := y)).mdifferentiableAt
      (by simp)) (hsymm.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, φ.left_inv hy] at h1
    rw [h1] at h
    exact Function.Surjective.of_comp h
  · have h2 : g =ᶠ[𝓝 y] (g ∘ φ.symm) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hy] with x hx
      simp [φ.left_inv hx]
    rw [h2.mfderiv_eq, mfderiv_comp y ((hg.contMDiffAt.comp _ hsymm).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hφ hy).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h
    exact Function.Surjective.of_comp h

/-- The regular points of a smooth function form an open set. -/
theorem isOpen_setOf_surjective_mfderiv {F : V → ℂ} (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) :
    IsOpen {x | Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x)} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  set φ := chartAt (ℂ × ℂ) x
  have hxs : x ∈ φ.source := mem_chart_source _ x
  have h : ContinuousAt (fderiv ℝ (F ∘ φ.symm)) (φ x) :=
    ((hF.contMDiffAt.comp _ (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      x) (φ.map_source hxs))).contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [(h.comp (φ.continuousAt hxs)).eventually
    (ClosedCriticalValues.eventually_surjective ((surjective_fderiv_chart_iff hF hxs).2 hx)),
    φ.open_source.mem_nhds hxs] with y hy hys
  exact (surjective_fderiv_chart_iff hF hys).1 hy

/-- A function that is holomorphic near a point is smooth over the complex numbers in the chart. -/
theorem contDiffAt_chart {F : V → ℂ} {x : V}
    (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y) :
    ContDiffAt ℂ 2 (F ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) := by
  set φ := chartAt (ℂ × ℂ) x
  have hx : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (((φ.continuousAt_symm (φ.map_source
    hx)).eventually (by rwa [φ.left_inv hx])).and (φ.open_target.mem_nhds (φ.map_source hx)))
  refine ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hUo fun z hz => ?_).contDiffAt
    (hUo.mem_nhds hxU)).of_le (by norm_cast)
  exact (mdifferentiableAt_iff_differentiableAt.1 ((hU z hz).1.comp z (mdifferentiableAt_atlas_symm
    (chart_mem_atlas _ x) (hU z hz).2))).differentiableWithinAt

/-- A complex differentiable function is a submersion exactly where its derivative is not zero. -/
theorem surjective_fderiv_iff {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : DifferentiableAt ℂ f z) :
    Function.Surjective (fderiv ℝ f z) ↔ fderiv ℂ f z ≠ 0 := by
  rw [hf.fderiv_restrictScalars ℝ]
  refine ⟨fun h h0 => ?_, fun h => LinearMap.surjective (f := (fderiv ℂ f z).toLinearMap) ?_⟩
  · obtain ⟨v, hv⟩ := h 1
    simp [h0] at hv
  · exact fun h0 => h (ContinuousLinearMap.coe_injective h0)

/-- **Nondegenerate critical points are isolated.** -/
theorem eventually_surjective_mfderiv {F : V → ℂ} (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) {p : V}
    (hhol : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y)
    (hnd : ∀ v : ℂ × ℂ, v ≠ 0 → ∃ w : ℂ × ℂ,
      fderiv ℂ (fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) p).symm)) (chartAt (ℂ × ℂ) p p) v w ≠ 0) :
    ∀ᶠ y in 𝓝[≠] p, Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F y) := by
  set φ := chartAt (ℂ × ℂ) p
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hf := contDiffAt_chart hhol
  have hker : (fderiv ℂ (fderiv ℂ (F ∘ φ.symm)) (φ p)).toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => by_contra fun h => ?_
    obtain ⟨w, hw⟩ := hnd v h
    have hv : fderiv ℂ (fderiv ℂ (F ∘ φ.symm)) (φ p) v = 0 := hv
    simp [hv] at hw
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have h := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.eventually_ne (c := 0) ⟨K, hK⟩
  have hφ : Tendsto φ (𝓝[≠] p) (𝓝[≠] φ p) :=
    tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_source.mem_nhds hp)]
        with y hy hys using fun h => hy (φ.injOn hys hp h)⟩
  filter_upwards [hφ.eventually h, nhdsWithin_le_nhds ((φ.continuousAt hp).eventually
    (hf.eventually (by simp))), nhdsWithin_le_nhds (φ.open_source.mem_nhds hp)] with y hy hy' hys
  exact (surjective_fderiv_chart_iff hF hys).1
    ((surjective_fderiv_iff (hy'.differentiableAt two_ne_zero)).2 hy)

/-- **Small changes keep regular points regular**, and they create no local maximum of a strictly
plurisubharmonic function on the fibres. -/
theorem eventually_regular_add_mul {ρ : V → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    {F κ : V → ℂ} (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hκ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ κ) {x₀ : V}
    (hx : IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x₀)
    (hhol : ∀ᶠ y in 𝓝 x₀, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x₀)) :
    ∀ᶠ q : ℂ × V in 𝓝 (0, x₀),
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => F y + q.1 * κ y) q.2) ∧
        ¬IsLocalMaxOn ρ ((fun y => F y + q.1 * κ y) ⁻¹' {F q.2 + q.1 * κ q.2}) q.2 := by
  set φ := chartAt (ℂ × ℂ) x₀
  have hφs : x₀ ∈ φ.source := mem_chart_source _ x₀
  have hsymm : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ.symm (φ x₀) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) (φ.map_source hφs)
  have hcomp : ∀ {g : V → ℂ}, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ g →
      ContDiffAt ℝ 2 (g ∘ φ.symm) (φ x₀) := fun hg =>
    (hg.contMDiffAt.comp _ hsymm).contDiffAt.of_le (by norm_cast)
  have hr : ContDiffAt ℝ 2 (ρ ∘ φ.symm) (φ x₀) :=
    (hρ.contMDiffAt.comp _ hsymm).contDiffAt.of_le (by norm_cast)
  -- a vector `a` tangent to the fibre, and `i a`
  have hf := contDiffAt_chart hhol
  have hfr : ∀ v, fderiv ℝ (F ∘ φ.symm) (φ x₀) v = fderiv ℂ (F ∘ φ.symm) (φ x₀) v := fun v =>
    congr($((hf.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ) v)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (fderiv ℂ (F ∘ φ.symm) (φ x₀)).toLinearMap) (by simp))
  have ha : fderiv ℂ (F ∘ φ.symm) (φ x₀) a = 0 := ha
  -- the family in the chart
  let G : ℂ × (ℂ × ℂ) → ℂ := fun q => (F ∘ φ.symm) q.2 + q.1 * (κ ∘ φ.symm) q.2
  have hG : ContDiffAt ℝ 2 G (0, φ x₀) := (hcomp hF).snd'.add (contDiffAt_fst.mul (hcomp hκ).snd')
  have hG0 : (fun y => G (0, y)) = F ∘ φ.symm := by ext y; simp [G]
  have key := eventually_not_isLocalMaxOn_fibre (q₀ := (0, φ x₀)) (a := a) (b := Complex.I • a)
    hr hG (by simpa only [hG0] using (surjective_fderiv_chart_iff hF hφs).2 hsurj)
    (by simpa only [hG0, hfr] using ha) (by simp [hG0, hfr, ha])
    (by simpa only [hG0] using fderiv_fderiv_add_fderiv_fderiv_smul_I hf a) (hx a ha0)
  have hlim : Tendsto (fun q : ℂ × V => (q.1, φ q.2)) (𝓝 (0, x₀)) (𝓝 (0, φ x₀)) :=
    (continuousAt_fst.prodMk ((φ.continuousAt hφs).comp continuousAt_snd)).tendsto
  have hsrc : ∀ᶠ q : ℂ × V in 𝓝 (0, x₀), q.2 ∈ φ.source :=
    continuousAt_snd.eventually (φ.open_source.mem_nhds hφs)
  filter_upwards [hlim.eventually key, hsrc] with q ⟨hq, hq'⟩ hqs
  refine ⟨(surjective_fderiv_chart_iff (hF.add ((ContinuousLinearMap.mul ℝ ℂ q.1).contMDiff.comp
    hκ)) hqs).1 hq, fun hmax => hq' ?_⟩
  have h3 : Tendsto φ.symm (𝓝[(fun y => G (q.1, y)) ⁻¹' {G (q.1, φ q.2)}] φ q.2)
      (𝓝[(fun y => F y + q.1 * κ y) ⁻¹' {F q.2 + q.1 * κ q.2}] q.2) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (φ.continuousAt_symm (φ.map_source hqs)).tendsto
      rw [φ.left_inv hqs] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [G, φ.left_inv hqs] using hy
  simpa [IsLocalMaxOn, IsMaxFilter, φ.left_inv hqs] using h3.eventually hmax

end FurtherProofs.ContactClass
