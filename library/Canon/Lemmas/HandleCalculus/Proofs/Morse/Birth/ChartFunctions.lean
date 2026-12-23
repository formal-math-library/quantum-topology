/-
Functions given in one chart and elsewhere by a member of a family.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Model
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.CriticalCurves

/-!
# Functions changed in one chart

A smooth function of the chart coordinates and a parameter with compact support extends by zero, and
a function is Morse if it is so in the chart and outside.

## Main results

* `HandleCalculus.contMDiff_indicator_chart`: the extension by zero.
* `HandleCalculus.isMorseFunction_of_eq_blend`: Morse functions.
-/

open Set Filter Function Metric Module Canon
open HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- A function of a parameter and chart coordinates which vanishes outside a compact part of the
chart, extended by zero, is smooth. -/
theorem contMDiff_indicator_chart [T2Space M] {ψ : OpenPartialHomeomorph M (Space n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) {X : ℝ × (Space n) → ℝ}
    (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ψ.target)) {K : Set (Space n)} (hK : IsCompact K)
    (hKt : K ⊆ ψ.target) (h0 : ∀ m, ∀ p ∈ ψ.target, p ∉ K → X (m, p) = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × M => ψ.source.indicator (fun x => X (q.1, ψ x)) q.2 := by
  rintro ⟨m, x⟩
  by_cases hx : x ∈ ψ.source
  · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ × (Space n)) ∞
        (fun q : ℝ × M => (q.1, ψ q.2)) (m, x) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas hψ hx).comp (m, x)
        contMDiffAt_snd)
    refine ((hX.contDiffAt ((isOpen_univ.prod ψ.open_target).mem_nhds
      ⟨trivial, ψ.map_source hx⟩)).contMDiffAt.comp _ h1).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (ψ.open_source.mem_nhds hx)] with q hq
    exact indicator_of_mem hq _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hcl : IsClosed (ψ.symm '' K) :=
      (hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKt)).isClosed
    have hxK : x ∉ ψ.symm '' K := by
      rintro ⟨p, hp, rfl⟩
      exact hx (ψ.map_target (hKt hp))
    filter_upwards [continuousAt_snd.eventually (hcl.isOpen_compl.mem_nhds hxK)] with q hq
    by_cases hqs : q.2 ∈ ψ.source
    · rw [indicator_of_mem hqs]
      exact h0 _ _ (ψ.map_source hqs) fun h => hq ⟨_, h, ψ.left_inv hqs⟩
    · exact indicator_of_notMem hqs _

/-- A function which is `a` times a blend plus a constant in a chart, and elsewhere a member
without degenerate critical points, is Morse if the blend has none in the ball. -/
theorem isMorseFunction_of_eq_blend {ψ : OpenPartialHomeomorph M (Space n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) {f f₀ : M → ℝ}
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f) {K : Set (Space n)} (hKt : K ⊆ ψ.target)
    (hout : ∀ x ∉ ψ.symm '' K, f =ᶠ[𝓝 x] f₀)
    (hout' : ∀ x ∉ ψ.symm '' K, IsCriticalPoint (𝓡 (n + 1)) f₀ x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) f₀ x)
    {H : (Space n) → ℝ} {a c : ℝ} (ha : a ≠ 0)
    (hin : ∀ p ∈ ψ.target, f (ψ.symm p) = a * H p + c)
    (hH : ∀ p ∈ K, fderiv ℝ H p = 0 → Injective (fderiv ℝ (fderiv ℝ H) p)) :
    IsMorseFunction (𝓡 (n + 1)) f := by
  refine ⟨hf, fun x hx => ?_⟩
  by_cases hxK : x ∈ ψ.symm '' K
  swap
  · exact IsNondegenerateCriticalPoint.congr_of_eventuallyEq
      (hout' x hxK ((isCriticalPoint_iff_of_eventuallyEq (hout x hxK)).1 hx)) (hout x hxK)
  obtain ⟨p, hp, rfl⟩ := hxK
  have hs := ψ.map_target (hKt hp)
  have h2 : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 2 f (ψ.symm p) :=
    (hf.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
  have hev : f ∘ (ψ.extend (𝓡 (n + 1))).symm =ᶠ[𝓝 p] fun q => a * H q + c :=
    eventually_of_mem (ψ.open_target.mem_nhds (hKt hp)) fun q hq => by simpa using hin q hq
  have hap : ψ.extend (𝓡 (n + 1)) (ψ.symm p) = p := by simp [hKt hp]
  have hcd := contDiffAt_comp_extend_symm hψ hs BoundarylessManifold.isInteriorPoint h2
  rw [hap] at hcd
  replace hcd := hcd.congr_of_eventuallyEq hev.symm
  have hH2 : ContDiffAt ℝ 2 H p :=
    ((hcd.sub (contDiffAt_const (c := c))).const_smul a⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp; field_simp)
  have e1 : fderiv ℝ (f ∘ (ψ.extend (𝓡 (n + 1))).symm) =ᶠ[𝓝 p] fun q => a • fderiv ℝ H q := by
    filter_upwards [hev.eventuallyEq_nhds, hH2.eventually (by simp)] with q hq hd
    rw [hq.fderiv_eq]
    exact (((hd.differentiableAt (by simp)).hasFDerivAt.const_mul a).add_const c).fderiv
  have e2 : fderiv ℝ (fderiv ℝ (f ∘ (ψ.extend (𝓡 (n + 1))).symm)) p =
      a • fderiv ℝ (fderiv ℝ H) p := by
    rw [e1.fderiv_eq, fderiv_fun_const_smul
      (((hH2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))) a]
  have h0 : fderiv ℝ H p = 0 := by
    have := (isCriticalPoint_iff_fderiv_extend_eq_zero hψ hs
      BoundarylessManifold.isInteriorPoint h2).1 hx
    rw [hap, e1.self_of_nhds] at this
    exact (smul_eq_zero.1 this).resolve_left ha
  refine (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas hψ hs
    BoundarylessManifold.isInteriorPoint h2).2 ⟨?_, fun u hu => ?_⟩ <;> rw [hap] at *
  · rw [e1.self_of_nhds]
    show a • fderiv ℝ H p = 0
    rw [h0, smul_zero]
  · refine (injective_iff_map_eq_zero _).1 (hH p hp h0) u (ContinuousLinearMap.ext fun v => ?_)
    have := hu v
    rw [e2] at this
    simpa [ha] using this

end HandleCalculus
