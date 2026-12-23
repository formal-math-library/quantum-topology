/-
A chart in which a curve is the real axis near one of its smooth points.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerAnalysis.CLS.Straightening

/-!
# Axis charts

Where a simple closed curve on a surface is smooth with nonzero velocity, and away from a closed
set, a chart onto the disc shows it as the real axis and nothing of that set.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.exists_axisChart`: the chart.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Set Filter Metric Complex HeegaardFloer FloerAnalysis
open scoped Manifold Topology ContDiff ComplexConjugate

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **A chart in which a curve is the real axis.** -/
theorem exists_axisChart {c : Circle → X} (hc : Topology.IsEmbedding c) {W : Set Circle}
    (hW : IsOpen W) {s : Circle} (hs : s ∈ W)
    (hsm : ∀ u ∈ W, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c u) (hv : velocity c s ≠ 0) {T : Set X}
    (hT : IsClosed T) (hp : c s ∉ T) :
    ∃ e : OpenPartialHomeomorph X ℂ, c s ∈ e.source ∧ e.target = ball 0 1 ∧
      ∀ x ∈ e.source, x ∈ range c ∪ T ↔ (e x).im = 0 := by
  set p := c s
  set φ := chartAt ℂ p
  set v := velocity c s
  set γ : ℝ → X := fun u => c (s * Circle.exp u)
  have hγ0 : γ 0 = p := by simp [γ, p]
  have hturn : Continuous fun u : ℝ => s * Circle.exp u :=
    continuous_const.mul Circle.exp.continuous
  have hγc : Continuous γ := hc.continuous.comp hturn
  -- the curve and a line across it
  have h₁ : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ φ.source ∧ ContDiffAt ℝ (1 : ℕ∞) (φ ∘ γ) u := by
    filter_upwards [hγc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds
      (hγ0.symm ▸ mem_chart_source ℂ p)), hturn.continuousAt.preimage_mem_nhds
      (hW.mem_nhds (by simpa using hs))] with u hu huW
    refine ⟨hu, ?_⟩
    have : IsManifold 𝓘(ℝ, ℂ) (1 : ℕ∞) X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (1 : ℕ∞) φ (γ u) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hu
    exact contMDiffAt_iff_contDiffAt.1 (h.comp u (((hsm _ huW).of_le
      (by exact_mod_cast le_top)).comp u
        ((contMDiff_const.mul contMDiff_circleExp).contMDiffAt.of_le le_top)))
  have d₁ : HasDerivAt (φ ∘ γ) v 0 := BorderedFloer.Gluing.hasDerivAt_velocity (hsm s hs)
  set line : ℝ → X := fun u => φ.symm (φ p + u * (I * v))
  have hline : Continuous fun u : ℝ => φ p + u * (I * v) := by fun_prop
  have hev : ∀ᶠ u : ℝ in 𝓝 0, φ p + u * (I * v) ∈ φ.target :=
    hline.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (by simp [φ]))
  have h₂ : ∀ᶠ u in 𝓝 (0 : ℝ), line u ∈ φ.source ∧ ContDiffAt ℝ (1 : ℕ∞) (φ ∘ line) u := by
    filter_upwards [hev.eventually_nhds] with u hu
    refine ⟨φ.map_target hu.self_of_nhds, ?_⟩
    have h : ContDiffAt ℝ (1 : ℕ∞) (fun u : ℝ => φ p + u * (I * v)) u :=
      contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
    exact h.congr_of_eventuallyEq (hu.mono fun w hw => φ.right_inv hw)
  have d₂ : HasDerivAt (φ ∘ line) (I * v) 0 := by
    have h : HasDerivAt (fun u : ℝ => φ p + u * (I * v)) (I * v) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (I * v)).const_add (φ p)
    exact h.congr_of_eventuallyEq (hev.mono fun w hw => φ.right_inv hw)
  -- near the point only the short arc is met
  set U : ℝ → Set X := fun ρ => (T ∪ c '' ((fun u => s * Circle.exp u) '' Ioo (-ρ) ρ)ᶜ)ᶜ
  have hU : ∀ ρ, 0 < ρ → U ρ ∈ 𝓝 p := fun ρ hρ => by
    have ho : IsOpen ((fun u => s * Circle.exp u) '' Ioo (-ρ) ρ) :=
      ((isOpenMap_mul_left s).comp isLocalHomeomorph_circleExp.isOpenMap) _ isOpen_Ioo
    refine
      (hT.union (ho.isClosed_compl.isCompact.image hc.continuous).isClosed).isOpen_compl.mem_nhds
      ?_
    rintro (h | ⟨u, hu, he⟩)
    · exact hp h
    · exact hu ⟨0, ⟨neg_lt_zero.2 hρ, hρ⟩, by simpa using (hc.injective he).symm⟩
  obtain ⟨r, ρ, hr, hrρ, -, Ψ, hΨ, hsub, hsc, -, haxis⟩ := exists_straightening_pair
    (n := (1 : ℕ∞)) one_ne_zero hγ0 (by simpa [line] using φ.left_inv (mem_chart_source ℂ p))
    h₁ h₂ d₁ d₂ (by
      rw [show conj v * (I * v) = I * (conj v * v) by ring, ← Complex.normSq_eq_conj_mul_self,
        Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 hv) hU one_pos
  refine ⟨Ψ, hΨ.mem_source, hΨ.target_eq, fun x hx => ⟨?_, fun h0 => ?_⟩⟩
  · rintro (⟨u, rfl⟩ | hxT)
    · obtain ⟨θ, hθ, rfl⟩ : u ∈ (fun u => s * Circle.exp u) '' Ioo (-ρ) ρ := by
        by_contra hu
        exact hsub hx (Or.inr ⟨u, hu, rfl⟩)
      exact (haxis _ hx θ (abs_lt.2 hθ)).1 rfl
    · exact absurd (Or.inl hxT) (hsub hx)
  · have hu : |(Ψ x).re| < 1 := (Complex.abs_re_le_norm _).trans_lt
      (mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hx))
    refine Or.inl ⟨s * Circle.exp (r * (Ψ x).re), ?_⟩
    show γ _ = x
    rw [← hsc _ hu, show ((Ψ x).re : ℂ) = Ψ x from Complex.ext rfl (by simp [h0]), Ψ.left_inv hx]

end

end FloerTheory.BorderedUniqueness.CodeSquare
