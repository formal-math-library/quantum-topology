/-
Circles next to a neck of a three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckDiscs

/-!
# Circles next to a neck

A neck replaces two balls of a three-manifold in which a set is a half space, and the set is
completed by one half of the neck.  The equator of the middle sphere of the neck bounds a disc on
either side, and a circle off the balls which bounds a disc on one side still does so.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_disc_equator`: the half spheres.
* `FurtherProofs.InvolutiveCobordism.boundsDiscIn_neck`: the old circles.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InvolutiveCobordism

open FloerAnalysis.MOV RibbonDiagrams

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace N]
  [ChartedSpace E3 N] {i : N → M} {G : ℝ × sphere (0 : E3) 1 → N} {b : Bool → E3 → M}

/-- The equator of the middle sphere of a neck bounds both half spheres. -/
theorem exists_disc_equator (h : IsNeck i G b) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ F : C(closedBall (0 : ℂ) 1, N),
      (∀ ζ, ∃ v : sphere (0 : E3) 1, F ζ = G (0, v) ∧ 0 ≤ σ * v.1 0 ∧
        (‖(ζ : ℂ)‖ < 1 → 0 < σ * v.1 0)) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (v : sphere (0 : E3) 1),
        v.1 = !₂[0, (ζ : ℂ).re, (ζ : ℂ).im] → F ζ = G (0, v) := by
  have hn : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ ^ 2 ≤ 1 := fun ζ =>
    pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ζ.2)
  let V : closedBall (0 : ℂ) 1 → E3 := fun ζ =>
    !₂[σ * √(1 - ‖(ζ : ℂ)‖ ^ 2), (ζ : ℂ).re, (ζ : ℂ).im]
  have hV : ∀ ζ, V ζ ∈ sphere (0 : E3) 1 := fun ζ => by
    have h1 : ‖V ζ‖ ^ 2 = 1 := by
      have h2 := Real.sq_sqrt (sub_nonneg.2 (hn ζ))
      have h3 := Complex.sq_norm (ζ : ℂ)
      rw [Complex.normSq_apply] at h3
      simp only [V, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, hσ, h2]
      linarith
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hVc : Continuous V := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    fin_cases l <;> simp <;> fun_prop
  have hG : ContinuousOn G (Ioo (-1) 1 ×ˢ univ) := h.contMDiffOn_neck.continuousOn
  refine ⟨⟨fun ζ => G (0, ⟨V ζ, hV ζ⟩), hG.comp_continuous
    (continuous_const.prodMk (hVc.subtype_mk hV)) fun ζ => ⟨by norm_num, trivial⟩⟩,
    fun ζ => ⟨⟨V ζ, hV ζ⟩, rfl, ?_, fun hζ => ?_⟩, fun ζ v hv => ?_⟩
  · show 0 ≤ σ * (σ * √(1 - ‖(ζ : ℂ)‖ ^ 2))
    rw [← mul_assoc, ← sq, hσ, one_mul]
    positivity
  · show 0 < σ * (σ * √(1 - ‖(ζ : ℂ)‖ ^ 2))
    rw [← mul_assoc, ← sq, hσ, one_mul]
    exact Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hζ two_ne_zero))
  · refine congrArg (fun w => G (0, w)) (Subtype.ext ?_)
    have h1 : ‖v.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 v.2, one_pow]
    have h2 : ‖(ζ : ℂ)‖ ^ 2 = 1 := by
      refine Eq.trans ?_ h1
      rw [hv, EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp [Fin.sum_univ_three, sq]
    rw [hv]
    show V ζ = _
    simp only [V, h2, sub_self, Real.sqrt_zero, mul_zero]

/-- **Discs beside a neck.**  Let the neck join two balls in which a set is the half space of the
negative first coordinates.  A circle off the balls which bounds a disc in the closed set, or in its
complement, comes from a circle which bounds a disc in the closure of the set with one half of the
neck, or in its complement. -/
theorem boundsDiscIn_neck [T2Space M] [T2Space N] (h : IsNeck i G b) {k : M → ℝ}
    (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ j, ∀ y ∈ ball (0 : E3) 1, k (b j y) = δ * y 0)
    (hcl : ∀ x, k x ≤ 0 → x ∈ closure {x | k x < 0}) {V : Set N}
    (hV : ∀ x, x ∈ V ↔ (x ∉ G '' ({0} ×ˢ univ) ∧ k (i x) < 0) ∨
      ∃ v : sphere (0 : E3) 1, x = G (0, v) ∧ v.1 0 < 0)
    {γ : Circle → M} {γ' : Circle → N} (hoff : ∀ u j, γ u ∉ b j '' ball 0 1)
    (hγ : ∀ u, γ' u ∉ G '' ({0} ×ˢ univ) ∧ i (γ' u) = γ u) :
    (BoundsDiscIn (closure {x | k x < 0}) γ → BoundsDiscIn (closure V) γ') ∧
      (BoundsDiscIn {x | k x < 0}ᶜ γ → BoundsDiscIn Vᶜ γ') := by
  have key : ∀ (σ : ℝ), σ ≠ 0 → ∀ F : C(closedBall (0 : ℂ) 1, M), (∀ ζ, σ * k (F ζ) ≤ 0) →
      (∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = γ u) →
      ∃ F' : C(closedBall (0 : ℂ) 1, N),
        (∀ ζ, F' ζ ∉ G '' ({0} ×ˢ univ) ∧ σ * k (i (F' ζ)) ≤ 0) ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F' ζ = γ' u := by
    intro σ hσ F hF hFγ
    obtain ⟨F', h1, h2⟩ := h.exists_disc hk hδ hball hσ F hF fun ζ hζ j => by
      rw [hFγ ζ ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩ rfl]
      exact hoff _ j
    refine ⟨F', h1, fun ζ u hu => h.injOn_compl (h1 ζ).1 (hγ u).1 ?_⟩
    rw [h2 ζ (hu ▸ Circle.norm_coe u), hFγ ζ u hu, (hγ u).2]
  constructor
  · rintro ⟨F, hF, hFγ⟩
    have hk' : ∀ ζ, 1 * k (F ζ) ≤ 0 := fun ζ => by
      rw [one_mul]
      exact closure_minimal (fun x hx => le_of_lt hx) (isClosed_le hk continuous_const)
        (hF (mem_range_self ζ))
    obtain ⟨F', h1, h2⟩ := key 1 one_ne_zero F hk' hFγ
    refine ⟨F', range_subset_iff.2 fun ζ => ?_, h2⟩
    obtain ⟨h3, h4⟩ := h1 ζ
    rw [one_mul] at h4
    have h5 := mem_closure_iff_frequently.1 (hcl _ h4)
    rw [← h.isLocalDiffeomorphOn.isLocalHomeomorphOn.map_nhds_eq h3, frequently_map] at h5
    have hS : IsClosed (G '' ({0} ×ˢ univ)) := ((isCompact_singleton.prod
      isCompact_univ).image_of_continuousOn (h.contMDiffOn_neck.continuousOn.mono
        (prod_mono_left (singleton_subset_iff.2 (by norm_num))))).isClosed
    exact mem_closure_iff_frequently.2 (h5.mp ((hS.isOpen_compl.eventually_mem h3).mono
      fun y hy hy' => (hV y).2 (.inl ⟨hy, hy'⟩)))
  · rintro ⟨F, hF, hFγ⟩
    have hk' : ∀ ζ, -1 * k (F ζ) ≤ 0 := fun ζ => by
      have := hF (mem_range_self ζ)
      rw [mem_compl_iff, mem_ofPred_eq, not_lt] at this
      linarith
    obtain ⟨F', h1, h2⟩ := key (-1) (by norm_num) F hk' hFγ
    refine ⟨F', range_subset_iff.2 fun ζ => ?_, h2⟩
    obtain ⟨h3, h4⟩ := h1 ζ
    rw [mem_compl_iff, hV]
    rintro (⟨-, h5⟩ | ⟨v, h5, -⟩)
    · linarith
    · exact h3 ⟨(0, v), ⟨rfl, trivial⟩, h5.symm⟩

end FurtherProofs.InvolutiveCobordism
