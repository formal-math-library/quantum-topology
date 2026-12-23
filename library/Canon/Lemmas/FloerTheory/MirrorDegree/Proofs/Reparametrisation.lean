/-
Circles with the same points on a surface.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Reparametrised circles

Two smoothly embedded circles with the same points differ by a diffeomorphism of the circle, of
degree `ε = ±1`.  So their velocities at a common point are proportional with the constant sign
`ε`: crossings with other curves change by this sign, and so does the jump of a function across
the circle.

## Main results

* `FloerTheory.MirrorDegree.exists_sign_velocity`: the velocities;
* `FloerTheory.MirrorDegree.crossingSign_ne_zero_of_range_eq`: transversality;
* `FloerTheory.MirrorDegree.exists_hasCircleJump_of_range_eq`: jumps.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.MirrorDegree

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- An embedded circle in an angle, read in a chart, has the velocity as derivative. -/
theorem hasDerivAt_chartAt_exp {γ : Circle → S}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (t : ℝ) :
    HasStrictDerivAt (fun θ => chartAt ℂ (γ (Circle.exp t)) (γ (Circle.exp θ)))
      (velocity γ (Circle.exp t)) t := by
  set p := γ (Circle.exp t) with hp
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ => chartAt ℂ p (γ (Circle.exp θ))) t :=
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := p)).comp t
      ((hγ.comp contMDiff_circleExp).contMDiffAt)
  have hs := (contMDiffAt_iff_contDiffAt.1 hc).hasStrictDerivAt (by simp)
  have hv : deriv (fun θ => chartAt ℂ p (γ (Circle.exp θ))) t = velocity γ (Circle.exp t) := by
    have h0 : HasDerivAt (fun θ => chartAt ℂ p (γ (Circle.exp θ)))
        (deriv (fun θ => chartAt ℂ p (γ (Circle.exp θ))) t) (t + 0) := by
      rw [add_zero]
      exact hs.hasDerivAt
    have h1 := (h0.comp_const_add t 0).deriv
    rw [← h1]
    simp only [velocity, ← Circle.exp_add]
    rfl
  exact hv ▸ hs

/-- **The velocities of two circles with the same points** are proportional, with a constant
sign. -/
theorem exists_sign_velocity {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hr : range γ' = range γ) :
    ∃ ε : SignType, ε ≠ 0 ∧ ∀ s, ∃ (t : Circle) (r : ℝ), γ' s = γ t ∧ SignType.sign r = ε ∧
      velocity γ' s = r * velocity γ t := by
  have hcurve : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ∀ s, velocity c s ≠ 0 := fun {c} hc s =>
    (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c) (fun _ => hc)
      fun i j hij => absurd (Subsingleton.elim i j) hij).velocity_ne_zero 0 s
  set e : Circle ≃ₜ range γ := hγ.isEmbedding.toHomeomorph
  set φ : Circle → Circle := fun u => e.symm ⟨γ' u, hr ▸ mem_range_self u⟩ with hφdef
  have hφc : Continuous φ := e.symm.continuous.comp (hγ'.isEmbedding.continuous.subtype_mk _)
  have hφ : ∀ u, γ (φ u) = γ' u := fun u => by
    have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨γ' u, hr ▸ mem_range_self u⟩)
    exact h1
  obtain ⟨ψ, hψc, hψ⟩ := Surgery.exists_continuous_exp_eq
    (hφc.comp Circle.exp.continuous)
  have hψ' : ∀ u, γ (Circle.exp (ψ u)) = γ' (Circle.exp u) := fun u => by rw [hψ u]; exact hφ _
  have key : ∀ u₀, ∃ r : ℝ, HasDerivAt ψ r u₀ ∧
      velocity γ' (Circle.exp u₀) = r * velocity γ (Circle.exp (ψ u₀)) := by
    intro u₀
    have hf := hasDerivAt_chartAt_exp hγ.contMDiff (ψ u₀)
    have hg := hasDerivAt_chartAt_exp hγ'.contMDiff u₀
    rw [hψ' u₀] at hf
    set v := velocity γ (Circle.exp (ψ u₀))
    set w := velocity γ' (Circle.exp u₀)
    set C := chartAt ℂ (γ' (Circle.exp u₀))
    have hv : v ≠ 0 := hcurve hγ _
    set ℓ : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ v⁻¹) with hℓ
    have hℓv : ℓ v = 1 := by simp [hℓ, inv_mul_cancel₀ hv]
    have hh : HasStrictDerivAt (fun θ => ℓ (C (γ (Circle.exp θ)))) 1 (ψ u₀) := by
      have := ℓ.hasStrictFDerivAt.comp_hasStrictDerivAt (ψ u₀) hf
      rwa [hℓv] at this
    have hk : HasDerivAt (fun u => ℓ (C (γ' (Circle.exp u)))) (ℓ w) u₀ :=
      ℓ.hasFDerivAt.comp_hasDerivAt u₀ hg.hasDerivAt
    set L := hh.localInverse _ _ _ one_ne_zero
    have hL : HasDerivAt L 1 (ℓ (C (γ' (Circle.exp u₀)))) := by
      have := (hh.to_localInverse one_ne_zero).hasDerivAt
      simp only [inv_one, hψ'] at this
      exact this
    have hev : ψ =ᶠ[𝓝 u₀] L ∘ fun u => ℓ (C (γ' (Circle.exp u))) := by
      filter_upwards [hψc.continuousAt.eventually (hh.eventually_left_inverse one_ne_zero)] with u hu
      simp only [hψ'] at hu
      exact hu.symm
    have hd : HasDerivAt ψ (ℓ w) u₀ := by
      refine ((hL.comp u₀ hk).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [one_mul]
    refine ⟨ℓ w, hd, hg.hasDerivAt.unique ?_⟩
    refine ((hf.hasDerivAt.scomp u₀ hd).congr_of_eventuallyEq ?_).congr_deriv
      (Complex.real_smul)
    exact Eventually.of_forall fun u => congrArg C (hψ' u).symm
  choose R hR hRv using key
  have hR0 : ∀ u, R u ≠ 0 := fun u h0 => hcurve hγ' (Circle.exp u) (by rw [hRv u, h0]; simp)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (m := 0) convex_univ
      (fun u _ => (hR u).hasDerivWithinAt) (fun u _ => hR0 u) with h | h
  · refine ⟨-1, by simp, fun s => ?_⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective s
    exact ⟨_, R u, (hψ' u).symm, sign_neg (h u trivial), hRv u⟩
  · refine ⟨1, by simp, fun s => ?_⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective s
    exact ⟨_, R u, (hψ' u).symm, sign_pos (h u trivial), hRv u⟩

/-- **Transversality depends on the points of a circle alone.** -/
theorem crossingSign_ne_zero_of_range_eq {γ γ' δ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hr : range γ' = range γ)
    (h : ∀ t u, γ t = δ u → crossingSign γ δ t u ≠ 0) {s u : Circle} (hsu : γ' s = δ u) :
    crossingSign γ' δ s u ≠ 0 := by
  obtain ⟨ε, hε, hv⟩ := exists_sign_velocity hγ hγ' hr
  obtain ⟨t, r, hst, hr', hv⟩ := hv s
  have := h t u (hst.symm.trans hsu)
  simp only [crossingSign] at this ⊢
  rw [hv, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, sign_mul, hr']
  revert this hε
  generalize SignType.sign (conj (velocity γ t) * velocity δ u).im = σ
  cases ε <;> cases σ <;> decide

omit [RiemannSurface S] in
/-- The two sides of a curve at a point, at a multiple of the velocity. -/
theorem eventually_sides_smul {P : S → ℤ} {p : S} {v : ℂ} {r : ℝ} (hr : r ≠ 0) {k : ℤ}
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0,
      P ((chartAt ℂ p).symm (chartAt ℂ p p + x * (Complex.I * v))) -
        P ((chartAt ℂ p).symm (chartAt ℂ p p - x * (Complex.I * v))) = k) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,
      P ((chartAt ℂ p).symm (chartAt ℂ p p + x * (Complex.I * (r * v)))) -
        P ((chartAt ℂ p).symm (chartAt ℂ p p - x * (Complex.I * (r * v)))) =
          (SignType.sign r : ℤ) * k := by
  have ht : Tendsto (fun x : ℝ => x * |r|) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_mul_const |r|).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hx (abs_pos.2 hr)
  filter_upwards [ht.eventually h] with x hx
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rw [abs_of_neg hneg] at hx
    push_cast at hx
    have e : (x : ℂ) * (Complex.I * (r * v)) = -((x : ℂ) * -(r : ℂ) * (Complex.I * v)) := by ring
    rw [sign_neg hneg, e, ← sub_eq_add_neg, sub_neg_eq_add, SignType.coe_neg_one, neg_one_mul]
    omega
  · rw [abs_of_pos hpos] at hx
    push_cast at hx
    have e : (x : ℂ) * (Complex.I * (r * v)) = (x : ℂ) * (r : ℂ) * (Complex.I * v) := by ring
    rw [sign_pos hpos, e, SignType.coe_one, one_mul]
    exact hx

/-- **The jump across a circle**, on another one with the same points. -/
theorem exists_hasCircleJump_of_range_eq {P : S → ℤ} {others : Set S} {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hr : range γ' = range γ) {k : ℤ}
    (h : HasCircleJump P others γ k) : ∃ k', HasCircleJump P others γ' k' := by
  obtain ⟨ε, hε, hv⟩ := exists_sign_velocity hγ hγ' hr
  refine ⟨ε * k, fun s hs => ?_⟩
  obtain ⟨t, r, hst, hr', hvs⟩ := hv s
  rw [hst] at hs
  have hr0 : r ≠ 0 := fun h0 => hε (by rw [← hr', h0, sign_zero])
  rw [hst, hvs, ← hr']
  exact eventually_sides_smul hr0 (h t hs)

end FloerTheory.MirrorDegree

end
