/-
Closed curves in three-manifolds are the closed sets that are covered by smooth arcs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LocalCurves

/-!
# Closed curves and smooth arcs

A closed set in a closed three-manifold that is covered by smoothly embedded arcs, open in it, is a
finite union of disjoint smooth circles, and conversely.  So a closed curve can be put together from
arcs, and whether it is transverse to a surface is read from the arcs.

## Main results

* `FurtherProofs.InstantonKnot.isTransverseCurve_of_forall_exists_arc`
* `FurtherProofs.InstantonKnot.exists_arc_of_isTransverseCurve`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff
open InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- Euclidean space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {θ : Y → ℂ} {w : Set Y} {γ γ' : ℝ → Y} {t t' : ℝ}

/-- The velocity of a curve. -/
private def velocity (γ : ℝ → Y) (t : ℝ) : Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)

/-- A map that is constant on a curve kills its velocity. -/
private theorem mfderiv_velocity_eq_zero {f : Y → ℝ × ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (h : ∀ᶠ r in 𝓝 t, f (γ r) = 0) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f (γ t) : Space →L[ℝ] ℝ × ℝ) (velocity γ t) = 0 := by
  have h1 : f ∘ γ =ᶠ[𝓝 t] fun _ => 0 := h
  exact DFunLike.congr_fun
    ((mfderiv_comp t hf hγ).symm.trans (h1.mfderiv_eq.trans mfderiv_const)) (1 : ℝ)

/-- Two curves in a smooth curve have proportional velocities where they meet. -/
theorem IsLocalCurve.exists_smul_eq (hw : IsLocalCurve w)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ' t')
    (hγw : ∀ᶠ r in 𝓝 t, γ r ∈ w) (hγw' : ∀ᶠ r in 𝓝 t', γ' r ∈ w) (ht : γ' t' = γ t)
    (h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0) :
    ∃ a : ℝ, a • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' t' (1 : ℝ) := by
  obtain ⟨f, hf, hs, hfw⟩ := hw _ hγw.self_of_nhds
  have hf := hf.mdifferentiableAt (by simp)
  let D : Space →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f (γ t)
  have h1 : D (velocity γ t) = 0 := mfderiv_velocity_eq_zero hf hγ
    ((hγw.and (hγ.continuousAt.eventually hfw)).mono fun r hr => hr.2.1 hr.1)
  have h2 : D (velocity γ' t') = 0 := by
    rw [← ht] at hf hfw
    have := mfderiv_velocity_eq_zero hf hγ'
      ((hγw'.and (hγ'.continuousAt.eventually hfw)).mono fun r hr => hr.2.1 hr.1)
    rwa [ht] at this
  have h3 : finrank ℝ (LinearMap.ker (D : Space →ₗ[ℝ] ℝ × ℝ)) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (D : Space →ₗ[ℝ] ℝ × ℝ)
    rw [show LinearMap.range (D : Space →ₗ[ℝ] ℝ × ℝ) = ⊤ from LinearMap.range_eq_top.2 hs,
      finrank_top] at h
    simp at h
    omega
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨velocity γ t, h1⟩ :
    LinearMap.ker (D : Space →ₗ[ℝ] ℝ × ℝ)) fun h => h0 (congrArg Subtype.val h)).1 h3
      ⟨velocity γ' t', h2⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- The angular form is linear. -/
theorem angularForm_smul {x : Y} (v : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    Manifold.angularForm (𝓡 3) θ x (fun _ => a • v) =
      a * Manifold.angularForm (𝓡 3) θ x (fun _ => v) := by
  let D : Space →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x
  have h (u : Space) : Manifold.angularForm (𝓡 3) θ x (fun _ => u) =
    (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ x) * D u).im := rfl
  rw [h, h, map_smul, mul_smul_comm, Complex.smul_im, smul_eq_mul]
  ring

/-- The velocity of a curve that is run through in another way. -/
private theorem velocity_comp {τ : ℝ → ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ (τ t))
    (hτ : DifferentiableAt ℝ τ t) : velocity (γ ∘ τ) t = deriv τ t • velocity γ (τ t) := by
  let D : ℝ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (τ t)
  refine (DFunLike.congr_fun (mfderiv_comp t hγ hτ.mdifferentiableAt) (1 : ℝ)).trans ?_
  rw [mfderiv_eq_fderiv]
  show D (fderiv ℝ τ t 1) = deriv τ t • D 1
  rw [fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]

variable [IsManifold (𝓡 3) ∞ Y]

/-- An embedded arc is a smooth curve. -/
theorem isLocalCurve_range (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (he : IsEmbedding γ)
    (h0 : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0) : IsLocalCurve (range γ) := by
  rintro _ ⟨t, rfl⟩
  have hi : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t) := by
    let A : ℝ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t
    refine (injective_iff_map_eq_zero A).2 fun a ha => ?_
    rw [show a = a • (1 : ℝ) by simp, map_smul] at ha
    exact (smul_eq_zero.1 ha).resolve_right (h0 t)
  have h : Manifold.IsImmersionAtOfComplement (ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t :=
    Manifold.isImmersionAtOfComplement_of_injective_mfderiv (by simp) _ (by simp) univ_mem
      hγ.contMDiffOn hi
  have hφ {u} (hu : u ∈ h.domChart.source) : h.codChart (γ u) = h.equiv (h.domChart u, 0) := by
    have h1 : h.codChart (γ (h.domChart.symm (h.domChart u))) = h.equiv (h.domChart u, 0) :=
      h.writtenInCharts (by simpa using h.domChart.map_source hu)
    rwa [h.domChart.left_inv hu] at h1
  have hz := h.mem_domChart_source
  have hψ := h.codChart.open_source.mem_nhds h.mem_codChart_source
  have hd : h.codChart.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mdifferentiableOn
        (by simp)⟩
  -- the last two coordinates
  let A : Space →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp h.equiv.symm.toContinuousLinearMap
  refine ⟨A ∘ h.codChart, A.contMDiff.contMDiffAt.comp _
    ((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt hψ), ?_, ?_⟩
  · rw [mfderiv_comp _ A.mdifferentiableAt (hd.mdifferentiableAt h.mem_codChart_source),
      A.mfderiv_eq]
    exact (Prod.snd_surjective.comp h.equiv.symm.surjective).comp
      (hd.mfderiv_surjective h.mem_codChart_source)
  · obtain ⟨W, hW, hWφ⟩ := he.isOpen_iff.1 h.domChart.open_source
    have h2 : ∀ᶠ y in 𝓝 (γ t), (h.equiv.symm (h.codChart y)).1 ∈ h.domChart.target := by
      refine ContinuousAt.eventually_mem (f := fun y => (h.equiv.symm (h.codChart y)).1)
        (continuous_fst.continuousAt.comp (h.equiv.symm.continuous.continuousAt.comp
          (h.codChart.continuousAt h.mem_codChart_source))) (h.domChart.open_target.mem_nhds ?_)
      rw [hφ hz, h.equiv.symm_apply_apply]
      exact h.domChart.map_source hz
    filter_upwards [h2, hψ, hW.mem_nhds (hWφ.ge hz)] with y h2 h3 h4
    constructor
    · rintro ⟨u, rfl⟩
      show (h.equiv.symm (h.codChart (γ u))).2 = 0
      rw [hφ (hWφ.le h4), h.equiv.symm_apply_apply]
    · intro hy
      have hs := h.domChart.map_target h2
      have h5 : h.codChart (γ (h.domChart.symm (h.equiv.symm (h.codChart y)).1)) =
          h.codChart y := by
        rw [hφ hs, h.domChart.right_inv h2, h.equiv.eq_symm_apply.symm]
        exact Prod.ext rfl (Eq.symm hy)
      exact ⟨_, h.codChart.injOn (h.source_subset_preimage_source hs) h3 h5⟩

variable [T2Space Y] [CompactSpace Y]

/-- **A closed set that is covered by smooth arcs, open in it, is a closed curve.**  It is
transverse to a surface if the arcs are. -/
theorem isTransverseCurve_of_forall_exists_arc (hw : IsClosed w)
    (h : ∀ y ∈ w, ∃ c : ℝ → Y, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ IsEmbedding c ∧ y ∈ range c ∧
      range c ⊆ w ∧ range c ∈ 𝓝[w] y ∧ ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) ≠ 0 ∧
        (θ (c t) = 1 → Manifold.angularForm (𝓡 3) θ (c t)
          (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) ≠ 0)) :
    IsTransverseCurve (𝓡 3) θ w := by
  have hl : IsLocalCurve w := fun y hy => by
    obtain ⟨c, hc, he, hyc, hcw, hn, h0⟩ := h y hy
    obtain ⟨f, hf, hs, hfc⟩ := isLocalCurve_range hc he (fun t => (h0 t).1) y hyc
    refine ⟨f, hf, hs, ?_⟩
    filter_upwards [hfc, mem_nhdsWithin_iff_eventually.1 hn] with z h1 h2
    exact ⟨fun hz => h1.1 (h2 hz), fun hz => hcw (h1.2 hz)⟩
  obtain ⟨n, c, hc⟩ := hl.exists_isCircles hw.isCompact
  refine ⟨n, c, hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion, fun k t =>
    ⟨hc.mfderiv_ne_zero k t, fun hk h1 => ?_⟩⟩
  have hcw (r : ℝ) : c k (Circle.exp r) ∈ w := hc.eq_iUnion ▸ mem_iUnion.2 ⟨k, _, rfl⟩
  obtain ⟨σ, hσ, -, ⟨s, hs⟩, hσw, -, h0⟩ := h _ (hcw t)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a • velocity (fun r => c k (Circle.exp r)) t = velocity σ s :=
    hl.exists_smul_eq (((c k).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t)
      (hσ.mdifferentiable (by simp) s) (.of_forall hcw) (.of_forall fun r => hσw ⟨r, rfl⟩) hs
      (hc.mfderiv_ne_zero k t)
  refine (h0 s).2 (hs ▸ hk) ?_
  have h2 : Manifold.angularForm (𝓡 3) θ (σ s) (fun _ => velocity σ s) = 0 := by
    rw [← ha, angularForm_smul, hs]
    exact mul_eq_zero_of_right a h1
  exact h2

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- **A closed curve is covered by smooth arcs that are open in it**, transverse to a surface if the
curve is. -/
theorem exists_arc_of_isTransverseCurve (hw : IsTransverseCurve (𝓡 3) θ w) {y : Y} (hy : y ∈ w) :
    ∃ c : ℝ → Y, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ IsEmbedding c ∧ c 0 = y ∧
      range c ⊆ w ∧ range c ∈ 𝓝[w] y ∧ ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) ≠ 0 ∧
        (θ (c t) = 1 → Manifold.angularForm (𝓡 3) θ (c t)
          (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) ≠ 0) := by
  obtain ⟨n, c, he, hd, rfl, h0⟩ := hw
  obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨t₀, rfl⟩ : ∃ t, Circle.exp t = z := ⟨Complex.arg z, Circle.exp_arg z⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun r => c k (Circle.exp r) :=
    (c k).contMDiff.comp contMDiff_circleExp
  -- an arc of the circle
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, τ = fun r => t₀ + squeeze 1 r := ⟨_, rfl⟩
  have hτd (r : ℝ) : HasDerivAt τ (2 * 1 / Real.pi * (1 / (1 + r ^ 2))) r :=
    hτ ▸ ((Real.hasDerivAt_arctan r).const_mul _).const_add t₀
  have hτs : ContDiff ℝ ∞ τ :=
    hτ ▸ contDiff_const.add (isLocalDiffeomorph_squeeze one_pos).contMDiff.contDiff
  have hτe : IsOpenEmbedding fun r => Circle.exp (τ r) := by
    rw [hτ]
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective (isLocalHomeomorph_circleExp.comp
      ((Homeomorph.addLeft t₀).isLocalHomeomorph.comp
        (isLocalDiffeomorph_squeeze one_pos).isLocalHomeomorph)) fun r r' h => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 := squeeze_mem one_pos r
    have h2 := squeeze_mem one_pos r'
    have h3 : m = 0 := by
      by_contra h3
      have h4 : (1 : ℝ) ≤ |(m : ℝ)| := mod_cast Int.one_le_abs h3
      have h5 : |(m : ℝ)| * (2 * Real.pi) < 2 := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← sub_eq_iff_eq_add'.2 hm, abs_lt]
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      nlinarith [Real.two_le_pi]
    exact (strictMono_squeeze one_pos).injective (by simpa [h3] using hm)
  have hv (r : ℝ) := velocity_comp (hγ.mdifferentiable (by simp) (τ r)) (hτd r).differentiableAt
  have h1 (r : ℝ) : deriv τ r ≠ 0 := by
    rw [(hτd r).deriv]
    positivity
  refine ⟨(fun r => c k (Circle.exp r)) ∘ τ, hγ.comp hτs.contMDiff, (he k).comp hτe.isEmbedding,
    by simp [hτ], ?_, ?_, fun r => ⟨?_, fun hr => ?_⟩⟩
  · rintro _ ⟨r, rfl⟩
    exact mem_iUnion.2 ⟨k, _, rfl⟩
  · obtain ⟨W, hW, hWe⟩ := (he k).isOpen_iff.1 hτe.isOpen_range
    have h2 : ∀ᶠ y in 𝓝 (c k (Circle.exp t₀)), ∀ l, l ≠ k → y ∉ range (c l) := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : l = k
      · exact .of_forall fun y hy => (hy hl).elim
      · exact mem_of_superset ((isCompact_range
          (c l).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds fun hy =>
            disjoint_left.1 (hd hl) hy ⟨_, rfl⟩) fun y hy _ => hy
    have h3 : c k (Circle.exp t₀) ∈ W := hWe.ge ⟨0, by simp [hτ]⟩
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [h2, hW.mem_nhds h3] with y h4 h5 h6
    obtain ⟨l, u, rfl⟩ := mem_iUnion.1 h6
    obtain rfl : l = k := by_contra fun hl => h4 l hl ⟨u, rfl⟩
    obtain ⟨r, rfl⟩ := hWe.le h5
    exact ⟨r, rfl⟩
  · show velocity _ r ≠ 0
    rw [hv]
    exact smul_ne_zero (h1 r) (h0 k _).1
  · show Manifold.angularForm (𝓡 3) θ _ (fun _ => velocity _ r) ≠ 0
    rw [hv, angularForm_smul]
    exact mul_ne_zero (h1 r) ((h0 k _).2 hr)

end FurtherProofs.InstantonKnot
