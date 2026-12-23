/-
The edge term of Stokes' formula as integrals along the components of the edge.
-/
import Canon.Lemmas.Knot.GordonLitherland.TwistedStokes
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The edge term of Stokes' formula

The edge of a surface is a link.  Along a component the normal `n` for which `T × w` points along
`n`, `T` the velocity and `w` an inward vector, orients the parameters of every half-plane chart;
so the edge term of Stokes' formula is the sum of the integrals of `Ω (L t) (n t) (L' t)` over a
period of the components.

## Main results

* `Knot.sum_setIntegral_axis_eq`: the edge term.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter MeasureTheory

noncomputable section

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ι : Type*} [Fintype ι]

/-- The first parameter along a component of the edge in a half-plane chart. -/
theorem hasDerivAt_coord_edge (c : EdgeParam F L.carrier) (hLF : ∀ j t, L j t ∈ F) {j : Fin n}
    {t : ℝ} (ht : L j t ∈ c.chart.source) :
    ∃ a : ℝ, a ≠ 0 ∧ c.coord (L j t) = ((c.coord (L j t)).1, 0) ∧
      c.coord (L j t) ∈ c.dom ∧ HasDerivAt (fun s => (c.coord (L j s)).1) a t ∧
      deriv (L j) t = a • fderiv ℝ c.param (c.coord (L j t)) (1, 0) := by
  have hflat : ∀ s, L j s ∈ c.chart.source → (c.coord (L j s)).2 = 0 := fun s hs => by
    obtain ⟨h1, -, h3⟩ := c.coord_mem_dom hs (hLF j s)
    exact (c.param_mem_edge_iff h1).1 (by rw [h3]; exact mem_iUnion.2 ⟨j, s, rfl⟩)
  obtain ⟨hd, -, hp⟩ := c.coord_mem_dom ht (hLF j t)
  have hcd : DifferentiableAt ℝ c.coord (L j t) :=
    (c.contDiffOn_coord.differentiableOn (by simp)).differentiableAt
      (c.chart.open_source.mem_nhds ht)
  have hLd : HasDerivAt (L j) (deriv (L j) t) t :=
    ((L.contDiff j).differentiable (by simp) t).hasDerivAt
  set u := fderiv ℝ c.coord (L j t) (deriv (L j) t) with hu
  have h1 : HasDerivAt (fun s => c.coord (L j s)) u t :=
    hcd.hasFDerivAt.comp_hasDerivAt t hLd
  have hev : ∀ᶠ s in 𝓝 t, L j s ∈ c.chart.source :=
    (L.contDiff j).continuous.continuousAt.preimage_mem_nhds (c.chart.open_source.mem_nhds ht)
  have hsnd : HasDerivAt (fun s => (c.coord (L j s)).2) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => hflat s hs)
  have hsnd' : HasDerivAt (fun s => (c.coord (L j s)).2) u.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have hu2 : u = (u.1, 0) := Prod.ext rfl (hsnd'.unique hsnd)
  have h2' : HasDerivAt (fun s => c.param (c.coord (L j s)))
      (fderiv ℝ c.param (c.coord (L j t)) u) t :=
    HasFDerivAt.comp_hasDerivAt (l := c.param) t (c.hasFDerivAt_param hd) h1
  have h2 : HasDerivAt (L j) (fderiv ℝ c.param (c.coord (L j t)) u) t :=
    h2'.congr_of_eventuallyEq (hev.mono fun s hs => (c.coord_mem_dom hs (hLF j s)).2.2.symm)
  have h3 : deriv (L j) t = u.1 • fderiv ℝ c.param (c.coord (L j t)) (1, 0) := by
    rw [← map_smul, hLd.unique h2, hu2]
    simp
  refine ⟨u.1, fun h => L.deriv_ne_zero j t (by rw [h3, h, zero_smul]),
    Prod.ext rfl (hflat t ht), hd,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1, h3⟩

/-- The edge term of Stokes' formula is the sum of the integrals of the form along the components
of the edge, with the normals that the inward directions single out. -/
theorem sum_setIntegral_axis_eq {W : Set (EuclideanSpace ℝ (Fin 3))} {c : ι → EdgeParam F
    L.carrier} {ρ : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        ℝ} {ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hLF : ∀ j t, L j t ∈ F)
    (hFW : F ⊆ W) (hΩ : ContDiffOn ℝ ∞ Ω W)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
      tsupport (ρ i) ⊆ (c i).chart.source ∩ W)
    (hsum : ∀ x ∈ F, ∑ i, ρ i x = 1) (hνc : ∀ j, Continuous (ν j))
    (hν : ∀ j t, ‖ν j t‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (L j t), ⟪ν j t, w⟫_ℝ = 0)
    (hsign : ∀ j t, ∀ w ∈ posTangentConeAt F (L j t), (∀ a : ℝ, w ≠ a • deriv (L j) t) →
      0 < ⟪ν j t, cross (deriv (L j) t) w⟫_ℝ) :
    ∑ i, ∫ p in (c i).axis, ρ i ((c i).param (p, 0)) * (c i).pullForm Ω (p, 0) (1, 0) =
      ∑ j, ∫ t in (0 : ℝ)..2 * Real.pi, Ω (L j t) (ν j t) (deriv (L j) t) := by
  set f : Fin n → ℝ → ℝ := fun j t => Ω (L j t) (ν j t) (deriv (L j) t) with hf
  have hfc : ∀ j, Continuous (f j) := fun j =>
    ((hΩ.continuousOn.comp_continuous (L.contDiff j).continuous
      fun t => hFW (hLF j t)).clm_apply (hνc j)).clm_apply
      ((contDiff_infty_iff_deriv.1 (L.contDiff j)).2.continuous)
  -- parameters in a period that the chart sees
  set T : ι → Fin n → Set ℝ := fun i j =>
    Ico 0 (2 * Real.pi) ∩ L j ⁻¹' (c i).chart.source with hT
  have hTm : ∀ i j, MeasurableSet (T i j) := fun i j =>
    measurableSet_Ico.inter
      ((c i).chart.open_source.preimage (L.contDiff j).continuous).measurableSet
  set π₁ : ι → Fin n → ℝ → ℝ := fun i j t => ((c i).coord (L j t)).1 with hπ
  have hpt : ∀ i j, ∀ t ∈ T i j, (c i).param (π₁ i j t, 0) = L j t ∧
      (π₁ i j t, (0 : ℝ)) ∈ (c i).dom := fun i j t ht => by
    obtain ⟨a, -, h0, hd, -, -⟩ := hasDerivAt_coord_edge (c i) hLF ht.2
    refine ⟨?_, by rwa [← h0]⟩
    show (c i).param (((c i).coord (L j t)).1, 0) = L j t
    rw [← h0]
    exact ((c i).coord_mem_dom ht.2 (hLF j t)).2.2
  have hinj : ∀ i j k, ∀ s ∈ T i j, ∀ t ∈ T i k, π₁ i j s = π₁ i k t → j = k ∧ s = t := by
    intro i j k s hs t ht h
    have he : L j s = L k t := by rw [← (hpt i j s hs).1, ← (hpt i k t ht).1, h]
    obtain ⟨hjk, m, hm⟩ := L.injective he
    refine ⟨hjk, ?_⟩
    have hpi := Real.two_pi_pos
    have h1 : ((m : ℝ)) < 1 := by
      refine lt_of_mul_lt_mul_right ?_ hpi.le
      rw [← hm]
      linarith [hs.1.2, ht.1.1]
    have h2 : -1 < (m : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hpi.le
      rw [← hm]
      linarith [hs.1.1, ht.1.2]
    have h3 : m = 0 := by
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    rw [h3] at hm
    simpa [sub_eq_zero] using hm
  have hcover : ∀ i, (c i).axis = ⋃ j, π₁ i j '' T i j := fun i => by
    refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun j => ?_)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 (((c i).param_mem_edge_iff hp).2 rfl)
      set t' := toIcoMod Real.two_pi_pos 0 t with ht'
      have hmem : t' ∈ Ico (0 : ℝ) (2 * Real.pi) := by
        simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t
      have he : L j t' = (c i).param (p, 0) := by
        rw [← ht, ht', toIcoMod, zsmul_eq_mul]
        exact (L.periodic j).sub_int_mul_eq (toIcoDiv Real.two_pi_pos 0 t)
      refine mem_iUnion.2 ⟨j, t', ⟨hmem, ?_⟩, ?_⟩
      · show L j t' ∈ (c i).chart.source
        rw [he]
        exact (c i).param_mem_source hp
      · show ((c i).coord (L j t')).1 = p
        rw [he, (c i).coord_param hp]
    · rintro _ ⟨t, ht, rfl⟩
      exact (hpt i j t ht).2
  -- the integrand on the axis is integrable
  have hint : ∀ i, IntegrableOn
      (fun p => ρ i ((c i).param (p, 0)) * (c i).pullForm Ω (p, 0) (1, 0)) (c i).axis := by
    intro i
    obtain ⟨hK, hKdom, hKmem⟩ := (c i).isCompact_preimage (hρ i).2.1
      ((hρ i).2.2.trans inter_subset_left)
    have hcont : Continuous fun p : ℝ => ((p, (0 : ℝ)) : (ℝ × ℝ)) := by fun_prop
    have hclosed : Topology.IsClosedEmbedding fun p : ℝ => ((p, (0 : ℝ)) : (ℝ × ℝ)) :=
      (isometry_iff_dist_eq.2 fun a b => by simp [Prod.dist_eq]).isClosedEmbedding
    have hK' := hclosed.isCompact_preimage hK
    have hOsub : ∀ p ∈ (c i).axis, ((p, (0 : ℝ)) : (ℝ × ℝ)) ∈ (c i).dom ∩ (c i).param ⁻¹' W :=
      fun p hp => ⟨hp, hFW ((c i).param_mem hp le_rfl)⟩
    have hg : ContinuousOn
        (fun p => ρ i ((c i).param (p, 0)) * (c i).pullForm Ω (p, 0) (1, 0)) (c i).axis :=
      (((hρ i).1.continuous.comp_continuousOn ((c i).contDiffOn_param.continuousOn.mono
        inter_subset_left)).mul ((c i).contDiffOn_pullForm hΩ (1, 0)).continuousOn).comp
          hcont.continuousOn hOsub
    refine ((hg.mono fun p hp => hKdom hp).integrableOn_compact
      hK').of_forall_sdiff_eq_zero (((c i).isOpen_dom.preimage hcont).measurableSet) fun p hp => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hp.2 (hKmem _ hp.1 h), zero_mul]
  have hpiece : ∀ i j, ∫ p in π₁ i j '' T i j,
      ρ i ((c i).param (p, 0)) * (c i).pullForm Ω (p, 0) (1, 0) =
        ∫ t in Ico 0 (2 * Real.pi), ρ i (L j t) * f j t := by
    intro i j
    have hder : ∀ t ∈ T i j, HasDerivAt (π₁ i j) (deriv (π₁ i j) t) t := fun t ht => by
      obtain ⟨a, -, -, -, ha, -⟩ := hasDerivAt_coord_edge (c i) hLF ht.2
      exact ha.differentiableAt.hasDerivAt
    rw [integral_image_eq_integral_abs_deriv_smul (hTm i j)
      (fun t ht => (hder t ht).hasDerivWithinAt) (fun s hs t ht h => (hinj i j j s hs t ht h).2),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico inter_subset_left
        (f := fun t => ρ i (L j t) * f j t) (s := T i j) fun t ht => by
          rw [image_eq_zero_of_notMem_tsupport fun h => ht.2 ⟨ht.1, ((hρ i).2.2 h).1⟩,
            zero_mul]]
    refine setIntegral_congr_fun (hTm i j) fun t ht => ?_
    obtain ⟨a, ha0, h0, hd, ha, hT'⟩ := hasDerivAt_coord_edge (c i) hLF ht.2
    obtain ⟨hp, hdom⟩ := hpt i j t ht
    rw [h0] at hT'
    rw [(ha.deriv : deriv (π₁ i j) t = a)]
    set q : (ℝ × ℝ) := (π₁ i j t, 0) with hq
    set e₁ := fderiv ℝ (c i).param q (1, 0) with he₁
    set e₂ := fderiv ℝ (c i).param q (0, 1) with he₂
    have hT'' : deriv (L j) t = a • e₁ := hT'
    have horth : ∀ ξ, ⟪ν j t, fderiv ℝ (c i).param q ξ⟫_ℝ = 0 := fun ξ => by
      refine (hν j t).2 _ ?_
      rw [← hp, (c i).mem_tangentConeAt_iff hdom le_rfl]
      exact mem_range_self ξ
    have hνN := (c i).eq_smul_normal hdom horth
    set s := ⟪ν j t, (c i).normal q⟫_ℝ with hs
    have hs1 : |s| = 1 := by
      have := (hν j t).1
      rw [hνN, norm_smul, (c i).norm_normal hdom, mul_one] at this
      exact this
    have hin : e₂ ∈ posTangentConeAt F (L j t) := by
      rw [← hp, (c i).mem_posTangentConeAt_iff hdom rfl]
      exact ⟨(0, 1), zero_le_one, rfl⟩
    have hnt : ∀ b : ℝ, e₂ ≠ b • deriv (L j) t := fun b hb => by
      rw [hT'', smul_smul, he₂, he₁, ← map_smul] at hb
      simpa using (c i).fderiv_param_injective hdom hb
    have hpos := hsign j t e₂ hin hnt
    have hcross : cross (a • e₁) e₂ = a • (c i).rawNormal q := by
      rw [EdgeParam.rawNormal, ← he₁, ← he₂]
      ext k
      fin_cases k <;> simp [cross] <;> ring
    rw [hT'', hcross, hνN, inner_smul_right, inner_smul_left, EdgeParam.normal, inner_smul_left,
      real_inner_self_eq_norm_sq] at hpos
    simp only [RCLike.conj_to_real] at hpos
    have hn : 0 < ‖(c i).rawNormal q‖⁻¹ * ‖(c i).rawNormal q‖ ^ 2 := by
      have := norm_pos_iff.2 ((c i).rawNormal_ne_zero hdom)
      positivity
    have hsa : 0 < s * a := by
      by_contra h
      nlinarith [not_lt.1 h, hn]
    have habs : |a| = s * a := by
      rcases (abs_eq zero_le_one).1 hs1 with h | h <;> rw [h] at hsa ⊢
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    show |a| • (ρ i ((c i).param q) * (c i).pullForm Ω q (1, 0)) = ρ i (L j t) * f j t
    rw [hp, hf, habs]
    simp only [EdgeParam.pullForm, hT'', hνN, map_smul, smul_apply, smul_eq_mul, ← he₁, hp]
    ring
  calc ∑ i, ∫ p in (c i).axis, ρ i ((c i).param (p, 0)) * (c i).pullForm Ω (p, 0) (1, 0)
      = ∑ i, ∑ j, ∫ t in Ico 0 (2 * Real.pi), ρ i (L j t) * f j t := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcover i, integral_iUnion_fintype (fun j => ?_) (fun j k hjk => ?_) fun j => ?_]
        · exact Finset.sum_congr rfl fun j _ => hpiece i j
        · refine (hTm i j).image_of_continuousOn_injOn ?_
            fun s hs t ht h => (hinj i j j s hs t ht h).2
          exact (continuous_fst.comp_continuousOn ((c i).contDiffOn_coord.continuousOn.comp
            (L.contDiff j).continuous.continuousOn fun t ht => ht.2))
        · exact disjoint_left.2 fun p ⟨s, hs, hsp⟩ ⟨t, ht, htp⟩ =>
            hjk (hinj i j k s hs t ht (hsp.trans htp.symm)).1
        · exact (hint i).mono_set 
            (by rw [hcover i]; exact subset_iUnion (fun j => π₁ i j '' T i j) j)
    _ = ∑ j, ∫ t in Ico 0 (2 * Real.pi), f j t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi : ∀ i, IntegrableOn (fun t => ρ i (L j t) * f j t) (Ico 0 (2 * Real.pi)) :=
          fun i => ((((hρ i).1.continuous.comp (L.contDiff j).continuous).mul
            (hfc j)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
        rw [← integral_finsetSum _ fun i _ => hi i]
        exact setIntegral_congr_fun measurableSet_Ico fun t _ => by
          simp [← Finset.sum_mul, hsum _ (hLF j t)]
    _ = ∑ j, ∫ t in (0 : ℝ)..2 * Real.pi, f j t := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ico_eq_integral_Ioc]

end Knot
