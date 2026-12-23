/-
The non-integral surface of a link with an arc: a small torus around the component where the arc
starts.
-/
import Canon.Lemmas.InstantonFloer.ArcLinkLocus
import Canon.Lemmas.InstantonFloer.CollarSurface
import Canon.Lemmas.InstantonFloer.TorusSlice
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The non-integral condition for a link with an arc

If the link of a link with an arc has a tubular neighbourhood, then a thin torus around the
component on which the arc starts misses the link and crosses the arc once, because the arc
leaves that component transversely and ends on another one.

## Main results

* `Knot.Tube.exists_lift_near_core`: a curve that starts on the core of a tube has smooth tube
  coordinates near its start, and their disc coordinate starts with non-zero velocity unless the
  curve is tangent to the core.
* `SingularInstanton.ArcLink.exists_collar`: the thin torus around the component, with its
  collar.
* `SingularInstanton.ArcLink.isLinkCurve_of_tube`: such a link with its arc satisfies the
  non-integral condition.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **Tube coordinates of a curve near the core.**  A smooth curve that passes at the parameter
`0` through the core of a tube, not tangent to it, has smooth tube coordinates nearby, and the
disc coordinate has non-zero velocity at `0`. -/
theorem exists_lift_near_core [IsManifold (𝓡 3) ∞ M] (N : Tube L) {a : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ a) {i : Fin n} {s : ℝ} (he : a 0 = L i s)
    (hne : ∀ r : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a 0 (1 : ℝ) ≠
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) s (1 : ℝ)) :
    ∃ W : Set ℝ, IsOpen W ∧ (0 : ℝ) ∈ W ∧ ∃ γ : ℝ → ℝ × ℂ, ContDiffOn ℝ ∞ γ W ∧ γ 0 = (s, 0) ∧
      (∀ u ∈ W, a u = N i (γ u)) ∧ deriv (fun u => (γ u).2) 0 ≠ 0 := by
  set x := L i s with hx
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x with hc
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (N i) := by
    have h := N.contMDiff i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hTinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (N i) (s, 0)) := by
    have h := N.mfderiv_injective i (s, 0)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  set U := N i ⁻¹' c.source with hUdef
  have hU : IsOpen U := c.open_source.preimage hT.continuous
  have hsU : ((s, 0) : ℝ × ℂ) ∈ U := by
    show N i (s, 0) ∈ c.source
    rw [N.core]
    exact mem_chart_source _ x
  set g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => c (N i p) with hgdef
  have hg : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chart (I := 𝓡 3) (x := x)).comp hT.contMDiffOn fun _ hp => hp)
  have hgd : Injective (fderiv ℝ g (s, 0)) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (N i) (s, 0) :=
      (hT.mdifferentiable (by simp)) _
    rw [h1.mfderiv] at hTinj
    simp only [writtenInExtChartAt, extChartAt, Function.comp_def, N.core] at hTinj
    simp only [mfld_simps, fderivWithin_univ] at hTinj
    exact hTinj
  obtain ⟨q, hq, Λ, Θ, V, hV, hsV, hVU, hΘ, -, hΘg⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) hU hsU hg hgd
  have hq0 : Subsingleton q := by
    have h1 := Λ.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod] at h1
    simp [Complex.finrank_real_complex] at h1
    subst h1
    infer_instance
  set γ : ℝ → ℝ × ℂ := fun u => (Λ.symm (Θ (c (a u)))).1 with hγdef
  set A := (a ⁻¹' c.source) ∩ (fun u => c (a u)) ⁻¹' Θ.source with hAdef
  have hcs : IsOpen (a ⁻¹' c.source) := c.open_source.preimage ha.continuous
  have hA : IsOpen A :=
    (Manifold.contDiffOn_chartAt_comp ha x).continuousOn.isOpen_inter_preimage hcs Θ.open_source
  have hγA : ContDiffOn ℝ ∞ γ A :=
    (contDiff_fst.comp Λ.symm.contDiff).comp_contDiffOn
      (hΘ.comp ((Manifold.contDiffOn_chartAt_comp ha x).mono inter_subset_left) fun _ hu => hu.2)
  set W := A ∩ γ ⁻¹' V with hWdef
  have hW : IsOpen W := hγA.continuousOn.isOpen_inter_preimage hA hV
  have ha0 : c (a 0) = g (s, 0) := by simp [hgdef, he, N.core, hx]
  have hγ0 : γ 0 = (s, 0) := by
    simp [hγdef, ha0, (hΘg _ hsV).2]
  have h0W : (0 : ℝ) ∈ W := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show a 0 ∈ c.source
      rw [he]
      exact mem_chart_source _ x
    · show c (a 0) ∈ Θ.source
      rw [ha0]
      exact (hΘg _ hsV).1
    · show γ 0 ∈ V
      rwa [hγ0]
  have hlift : ∀ u ∈ W, a u = N i (γ u) := by
    rintro u ⟨⟨hu1, hu2⟩, hu3⟩
    obtain ⟨h1, h2⟩ := hΘg _ hu3
    have h3 : Θ (g (γ u)) = Θ (c (a u)) := by
      rw [h2]
      have hz : Λ.symm (Θ (c (a u))) = (γ u, 0) := Prod.ext rfl (Subsingleton.elim _ _)
      rw [← hz, Λ.apply_symm_apply]
    exact c.injOn hu1 (hVU hu3) (Θ.injOn h1 hu2 h3).symm
  refine ⟨W, hW, h0W, γ, hγA.mono inter_subset_left, hγ0, hlift, ?_⟩
  intro hw
  have hγd : HasDerivAt γ (deriv γ 0) 0 :=
    (((hγA.mono inter_subset_left).contDiffAt (hW.mem_nhds h0W)).differentiableAt
      (by simp)).hasDerivAt
  have hd2 : (deriv γ 0).2 = 0 := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hγd
    exact h.deriv.symm.trans hw
  have hgd' : HasFDerivAt g (fderiv ℝ g (s, 0)) (s, 0) :=
    ((hg.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasFDerivAt
  have hca : HasDerivAt (fun u => c (a u)) (fderiv ℝ g (s, 0) (deriv γ 0)) 0 := by
    have hgd₀ : HasFDerivAt g (fderiv ℝ g (s, 0)) (γ 0) := by
      rw [hγ0]
      exact hgd'
    refine (hgd₀.comp_hasDerivAt 0 hγd).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds h0W] with u hu
    simp [hgdef, hlift u hu]
  have hcL : HasDerivAt (fun r => c (L i r)) (fderiv ℝ g (s, 0) ((1 : ℝ), (0 : ℂ))) s := by
    have hp : HasDerivAt (fun r : ℝ => ((r, 0) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ))
    refine (hgd'.comp_hasDerivAt s hp).congr_of_eventuallyEq ?_
    filter_upwards with r
    simp [hgdef, N.core]
  refine hne (deriv γ 0).1 ?_
  have e1 := Manifold.mfderiv_curve_eq_deriv_chartAt he ((ha.mdifferentiable (by simp)) 0)
  have e2 := Manifold.mfderiv_curve_eq_deriv_chartAt hx.symm
    (((L.contMDiff i).mdifferentiable (by simp)) s)
  refine e1.trans (hca.deriv.trans ?_)
  refine Eq.trans ?_ (congrArg (fun w => (deriv γ 0).1 • w) (e2.trans hcL.deriv)).symm
  refine (congrArg (fderiv ℝ g (s, 0)) (Prod.ext ?_ ?_)).trans
    ((fderiv ℝ g (s, 0)).map_smul (deriv γ 0).1 ((1 : ℝ), (0 : ℂ)))
  · simp
  · simpa using hd2

/-- A curve in the plane that starts at the origin with non-zero velocity moves away from it for
a short time. -/
theorem exists_strictMonoOn_norm {W : Set ℝ} (hW : IsOpen W) (h0 : (0 : ℝ) ∈ W) {w : ℝ → ℂ}
    (hw : ContDiffOn ℝ ∞ w W) (hw0 : w 0 = 0) (hd : deriv w 0 ≠ 0) :
    ∃ δ > (0 : ℝ), Icc 0 δ ⊆ W ∧ StrictMonoOn (fun u => ‖w u‖) (Icc 0 δ) := by
  set a := deriv w 0 with ha
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 hd
  have hcont : ContinuousAt (deriv w) 0 :=
    (hw.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hW.eventually_mem h0).and (Metric.tendsto_nhds.1 hcont (‖a‖ / 4) (by positivity)))
  have hmem : ∀ u ∈ Icc (0 : ℝ) (δ / 2), u ∈ W ∧ ‖deriv w u - a‖ ≤ ‖a‖ / 4 := fun u hu => by
    obtain ⟨h1, h2⟩ := hball (y := u) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2])
    exact ⟨h1, by rw [← dist_eq_norm]; exact h2.le⟩
  have hderiv : ∀ u ∈ Icc (0 : ℝ) (δ / 2), HasDerivAt w (deriv w u) u := fun u hu =>
    ((hw.contDiffAt (hW.mem_nhds (hmem u hu).1)).differentiableAt (by simp)).hasDerivAt
  refine ⟨δ / 2, half_pos hδ, fun u hu => (hmem u hu).1, ?_⟩
  -- the curve stays close to the line `u ↦ u • a`
  have hclose : ∀ u ∈ Icc (0 : ℝ) (δ / 2), ‖w u - u • a‖ ≤ ‖a‖ / 4 * u := fun u hu => by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => w v - v • a)
      (f' := fun v => deriv w v - a) (a := 0) (b := δ / 2) (C := ‖a‖ / 4)
      (fun v hv => ((hderiv v hv).sub (((hasDerivAt_id v).smul_const a).congr_deriv
        (one_smul ℝ a))).hasDerivWithinAt)
      (fun v hv => (hmem v (Ico_subset_Icc_self hv)).2) u hu
    simpa [hw0] using h
  have hsq : StrictMonoOn (fun u => ‖w u‖ ^ 2) (Icc 0 (δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) ?_ ?_
    · exact ((hw.continuousOn.mono fun u hu => (hmem u hu).1).norm.pow 2)
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      rw [(hderiv u hu').norm_sq.deriv]
      have h1 := hclose u hu'
      have h2 := (hmem u hu').2
      have e : ⟪w u, deriv w u⟫ = u * ‖a‖ ^ 2 + u * ⟪a, deriv w u - a⟫ +
          ⟪w u - u • a, a⟫ + ⟪w u - u • a, deriv w u - a⟫ := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
        rw [real_inner_self_eq_norm_sq]
        ring
      have b1 := neg_le_of_abs_le (abs_real_inner_le_norm a (deriv w u - a))
      have b2 := neg_le_of_abs_le (abs_real_inner_le_norm (w u - u • a) a)
      have b3 := neg_le_of_abs_le
        (abs_real_inner_le_norm (w u - u • a) (deriv w u - a))
      have c1 : ‖w u - u • a‖ * ‖a‖ ≤ ‖a‖ / 4 * u * ‖a‖ :=
        mul_le_mul_of_nonneg_right h1 hapos.le
      have c2 : ‖w u - u • a‖ * ‖deriv w u - a‖ ≤ ‖a‖ / 4 * u * (‖a‖ / 4) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by nlinarith [hu.1])
      have c3 : u * (‖a‖ * ‖deriv w u - a‖) ≤ u * (‖a‖ * (‖a‖ / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hapos.le) hu.1.le
      nlinarith [mul_le_mul_of_nonneg_left b1 hu.1.le, mul_pos hu.1 (pow_pos hapos 2)]
  intro u hu v hv huv
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hsq hu hv huv)

/-- A tube of a link, read on `S¹ × ℂ` at one component, is an open embedding. -/
theorem isOpenEmbedding_apply_arg_component (N : Tube L) (i : Fin n) :
    IsOpenEmbedding fun p : Circle × ℂ => N i (Complex.arg (p.1 : ℂ), p.2) := by
  have hc : Continuous fun p : Circle × ℂ => N i (Complex.arg (p.1 : ℂ), p.2) := by
    simpa using N.continuous_apply_int_mul_arg i 1
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc ?_ fun S hS => ?_
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    obtain ⟨-, h2, m, hm⟩ := N.injective h
    refine Prod.ext ?_ h2
    show z = z'
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · have e : (fun p : Circle × ℂ => N i (Complex.arg (p.1 : ℂ), p.2)) '' S =
        N i '' (Prod.map Circle.exp id ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨⟨z, w⟩, hp, rfl⟩
        refine ⟨(Complex.arg (z : ℂ), w), ?_, rfl⟩
        show (Circle.exp (Complex.arg (z : ℂ)), w) ∈ S
        rwa [Circle.exp_arg]
      · rintro ⟨⟨t, w⟩, hp, rfl⟩
        exact ⟨(Circle.exp t, w), hp, N.apply_arg_exp i t w⟩
    rw [e]
    exact N.isOpenMap i _ (hS.preimage (Circle.exp.continuous.prodMap continuous_id))

end Knot.Tube

namespace SingularInstanton

namespace ArcLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- **A thin torus around the first component.**  If the link has a tube, then a collar over the
torus misses the link and meets the arc in one of its lines. -/
theorem exists_collar (Γ : ArcLink M n) (N : Knot.Tube Γ.link) :
    ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ c ⁻¹' Γ.link.carrier = ∅ ∧
      c ⁻¹' (Γ.arc '' Icc 0 1) = ({((1 : Circle), (1 : Circle))} : Set (Circle × Circle)) ×ˢ univ := by
  have := Γ.link.isManifold
  have := Γ.link.t2Space
  obtain ⟨i, j, s, t, hij, e0, e1, ht0, -⟩ := Γ.exists_ends
  obtain ⟨W, hW, h0W, γ, hγ, hγ0, hlift, hvel⟩ :=
    N.exists_lift_near_core Γ.contMDiff_arc e0 ht0
  have hγw : ContDiffOn ℝ ∞ (fun u => (γ u).2) W := contDiff_snd.comp_contDiffOn hγ
  obtain ⟨δ₀, hδ₀, hδW, hmono⟩ :=
    Knot.Tube.exists_strictMonoOn_norm hW h0W hγw (by simp [hγ0]) hvel
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hsub : Icc (0 : ℝ) δ ⊆ Icc 0 δ₀ := Icc_subset_Icc_right (min_le_left _ _)
  have hsubI : Icc (0 : ℝ) δ ⊆ Icc 0 1 := Icc_subset_Icc_right (min_le_right _ _)
  set P : Circle × ℂ → M := fun p => N i (Complex.arg (p.1 : ℂ), p.2) with hPdef
  have hP : IsOpenEmbedding P := N.isOpenEmbedding_apply_arg_component i
  -- the rest of the arc stays away from the core
  set Far := P ⁻¹' (Γ.arc '' Icc δ 1) with hFar
  have hFarC : IsClosed Far :=
    ((isCompact_Icc.image Γ.contMDiff_arc.continuous).isClosed).preimage hP.continuous
  have hcore : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ Farᶜ := by
    rintro ⟨z, w⟩ ⟨-, rfl⟩ ⟨u, hu, he⟩
    have he' : Γ.arc u = Γ.link i (Complex.arg (z : ℂ)) := he.trans (N.core _ _)
    rcases hu.2.eq_or_lt with rfl | hlt
    · exact hij (Γ.link.injective (e1.symm.trans he')).1.symm
    · exact Γ.arc_ne_link u ⟨lt_of_lt_of_le hδ hu.1, hlt⟩ i _ he'
  obtain ⟨O, O', -, hO', hOu, hO'0, hOO⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hFarC.isOpen_compl hcore
  obtain ⟨R₁, hR₁, hball⟩ := Metric.isOpen_iff.1 hO' 0 (hO'0 rfl)
  set m : ℝ → ℝ := fun u => ‖(γ u).2‖ with hmdef
  have hmcont : ContinuousOn m (Icc 0 δ) :=
    (hγw.continuousOn.mono (hsub.trans hδW)).norm
  have hminj : InjOn m (Icc 0 δ) := (hmono.mono hsub).injOn
  have hm0 : m 0 = 0 := by simp [hmdef, hγ0]
  have hmδ : 0 < m δ := hm0 ▸ hmono ⟨le_rfl, hδ₀.le⟩ (hsub ⟨hδ.le, le_rfl⟩) hδ
  set R := min R₁ (m δ) with hRdef
  have hR : 0 < R := lt_min hR₁ hmδ
  obtain ⟨ρ, hρ, hρR⟩ := InstantonFloer.exists_isOpenEmbedding_interval hR
  -- the parameter of the point of the arc at distance `r` from the core
  set mI : Icc (0 : ℝ) δ → ℝ := (Icc (0 : ℝ) δ).domRestrict m with hmIdef
  have hmI : IsClosedEmbedding mI :=
    (continuousOn_iff_continuous_domRestrict.1 hmcont).isClosedEmbedding
      fun u v h => Subtype.ext (hminj u.2 v.2 h)
  have hmem : ∀ u, (ρ u : ℝ) ∈ range mI := fun u => by
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hδ.le hmcont
      (show (ρ u : ℝ) ∈ Icc (m 0) (m δ) from
        ⟨by rw [hm0]; exact (ρ u).2.out.le, ((hρR u).trans_le (min_le_right _ _)).le⟩)
    exact ⟨⟨v, hv⟩, hv'⟩
  set σ : ℝ → Icc (0 : ℝ) δ :=
    fun u => hmI.isEmbedding.toHomeomorph.symm ⟨(ρ u : ℝ), hmem u⟩ with hσdef
  have hσ : Continuous σ :=
    hmI.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp hρ.continuous).subtype_mk hmem)
  have hσm : ∀ u, m (σ u) = ρ u := fun u =>
    congrArg Subtype.val (hmI.isEmbedding.toHomeomorph.apply_symm_apply ⟨(ρ u : ℝ), hmem u⟩)
  have hγσ : Continuous fun u => γ (σ u) :=
    (hγ.continuousOn.mono (hsub.trans hδW)).comp_continuous (continuous_subtype_val.comp hσ)
      fun u => (σ u).2
  -- its angle and the direction of its disc coordinate
  set Z : ℝ → Circle := fun u => Circle.exp (γ (σ u)).1 with hZdef
  have hZ : Continuous Z := Circle.exp.continuous.comp (continuous_fst.comp hγσ)
  have hnorm : ∀ u, ‖(γ (σ u)).2‖ = (ρ u : ℝ) := hσm
  have hρpos : ∀ u, (0 : ℝ) < ρ u := fun u => (ρ u).2
  have hunit : ∀ u, ‖(γ (σ u)).2 / ((ρ u : ℝ) : ℂ)‖ = 1 := fun u => by
    rw [norm_div, hnorm, Complex.norm_real, Real.norm_of_nonneg (hρpos u).le,
      div_self (hρpos u).ne']
  set D : ℝ → Circle := fun u =>
    ⟨(γ (σ u)).2 / ((ρ u : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 (hunit u)⟩ with hDdef
  have hD : Continuous D :=
    ((continuous_snd.comp hγσ).div
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp hρ.continuous))
      fun u => Complex.ofReal_ne_zero.2 (hρpos u).ne').subtype_mk _
  have hDmul : ∀ u, ((ρ u : ℝ) : ℂ) * (D u : ℂ) = (γ (σ u)).2 := fun u =>
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hρpos u).ne')
  set H : (Circle × Circle) × ℝ → Circle × ℂ := fun p =>
    (p.1.1 * Z p.2, ((ρ p.2 : ℝ) : ℂ) * ((p.1.2 * D p.2 : Circle) : ℂ)) with hHdef
  have hHnorm : ∀ p, ‖(H p).2‖ = (ρ p.2 : ℝ) := fun p => by
    rw [hHdef]
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hρpos p.2).le]
  refine ⟨P ∘ H, hP.comp (InstantonFloer.isOpenEmbedding_polarCollar hρ hZ hD), ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨k, r, hr⟩ := by simpa [Knot.Link.carrier] using hp
    rw [← N.core k r] at hr
    have h0 : (H p).2 = 0 := ((N.injective hr).2.1).symm
    have := hHnorm p
    rw [h0, norm_zero] at this
    exact (hρpos p.2).ne this
  · ext ⟨⟨a, b⟩, u⟩
    simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true, Function.comp_apply]
    constructor
    · rintro ⟨v, hv, he⟩
      have hvδ : v ≤ δ := by
        by_contra hlt
        have hb : (H ((a, b), u)).2 ∈ O' := hball (by
          rw [mem_ball_zero_iff, hHnorm]
          exact (hρR u).trans_le (min_le_left _ _))
        exact hOO (mk_mem_prod (hOu (mem_univ _)) hb)
          ⟨v, ⟨(not_le.1 hlt).le, hv.2⟩, he⟩
      have hvI : v ∈ Icc (0 : ℝ) δ := ⟨hv.1, hvδ⟩
      have he' : N i (γ v) = P (H ((a, b), u)) := (hlift v (hδW (hsub hvI))).symm.trans he
      obtain ⟨-, hw, k, hk⟩ := N.injective (s := (γ v).1) (w := (γ v).2) he'
      have hmv : m v = (ρ u : ℝ) := by
        show ‖(γ v).2‖ = _
        rw [hw, hHnorm]
      have hvσ : v = (σ u : ℝ) := hminj hvI (σ u).2 (hmv.trans (hσm u).symm)
      have hb : b * D u = D u := by
        apply Circle.ext
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hρpos u).ne')
        rw [hDmul, ← hvσ, hw]
      have ha : a * Z u = Z u := by
        rw [← Circle.exp_arg (a * Z u)]
        show _ = Circle.exp (γ (σ u)).1
        rw [← hvσ]
        refine Circle.exp_eq_exp.2 ⟨-k, ?_⟩
        have hk' : (γ v).1 - Complex.arg ((a * Z u : Circle) : ℂ) = k * (2 * Real.pi) := hk
        push_cast at hk' ⊢
        linarith
      exact Prod.ext (mul_eq_right.1 ha) (mul_eq_right.1 hb)
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      refine ⟨σ u, hsubI (σ u).2, ?_⟩
      rw [hlift _ (hδW (hsub (σ u).2))]
      simp only [hPdef, hHdef, one_mul, hDmul]
      exact (N.apply_arg_exp i _ _).symm

/-- **The non-integral condition.**  A link with an arc whose link has a tubular neighbourhood
satisfies the non-integral condition: a thin torus around one component misses the link and
crosses the arc once. -/
theorem isLinkCurve_of_tube (Γ : ArcLink M n) (N : Knot.Tube Γ.link) :
    InstantonFloer.IsLinkCurve Γ.link.carrier (Γ.arc '' Icc 0 1) := by
  obtain ⟨c, hc, hK, hC⟩ := Γ.exists_collar N
  set φ := InstantonFloer.torusHomeo with hφ
  set c' := c ∘ (φ.prodCongr (Homeomorph.refl ℝ)) with hc'
  obtain ⟨S, hS⟩ := InstantonFloer.exists_isTransverseSurface_of_collar
    (c := c') (hc.comp (φ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
    InstantonFloer.TorusSlice.exists_isOpenEmbedding_plane
    InstantonFloer.nonempty_rOrientation_torus
  obtain ⟨G₀, hG₀, hcard₀⟩ := hS Γ.link.carrier ∅ (by
    rw [hc', preimage_comp, hK]
    simp)
  obtain ⟨G, hG, hcard⟩ := hS (Γ.arc '' Icc 0 1) {φ.symm ((1 : Circle), (1 : Circle))} (by
    rw [hc', preimage_comp, hC]
    ext ⟨τ, u⟩
    simp [φ.eq_symm_apply])
  refine ⟨Γ.isLinkLocus_arc, S, ∅, ?_, Or.inr ⟨rfl, G, hG, ?_⟩⟩
  · rwa [Finset.card_eq_zero.1 (hcard₀.trans Finset.card_empty)] at hG₀
  · rw [hcard, Finset.card_singleton]
    exact odd_one

end ArcLink

end SingularInstanton
