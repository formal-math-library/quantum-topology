/-
A thin torus around the component of a link where an arc starts.
-/
import Canon.Lemmas.InstantonFloer.ArcLinkTube
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Coordinates near a thin torus

A thin torus around the component of a link where an arc starts misses the link and meets the arc in
one point.  Near the torus there are coordinates, periodic in the last two of them, in which the arc
is the first axis and the lines in the last direction are short meridians of the link.

## Main result

* `SingularInstanton.ArcLink.exists_torusCoordinates`
-/

open Function Metric Set
open scoped ContDiff Manifold RealInnerProductSpace Real Topology

noncomputable section

namespace SingularInstanton.ArcLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A thin tube around the component where the arc starts misses the rest of the arc. -/
private theorem exists_forall_notMem (Γ : ArcLink M n) (N : Knot.Tube Γ.link) {i j : Fin n}
    (hij : i ≠ j) {t δ : ℝ} (h1 : Γ.arc 1 = Γ.link j t) (hδ : 0 < δ) :
    ∃ R > 0, ∀ θ w, ‖w‖ < R → N i (θ, w) ∉ Γ.arc '' Icc δ 1 := by
  have := Γ.link.t2Space
  have hc : IsClosed (N i ⁻¹' (Γ.arc '' Icc δ 1)) :=
    ((isCompact_Icc.image Γ.contMDiff_arc.continuous).isClosed).preimage (N.continuous i)
  obtain ⟨O, O', -, hO', hO, h0, hOO⟩ := generalized_tube_lemma (isCompact_Icc (a := -π) (b := π))
    (isCompact_singleton (x := (0 : ℂ))) hc.isOpen_compl (by
      rintro ⟨θ, w⟩ ⟨-, rfl⟩ ⟨u, hu, he⟩
      rw [N.core] at he
      rcases hu.2.eq_or_lt with rfl | hlt
      · exact hij (Γ.link.injective (h1.symm.trans he)).1.symm
      · exact Γ.arc_ne_link u ⟨hδ.trans_le hu.1, hlt⟩ i _ he)
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO' 0 (h0 rfl)
  refine ⟨R, hR, fun θ w hw => ?_⟩
  rw [← N.apply_arg_exp]
  exact hOO (mk_mem_prod (hO ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
    (hRO (mem_ball_zero_iff.2 hw)))

/-- **Coordinates near a thin torus.**  They have the period `2` in the last two variables, and the
lines in the last direction are meridians of radius less than `ρ`. -/
theorem exists_torusCoordinates (Γ : ArcLink M n) (N : Knot.Tube Γ.link) : ∃ i, ∀ ρ > 0,
    ∃ F : EuclideanSpace ℝ (Fin 3) → M, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ F
        (ball 0 2) ∧ IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ F 0 ∧
      (∀ v, F (v + EuclideanSpace.single 1 2) = F v ∧ F (v + EuclideanSpace.single 2 2) = F v) ∧
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2, F v ∉ Γ.link.carrier ∧
        (F v ∈ Γ.arc '' Icc 0 1 ↔ v 1 = 0 ∧ v 2 = 0)) ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2, ∃ θ w, w ≠ 0 ∧ ‖w‖ < ρ ∧ ∀ s : ℝ,
        F (v + s • EuclideanSpace.single 2 2) =
          N i (θ, w * Complex.exp ((2 * π * s : ℝ) * Complex.I)) := by
  have := Γ.link.isManifold
  have := Γ.link.t2Space
  obtain ⟨i, j, s, t, hij, e0, e1, ht0, -⟩ := Γ.exists_ends
  refine ⟨i, fun ρ hρ => ?_⟩
  obtain ⟨W, hW, h0W, γ, hγ, hγ0, hlift, hvel⟩ :=
    N.exists_lift_near_core Γ.contMDiff_arc e0 ht0
  have hγw : ContDiffOn ℝ ∞ (fun u => (γ u).2) W := contDiff_snd.comp_contDiffOn hγ
  obtain ⟨δ₀, hδ₀, hδW, hmono⟩ :=
    Knot.Tube.exists_strictMonoOn_norm hW h0W hγw (by simp [hγ0]) hvel
  obtain ⟨R, hR, hfar⟩ := exists_forall_notMem Γ N hij e1 (lt_min hδ₀ one_pos)
  -- near its start the arc stays in the tubes of the radii `R` and `ρ`
  obtain ⟨δ, hδ, hδR⟩ : ∃ δ ∈ Ioc 0 (min δ₀ 1), ∀ u ∈ Icc 0 δ, ‖(γ u).2‖ < min R ρ := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
      (((hγw.continuousOn.continuousAt (hW.mem_nhds h0W)).norm).eventually_lt_const
        (show ‖(γ 0).2‖ < min R ρ by simpa [hγ0] using ⟨hR, hρ⟩))
    refine ⟨min (δ / 2) (min δ₀ 1), ⟨by positivity, min_le_right _ _⟩, fun u hu => h ?_⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hu.1]
    linarith [hu.2.trans (min_le_left _ _)]
  have hsub : Icc 0 δ ⊆ W := (Icc_subset_Icc_right (hδ.2.trans (min_le_left _ _))).trans hδW
  have hmono' : StrictMonoOn (fun u => ‖(γ u).2‖) (Icc 0 δ) :=
    hmono.mono (Icc_subset_Icc_right (hδ.2.trans (min_le_left _ _)))
  have hpos : ∀ u ∈ Ioo 0 δ, 0 < ‖(γ u).2‖ := fun u hu => by
    simpa [hγ0] using hmono' ⟨le_rfl, hδ.1.le⟩ (Ioo_subset_Icc_self hu) hu.1
  have hγd : ∀ u ∈ Icc 0 δ, HasDerivAt γ (deriv γ u) u := fun u hu =>
    ((hγ.contDiffAt (hW.mem_nhds (hsub hu))).differentiableAt (by simp)).hasDerivAt
  have hwd : ∀ u ∈ Icc 0 δ, HasDerivAt (fun u => (γ u).2) (deriv γ u).2 u := fun u hu =>
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u (hγd u hu)
  -- a torus which is transverse to the arc
  obtain ⟨u₀, hu₀, hd0⟩ := exists_hasDerivAt_eq_slope (fun u => ‖(γ u).2‖ ^ 2) _ hδ.1
    ((hγw.continuousOn.mono hsub).norm.pow 2) fun u hu => (hwd u (Ioo_subset_Icc_self hu)).norm_sq
  have hd0 : ⟪(γ u₀).2, (deriv γ u₀).2⟫ ≠ 0 := fun h0 => by
    have h1 := hmono' ⟨le_rfl, hδ.1.le⟩ ⟨hδ.1.le, le_rfl⟩ hδ.1
    simp only [hγ0, norm_zero] at h1
    rw [h0, mul_zero, hγ0, eq_comm, div_eq_zero_iff] at hd0
    simp [hδ.1.ne', norm_pos_iff.1 h1] at hd0
  obtain ⟨ε, hε, hεu⟩ : ∃ ε > 0, ∀ a, |a| < 2 → u₀ + ε * a ∈ Ioo 0 δ := by
    refine ⟨min u₀ (δ - u₀) / 2, half_pos (lt_min hu₀.1 (sub_pos.2 hu₀.2)), fun a ha => ?_⟩
    have h0 := lt_min hu₀.1 (sub_pos.2 hu₀.2)
    have h1 := min_le_left u₀ (δ - u₀)
    have h2 := min_le_right u₀ (δ - u₀)
    obtain ⟨h3, h4⟩ := abs_lt.1 ha
    constructor <;> nlinarith
  let E (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ := ((γ (u₀ + ε * v 0)).1 + π * v 1,
    (γ (u₀ + ε * v 0)).2 * Complex.exp ((π * v 2 : ℝ) * Complex.I))
  have hball : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2, ∀ k, |v k| < 2 := fun v hv k =>
    (PiLp.norm_apply_le v k).trans_lt (mem_ball_zero_iff.1 hv)
  have hE : ContDiffOn ℝ ∞ E (ball 0 2) := by
    have h1 : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => γ (u₀ + ε * v 0)) (ball 0 2) :=
      hγ.comp (by fun_prop) fun v hv => hsub (Ioo_subset_Icc_self (hεu _ (hball v hv 0)))
    have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => π * v 2 := by fun_prop
    exact ((contDiff_fst.comp_contDiffOn h1).add (by fun_prop)).prodMk
      ((contDiff_snd.comp_contDiffOn h1).mul
        ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const).cexp.contDiffOn)
  have hnorm : ∀ v, ‖(E v).2‖ = ‖(γ (u₀ + ε * v 0)).2‖ := fun v => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint {a : ℝ} {k : ℤ} (ha : |a| < 2) (hk : a = 2 * k) : a = 0 := by
    have h1 : |(k : ℝ)| < 1 := by
      rw [hk, abs_mul, abs_of_pos two_pos] at ha
      linarith
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hk, Int.cast_zero, mul_zero]
  refine ⟨N i ∘ E, (N.contMDiff_self i).comp_contMDiffOn hE.contMDiffOn, ?_, fun v => ⟨?_, ?_⟩,
    fun v hv => ⟨fun hL => ?_, fun ⟨u, hu, he⟩ => ?_, fun hv' => ?_⟩, fun v hv =>
      ⟨(E v).1, (E v).2, norm_pos_iff.1 (hnorm v ▸ hpos _ (hεu _ (hball v hv 0))),
        (hnorm v).trans_lt ((hδR _ (Ioo_subset_Icc_self (hεu _ (hball v hv 0)))).trans_le
          (min_le_right _ _)), fun s => ?_⟩⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 2 := mem_ball_self two_pos
    have hd := ((hE.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    have key (h : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ E 0 h =
        ((ε * h 0) * (deriv γ u₀).1 + π * h 1,
          (ε * h 0 : ℝ) * (deriv γ u₀).2 + (γ u₀).2 * ((π * h 2 : ℝ) * Complex.I)) := by
      have h1 := hd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).smul_const h) (by simp)
      rw [one_smul] at h1
      have h2 : HasDerivAt (fun t => γ (u₀ + ε * (t * h 0))) ((ε * h 0) • deriv γ u₀) 0 := by
        refine (hγd u₀ (Ioo_subset_Icc_self hu₀)).scomp_of_eq 0 ?_ (by simp)
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_mul ε).const_add u₀
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((π * (t * h 2) : ℝ) * Complex.I))
          ((π * h 2 : ℝ) * Complex.I) 0 := by
        have h4 := (((hasDerivAt_id (0 : ℝ)).mul_const (h 2)).const_mul π).ofReal_comp.mul_const
          Complex.I |>.cexp
        simpa using h4
      have h5 := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 h2).add
        (((hasDerivAt_id (0 : ℝ)).mul_const (h 1)).const_mul π)
      have h6 := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 h2).mul h3
      have h7 := h1.unique (h5.prodMk h6)
      simpa using h7
    have hinj : Injective (fderiv ℝ E 0) := by
      refine (injective_iff_map_eq_zero _).2 fun h h0 => ?_
      rw [key, Prod.mk_eq_zero] at h0
      have hre := congrArg Complex.re h0.2
      have him := congrArg Complex.im h0.2
      simp at hre him
      have h1 : ε * h 0 * ⟪(γ u₀).2, (deriv γ u₀).2⟫ = 0 := by
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        linear_combination (γ u₀).2.re * hre + (γ u₀).2.im * him
      have h2 := (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hd0)).resolve_left hε.ne'
      have h3 : (γ u₀).2 ≠ 0 := norm_pos_iff.1 (hpos _ hu₀)
      simp [h2, h3] at h0
      ext k
      fin_cases k
      exacts [h2, h0.1, h0.2]
    refine IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      ?_ hd ⟨hinj, ?_⟩) (N.isLocalDiffeomorphAt_self i (E 0))
    · filter_upwards [isOpen_ball.mem_nhds h0] with v hv
        using hE.contDiffAt (isOpen_ball.mem_nhds hv)
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ E 0).toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj
  · have h1 : (γ (u₀ + ε * v 0)).1 + π * (v 1 + 2) =
        (γ (u₀ + ε * v 0)).1 + π * v 1 + 2 * π := by ring
    simp [E, h1, N.periodic]
  · have h1 : Complex.exp (π * (v 2 + 2) * Complex.I) = Complex.exp (π * v 2 * Complex.I) := by
      rw [show π * (v 2 + 2) * Complex.I = π * v 2 * Complex.I + 2 * π * Complex.I by ring,
        Complex.exp_periodic]
    simp [E, h1]
  · obtain ⟨k, r, hr⟩ := by simpa [Knot.Link.carrier] using hL
    rw [← N.core k r] at hr
    have h0 : (E v).2 = 0 := ((N.injective hr).2.1).symm
    have h1 := hpos _ (hεu _ (hball v hv 0))
    rw [← hnorm, h0, norm_zero] at h1
    exact h1.false
  · have hv0 := hεu _ (hball v hv 0)
    have hu' : u ≤ min δ₀ 1 := le_of_not_gt fun h => hfar (E v).1 (E v).2
      ((hnorm v).trans_lt ((hδR _ (Ioo_subset_Icc_self hv0)).trans_le (min_le_left _ _)))
        ⟨u, ⟨h.le, hu.2⟩, he⟩
    have hu₁ : u ∈ Icc 0 δ₀ := ⟨hu.1, hu'.trans (min_le_left _ _)⟩
    obtain ⟨-, h2, k, hk⟩ := N.injective ((hlift u (hδW hu₁)).symm.trans he)
    obtain rfl : u = u₀ + ε * v 0 := hmono.injOn hu₁
      ⟨hv0.1.le, hv0.2.le.trans (hδ.2.trans (min_le_left _ _))⟩
      ((congrArg norm h2).trans (hnorm v))
    have h3 := hpos _ hv0
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (mul_left_cancel₀ (norm_pos_iff.1 h3)
      (h2.symm.trans (mul_one _).symm))
    have h4 : π * v 2 = m * (2 * π) := by simpa using congrArg Complex.im hm
    have h5 : -(π * v 1) = k * (2 * π) := by simpa using hk
    exact ⟨hint (k := -k) (hball v hv 1) (mul_left_cancel₀ Real.pi_ne_zero (by
        push_cast
        linarith)),
      hint (k := m) (hball v hv 2) (mul_left_cancel₀ Real.pi_ne_zero (by linarith))⟩
  · refine ⟨u₀ + ε * v 0, ?_, ?_⟩
    · have h1 := hεu _ (hball v hv 0)
      exact ⟨h1.1.le, h1.2.le.trans (hδ.2.trans (min_le_right _ _))⟩
    · rw [hlift _ (hsub (Ioo_subset_Icc_self (hεu _ (hball v hv 0))))]
      simp [E, hv'.1, hv'.2]
  · have h1 (k : Fin 3) : (v + s • EuclideanSpace.single 2 2 : EuclideanSpace ℝ (Fin 3)) k =
        v k + if k = 2 then s * 2 else 0 := by simp
    simp only [Function.comp_apply, E, h1]
    simp [mul_add, Complex.exp_add, mul_left_comm, mul_comm]

end SingularInstanton.ArcLink
