/-
Loops at a point of a page are laid into the page near the point.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.FlowTime
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Stars are made flat

Loops at a point of a page leave it along the rays of a surface that is transverse to the flow which
turns the pages.  The flow for a variable time, which is the height of the surface near the point,
lays the ends of the loops into the page.

## Main results

* `FurtherProofs.ContactClass.exists_flattening`: the time that a surface needs to reach the page.
* `FurtherProofs.ContactClass.exists_isotopy_flat_star`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {v : (x : M) → TangentSpace (𝓡 3) x} {H : ℝ → M → M}
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
  (hH0 : ∀ x, H 0 x = x) (hHc : ∀ x, IsMIntegralCurve (fun t => H t x) v)
  (hHadd : ∀ s t x, H (s + t) x = H s (H t x)) {χ : ℂ → M}
  (hχ : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ z)
  (hχ' : ∀ (z : ℂ) (c : ℝ), (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 z) =
    c • (show EuclideanSpace ℝ (Fin 3) from v (χ 0)) → z = 0 ∧ c = 0)

include hH hH0 hHc hχ hχ'

/-- A surface that is transverse to a flow gives coordinates with the time of the flow. -/
theorem isLocalDiffeomorphAt_flow_surface :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun p : ℂ × ℝ => H p.2 (χ p.1)) (0, 0) := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · exact (continuous_fst.tendsto ((0 : ℂ), (0 : ℝ))).eventually hχ |>.mono fun p hp =>
      hH.contMDiffAt.comp p (contDiff_snd.contMDiff.contMDiffAt.prodMk
        (hp.comp p contDiff_fst.contMDiff.contMDiffAt))
  · have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => H p.1 p.2) (0, χ 0) :=
      hH.contMDiffAt.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) χ 0 := hχ.self_of_nhds.mdifferentiableAt (by simp)
    have h3 := HasMFDerivAt.comp (f := fun p : ℂ × ℝ => (p.2, χ p.1))
      (g := fun p : ℝ × M => H p.1 p.2) ((0 : ℂ), (0 : ℝ)) h1.hasMFDerivAt
      ((hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
        (HasMFDerivAt.comp (f := Prod.fst) ((0 : ℂ), (0 : ℝ)) h2.hasMFDerivAt
          (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_fst (𝕜 := ℝ)))))
    let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p : ℂ × ℝ => H p.2 (χ p.1)) (0, 0)
    let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0
    let u : EuclideanSpace ℝ (Fin 3) := v (χ 0)
    have hD : ∀ z c, D (z, c) = c • u + A z := fun z c => by
      refine (DFunLike.congr_fun h3.mfderiv (z, c)).trans ((mfderiv_prod_eq_add_apply h1).trans ?_)
      have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s (χ 0)) 0 c = c • v (H 0 (χ 0)) :=
        DFunLike.congr_fun (hHc (χ 0) 0).mfderiv c
      have h5 : mfderiv (𝓡 3) (𝓡 3) (H 0) (χ 0) (A z) = A z := by
        rw [show H 0 = id from funext hH0, mfderiv_id]
        rfl
      rw [hH0] at h4
      exact congrArg₂ (· + ·) h4 h5
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun ⟨z, c⟩ hzc => ?_
      rw [hD, add_comm] at hzc
      have h4 := hχ' z (-c) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hzc)
      exact Prod.ext h4.1 (neg_eq_zero.1 h4.2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp)).1 hinj⟩

include hHadd

/-- **The time that a surface needs to reach a page.**  Near a point of a surface, which is
transverse to the flow `H`, the small time `-G` on the surface is extended to a function that has
small support and changes more slowly than the time. -/
theorem exists_flattening [CompactSpace M] [T2Space M]
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M))
    {G : ℂ → ℝ} (hG : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ G z) (hG0 : G 0 = 0) :
    ∃ N ∈ 𝓝 (0 : ℂ), ∀ W ∈ 𝓝 (χ 0), ∃ (f : M → ℝ) (c : ℂ → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (v x))| < 1) ∧ (∀ x ∉ W, f x = 0) ∧
      (∀ z, 0 ≤ c z ∧ c z ≤ 1) ∧ (∀ᶠ z in 𝓝 0, c z = 1) ∧ ∀ z ∈ N, f (χ z) = -(c z * G z) := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := isLocalDiffeomorphAt_flow_surface hH hH0 hHc hχ hχ'
  have hΦs : ∀ z τ, (z, τ) ∈ Φ.source → H τ (χ z) ∈ Φ.target ∧ Φ.invFun (H τ (χ z)) = (z, τ) :=
    fun z τ h => by
      rw [show H τ (χ z) = Φ (z, τ) from hΦ h]
      exact ⟨Φ.map_source h, Φ.left_inv h⟩
  have hΦt : ∀ x ∈ Φ.target, ∃ z τ, (z, τ) ∈ Φ.source ∧ H τ (χ z) = x := fun x hx =>
    ⟨(Φ.invFun x).1, (Φ.invFun x).2, Φ.map_target hx, (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)⟩
  have hw : Φ.target ∈ 𝓝 (χ 0) := Φ.open_target.mem_nhds (hH0 (χ 0) ▸ (hΦs 0 0 hΦ0).1)
  refine ⟨{z | (z, 0) ∈ Φ.source}, (Φ.open_source.preimage (by fun_prop)).mem_nhds hΦ0,
    fun W hW => ?_⟩
  obtain ⟨θ, -, hθ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (χ 0)).mem_iff.1
    (inter_mem hW hw)
  have hθv : Continuous fun x => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (v x)) :=
    continuous_iff_continuousAt.2 fun x => (Manifold.contMDiffAt_mfderiv_apply
      θ.contMDiff.contMDiffAt hv.contMDiffAt).continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hθv.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (χ 0) (mem_univ _))
  have hC1 : 0 < 1 / (C + 1) := by positivity
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hG.and
    (hG.self_of_nhds.continuousAt.abs.eventually_lt continuousAt_const
      (show |G 0| < 1 / (C + 1) by rwa [hG0, abs_zero])))
  let ρ : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hρ : tsupport ρ ⊆ Metric.ball 0 r := by
    rw [ρ.tsupport_eq]
    exact Metric.closedBall_subset_ball (show r / 2 < r by linarith)
  let g : ℂ → ℝ := fun z => ρ z * G z
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun z hz =>
    (ρ.contDiff.contDiffAt.mul (hr' z (hρ (tsupport_mul_subset_left hz))).1).contMDiffAt)
  have hg1 : ∀ z, |g z| < 1 / (C + 1) := fun z => by
    by_cases hz : z ∈ tsupport ρ
    · have h1 := (hr' z (hρ hz)).2
      rw [show g z = ρ z * G z from rfl, abs_mul, abs_of_nonneg ρ.nonneg]
      nlinarith [ρ.nonneg (x := z), ρ.le_one (x := z), abs_nonneg (G z)]
    · rw [show g z = ρ z * G z from rfl, image_eq_zero_of_notMem_tsupport hz, zero_mul, abs_zero]
      exact hC1
  let f : M → ℝ := fun x => -(θ x * g (Φ.invFun x).1)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
    refine ContMDiff.neg (contMDiff_of_tsupport fun x hx => θ.contMDiff.contMDiffAt.mul ?_)
    have h1 := Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds (hθ (tsupport_mul_subset_left hx)).2)
    exact (hg.comp contDiff_fst).contMDiff.contMDiffAt.comp x h1
  refine ⟨f, fun z => θ (χ z) * ρ z, hf, fun x => ?_, fun x hx => ?_, fun z => ?_, ?_,
    fun z hz => ?_⟩
  · have h1 : ∃ z, ∀ᶠ s in 𝓝 (0 : ℝ), f (H s x) = -(θ (H s x) * g z) := by
      by_cases hx : x ∈ Φ.target
      · obtain ⟨z, τ, hz, rfl⟩ := hΦt x hx
        refine ⟨z, ?_⟩
        have h2 : ContinuousAt (fun s : ℝ => (z, s + τ)) 0 := by fun_prop
        filter_upwards [h2.eventually_mem (Φ.open_source.mem_nhds (by rwa [zero_add]))] with s hs
        show -(θ (H s (H τ (χ z))) * g (Φ.invFun (H s (H τ (χ z)))).1) = _
        rw [← hHadd, (hΦs z (s + τ) hs).2]
      · refine ⟨0, ?_⟩
        have h2 : ContinuousAt (fun s : ℝ => H s x) 0 := (hHc x 0).continuousAt
        have h3 : (tsupport θ)ᶜ ∈ 𝓝 (H 0 x) := by
          rw [hH0]
          exact (isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθ h).2
        filter_upwards [h2.eventually_mem h3] with s hs
        show -(θ (H s x) * g _) = _
        rw [image_eq_zero_of_notMem_tsupport hs, zero_mul, zero_mul]
    obtain ⟨z, hz⟩ := h1
    have h2 : ∀ {F : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F → HasDerivAt (fun s => F (H s x))
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x (v x)) 0 := fun {F} hF => by
      have h3 : HasDerivAt (fun s => F (H s x))
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (H 0 x) (v (H 0 x))) 0 :=
        Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hF _).mdifferentiableAt (by simp)) (hHc x 0)
      rwa [hH0] at h3
    have h4 := (h2 hf).unique
      ((((h2 θ.contMDiff).mul_const (g z)).fun_neg).congr_of_eventuallyEq hz)
    rw [h4, abs_neg, abs_mul]
    have h5 := hC x (mem_univ x)
    rw [Real.norm_eq_abs] at h5
    calc _ ≤ C * (1 / (C + 1)) := mul_le_mul h5 (hg1 z).le (abs_nonneg _) hC0
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  · show -(θ x * g _) = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hθ h).1, zero_mul, neg_zero]
  · exact ⟨mul_nonneg θ.nonneg ρ.nonneg, mul_le_one₀ θ.le_one ρ.nonneg ρ.le_one⟩
  · filter_upwards [hχ.self_of_nhds.continuousAt.eventually θ.eventuallyEq_one,
      ρ.eventuallyEq_one] with z h1 h2
    rw [h1, h2]
    exact one_mul 1
  · have h1 := (hΦs z 0 hz).2
    rw [hH0] at h1
    show -(θ (χ z) * g (Φ.invFun (χ z)).1) = _
    rw [h1, mul_assoc]

/-- **Stars are made flat.**  Loops at the point `w` of the page of angle `π` have the heights `t k`
over curves `q k` of the page, and near `w` they are rays of a smooth surface that is transverse to
the turning field.  Then an isotopy near `w`, which fixes `w` and moves the points along the turning
field, makes the heights zero near the ends of the loops. -/
theorem exists_isotopy_flat_star [T2Space M] [CompactSpace M] {B : Set M} {π : M → ℂ}
    (hv : IsTurningField B π v) (hB : IsClosed B) {w : M} (hw : w ∉ B ∧ π w = -1) (hχ0 : χ 0 = w)
    {κ : Type*} [Finite κ] {q : κ → ℝ → M}
    (hq : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (q k) u)
    (hqπ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, q k u ∉ B ∧ π (q k u) = -1) {t : κ → ℝ → ℝ}
    (ht : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (t k) u) (ht0 : ∀ k, t k 0 = 0 ∧ t k 1 = 0)
    (hqw : ∀ k, ∀ u ∈ Ioo (0 : ℝ) 1, H (t k u) (q k u) ≠ w) {a : κ × Bool → ℂ}
    (hstar : ∀ k, ∀ᶠ u : ℝ in 𝓝 0, H (t k u) (q k u) = χ (u * a (k, false)) ∧
      H (t k (1 - u)) (q k (1 - u)) = χ (u * a (k, true)))
    {U : Set M} (hU : U ∈ 𝓝 w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (t' : κ → ℝ → ℝ), Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ s, ψ s w = w) ∧ (∀ s, ∀ x ∉ U, ψ s x = x) ∧ (∀ k, ContDiff ℝ ∞ (t' k)) ∧
      (∀ k, ∀ᶠ u : ℝ in 𝓝 0, t' k u = 0 ∧ t' k (1 - u) = 0) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, t' k u ∈ uIcc 0 (t k u) ∧ (t' k u ≠ t k u → u < ε ∨ 1 - ε < u)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (H (t k u) (q k u)) = H (t' k u) (q k u)) ∧
      ∀ x, ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡 3) (𝓡 3) (ψ 1) x (v x) = c • v (ψ 1 x) := by
  subst hχ0
  have hπ : ∀ s, ∀ x ∉ B, π (H s x) = Complex.exp (s * Complex.I) * π x := fun s x hx => by
    obtain ⟨Θ, -, -, -, -, hΘu, -, hΘπ⟩ := hv.exists_flow
    have h1 := hΘu (fun s => H s x) (-(|s| + 1)) (|s| + 1) ⟨by linarith [abs_nonneg s],
      by linarith [abs_nonneg s]⟩ ((hHc x).isMIntegralCurveOn _) s
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    rw [hH0] at h1
    exact (congrArg π h1).trans (hΘπ s x hx).2
  -- the height of the surface
  let G : ℂ → ℝ := fun z => (Complex.log (-π (χ z))).im
  have hG : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ G z := by
    have h1 : ContinuousAt χ 0 := hχ.self_of_nhds.continuousAt
    have h2 : ContinuousAt (fun z => -π (χ z)) 0 :=
      ((hv.contMDiffAt _ hw.1).continuousAt.comp h1).neg
    filter_upwards [hχ, h1.eventually_mem (hB.isOpen_compl.mem_nhds hw.1),
      h2.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hw.2]))] with z h3 h4 h5
    have h6 : ContDiffAt ℝ ∞ (fun z => -π (χ z)) z :=
      (contMDiffAt_iff_contDiffAt.1 ((hv.contMDiffAt _ h4).comp z h3)).neg
    exact Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log h5).restrict_scalars ℝ).comp z h6)
  have hG0 : G 0 = 0 := by simp [G, hw.2]
  obtain ⟨N, hN, hN'⟩ := exists_flattening hH hH0 hHc hHadd hχ hχ' hv.contMDiff hG hG0
  -- the two ends
  let e : Bool → ℝ → ℝ := fun σ u => cond σ (1 - u) u
  have he : ∀ σ, ContinuousAt (e σ) 0 := fun σ => by cases σ <;> (simp only [e, cond]; fun_prop)
  have he1 : ∀ σ, ∀ u ∈ Icc (0 : ℝ) 1, e σ u ∈ Icc (0 : ℝ) 1 := fun σ u hu => by
    cases σ
    · exact hu
    · exact ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
  have hend : ∀ k σ, ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ u → u * a (k, σ) ∈ N ∧
      H (t k (e σ u)) (q k (e σ u)) = χ (u * a (k, σ)) ∧ G (u * a (k, σ)) = t k (e σ u) := by
    intro k σ
    have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) * a (k, σ)) 0 := by fun_prop
    have h2 : ∀ᶠ u : ℝ in 𝓝 0, H (t k (e σ u)) (q k (e σ u)) = χ (u * a (k, σ)) := by
      cases σ
      · exact (hstar k).mono fun u hu => hu.1
      · exact (hstar k).mono fun u hu => hu.2
    have h3 : ContinuousAt (fun u => |t k (e σ u)|) 0 :=
      (ContinuousAt.comp (ht k _ (by cases σ <;> simp [e])).continuousAt (he σ)).abs
    have h4 : |t k (e σ 0)| < Real.pi := by cases σ <;> simp [e, ht0, Real.pi_pos]
    filter_upwards [h1.eventually_mem (by simpa using hN), h2,
      h3.eventually_lt continuousAt_const h4, Iio_mem_nhds one_pos] with u h1 h2 h3 hu1 hu0
    have h5 := hqπ k (e σ u) (he1 σ u ⟨hu0, (mem_Iio.1 hu1).le⟩)
    have h6 := abs_lt.1 h3
    refine ⟨h1, h2, ?_⟩
    show (Complex.log (-π (χ (u * a (k, σ))))).im = _
    rw [← h2, hπ _ _ h5.1, h5.2, mul_neg_one, neg_neg, Complex.log_exp (by simpa using h6.1)
      (by simpa using h6.2.le)]
    simp
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_all.2 fun k => eventually_all.2 fun σ => hend k σ)
  let ε₁ := min (δ / 2) ε
  have hε₁ : 0 < ε₁ := lt_min (half_pos hδ) hε
  -- the middles of the loops
  let K : Set M := ⋃ k, (fun u => H (t k u) (q k u)) '' Icc ε₁ (1 - ε₁)
  have hc : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (fun u => H (t k u) (q k u)) u := fun k u hu =>
    ContinuousAt.comp (g := fun p : ℝ × M => H p.1 p.2) hH.continuous.continuousAt
      ((ht k u hu).continuousAt.prodMk (hq k u hu).continuousAt)
  have hK : IsCompact K := isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn fun u hu =>
    (hc k u ⟨hε₁.le.trans hu.1, by linarith [hu.2]⟩).continuousWithinAt
  have hKw : χ 0 ∉ K := fun h => by
    obtain ⟨k, u, hu, h⟩ := mem_iUnion.1 h
    exact hqw k u ⟨hε₁.trans_le hu.1, by linarith [hu.2]⟩ h
  obtain ⟨f, c, hf, hfv, hfW, hc01, hc1, hfc⟩ := hN' (U ∩ Kᶜ)
    (inter_mem hU (hK.isClosed.isOpen_compl.mem_nhds hKw))
  -- the heights after the isotopy
  let F : κ → ℝ → ℝ := fun k u => t k u + f (H (t k u) (q k u))
  have hFe : ∀ k σ, ∀ u ∈ Ico 0 ε₁, F k (e σ u) = (1 - c (u * a (k, σ))) * t k (e σ u) :=
    fun k σ u hu => by
      have h1 : u < δ / 2 := hu.2.trans_le (min_le_left _ _)
      obtain ⟨h2, h3, h4⟩ := hδ' u (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hu.1]
        linarith) k σ hu.1
      show t k (e σ u) + f _ = _
      rw [h3, hfc _ h2, h4]
      ring
  have hF : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ F k u = b * t k u ∧
      (b ≠ 1 → u < ε ∨ 1 - ε < u) := fun k u hu => by
    have hεε : ε₁ ≤ ε := min_le_right _ _
    rcases lt_or_ge u ε₁ with h1 | h1
    · exact ⟨_, sub_nonneg.2 (hc01 _).2, sub_le_self _ (hc01 _).1, hFe k false u ⟨hu.1, h1⟩,
        fun _ => .inl (h1.trans_le hεε)⟩
    rcases lt_or_ge (1 - u) ε₁ with h2 | h2
    · have h3 := hFe k true (1 - u) ⟨sub_nonneg.2 hu.2, h2⟩
      rw [show e true (1 - u) = u from sub_sub_cancel 1 u] at h3
      exact ⟨_, sub_nonneg.2 (hc01 _).2, sub_le_self _ (hc01 _).1, h3, fun _ => .inr (by linarith)⟩
    · refine ⟨1, zero_le_one, le_rfl, ?_, fun h => absurd rfl h⟩
      show t k u + f _ = _
      rw [hfW _ fun h => h.2 (mem_iUnion.2 ⟨k, u, ⟨h1, by linarith⟩, rfl⟩), add_zero, one_mul]
  have hF0 : ∀ k σ, ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ u → F k (e σ u) = 0 := fun k σ => by
    have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) * a (k, σ)) 0 := by fun_prop
    filter_upwards [h1.eventually (by simpa using hc1), Iio_mem_nhds hε₁] with u h2 h3 h4
    rw [hFe k σ u ⟨h4, h3⟩, h2, sub_self, zero_mul]
  let t' : κ → ℝ → ℝ := fun k => (Icc (0 : ℝ) 1).indicator (F k)
  have ht' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, t' k u = F k u := fun k u hu => indicator_of_mem hu _
  have ht'0 : ∀ k, ∀ᶠ u : ℝ in 𝓝 0, t' k u = 0 ∧ t' k (1 - u) = 0 := fun k => by
    filter_upwards [hF0 k false, hF0 k true, Iio_mem_nhds one_pos] with u h1 h2 h3
    rcases lt_or_ge u 0 with h4 | h4
    · exact ⟨indicator_of_notMem (fun h => h4.not_ge h.1) _,
        indicator_of_notMem (fun h => by linarith [h.2]) _⟩
    · have h5 : u ∈ Icc (0 : ℝ) 1 := ⟨h4, (mem_Iio.1 h3).le⟩
      exact ⟨(ht' k u h5).trans (h1 h4), (ht' k _ (he1 true u h5)).trans (h2 h4)⟩
  obtain ⟨ψ, hψ, hψf, hψv⟩ := exists_isotopy_flow_time hH hH0 hHc hHadd hf hfv
  refine ⟨ψ, t', hψ, fun s => ?_, fun s x hx => ?_, fun k => contDiff_iff_contDiffAt.2 fun u => ?_,
    ht'0, fun k u hu => ?_, fun k u hu => ?_, hψv⟩
  · rw [hψf, hfc 0 (mem_of_mem_nhds hN), hG0, mul_zero, neg_zero, mul_zero, hH0]
  · rw [hψf, hfW x fun h => hx h.1, mul_zero, hH0]
  · by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rcases hu.1.eq_or_lt with rfl | h0
      · exact contDiffAt_const.congr_of_eventuallyEq ((ht'0 k).mono fun x hx => hx.1)
      rcases hu.2.eq_or_lt with rfl | h1
      · have h1 : ContinuousAt (fun u : ℝ => 1 - u) 1 := by fun_prop
        rw [ContinuousAt, sub_self] at h1
        exact contDiffAt_const.congr_of_eventuallyEq ((h1.eventually (ht'0 k)).mono fun x hx =>
          (sub_sub_cancel (1 : ℝ) x) ▸ hx.2)
      · have h2 := hf.contMDiffAt.comp u
          (hH.contMDiffAt.comp u ((ht k u hu).contMDiffAt.prodMk (hq k u hu)))
        exact ((ht k u hu).add (contMDiffAt_iff_contDiffAt.1 h2)).congr_of_eventuallyEq
          (eventually_of_mem (Icc_mem_nhds h0 h1) (ht' k))
    · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (isClosed_Icc.isOpen_compl.mem_nhds hu) fun x hx => indicator_of_notMem hx _)
  · obtain ⟨b, hb0, hb1, hb, hbε⟩ := hF k u hu
    rw [ht' k u hu, hb]
    refine ⟨?_, fun h => hbε fun h' => h (by rw [h', one_mul])⟩
    rcases le_total 0 (t k u) with h | h
    · exact mem_uIcc.2 (.inl ⟨mul_nonneg hb0 h, mul_le_of_le_one_left h hb1⟩)
    · exact mem_uIcc.2 (.inr ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hb0 h⟩)
  · rw [hψf, Real.smoothTransition.one, one_mul, ← hHadd, ht' k u hu, add_comm]

end FurtherProofs.ContactClass
