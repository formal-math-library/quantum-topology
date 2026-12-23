/-
Columns from points of a plane up to a curve over the plane.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes
import Mathlib.Combinatorics.Hall.Basic

/-!
# Columns

Columns stand on a plane in a 3-manifold and lead up to a curve, all near one point of the curve.
Under the curve an isotopy of the plane moves them to given places.

## Main results

* `FurtherProofs.SingularCube.exists_discs`: discs near one point of a curve in the plane, and an
  isotopy of the plane which carries them to given points of another curve.
* `FurtherProofs.SingularCube.exists_isColumn`: the columns.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- Near a zero where its derivative does not vanish, a function on the plane is the real part in
coordinates which keep the orientation. -/
private theorem exists_germ {f : ℂ → ℝ} {w : ℂ} (hf : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ f z)
    (h0 : f w = 0) (hf' : fderiv ℝ f w ≠ 0) : ∃ α : ℂ → ℂ, α 0 = w ∧
      ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ α v ∧ f (α v) = v.re ∧ 0 < (fderiv ℝ α v).det := by
  obtain ⟨U, hUf, hU, hw⟩ := _root_.eventually_nhds_iff.1 hf
  obtain ⟨e, he, -, hef, hes, hes'⟩ := PlaneCurve.exists_chart hU hw
    (fun z hz => (hUf z hz).contDiffWithinAt) hf'
  let β (v : ℂ) : ℂ := e.symm (v.re, v.im + (e w).2)
  have hew : e w = (0, (e w).2) := Prod.ext ((hef w he).trans h0) rfl
  have hβ0 : β 0 = w := by
    simp only [β, Complex.zero_re, Complex.zero_im, zero_add, ← hew]
    exact e.left_inv he
  have ht : ∀ᶠ v : ℂ in 𝓝 0, (v.re, v.im + (e w).2) ∈ e.target := by
    refine ContinuousAt.eventually_mem (f := fun v : ℂ => (v.re, v.im + (e w).2)) (by fun_prop) ?_
    simpa [← hew] using e.open_target.mem_nhds (e.map_source he)
  have hβ : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ β v ∧ f (β v) = v.re ∧ (fderiv ℝ β v).det ≠ 0 := by
    filter_upwards [ht.eventually_nhds] with v hv
    have hv0 := hv.self_of_nhds
    have h1 : ContDiffAt ℝ ∞ β v :=
      (hes'.contDiffAt (e.open_target.mem_nhds hv0)).comp v
        (f := fun v : ℂ => (v.re, v.im + (e w).2)) (Complex.reCLM.contDiff.contDiffAt.prodMk
          (Complex.imCLM.contDiff.contDiffAt.add contDiffAt_const))
    refine ⟨h1, (hef _ (e.map_target hv0)).symm.trans (congrArg Prod.fst (e.right_inv hv0)), ?_⟩
    let γ (z : ℂ) : ℂ := ⟨(e z).1, (e z).2 - (e w).2⟩
    have h2 : γ ∘ β =ᶠ[𝓝 v] id := by
      filter_upwards [hv] with u hu
      simp only [comp_apply, γ, β, e.right_inv hu, add_sub_cancel_right]
      rfl
    have h3 : DifferentiableAt ℝ γ (β v) := by
      have h3 := hes.contDiffAt (e.open_source.mem_nhds (e.map_target hv0))
      exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (β v)
        (f := fun z => ((e z).1, (e z).2 - (e w).2))
          (h3.fst.prodMk (h3.snd.sub contDiffAt_const))).differentiableAt (by simp)
    have h4 := h2.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp v h3 (h1.differentiableAt (by simp)), fderiv_id] at h4
    intro h5
    have h6 : (fderiv ℝ γ (β v)).det * (fderiv ℝ β v).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans ((congrArg ContinuousLinearMap.det h4).trans
        LinearMap.det_id)
    rw [h5, mul_zero] at h6
    exact zero_ne_one h6
  have hpos {α : ℂ → ℂ} (h1 : ContDiffAt ℝ ∞ α 0) (h2 : 0 < (fderiv ℝ α 0).det) :
      ∀ᶠ v in 𝓝 0, 0 < (fderiv ℝ α v).det :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp (h1.continuousAt_fderiv
      (by simp))).eventually_const_lt h2
  obtain ⟨h1, -, h2⟩ := hβ.self_of_nhds
  rcases h2.lt_or_gt with h2 | h2
  · let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
    have hc : Tendsto c (𝓝 0) (𝓝 0) := c.continuous.tendsto' 0 0 (map_zero c)
    have h3 {v : ℂ} (hv : ContDiffAt ℝ ∞ β (c v)) :
        (fderiv ℝ (β ∘ c) v).det = -(fderiv ℝ β (c v)).det := by
      rw [fderiv_comp v (hv.differentiableAt (by simp)) c.differentiableAt, c.fderiv]
      refine (LinearMap.det_comp _ _).trans ?_
      rw [show LinearMap.det (c : ℂ →ₗ[ℝ] ℂ) = -1 from Complex.det_conjAe, mul_neg_one]
    have h4 : ContDiffAt ℝ ∞ (β ∘ c) 0 :=
      ContDiffAt.comp 0 (by rwa [map_zero]) c.contDiff.contDiffAt
    refine ⟨β ∘ c, by simp [hβ0], ((hc.eventually hβ).and (hpos h4 ?_)).mono fun v hv =>
      ⟨hv.1.1.comp v c.contDiff.contDiffAt, hv.1.2.1.trans (Complex.conj_re v), hv.2⟩⟩
    rw [h3 (by rwa [map_zero]), map_zero]
    exact neg_pos.2 h2
  · exact ⟨β, hβ0, (hβ.and (hpos h1 h2)).mono fun v hv => ⟨hv.1.1, hv.1.2.1, hv.2⟩⟩

/-- The plane as a small disc: the map keeps the line where the real part vanishes. -/
private theorem exists_smallDisc {r : ℝ} (hr : 0 < r) : ∃ σ : ℂ → ℂ, ContDiff ℝ ∞ σ ∧ Injective σ ∧
    σ 0 = 0 ∧ ∀ v, Bijective (fderiv ℝ σ v) ∧ ‖σ v‖ < r ∧ ((σ v).re = 0 ↔ v.re = 0) := by
  have hs := OpenPartialHomeomorph.univBall_source (0 : ℂ) r
  have ht := OpenPartialHomeomorph.univBall_target (0 : ℂ) hr
  have hc := OpenPartialHomeomorph.contDiff_univBall (n := ⊤) (c := (0 : ℂ)) (r := r)
  set σ := OpenPartialHomeomorph.univBall (0 : ℂ) r with hσ
  refine ⟨σ, hc, injOn_univ.1 (hs ▸ σ.injOn), OpenPartialHomeomorph.univBall_apply_zero _ _,
    fun v => ⟨?_, ?_, ?_⟩⟩
  · rw [← mfderiv_eq_fderiv]
    refine (isLocalDiffeomorphAt_of_symm_contMDiffOn σ hc.contMDiff.contMDiffOn ?_
      (hs ▸ mem_univ v)).bijective_mfderiv (n := ∞) (by simp)
    rw [ht]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
  · exact mem_ball_zero_iff.1 (ht ▸ σ.map_source (hs ▸ mem_univ v))
  · have h1 : σ v = (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := by
      have h2 : σ v = OpenPartialHomeomorph.unitBallBall (0 : ℂ) r hr
          (OpenPartialHomeomorph.univUnitBall v) := by
        rw [hσ, OpenPartialHomeomorph.univBall, dif_pos hr]
        rfl
      rw [h2, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply,
        vadd_eq_add, add_zero, smul_smul]
    have h2 : r * (√(1 + ‖v‖ ^ 2))⁻¹ ≠ 0 := (mul_pos hr (by positivity)).ne'
    rw [h1, Complex.smul_re, smul_eq_mul, mul_eq_zero, or_iff_right h2]

/-- **Discs** near a point of the curve `f = 0`, which an isotopy of the plane carries to discs
near given points of the curve `g = 0`. -/
theorem exists_discs {O : Set ℂ} (hO : IsOpen O) (hO' : IsPreconnected O) {w : ℂ} (hw : w ∈ O)
    {f : ℂ → ℝ} (hf : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ f z) (h0 : f w = 0) (hf' : fderiv ℝ f w ≠ 0)
    {X : Type*} [Finite X] {z : X → ℂ} (hz : Injective z) (hzO : ∀ x, z x ∈ O) {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x, g (z x) = 0) (hg' : ∀ x, fderiv ℝ g (z x) ≠ 0)
    {M : X → Set ℂ} (hM : ∀ x, M x ∈ 𝓝 (z x)) {N : Set ℂ} (hN : N ∈ 𝓝 w) :
    ∃ (G : ℝ → ℂ → ℂ) (e : X → ℂ → ℂ), IsSupportedFamily O G ∧
      (∀ x, ContDiff ℝ ∞ (e x) ∧ Injective (e x) ∧ ∀ v, Bijective (fderiv ℝ (e x) v)) ∧
      (Pairwise fun x y => Disjoint (range (e x)) (range (e y))) ∧ ∀ x, G 1 (e x 0) = z x ∧
        ∀ v, e x v ∈ N ∧ (f (e x v) = 0 ↔ v.re = 0) ∧ G 1 (e x v) ∈ M x ∧
          (g (G 1 (e x v)) = 0 ↔ v.re = 0) := by
  obtain ⟨α, hα0, hα⟩ := exists_germ hf h0 hf'
  choose ψ hψ0 hψ using fun x => exists_germ (.of_forall fun _ => hg.contDiffAt) (hg0 x) (hg' x)
  -- different points of the first curve
  obtain ⟨t, ht, htO⟩ : ∃ t : X → ℂ, Injective (fun x => α (t x)) ∧ ∀ x, (t x).re = 0 ∧
      α (t x) ∈ O ∩ interior N ∧
        ∀ᶠ v in 𝓝 (t x), ContDiffAt ℝ ∞ α v ∧ f (α v) = v.re ∧ 0 < (fderiv ℝ α v).det := by
    obtain ⟨hα1, -, hα2⟩ := hα.self_of_nhds
    obtain ⟨V, hV, hαV⟩ := (isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (hα.mono fun v hv => hv.1) (hα1.differentiableAt (by simp)).hasFDerivAt
      ((fderiv ℝ α 0).toContinuousLinearEquivOfDetNeZero hα2.ne').bijective).exists_injOn
    have h1 : ∀ᶠ v in 𝓝 0, α v ∈ O ∩ interior N := hα1.continuousAt.eventually_mem
      (hα0 ▸ inter_mem (hO.mem_nhds hw) (interior_mem_nhds.2 hN))
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1
      ((h1.and hα.eventually_nhds).and (eventually_mem_set.2 hV))
    obtain ⟨n, hn⟩ := Countable.exists_injective_nat X
    have h2 (x) : (⟨0, ρ / (n x + 2)⟩ : ℂ) ∈ ball 0 ρ := by
      have h3 : ρ / (n x + 2) < ρ := div_lt_self hρ (by linarith [(n x).cast_nonneg (α := ℝ)])
      refine mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
      simpa [abs_of_nonneg (show 0 ≤ ρ / (n x + 2) by positivity)] using h3
    refine ⟨fun x => ⟨0, ρ / (n x + 2)⟩, fun x y hxy => hn ?_, fun x => ⟨rfl, (hρ' _ (h2 x)).1⟩⟩
    have h3 : ρ / (n x + 2) = ρ / (n y + 2) :=
      congrArg Complex.im (hαV (hρ' _ (h2 x)).2 (hρ' _ (h2 y)).2 hxy)
    have h4 : (n x + 2 : ℝ) = n y + 2 := by
      rwa [div_eq_div_iff (by positivity) (by positivity), mul_right_inj' hρ.ne', eq_comm] at h3
    exact_mod_cast add_right_cancel h4
  let φ (x : X) (v : ℂ) : ℂ := α (t x + v)
  have hφ (x) : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (φ x) v ∧ f (φ x v) = v.re ∧
      0 < (fderiv ℝ (φ x) v).det := by
    have h1 : Tendsto (fun v => t x + v) (𝓝 0) (𝓝 (t x)) :=
      (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
    filter_upwards [h1.eventually (htO x).2.2] with v hv
    refine ⟨hv.1.comp v (contDiffAt_const.add contDiffAt_id), ?_, ?_⟩
    · simpa [(htO x).1] using hv.2.1
    · rw [fderiv_comp_add_left]
      exact hv.2.2
  obtain ⟨R, hR, hRψ⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerms hO hO'
    (ψ := ψ) (a := z) (fun x => (hψ x).mono fun v hv => hv.1) (fun x => (hψ x).self_of_nhds.2.2)
    (by simpa only [hψ0] using hz) hz (by simpa only [hψ0] using hzO) hzO
  obtain ⟨R', hR', hRφ⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerms hO hO'
    (ψ := φ) (a := z) (fun x => (hφ x).mono fun v hv => hv.1) (fun x => (hφ x).self_of_nhds.2.2)
    (by simpa only [φ, add_zero] using ht) hz
    (fun x => by simpa only [φ, add_zero] using (htO x).2.1.1) hzO
  obtain ⟨S, hS, hSR⟩ := hR.exists_inverse
  obtain ⟨S', hS', hSR'⟩ := hR'.exists_inverse
  have hu : ∀ᶠ u in 𝓝 0, ∀ x, S' 1 (z x + u) ∈ N ∧ f (S' 1 (z x + u)) = u.re ∧
      S 1 (z x + u) ∈ M x ∧ g (S 1 (z x + u)) = u.re := by
    refine eventually_all.2 fun x => ?_
    have h1 : ∀ᶠ u in 𝓝 0, φ x u ∈ N := by
      refine (hφ x).self_of_nhds.1.continuousAt.eventually_mem ?_
      simpa only [φ, add_zero] using mem_interior_iff_mem_nhds.1 (htO x).2.1.2
    have h2 : ∀ᶠ u in 𝓝 0, ψ x u ∈ M x :=
      (hψ x).self_of_nhds.1.continuousAt.eventually_mem (by simpa only [hψ0] using hM x)
    filter_upwards [h1, h2, hRψ x, hRφ x, hφ x, hψ x] with u h1 h2 h3 h4 h5 h6
    rw [← h3, (hSR 1 _).1, h3, ← h4, (hSR' 1 _).1]
    exact ⟨h1, h5.2.1, h2, h6.2.1⟩
  have hp : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), ∀ x y, x ≠ y → z x + p.1 ≠ z y + p.2 := by
    refine eventually_all.2 fun x => eventually_all.2 fun y =>
      eventually_imp_distrib_left.2 fun hxy => ?_
    refine (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds ?_
    simpa using hz.ne hxy
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, (∀ u, ‖u‖ < r → ∀ x, S' 1 (z x + u) ∈ N ∧
      f (S' 1 (z x + u)) = u.re ∧ S 1 (z x + u) ∈ M x ∧ g (S 1 (z x + u)) = u.re) ∧
        ∀ u u' : ℂ, ‖u‖ < r → ‖u'‖ < r → ∀ x y, x ≠ y → z x + u ≠ z y + u' := by
    obtain ⟨r₁, h₁, h₁'⟩ := Metric.eventually_nhds_iff_ball.1 hu
    obtain ⟨r₂, h₂, h₂'⟩ := Metric.eventually_nhds_iff_ball.1 hp
    refine ⟨min r₁ r₂, lt_min h₁ h₂, fun u hu => h₁' u (mem_ball_zero_iff.2 (hu.trans_le
      (min_le_left _ _))), fun u u' hu hu' => h₂' (u, u') ?_⟩
    rw [← ball_prod_same]
    exact ⟨mem_ball_zero_iff.2 (hu.trans_le (min_le_right _ _)),
      mem_ball_zero_iff.2 (hu'.trans_le (min_le_right _ _))⟩
  obtain ⟨σ, hσ, hσi, hσ0, hσ'⟩ := exists_smallDisc hr
  refine ⟨fun t v => S t (R' t v), fun x v => S' 1 (z x + σ v), hS.comp hR',
    fun x => ⟨?_, ?_, fun v => ?_⟩, fun x y hxy => ?_, fun x => ⟨?_, fun v => ?_⟩⟩
  · exact (hS'.contDiff 1).comp (contDiff_const.add hσ)
  · exact (hS'.bijective 1).1.comp ((add_right_injective _).comp hσi)
  · have h1 := ((hS'.contDiff 1).differentiable (by simp) (z x + σ v)).hasFDerivAt.comp v
      ((hσ.differentiable (by simp) v).hasFDerivAt.const_add (z x))
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ => Bijective L) h1.fderiv).mpr
      ((hS'.bijective_fderiv 1 _).comp (hσ' v).1)
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨v', hv⟩
    exact hr'.2 _ _ (hσ' v').2.1 (hσ' v).2.1 y x hxy.symm ((hS'.bijective 1).1 hv)
  · have h1 := (hRψ x).self_of_nhds
    rw [hψ0, add_zero] at h1
    simp only [hσ0, add_zero, (hSR' 1 _).2]
    exact (congrArg (S 1) h1).symm.trans (hSR 1 _).1
  · obtain ⟨h1, h2, h3, h4⟩ := hr'.1 _ (hσ' v).2.1 x
    simp only [(hSR' 1 _).2, h2, h4]
    exact ⟨h1, (hσ' v).2.2, h3, (hσ' v).2.2⟩

/-- A bounded increasing function which keeps the numbers zero and one. -/
private theorem exists_height {ε : ℝ} (hε : 0 < ε) : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
    (∀ h, 0 < deriv τ h) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ h, -ε < τ h) ∧ ∃ C, ∀ h, τ h ≤ C := by
  have h1 : 0 < Real.arctan 1 := by simpa using Real.arctan_strictMono one_pos
  have h2 : 0 < Real.log (1 + ε⁻¹) := Real.log_pos (by simpa using hε)
  set b := Real.log (1 + ε⁻¹) / Real.arctan 1 with hb
  have hb0 : 0 < b := div_pos h2 h1
  refine ⟨fun h => ε * (Real.exp (b * Real.arctan h) - 1), ?_, fun h => ?_, by simp, ?_,
    fun h => ?_, ε * (Real.exp (b * (Real.pi / 2)) - 1), fun h => ?_⟩
  · exact contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul
      Real.contDiff_arctan)).sub contDiff_const)
  · have h3 := (((Real.hasDerivAt_arctan h).const_mul b).exp.sub_const 1).const_mul ε
    rw [h3.deriv]
    positivity
  · simp only [hb, div_mul_cancel₀ _ h1.ne', Real.exp_log (show 0 < 1 + ε⁻¹ by positivity)]
    simp [hε.ne']
  · have h3 := mul_pos hε (Real.exp_pos (b * Real.arctan h))
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two h).le hb0.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 h3) 1) hε.le

/-- Different points in finitely many infinite sets. -/
private theorem exists_injective_of_infinite {X α : Type*} [Finite X] {S : X → Set α}
    (h : ∀ x, (S x).Infinite) : ∃ z : X → α, Injective z ∧ ∀ x, z x ∈ S x := by
  classical
  have := Fintype.ofFinite X
  choose t ht htc using fun x => (h x).exists_subset_card_eq (Fintype.card X)
  obtain ⟨z, hz, hzt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · exact (s.card_le_univ.trans (htc x).ge).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem t hx))
  exact ⟨z, hz, fun x => ht x (hzt x)⟩

/-- Near a zero where its derivative does not vanish, a function on the plane has infinitely many
zeros. -/
private theorem infinite_zeros {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℂ} (h0 : f p = 0)
    (hf' : fderiv ℝ f p ≠ 0) {N : Set ℂ} (hN : N ∈ 𝓝 p) : {z ∈ N | f z = 0}.Infinite := by
  obtain ⟨e, hp, -, hef, -⟩ := PlaneCurve.exists_chart isOpen_univ (mem_univ p) hf.contDiffOn hf'
  have hep : e p = (0, (e p).2) := Prod.ext ((hef p hp).trans h0) rfl
  have h1 : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝 (e p).2) (𝓝 (e p)) :=
    (Continuous.prodMk continuous_const continuous_id).tendsto' _ _ hep.symm
  have h2 := (h1.eventually (e.open_target.mem_nhds (e.map_source hp))).and
    (h1.eventually ((e.continuousAt_symm (e.map_source hp)).eventually_mem
      (by rwa [e.left_inv hp])))
  refine infinite_of_injOn_mapsTo (f := fun s => e.symm (0, s)) (fun s hs t ht h => ?_)
    (fun s hs => ⟨hs.2, ?_⟩) (infinite_of_mem_nhds _ h2)
  · exact congrArg Prod.snd (e.symm.injOn hs.1 ht.1 h)
  · rw [← hef _ (e.map_target hs.1), e.right_inv hs.1]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [T2Space Y]

/-- **Columns** from points of a plane up to a curve `c` over it, near given points. -/
theorem exists_isColumn {κ : ℂ × ℝ → Y} (hκ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ)
    (hκi : Injective κ) {c A : Set Y} {δ : ℝ} (hδ : 0 < δ) (hcA : ∀ z, ∀ u ≤ δ, κ (z, u) ∉ c ∪ A)
    {O : Set ℂ} (hO : IsOpen O) (hO' : IsPreconnected O) {w : ℂ} (hw : w ∈ O) {f η : ℂ → ℝ}
    (hfη : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ η z) (hf : f w = 0)
    (hf' : fderiv ℝ f w ≠ 0)
    (hc : ∀ᶠ z in 𝓝 w, ∀ u, κ (z, u) ∉ A ∧ (κ (z, u) ∈ c ↔ f z = 0 ∧ u = η z))
    {X : Type*} [Finite X] {a : X → ℂ} (haO : ∀ x, a x ∈ O) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (ha : ∀ x, g (a x) = 0) (hg' : ∀ z, g z = 0 → fderiv ℝ g z ≠ 0) {M : X → Set ℂ}
    (hM : ∀ x, M x ∈ 𝓝 (a x)) :
    ∃ (V : X → Set ℂ) (l : X → ℂ × ℝ → Y) (B : Set Y),
      (∀ x, IsOpen (V x) ∧ V x ⊆ M x ∧ (g ⁻¹' {0} ∩ V x).Nonempty) ∧ IsOpen B ∧ A ⊆ B ∧
      (∀ x, IsColumn B c κ (V x) (g ⁻¹' {0} ∩ V x) (l x)) ∧
      (Pairwise fun x y => Disjoint (range (l x)) (range (l y))) ∧
      ∀ x p, ∃ v ∈ O, ∃ u, l x p = κ (v, u) ∧ (0 < u ↔ 0 < p.2) ∧
        (p.2 ≤ 0 → -δ < u ∧ l x (p.1, 0) = κ (v, 0)) := by
  -- the neighbourhood
  have hη : δ < η w := by
    by_contra h
    exact hcA w (η w) (not_lt.1 h) (.inl ((hc.self_of_nhds _).2.2 ⟨hf, rfl⟩))
  have hηc : ContinuousAt η w := hfη.self_of_nhds.2.continuousAt
  obtain ⟨ρ, hρ, hN⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((hfη.and hc).and
    (((hηc.eventually_const_lt hη).and (hηc.eventually_lt_const (lt_add_one _))).and
      (hO.eventually_mem hw)))
  obtain ⟨z, hz, hzM⟩ := exists_injective_of_infinite fun x => infinite_zeros hg (ha x)
    (hg' _ (ha x)) (inter_mem (interior_mem_nhds.2 (hM x)) (hO.mem_nhds (haO x)))
  obtain ⟨G, e, hG, he, hee, he'⟩ := exists_discs hO hO' hw (hfη.mono fun _ h => h.1) hf hf' hz
    (fun x => (hzM x).1.2) hg (fun x => (hzM x).2) (fun x => hg' _ (hzM x).2)
    (fun x => isOpen_interior.mem_nhds (hzM x).1.1) (closedBall_mem_nhds w hρ)
  have hη1 : 0 < η w + 1 := by linarith
  obtain ⟨τ, hτ, hτ', hτ0, hτ1, hτε, C, hτC⟩ := exists_height (div_pos hδ hη1)
  have hτm : StrictMono τ := strictMono_of_deriv_pos hτ'
  have hC : 0 < C := zero_lt_one.trans_le (hτ1 ▸ hτC 1)
  have hS := Real.smoothTransition.contDiff (n := ⊤)
  -- the isotopy under the curve
  let χ (u : ℝ) : ℝ := Real.smoothTransition (2 - 3 / δ * u)
  have hχ : ContDiff ℝ ∞ χ := hS.comp (by fun_prop)
  have hχ1 {u : ℝ} (hu : u ≤ 0) : χ u = 1 := Real.smoothTransition.one_of_one_le (by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 / δ by positivity) hu
    linarith)
  have hχ0 {u : ℝ} (hu : δ < u) : χ u = 0 := Real.smoothTransition.zero_of_nonpos (by
    have h1 := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ 3 / δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at h1
    linarith)
  obtain ⟨G', hG', hGG'⟩ := hG.exists_inverse
  let D : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
  { toFun := fun q => (G (χ q.2) q.1, q.2)
    invFun := fun q => (G' (χ q.2) q.1, q.2)
    left_inv := fun q => Prod.ext (hGG' _ _).1 rfl
    right_inv := fun q => Prod.ext (hGG' _ _).2 rfl
    contMDiff_toFun := ((hG.1.comp ((hχ.comp contDiff_snd).prodMk contDiff_fst)).prodMk
      contDiff_snd).contMDiff
    contMDiff_invFun := ((hG'.1.comp ((hχ.comp contDiff_snd).prodMk contDiff_fst)).prodMk
      contDiff_snd).contMDiff }
  have hD {q : ℂ × ℝ} (hq : δ < q.2) : D q = q := Prod.ext (by
    show G (χ q.2) q.1 = q.1
    rw [hχ0 hq, hG.2.1]) rfl
  -- straight columns
  let P (x : X) (q : ℂ × ℝ) : ℂ := e x (q.1 - Real.smoothTransition q.2)
  let F (x : X) (q : ℂ × ℝ) : ℂ × ℝ := (P x q, η (P x q) * τ q.2)
  have hP (x q) : P x q ∈ closedBall w ρ := ((he' x).2 _).1
  have hP0 (x q) : δ < η (P x q) ∧ η (P x q) < η w + 1 := (hN (hP x q)).2.1
  have hF (x q) : (F x q).2 ∈ Ioc (-δ) ((η w + 1) * C) := by
    obtain ⟨h1, h2⟩ := hP0 x q
    have h3 : 0 < η (P x q) := hδ.trans h1
    constructor
    · rcases le_or_gt 0 (τ q.2) with h4 | h4
      · exact (neg_lt_zero.2 hδ).trans_le (mul_nonneg h3.le h4)
      · have h5 := mul_lt_mul_of_pos_left (hτε q.2) hη1
        rw [mul_neg, mul_div_cancel₀ _ hη1.ne'] at h5
        exact h5.trans (mul_lt_mul_of_neg_right h2 h4)
    · exact (mul_le_mul_of_nonneg_left (hτC q.2) h3.le).trans
        (mul_le_mul_of_nonneg_right h2.le hC.le)
  have hFi (x) : Injective (F x) := fun q q' hq => by
    have h1 : P x q = P x q' := congrArg Prod.fst hq
    have h2 : η (P x q) * τ q.2 = η (P x q') * τ q'.2 := congrArg Prod.snd hq
    rw [← h1] at h2
    have h3 := hτm.injective (mul_left_cancel₀ (hδ.trans (hP0 x q).1).ne' h2)
    have h4 := (he x).2.1 h1
    rw [h3] at h4
    exact Prod.ext (sub_left_injective h4) h3
  have hFd (x q) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (F x) q := by
    have h1 (q : ℂ × ℝ) : ContDiffAt ℝ ∞ η (P x q) := (hN (hP x q)).1.1.2
    have h2 : ContDiff ℝ ∞ (P x) := (he x).1.comp (contDiff_fst.sub
      (Complex.ofRealCLM.contDiff.comp (hS.comp contDiff_snd)))
    have h3 := ((he x).1.differentiable (by simp)
      (q.1 - Real.smoothTransition q.2)).hasFDerivAt.comp q
        (hasFDerivAt_fst.sub (Complex.ofRealCLM.hasFDerivAt.comp q
          (((hS.differentiable (by simp) q.2).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_snd)))
    have h4 := h3.prodMk ((((h1 q).differentiableAt (by simp)).hasFDerivAt.comp q h3).mul
      (((hτ.differentiable (by simp) q.2).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_snd))
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun q => h2.contDiffAt.prodMk
      (((h1 q).comp q h2.contDiffAt).mul (hτ.comp contDiff_snd).contDiffAt)) h4 ?_
    have h5 (L : ℂ × ℝ →L[ℝ] ℂ × ℝ) (hL : Injective L) : Bijective L :=
      ⟨hL, LinearMap.injective_iff_surjective (f := (L : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ)).1 hL⟩
    refine h5 _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    set E := fderiv ℝ (e x) (q.1 - Real.smoothTransition q.2)
    have h6 : E v.1 - E (v.2 * deriv Real.smoothTransition q.2) = 0 := by
      simpa using congrArg Prod.fst hv
    have h7 : η (P x q) * (v.2 * deriv τ q.2) + τ q.2 * fderiv ℝ η (P x q)
        (E v.1 - E (v.2 * deriv Real.smoothTransition q.2)) = 0 := by
      simpa using congrArg Prod.snd hv
    rw [h6, map_zero, mul_zero, add_zero] at h7
    have h8 : v.2 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left
      (hδ.trans (hP0 x q).1).ne')).resolve_right (hτ' _).ne'
    rw [h8, Complex.ofReal_zero, zero_mul, map_zero, sub_zero] at h6
    exact Prod.ext ((map_eq_zero_iff E ((he x).2.2 _).1).1 h6) h8
  have hl (x q) (hq : q.2 ≤ 0) : D (F x q) = (G 1 (e x q.1), η (P x q) * τ q.2) := by
    have h1 : η (P x q) * τ q.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hδ.trans (hP0 x q).1).le
      (hτ0 ▸ hτm.monotone hq)
    have h2 : P x q = e x q.1 := by
      simp only [P, Real.smoothTransition.zero_of_nonpos hq, Complex.ofReal_zero, sub_zero]
    refine Prod.ext ?_ rfl
    show G (χ (η (P x q) * τ q.2)) (P x q) = _
    rw [hχ1 h1, h2]
  have hA {q : ℂ × ℝ} (hq : q.1 ∈ closedBall w ρ) : κ (D q) ∉ A := by
    rcases le_or_gt q.2 δ with h1 | h1
    · exact fun h => hcA _ _ h1 (.inr h)
    · rw [hD h1]
      exact ((hN hq).1.2 q.2).1
  refine ⟨fun x => range fun v => G 1 (e x v), fun x q => κ (D (F x q)),
    (κ '' (D '' (closedBall w ρ ×ˢ Icc (-δ) ((η w + 1) * C))))ᶜ,
    fun x => ⟨?_, ?_, ?_⟩, ?_, ?_, fun x =>
      { isLocalDiffeomorph := fun q => ?_
        injective := ?_
        disjoint := ?_
        mem_iff := fun q => ?_
        exists_eq := ⟨fun v => G 1 (e x v), rfl, ?_, fun v => ?_⟩
        eq_zero := fun {q v} hq => ?_ }, fun x y hxy => ?_, fun x q => ?_⟩
  · refine IsLocalDiffeomorph.isOpen_range (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ∞) fun v => ?_
    exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun _ => ((hG.contDiff 1).comp (he x).1).contDiffAt)
      (((hG.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp v
        ((he x).1.differentiable (by simp) v).hasFDerivAt)
      ((hG.bijective_fderiv 1 _).comp ((he x).2.2 v))
  · rintro _ ⟨v, rfl⟩
    exact interior_subset ((he' x).2 v).2.2.1
  · exact ⟨z x, (hzM x).2, 0, (he' x).1⟩
  · exact ((((isCompact_closedBall w ρ).prod isCompact_Icc).image D.continuous).image
      hκ.contMDiff.continuous).isClosed.isOpen_compl
  · rintro y hy ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact hA hq.1 hy
  · exact ((hFd x q).comp _ _ (D.isLocalDiffeomorph _)).comp _ _ (hκ _)
  · exact hκi.comp (D.injective.comp (hFi x))
  · refine disjoint_compl_right_iff_subset.2 ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨_, ⟨hP x q, Ioc_subset_Icc_self (hF x q)⟩, rfl⟩, rfl⟩
  · have h1 : (F x q).2 = η (P x q) ↔ q.2 = 1 := by
      exact (mul_eq_left₀ (hδ.trans (hP0 x q).1).ne').trans
        ⟨fun h => hτm.injective (h.trans hτ1.symm), fun h => h ▸ hτ1⟩
    rcases le_or_gt (F x q).2 δ with h2 | h2
    · refine iff_of_false (fun h => hcA _ _ h2 (.inl h)) fun h => ?_
      exact (h1.2 h.2 ▸ h2).not_gt (hP0 x q).1
    · show κ (D (F x q)) ∈ c ↔ _
      rw [hD h2]
      refine (((hN (hP x q)).1.2 _).2.trans (and_congr ((he' x).2 _).2.1 h1)).trans
        (and_congr_left fun h3 => ?_)
      rw [h3, Real.smoothTransition.one_of_one_le le_rfl]
      simp [sub_eq_zero]
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨((he' x).2 v).2.2.2.2 hv, v, rfl⟩
    · rintro ⟨hy, v, rfl⟩
      exact ⟨v, ((he' x).2 v).2.2.2.1 hy, rfl⟩
  · show κ (D (F x (v, 0))) = _
    rw [hl x (v, 0) le_rfl, hτ0, mul_zero]
  · have h1 : η (P x q) * τ q.2 = 0 := congrArg Prod.snd (hκi hq)
    exact hτm.injective (((mul_eq_zero.1 h1).resolve_left
      (hδ.trans (hP0 x q).1).ne').trans hτ0.symm)
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
    exact disjoint_left.1 (hee hxy) (mem_range_self _)
      ⟨_, congrArg Prod.fst (D.injective (hκi hq))⟩
  · refine ⟨(D (F x q)).1, (hG.mem_iff _ _).2 (hN (hP x q)).2.2, (F x q).2, rfl, ?_, fun hq =>
      ⟨(hF x q).1, ?_⟩⟩
    · exact (mul_pos_iff_of_pos_left (hδ.trans (hP0 x q).1)).trans
        ((iff_of_eq (by rw [hτ0])).trans (hτm.lt_iff_lt (a := 0)))
    · show κ (D (F x (q.1, 0))) = _
      rw [hl x q hq, hl x (q.1, 0) le_rfl, hτ0, mul_zero]

end FurtherProofs.SingularCube
