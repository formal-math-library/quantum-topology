/-
Limits of the roots of polar maps.
-/
import Canon.Lemmas.GromovWitten.Tangent.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.Roots
import Canon.Lemmas.GromovWitten.VirtualClass.SphereDisc

/-!
# Limits of roots

When polar maps converge near a pole, so do their roots with converging derivatives at the pole.

## Main results

* `GromovWitten.tendstoUniformlyOn_id_of_pow`: holomorphic functions whose powers converge.
* `GromovWitten.PolarMap.exists_tendsto_root`: the roots of polar maps.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint StableMappingClass.Recon
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- Holomorphic functions on a disc with the value `0` at the centre whose derivatives there tend to
`1` and whose `m`-th powers tend to `u ^ m` tend to the identity. -/
theorem tendstoUniformlyOn_id_of_pow {α : Type*} {l : Filter α} {m : ℕ} (hm : m ≠ 0) {s t : ℝ}
    (hs : 0 < s) (ht : t < s) {v : α → ℂ → ℂ}
    (hv : ∀ᶠ a in l, DifferentiableOn ℂ (v a) (ball 0 s)) (h0 : ∀ᶠ a in l, v a 0 = 0)
    (hd : Tendsto (fun a => deriv (v a) 0) l (𝓝 1))
    (hp : TendstoUniformlyOn (fun a u => v a u ^ m) (fun u => u ^ m) l (ball 0 s)) :
    TendstoUniformlyOn v id l (ball 0 t) := by
  obtain ⟨t', ht', ht's⟩ := exists_between (max_lt hs ht)
  obtain ⟨s', hts', hs'⟩ := exists_between ht's
  have ht'0 : 0 < t' := (le_max_left _ _).trans_lt ht'
  have hs'0 : 0 < s' := ht'0.trans hts'
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε * (s' - t') / (16 * s * s)) with hδdef
  have hst : 0 < s' - t' := sub_pos.2 hts'
  have hδ : 0 < δ := lt_min one_half_pos (by positivity)
  filter_upwards [hv, h0, Metric.tendsto_nhds.1 hd (ε / (4 * s)) (by positivity),
    hp (δ * s' ^ m) (by positivity)] with a hva h0a hda hpa u hu
  set w : ℂ → ℂ := dslope (v a) 0 with hw
  have hball : ball (0 : ℂ) s ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hs
  have hwd : DifferentiableOn ℂ w (ball 0 s) := (Complex.differentiableOn_dslope hball).2 hva
  have hwv : ∀ z, v a z = z * w z := fun z => by
    have := sub_smul_dslope (v a) 0 z
    rw [h0a, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hpow : ∀ z ∈ closedBall (0 : ℂ) s', ‖w z ^ m - 1‖ ≤ δ := fun z hz => by
    have hcl : DiffContOnCl ℂ (fun z => w z ^ m - 1) (ball 0 s') := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hs'0.ne']
      exact ((hwd.mono (closedBall_subset_ball hs')).pow m).sub_const 1
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl (fun x hx => ?_)
      (by rwa [closure_ball _ hs'0.ne'])
    rw [frontier_ball _ hs'0.ne', mem_sphere_zero_iff_norm] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hx ▸ hs'0)
    have h1 := hpa x (by rw [mem_ball_zero_iff, hx]; exact hs')
    rw [dist_comm, dist_eq_norm, hwv, mul_pow, ← mul_sub_one, norm_mul, norm_pow, hx,
      mul_comm] at h1
    exact (lt_of_mul_lt_mul_right h1 (by positivity)).le
  have hder : ∀ z ∈ ball (0 : ℂ) t', ‖deriv w z‖ ≤ 4 * (δ / (s' - t')) := fun z hz => by
    have hsub : closedBall z (s' - t') ⊆ closedBall 0 s' := by
      refine closedBall_subset_closedBall' ?_
      have := (mem_ball.1 hz).le
      linarith
    have hwz : DifferentiableAt ℂ w z := hwd.differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (hts'.trans hs').le hz))
    have h1 : ‖deriv (fun z => w z ^ m - 1) z‖ ≤ δ / (s' - t') :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hst
        (((((hwd.mono (closedBall_subset_ball hs')).pow m).sub_const 1).mono
          hsub).diffContOnCl_ball Subset.rfl)
        fun x hx => hpow x (hsub (sphere_subset_closedBall hx))
    have h2 : deriv (fun z => w z ^ m - 1) z = m * w z ^ (m - 1) * deriv w z :=
      ((hwz.hasDerivAt.pow m).sub_const 1).deriv
    have h3 := hpow z (ball_subset_closedBall (ball_subset_ball hts'.le hz))
    have h4 : (1 : ℝ) / 2 ≤ ‖w z‖ ^ m := by
      have := norm_sub_norm_le (1 : ℂ) (w z ^ m)
      rw [norm_one, norm_sub_rev, norm_pow] at this
      linarith [min_le_left (1 / 2 : ℝ) (ε * (s' - t') / (16 * s * s))]
    have h5 : ‖w z‖ ≤ 2 := by
      by_contra! h
      have h6 : ‖w z ^ m‖ ≤ ‖w z ^ m - 1‖ + 1 := by
        simpa using norm_sub_norm_le (w z ^ m) 1
      have h7 : (2 : ℝ) ≤ ‖w z‖ ^ m := h.le.trans (le_self_pow₀ (one_lt_two.trans h).le hm)
      rw [norm_pow] at h6
      linarith [min_le_left (1 / 2 : ℝ) (ε * (s' - t') / (16 * s * s))]
    have h6 : (1 : ℝ) / 4 ≤ ‖w z‖ ^ (m - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [Nat.succ_sub_one]
      rw [pow_succ] at h4
      nlinarith [pow_nonneg (norm_nonneg (w z)) k]
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hm)
    rw [h2, norm_mul, norm_mul, norm_pow, Complex.norm_natCast] at h1
    have h7 : (1 / 4 : ℝ) ≤ m * ‖w z‖ ^ (m - 1) := by nlinarith
    nlinarith [norm_nonneg (deriv w z)]
  have hut : u ∈ ball (0 : ℂ) t' := ball_subset_ball ((le_max_right _ _).trans ht'.le) hu
  have hw0 : ‖w u - w 0‖ ≤ 4 * (δ / (s' - t')) * ‖u - 0‖ :=
    (convex_ball (0 : ℂ) t').norm_image_sub_le_of_norm_deriv_le (fun z hz => hwd.differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (hts'.trans hs').le hz))) hder
      (mem_ball_self ht'0) hut
  have hus : ‖u‖ < s := (mem_ball_zero_iff.1 hut).trans (hts'.trans hs')
  have hw1 : ‖w 0 - 1‖ < ε / (4 * s) := by
    rwa [hw, dslope_same, ← dist_eq_norm]
  have h8 : 4 * (δ / (s' - t')) * ‖u - 0‖ ≤ ε / (4 * s) := by
    have h9 : δ / (s' - t') ≤ ε / (16 * s * s) := by
      rw [div_le_iff₀ hst]
      calc δ ≤ _ := min_le_right _ _
        _ = _ := by ring
    rw [sub_zero]
    calc 4 * (δ / (s' - t')) * ‖u‖ ≤ 4 * (ε / (16 * s * s)) * s := by gcongr
      _ = ε / (4 * s) := by field_simp; ring
  have h10 : ‖w u - 1‖ < ε / (2 * s) := by
    calc ‖w u - 1‖ ≤ ‖w u - w 0‖ + ‖w 0 - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / (4 * s) + ε / (4 * s) := add_lt_add_of_le_of_lt (hw0.trans h8) hw1
      _ = ε / (2 * s) := by ring
  rw [id, dist_comm, dist_eq_norm, hwv, ← mul_sub_one, norm_mul]
  calc ‖u‖ * ‖w u - 1‖ ≤ s * (ε / (2 * s)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

variable {n : ℕ} {μ : Fin n → ℕ} {α : Type*} {l : Filter α} {P : α → PolarMap μ} {R : ℝ}
  {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}

/-- **The roots converge.**  Let holomorphic maps `k a` of a disc into the curves of polar maps send
`0` to the pole `i`, let the polar maps be near `u ^ (-μ i)` there, and let `k a` have nearly the
same derivative at `0` as the root.  Then `k a` is the root at a point near `u`. -/
theorem PolarMap.exists_tendsto_root (hR : 0 < R) (hD : ∀ a, (P a).IsRoots R (D a)) {i : Fin n}
    {s t : ℝ} (hs : 0 < s) (hsR : s ^ μ i < R) (ht : t < s) {k : ∀ a, ℂ → (P a).curve.carrier}
    (hk : ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (k a) (ball 0 s) ∧ k a 0 = (P a).curve.mark i)
    {c : α → ℂ} (hc : Tendsto c l (𝓝 1))
    (hkc : ∀ᶠ a in l, curveDeriv (k a) 0 1 = c a * curveDeriv (D a i) 0 1) {G : α → ℂ → ℂ}
    (hG : ∀ᶠ a in l, ∀ u ∈ ball (0 : ℂ) s,
      (P a).toFun (k a u) = sphereInv ((G a u : ℂ) : OnePoint ℂ))
    (hlim : TendstoUniformlyOn G (fun u => u ^ μ i) l (ball 0 s)) :
    ∃ g : α → ℂ → ℂ, TendstoUniformlyOn g id l (ball 0 t) ∧ ∀ᶠ a in l,
      DifferentiableOn ℂ (g a) (ball 0 s) ∧
        ∀ u ∈ ball (0 : ℂ) s, g a u ∈ rootDisc (μ i) R ∧ D a i (g a u) = k a u := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨fun _ => id, by simp [tendstoUniformlyOn_iff], by simp⟩
  have hμ : ∀ j, μ j ≠ 0 := fun j => ((P hl.nonempty.some).order_pos j).ne'
  have hU : ∀ j, IsOpen (rootDisc (μ j) R) := fun j => isOpen_rootDisc _ _
  have hdD : ∀ a j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (D a j) (rootDisc (μ j) R) := fun a j u hu =>
    ((hD a).isLocalDiffeomorphAt j u hu).contMDiffAt.mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt
  have h0 : ∀ j, (0 : ℂ) ∈ rootDisc (μ j) R := fun j => by
    rwa [mem_rootDisc, norm_zero, zero_pow (hμ j)]
  choose e hes het hesymm heD hed hed' using fun a =>
    RiemannSurfaceInjective.exists_chart (hU i) (hdD a i) ((hD a).injOn i)
  have key : ∀ᶠ a in l, ∀ u ∈ ball (0 : ℂ) s, k a u ∈ D a i '' rootDisc (μ i) R := by
    filter_upwards [hk, hG, Metric.tendstoUniformlyOn_iff.1 hlim (R - s ^ μ i) (sub_pos.2 hsR)]
      with a hka hGa hla
    have hTo : ∀ j, IsOpen (D a j '' rootDisc (μ j) R) := fun j =>
      RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hU j) (hdD a j)
        ((hD a).injOn j)
    have hTd : ∀ j j' y, y ∈ D a j '' rootDisc (μ j) R → y ∈ D a j' '' rootDisc (μ j') R →
        j = j' := fun j j' y hj hj' =>
      by_contra fun h => disjoint_left.1 ((hD a).disjoint h) hj hj'
    have h : ∀ y ∈ k a '' ball 0 s, ∃ j ∈ univ, y ∈ D a j '' rootDisc (μ j) R := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j, hj⟩ := (hD a).exists_apply_eq (k a u) (by
        rw [hGa u hu, sphereInv_sphereInv, coe_mem_sphereDisc]
        have h1 := hla u hu
        rw [dist_comm, dist_eq_norm] at h1
        have h2 : ‖u ^ μ i‖ ≤ s ^ μ i := by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg u) (mem_ball_zero_iff.1 hu).le _
        have h3 := norm_sub_norm_le (G a u) (u ^ μ i)
        linarith)
      exact ⟨j, mem_univ j, hj⟩
    obtain ⟨j, -, hj⟩ := exists_subset_of_isPreconnected
      ((convex_ball _ _).isPreconnected.image _ hka.1.continuousOn)
      ⟨_, 0, mem_ball_self hs, rfl⟩ (fun j _ => hTo j) (fun j _ j' _ y => hTd j j' y) h
    obtain rfl : j = i := hTd j i _ (hj ⟨0, mem_ball_self hs, hka.2⟩)
      ⟨0, h0 i, (hD a).apply_zero i⟩
    exact fun u hu => hj ⟨u, hu, rfl⟩
  have hg : ∀ᶠ a in l, DifferentiableOn ℂ (fun u => e a (k a u)) (ball 0 s) ∧
      ∀ u ∈ ball (0 : ℂ) s, e a (k a u) ∈ rootDisc (μ i) R ∧ D a i (e a (k a u)) = k a u := by
    filter_upwards [hk, key] with a hka hkey
    refine ⟨mdifferentiableOn_iff_differentiableOn.1 ((hed a).comp hka.1 fun u hu =>
      hes a ▸ hkey u hu), fun u hu => ⟨?_, ?_⟩⟩
    · rw [← het a]
      exact (e a).map_source (hes a ▸ hkey u hu)
    · rw [← hesymm a]
      exact (e a).left_inv (hes a ▸ hkey u hu)
  refine ⟨fun a u => e a (k a u), tendstoUniformlyOn_id_of_pow (hμ i) hs ht
    (hg.mono fun a ha => ha.1) ?_ (hc.congr' ?_) (hlim.congr ?_), hg⟩
  · filter_upwards [hk] with a hka
    rw [hka.2, ← (hD a).apply_zero i, heD a 0 (h0 i)]
  · filter_upwards [hk, hkc, hg] with a hka hca hga
    have h1 : e a (k a 0) = 0 := by rw [hka.2, ← (hD a).apply_zero i, heD a 0 (h0 i)]
    have hb : ball (0 : ℂ) s ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hs
    have hD0 := (hdD a i).mdifferentiableAt ((hU i).mem_nhds (h0 i))
    have h3 : k a =ᶠ[𝓝 0] D a i ∘ fun u => e a (k a u) := by
      filter_upwards [hb] with u hu using (hga.2 u hu).2.symm
    have h4 : curveDeriv (k a) 0 1 = deriv (fun u => e a (k a u)) 0 * curveDeriv (D a i) 0 1 := by
      have h5 := curveDeriv_comp_at (f := fun u => e a (k a u)) (f' := D a i) (x := (0 : ℂ))
        (by rwa [h1]) (mdifferentiableAt_iff_differentiableAt.2 (hga.1.differentiableAt hb)) 1
      rw [h1, curveDeriv, ← h3.mfderiv_eq] at h5
      refine h5.trans ?_
      rw [← smul_eq_mul, ← _root_.map_smul, smul_eq_mul, mul_one]
      refine congrArg (curveDeriv (D a i) 0) ?_
      exact DFunLike.congr_fun (mfderiv_eq_fderiv (f := fun u => e a (k a u)) (x := 0)) (1 : ℂ)
    have h6 : curveDeriv (D a i) 0 1 ≠ 0 := fun h => one_ne_zero (α := ℂ)
      ((((hD a).isLocalDiffeomorphAt i 0 (h0 i)).mfderivToContinuousLinearEquiv
        (by simp)).injective (h.trans (map_zero _).symm))
    exact mul_right_cancel₀ h6 (hca.symm.trans h4)
  · filter_upwards [hG, hg] with a hGa hga u hu
    have h1 := (hD a).toFun_apply i _ (hga.2 u hu).1
    rw [(hga.2 u hu).2, hGa u hu] at h1
    exact OnePoint.coe_injective (sphereInvHomeomorph.injective h1)

end GromovWitten
