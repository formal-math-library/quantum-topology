/-
Continuation of the roots of polar maps along connected sets.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Roots

/-!
# Continuation of roots

A branch of the root of a function is fixed on a connected set by its value at one point.  So when
functions converge on such a set, their roots converge on the whole set if they converge at one
point.  For polar maps this carries the convergence of the roots from a pole to the ring at the end
of the root disc, along a path that avoids the places where discs are glued in.

## Main results

* `GromovWitten.tendstoUniformlyOn_of_pow`: roots of converging functions.
* `GromovWitten.PolarMap.exists_tendstoUniformlyOn_root`: the roots of polar maps.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- Roots of converging functions on a connected set converge when they do so at one point. -/
theorem tendstoUniformlyOn_of_pow {α T : Type*} [TopologicalSpace T] {l : Filter α} {K : Set T}
    (hK : IsPreconnected K) {m : ℕ} (hm : m ≠ 0) {φ : α → T → ℂ} {φ₀ : T → ℂ}
    (hφ : ∀ᶠ a in l, ContinuousOn (φ a) K) (hφ₀ : ContinuousOn φ₀ K) {δ B : ℝ} (hδ : 0 < δ)
    (hδB : ∀ x ∈ K, δ ≤ ‖φ₀ x‖ ∧ ‖φ₀ x‖ ≤ B)
    (hpow : TendstoUniformlyOn (fun a x => φ a x ^ m) (fun x => φ₀ x ^ m) l K) {x₀ : T}
    (hx₀ : x₀ ∈ K) (hbase : Tendsto (fun a => φ a x₀) l (𝓝 (φ₀ x₀))) :
    TendstoUniformlyOn φ φ₀ l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hpow ⊢
  intro ε hε
  have hB : 0 < B := hδ.trans_le ((hδB x₀ hx₀).1.trans (hδB x₀ hx₀).2)
  -- a circle round `1` without roots of unity
  obtain ⟨ε', hε', hroot⟩ : ∃ ε' ∈ Ioo 0 (ε / B), ∀ q ∈ sphere (1 : ℂ) ε', q ^ m ≠ 1 := by
    have hfin : {q : ℂ | q ^ m = 1}.Finite := by
      refine (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.subset fun q hq => ?_
      exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm) _).2 hq
    obtain ⟨ε', h1, h2⟩ := ((Ioo_infinite (div_pos hε hB)).sdiff
      (hfin.image fun q => dist q 1)).nonempty
    exact ⟨ε', h1, fun q hq h => h2 ⟨q, h, hq⟩⟩
  obtain ⟨η, hη, hηs⟩ : ∃ η > 0, ∀ q ∈ sphere (1 : ℂ) ε', η ≤ ‖q ^ m - 1‖ := by
    have hc : ContinuousOn (fun q : ℂ => ‖q ^ m - 1‖) (sphere 1 ε') := by fun_prop
    obtain ⟨q, hq, hmin⟩ := (isCompact_sphere (1 : ℂ) ε').exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hε'.1.le) hc
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hroot q hq)), fun p hp => hmin hp⟩
  have hne : ∀ x ∈ K, φ₀ x ≠ 0 := fun x hx => norm_pos_iff.1 (hδ.trans_le (hδB x hx).1)
  have h0 : Tendsto (fun a => φ a x₀ / φ₀ x₀) l (𝓝 1) := by
    simpa [div_self (hne x₀ hx₀)] using hbase.div_const (φ₀ x₀)
  filter_upwards [hφ, hpow _ (mul_pos hη (pow_pos hδ m)), h0.eventually (ball_mem_nhds 1 hε'.1)]
    with a ha hpa h0a x hx
  have hq : ∀ y ∈ K, dist (φ a y / φ₀ y) 1 ≠ ε' := fun y hy h => by
    have h1 := hηs _ h
    have h2 : ‖(φ a y / φ₀ y) ^ m - 1‖ = ‖φ₀ y ^ m - φ a y ^ m‖ / ‖φ₀ y‖ ^ m := by
      rw [div_pow, div_sub_one (pow_ne_zero m (hne y hy)), norm_div, norm_pow, norm_sub_rev]
    have h3 := hpa y hy
    rw [dist_eq_norm] at h3
    rw [h2, le_div_iff₀ (pow_pos (hδ.trans_le (hδB y hy).1) m)] at h1
    have h4 : η * δ ^ m ≤ η * ‖φ₀ y‖ ^ m := by
      gcongr
      exact (hδB y hy).1
    linarith
  have hlt : dist (φ a x / φ₀ x) 1 < ε' := by
    by_contra hge
    have hcont : ContinuousOn (fun y => dist (φ a y / φ₀ y) 1) K :=
      continuous_dist.comp_continuousOn ((ha.div hφ₀ hne).prodMk continuousOn_const)
    obtain ⟨y, hy, h⟩ := hK.intermediate_value hx₀ hx hcont
      ⟨(mem_ball.1 h0a).le, not_lt.1 hge⟩
    exact hq y hy h
  have h5 : dist (φ₀ x) (φ a x) = ‖φ₀ x‖ * dist (φ a x / φ₀ x) 1 := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_mul, mul_sub, mul_div_cancel₀ _ (hne x hx), mul_one,
      norm_sub_rev]
  rw [h5]
  calc ‖φ₀ x‖ * dist (φ a x / φ₀ x) 1 ≤ B * dist (φ a x / φ₀ x) 1 := by
        gcongr
        exact (hδB x hx).2
    _ < B * (ε / B) := by
        gcongr
        exact hlt.trans hε'.2
    _ = ε := mul_div_cancel₀ _ hB.ne'

variable {n : ℕ} {μ : Fin n → ℕ}

/-- **Roots along a connected set.**  Let points `κ a u` of the polar maps `P a` depend continuously
on `u` in a connected compact set without `0`, and let `1 / P a` at `κ a u` tend to `u ^ μ i`.  If
the parameters of the roots at these points tend to `u` for one `u`, then they do so uniformly. -/
theorem PolarMap.exists_tendstoUniformlyOn_root {α : Type*} {l : Filter α}
    {P : α → PolarMap μ} {R : ℝ} {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
    (hD : ∀ a, (P a).IsRoots R (D a)) (hR : 0 < R) {i : Fin n} {K : Set ℂ}
    (hK : IsPreconnected K) (hKc : IsCompact K) (hKR : K ⊆ rootDisc (μ i) R) (h0 : (0 : ℂ) ∉ K)
    {κ : ∀ a, ℂ → (P a).curve.carrier} (hκ : ∀ᶠ a in l, ContinuousOn (κ a) K) {G : α → ℂ → ℂ}
    (hG : ∀ᶠ a in l, ∀ u ∈ K, (P a).toFun (κ a u) = sphereInv (G a u : OnePoint ℂ))
    (hlim : TendstoUniformlyOn G (fun u => u ^ μ i) l K) {u₀ : ℂ} (hu₀ : u₀ ∈ K) {v : α → ℂ}
    (hv : Tendsto v l (𝓝 u₀)) (hbase : ∀ᶠ a in l, κ a u₀ = D a i (v a)) :
    ∃ g : α → ℂ → ℂ, TendstoUniformlyOn g id l K ∧
      ∀ᶠ a in l, ∀ u ∈ K, g a u ∈ rootDisc (μ i) R ∧ κ a u = D a i (g a u) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨fun _ => id, by simp [TendstoUniformlyOn], by simp⟩
  have hμ : μ i ≠ 0 := by
    obtain ⟨a⟩ := hl.nonempty
    exact ((P a).order_pos i).ne'
  have hUo : ∀ j, IsOpen (rootDisc (μ j) R) := fun j => by
    obtain ⟨a⟩ := hl.nonempty
    rw [rootDisc_eq_ball ((P a).order_pos j).ne' hR.le]
    exact isOpen_ball
  have hd : ∀ a j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (D a j) (rootDisc (μ j) R) := fun a j u hu =>
    ((hD a).isLocalDiffeomorphAt j u hu).contMDiffAt.mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt
  choose e hes _h1 _h2 heD using fun a =>
    RiemannSurfaceInjective.exists_chart (hUo i) (hd a i) ((hD a).injOn i)
  -- the values `1 / P` are in the end small enough
  obtain ⟨R', hR', hKR'⟩ : ∃ R' < R, ∀ u ∈ K, ‖u‖ ^ μ i ≤ R' := by
    obtain ⟨u, hu, hmax⟩ := hKc.exists_isMaxOn ⟨u₀, hu₀⟩
      (f := fun u => ‖u‖ ^ μ i) (by fun_prop)
    exact ⟨_, hKR hu, fun v hv => hmax hv⟩
  have hG' : ∀ᶠ a in l, ∀ u ∈ K, ‖G a u‖ < R := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim _ (sub_pos.2 hR')] with a ha u hu
    have h1 := ha u hu
    have h2 := norm_le_norm_add_norm_sub' (G a u) (u ^ μ i)
    rw [dist_eq_norm, norm_sub_rev] at h1
    have h3 := hKR' u hu
    rw [← norm_pow] at h3
    linarith
  have hv' : ∀ᶠ a in l, v a ∈ rootDisc (μ i) R := hv.eventually ((hUo i).mem_nhds (hKR hu₀))
  have key : ∀ᶠ a in l, ∀ u ∈ K, κ a u ∈ D a i '' rootDisc (μ i) R := by
    filter_upwards [hκ, hG, hG', hbase, hv'] with a ha hGa hGa' hba hva
    have hcov : ∀ y ∈ κ a '' K, ∃ j ∈ univ, y ∈ D a j '' rootDisc (μ j) R := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j, hj⟩ := (hD a).exists_apply_eq (κ a u) (by
        rw [hGa u hu, sphereInv_sphereInv]
        exact ⟨_, mem_ball_zero_iff.2 (hGa' u hu), rfl⟩)
      exact ⟨j, mem_univ j, hj⟩
    obtain ⟨j, -, hj⟩ := exists_subset_of_isPreconnected (hK.image _ ha) ⟨_, u₀, hu₀, rfl⟩
      (fun j _ => RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hUo j)
        (hd a j) ((hD a).injOn j))
      (fun j _ k _ y hj hk => by_contra fun h => disjoint_left.1 ((hD a).disjoint h) hj hk) hcov
    obtain rfl : j = i := by_contra fun h => disjoint_left.1 ((hD a).disjoint h)
      (hj ⟨u₀, hu₀, rfl⟩) (hba ▸ ⟨_, hva, rfl⟩)
    exact fun u hu => hj ⟨u, hu, rfl⟩
  have hg : ∀ᶠ a in l, ∀ u ∈ K, e a (κ a u) ∈ rootDisc (μ i) R ∧ κ a u = D a i (e a (κ a u)) ∧
      e a (κ a u) ^ μ i = G a u := by
    filter_upwards [key, hG] with a ha hGa u hu
    obtain ⟨w, hw, hwu⟩ := ha u hu
    have h1 : e a (κ a u) = w := by rw [← hwu, (heD a).1 w hw]
    rw [h1]
    refine ⟨hw, hwu.symm, ?_⟩
    have h2 := (hD a).toFun_apply i w hw
    rw [hwu, hGa u hu] at h2
    exact OnePoint.coe_injective (sphereInvHomeomorph.injective h2.symm)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ u ∈ K, δ ≤ ‖u‖ := by
    obtain ⟨u, hu, hmin⟩ := hKc.exists_isMinOn ⟨u₀, hu₀⟩ continuous_norm.continuousOn
    exact ⟨_, norm_pos_iff.2 fun h => h0 (h ▸ hu), fun v hv => hmin hv⟩
  obtain ⟨B, hB⟩ := hKc.isBounded.exists_norm_le
  refine ⟨fun a u => e a (κ a u), tendstoUniformlyOn_of_pow hK hμ (φ₀ := id) ?_ continuousOn_id hδ
    (fun u hu => ⟨hδK u hu, hB u hu⟩) ?_ hu₀ ?_,
    hg.mono fun a ha u hu => ⟨(ha u hu).1, (ha u hu).2.1⟩⟩
  · filter_upwards [hκ, key] with a ha hka
    exact (e a).continuousOn.comp ha fun u hu => hes a ▸ hka u hu
  · exact hlim.congr (hg.mono fun a ha u hu => (ha u hu).2.2.symm)
  · refine hv.congr' ?_
    filter_upwards [hbase, hv'] with a ha hva
    rw [ha, (heD a).1 _ hva]

end GromovWitten
