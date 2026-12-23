/-
Isotopy extension for ribbons in space.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.PieceExtension
import Canon.Lemmas.Skein.Wall.RibbonTube
import Canon.Lemmas.Tangle.FramingClass

/-!
# Isotopy extension for ribbons

A smooth family of embedded curves in space with framings, arcs and closed curves, is carried along
by a family of diffeomorphisms of space.  These can be chosen so that they also carry the short
segments along the framing vectors, and so the thin ribbons of the framed curves.

## Main definitions

* `FurtherNotions.tube`: the tube along a framed curve.

## Main results

* `FurtherNotions.exists_supportedFamily_of_ribbons`
-/

open Set Function Filter Topology TangleB
open scoped ContDiff

noncomputable section

namespace FurtherNotions

/-- The tube along the curve `γ` with the framing `ν`: the second coordinate runs along the framing
vectors and the third one perpendicular to them and to the curve. -/
def tube (γ ν : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  γ p.1 + p.2.1 • ν p.1 + p.2.2 • cross (deriv γ p.1) (ν p.1)

/-- The tube is an immersion along the curve. -/
theorem bijective_fderiv_tube {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    {t : ℝ} (h : LinearIndependent ℝ ![deriv γ t, ν t]) :
    Bijective (fderiv ℝ (tube γ ν) (t, 0)) := by
  have h1 : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → HasFDerivAt (fun p : ℝ × ℝ × ℝ => f p.1)
      ((fderiv ℝ f t).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (t, 0) := fun hf =>
    ((hf.differentiable (by simp) t).hasFDerivAt).comp (t, (0 : ℝ × ℝ)) hasFDerivAt_fst
  have hμ : ContDiff ℝ ∞ fun t => cross (deriv γ t) (ν t) :=
    Curve.contDiff_cross_comp (contDiff_infty_iff_deriv.1 hγ).2 hν
  have h5 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, 0) :=
    hasFDerivAt_fst.comp (t, (0 : ℝ × ℝ)) hasFDerivAt_snd
  have h6 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, 0) :=
    hasFDerivAt_snd.comp (t, (0 : ℝ × ℝ)) hasFDerivAt_snd
  have h2 : HasFDerivAt (tube γ ν) _ (t, 0) :=
    ((h1 hγ).add (h5.smul (h1 hν))).add (h6.smul (h1 hμ))
  have h3 : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (tube γ ν) (t, 0) v =
      v.1 • deriv γ t + v.2.1 • ν t + v.2.2 • cross (deriv γ t) (ν t) := fun v => by
    rw [h2.fderiv]
    simp
  have h4 : Injective (fderiv ℝ (tube γ ν) (t, 0)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [h3] at hv
    have h7 := congrArg (dotL (cross (deriv γ t) (ν t))) hv
    simp only [map_add, map_smul, dotL_cross_left, dotL_cross_right, smul_eq_mul, mul_zero,
      zero_add, map_zero] at h7
    have h8 := (mul_eq_zero.1 h7).resolve_right (dotL_cross_self_pos h).ne'
    rw [h8, zero_smul, add_zero] at hv
    obtain ⟨h9, h10⟩ := LinearIndependent.pair_iff.1 h _ _ hv
    exact Prod.ext h9 (Prod.ext h10 h8)
  exact ⟨h4, LinearMap.injective_iff_surjective.1 h4⟩

/-- **Isotopy extension for ribbons.**  Let `γ u i` be a smooth family of embedded curves in space
with framings `ν u i`, arcs with the parameter interval `[0, 1]` or closed curves with period `1`.
Suppose that every point moves inside the open set `O` or stands still together with the points
near it.  Then a family of diffeomorphisms supported in `O` carries the points near the curves at
the time `0` to those at the time `1`, and short segments along framing vectors to such
segments. -/
theorem exists_supportedFamily_of_ribbons {ι : Type*} [Finite ι] {γ ν : ℝ → ι → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 i p.2)
    (hν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 i p.2) {P : ι → ℝ}
    (hP : ∀ u i, Periodic (γ u i) (P i) ∧ Periodic (ν u i) (P i))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      γ u i t = γ u j t' → i = j ∧ ∃ k : ℤ, t' = t + k * P i)
    (hli : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (γ u i) t, ν u i t])
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hmaps : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc (0 : ℝ) 1, γ u i t ∈ O) ∨
      ∀ᶠ t' in 𝓝 t, ∀ u, γ u i t' = γ 0 i t' ∧ ν u i t' = ν 0 i t') :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ ε₀ →
        Θ 1 (γ 0 i t + r • ν 0 i t) = γ 1 i t + r • ν 1 i t := by
  let e : ℝ → ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u i => tube (γ u i) (ν u i)
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ {0}
  have he : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => e p.1 i p.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
    have h2 := (hγ i).comp h1
    have h3 := (hν i).comp h1
    have h4 := Curve.contDiff_cross_comp
      ((Skein.contDiff_deriv_uncurry (g := fun u => γ u i) (hγ i)).comp h1) h3
    exact (h2.add ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1).smul h3)).add
      ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2).smul h4)
  have hγ' : ∀ u i, ContDiff ℝ ∞ (γ u i) := fun u i =>
    (hγ i).comp (contDiff_const.prodMk contDiff_id)
  have hν' : ∀ u i, ContDiff ℝ ∞ (ν u i) := fun u i =>
    (hν i).comp (contDiff_const.prodMk contDiff_id)
  have hcore : ∀ u i t, e u i (t, 0) = γ u i t := fun u i t => by simp [e, tube]
  have hper : ∀ u i (k : ℤ) (p : ℝ × ℝ × ℝ), e u i (p.1 + k * P i, p.2) = e u i p :=
    fun u i k p => by
      have h1 : ∀ t, γ u i (t + k * P i) = γ u i t := (hP u i).1.int_mul k
      have h2 : deriv (γ u i) (p.1 + k * P i) = deriv (γ u i) p.1 := by
        rw [← deriv_comp_add_const]
        simp only [h1]
      simp only [e, tube, h1, h2, (hP u i).2.int_mul k p.1]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ K, Bijective (fderiv ℝ (e u i) x) := by
    rintro u hu i ⟨t, x⟩ ⟨ht, hx⟩
    obtain rfl : x = 0 := hx
    exact bijective_fderiv_tube (hγ' u i) (hν' u i) (hli u hu i t ht)
  obtain ⟨Θ, hΘ, hev⟩ := exists_supportedFamily_of_pieces he (K := fun _ => K)
    (fun _ => isCompact_Icc.prod isCompact_singleton) hder
    (by
      rintro u hu i j ⟨t, x⟩ ⟨ht, hx⟩ ⟨t', x'⟩ ⟨ht', hx'⟩ h
      obtain rfl : x = 0 := hx
      obtain rfl : x' = 0 := hx'
      rw [hcore, hcore] at h
      obtain ⟨rfl, k, rfl⟩ := hinj u hu i j t ht t' ht' h
      exact (hper 0 i k (t, 0)).symm)
    (by
      rintro i j ⟨t, x⟩ ⟨ht, hx⟩ ⟨t', x'⟩ ⟨ht', hx'⟩ h
      obtain rfl : x = 0 := hx
      obtain rfl : x' = 0 := hx'
      rw [hcore, hcore] at h
      obtain ⟨rfl, k, rfl⟩ := hinj 0 h0 i j t ht t' ht' h
      have h1 : ContDiff ℝ ∞ (e 0 i) := (he i).comp (contDiff_const.prodMk contDiff_id)
      obtain ⟨g, -, hg, -⟩ := exists_localInverse_of_bijective_fderiv h1.contDiffAt
        (hder 0 h0 i (t, 0) ⟨ht, rfl⟩)
      have h2 : Tendsto (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (p.2.1 - k * P i, p.2.2))
          (𝓝 ((t, 0), (t + k * P i, 0))) (𝓝 (t, 0)) := by
        have : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (p.2.1 - k * P i, p.2.2) := by
          fun_prop
        simpa using this.tendsto ((t, 0), (t + k * P i, 0))
      filter_upwards [continuous_fst.continuousAt.eventually hg, h2.eventually hg] with p hp hp' h u
      have h3 := hper u i k (p.2.1 - k * P i, p.2.2)
      have h4 := hper 0 i k (p.2.1 - k * P i, p.2.2)
      simp only [sub_add_cancel, Prod.mk.eta] at h3 h4
      rw [h3, ← hp', ← h4, ← h, hp])
    hO
    (by
      rintro i ⟨t, x⟩ ⟨ht, hx⟩
      obtain rfl : x = 0 := hx
      refine (hmaps i t ht).imp (fun h u hu => by rw [hcore]; exact h u hu) fun h => ?_
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_eventually_nhds.2 h)]
        with p hp u
      have h1 : γ u i =ᶠ[𝓝 p.1] γ 0 i := hp.mono fun t ht => (ht u).1
      simp only [e, tube, h1.eq_of_nhds, h1.deriv_eq, (hp.self_of_nhds u).2])
  refine ⟨Θ, hΘ, ?_⟩
  have h1 : ∀ i, ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ) 1) ×ˢ 𝓝 (0 : ℝ × ℝ), Θ 1 (e 0 i x) = e 1 i x := fun i => by
    have := hev i
    rwa [isCompact_Icc.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at this
  choose pa hpa pb hpb hp using fun i => eventually_prod_iff.1 (h1 i)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hpb)
  refine ⟨ε / 2, half_pos hε, fun i t ht r hr => ?_⟩
  have h3 := hp i (subset_of_mem_nhdsSet (hpa i) ht) (h2 (y := (r, 0)) (by
    simp only [dist_zero_right, Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_lt (hr.trans_lt (half_lt_self hε)) hε) i)
  simpa [e, tube] using h3

end FurtherNotions

end
