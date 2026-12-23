/-
Central curves of the bands of a tangle, and transversality of curves with the same points.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Skein.TangleLift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Central curves of bands

A framed link is given by the points of its bands, so its central curves depend on a choice.  This
file says what all choices have in common.

* `Published2.TransverseTangle.exists_equiv_band`: the bands are the same up to order.
* `Published2.TransverseTangle.exists_core_eq`: the central curves cross every segment across a
  band.
* `Published2.TransverseTangle.isTangleParam_of_isBandFamily`: closed bands form a tangle.
* `Published2.TransverseTangle.isTransverseAtB_of_mem_range`: if a curve that runs inside a simple
  closed curve crosses a subset transversally, so does the simple closed curve.
-/

open scoped Manifold ContDiff Topology
open Set Skein

namespace Published2.TransverseTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The bands of a family are the bands of the system.**  If a system of bands has the same points
as a family of closed bands, then it has no arcs, and its bands are those of the family in some
order. -/
theorem exists_equiv_band [T2Space M] [IsManifold I ∞ M] {n n' m : ℕ} {b : Fin n → ℝ × ℝ → M}
    {c : Fin n' → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (h : IsBandSystem I c a) (he : bandSet b = bandSystemSet c a) :
    ∃ e : Fin n ≃ Fin n', ∀ i, band b i = band c (e i) := by
  have hset : bandSet b = bandSet c := by
    refine he.trans (union_eq_left.2 (iUnion_subset fun j => ?_))
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨by norm_num, by norm_num⟩
    obtain ⟨i, s, t, ht, hx⟩ : a j (0, 0) ∈ bandSet b :=
      he ▸ Or.inr (mem_iUnion.2 ⟨j, _, h0, rfl⟩)
    have h1 : a j (0, 0) ∈ I.boundary M := (h.2.2.2.2.1 j _ h0).2 (Or.inl rfl)
    rw [← hx, ← I.compl_interior] at h1
    exact absurd (hb.2.2.2.2 i s t ht) h1
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at hset
  exact FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band h.1.isConnected_band
    (fun i => (h.1.isCompact_band i).isClosed) h.1.pairwise_disjoint_band hset

/-- **Central curves cross the segments across the bands.**  If a system of bands has the same
points as a family of closed bands, then every segment across a band of the family has a point on a
central curve of the system, which is a closed curve. -/
theorem exists_core_eq [T2Space M] [IsManifold I ∞ M] {n n' m : ℕ} {b : Fin n → ℝ × ℝ → M}
    {c : Fin n' → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (h : IsBandSystem I c a) (he : bandSet b = bandSystemSet c a) (i : Fin n) (s : ℝ) :
    ∃ j, ∃ s' ∈ Ico (0 : ℝ) 1, ∃ t ∈ Icc (-1 : ℝ) 1, c j (s', 0) = b i (s, t) := by
  obtain ⟨e, he⟩ := exists_equiv_band hb h he
  have hcont : ContinuousOn (fun t => bandHeight c (e i) (b i (s, t))) (Icc (-1) 1) :=
    (hb.continuousOn_bandHeight h.1 (he i).subset).comp
      (by fun_prop : Continuous fun t : ℝ => (s, t)).continuousOn fun t ht => ⟨mem_univ _, ht⟩
  obtain ⟨t, ht, h0⟩ : (0 : ℝ) ∈ (fun t => bandHeight c (e i) (b i (s, t))) '' Icc (-1) 1 := by
    rcases hb.bandHeight_edges h.1 (he i) with h1 | h1
    · exact intermediate_value_Icc (by norm_num) hcont
        (by rw [(h1 s).1, (h1 s).2]; constructor <;> norm_num)
    · exact intermediate_value_Icc' (by norm_num) hcont
        (by rw [(h1 s).1, (h1 s).2]; constructor <;> norm_num)
  obtain ⟨-, s', hs'⟩ := exists_apply_bandHeight (b := c) (i := e i) (x := b i (s, t))
    (he i ▸ ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩)
  have hper : Function.Periodic (fun x => c (e i) (x, 0)) 1 := fun x => h.1.2.1 (e i) x 0
  refine ⟨e i, Int.fract s', ⟨Int.fract_nonneg s', Int.fract_lt_one s'⟩, t, ht, ?_⟩
  have h2 : c (e i) (Int.fract s', 0) = c (e i) (s', 0) := by
    have := hper.sub_int_mul_eq ⌊s'⌋ (x := s')
    simpa using this
  have h0' : bandHeight c (e i) (b i (s, t)) = 0 := h0
  rw [h2, ← hs', h0']

/-- **Closed bands form a tangle without ends.** -/
theorem isTangleParam_of_isBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (X : Set M) (a : Fin 0 → ℝ × ℝ → M × ℝ) :
    IsTangleParam I X b a := by
  have hi : ∀ p ∈ bandSystemSet b a, p ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (M × ℝ) := by
    rintro p (⟨i, s, t, ht, rfl⟩ | hp) h
    · rw [← (I.prod 𝓘(ℝ, ℝ)).compl_interior] at h
      exact h (hb.2.2.2.2 i s t ht)
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  refine ⟨⟨hb, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩,
    fun j => j.elim0, fun j => j.elim0, fun p hp _ _ hb _ _ _ => absurd hb (hi p hp)⟩
  exact disjoint_left.2 fun p _ hp => by
    obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- The set of points of a family of closed bands is a tangle without ends. -/
theorem exists_statedTangle_of_isBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) :
    ∃ K : StatedTangle I (∅ : Set M) Unit, K.1.1 = bandSet b :=
  ⟨⟨(bandSet b, bandEnds Fin.elim0 Fin.elim0), n, 0, b, Fin.elim0, Fin.elim0,
    isTangleParam_of_isBandFamily hb ∅ _, (HalfPlaneBand.bandSystemSet_elim0_right b).symm, rfl⟩,
    rfl⟩

/-- Near the time `t` a curve that runs inside a simple closed curve `γ` only has points of `γ` near
its own point at this time. -/
theorem eventually_mem_image [T2Space M] {γ β : ℝ → M} {s t : ℝ}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1)
    (hs : ∀ x y, γ x = γ y → ∃ k : ℤ, y = x + k)
    (hβ : ContinuousAt β t) (hr : ∀ᶠ x in 𝓝 t, β x ∈ range γ) (h : β t = γ s) {N : Set ℝ}
    (hN : N ∈ 𝓝 s) : ∀ᶠ x in 𝓝 t, β x ∈ γ '' N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have hK : IsClosed (γ '' Icc (s + ε / 2) (s + 1 - ε / 2)) :=
    (isCompact_Icc.image hγ).isClosed
  have hm : β t ∉ γ '' Icc (s + ε / 2) (s + 1 - ε / 2) := by
    rintro ⟨y, hy, e⟩
    obtain ⟨k, hk⟩ := hs s y (h ▸ e.symm)
    rw [hk] at hy
    have h1 : (0 : ℝ) < k := by linarith [hy.1]
    have h2 : (k : ℝ) < 1 := by linarith [hy.2]
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  filter_upwards [hr, hβ.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hm)] with x hx hx'
  obtain ⟨y, hy⟩ := hx
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (one_pos : (0 : ℝ) < 1) y (s - ε / 2)
  have hyk : γ (y + k • (1 : ℝ)) = γ y := by simpa using (hp.int_mul k) y
  refine ⟨y + k • (1 : ℝ), hεN ?_, hyk.trans hy⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  refine ⟨by linarith [hk.1], ?_⟩
  by_contra hlt
  push Not at hlt
  exact hx' ⟨y + k • (1 : ℝ), ⟨by linarith, by linarith [hk.2]⟩, hyk.trans hy⟩

/-- Along a curve with nonzero velocity some function has a nonzero derivative. -/
theorem exists_coordinate [IsManifold I ∞ M] {γ : ℝ → M} {s : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hv : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) ≠ 0) :
    ∃ g : M → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) g (γ s) ∧ ∃ d ≠ 0, HasStrictDerivAt (g ∘ γ) d s := by
  have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (γ s)) (γ s) := contMDiffAt_extChartAt
  have hγc : ContDiffAt ℝ ∞ (extChartAt I (γ s) ∘ γ) s :=
    (hchart.comp s hγ.contMDiffAt).contDiffAt
  have hvc : deriv (extChartAt I (γ s) ∘ γ) s = mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) := by
    rw [(hγ.mdifferentiable (by simp) s).mfderiv]
    simp only [writtenInExtChartAt, Function.comp_def, mfld_simps, fderivWithin_univ]
    exact fderiv_apply_one_eq_deriv.symm
  have hv' : deriv (extChartAt I (γ s) ∘ γ) s ≠ 0 := hvc ▸ hv
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv (extChartAt I (γ s) ∘ γ) s)
    (norm_ne_zero_iff.2 hv')
  have hd : HasDerivAt (ℓ ∘ extChartAt I (γ s) ∘ γ) (ℓ (deriv (extChartAt I (γ s) ∘ γ) s)) s :=
    ℓ.hasFDerivAt.comp_hasDerivAt s (hγc.differentiableAt (by simp)).hasDerivAt
  refine ⟨ℓ ∘ extChartAt I (γ s), ?_, _, ?_,
    (ℓ.contDiff.contDiffAt.comp s hγc).hasStrictDerivAt' hd (by simp)⟩
  · exact ℓ.differentiableAt.mdifferentiableAt.comp _ (hchart.mdifferentiableAt (by simp))
  · rw [hℓ]
    simpa using hv'

/-- **Transversality is a matter of the points of a simple closed curve.**  Let `β` run inside the
simple closed curve `γ` near the time `t`.  If `β` crosses `c` transversally at this time, then so
does `γ` at the same point. -/
theorem isTransverseAtB_of_mem_range [T2Space M] [IsManifold I ∞ M] {γ β : ℝ → M} {c : Set M}
    {s t : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hp : Function.Periodic γ 1)
    (hv : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) ≠ 0) (hs : ∀ x y, γ x = γ y → ∃ k : ℤ, y = x + k)
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) I β t) (hr : ∀ᶠ x in 𝓝 t, β x ∈ range γ) (h : β t = γ s)
    (hT : IsTransverseAtB I c β t) : IsTransverseAtB I c γ s := by
  obtain ⟨U, hU, φ, hφ, hc, d, hd, hder⟩ := hT
  rw [h] at hU
  have hφγ : DifferentiableAt ℝ (φ ∘ γ) s := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact ((hφ.contMDiffAt hU).mdifferentiableAt (by simp)).comp s (hγ.mdifferentiable (by simp) s)
  refine ⟨U, hU, φ, hφ, hc, deriv (φ ∘ γ) s, fun h0 => hd ?_, hφγ.hasDerivAt⟩
  obtain ⟨g, hg, d', hd', hgγ⟩ := exists_coordinate hγ hv
  -- the time on `γ` at which `β` is
  let u : ℝ → ℝ := hgγ.localInverse _ _ _ hd' ∘ g ∘ β
  have hu0 : u t = s := by
    change hgγ.localInverse _ _ _ hd' (g (β t)) = s
    rw [h]
    exact (hgγ.eventually_left_inverse hd').self_of_nhds
  have hu : DifferentiableAt ℝ u t := by
    have h1 : DifferentiableAt ℝ (g ∘ β) t := by
      rw [← h] at hg
      exact mdifferentiableAt_iff_differentiableAt.1 (hg.comp t hβ)
    have h2 := (hgγ.to_localInverse hd').hasDerivAt.differentiableAt
    have h3 : (g ∘ γ) s = (g ∘ β) t := congrArg g h.symm
    rw [h3] at h2
    exact h2.comp t h1
  have hβu : β =ᶠ[𝓝 t] γ ∘ u := by
    filter_upwards [eventually_mem_image hγ.continuous hp hs hβ.continuousAt hr h
      (hgγ.eventually_left_inverse hd')] with x hx
    obtain ⟨y, hy, hyx⟩ := hx
    change β x = γ (hgγ.localInverse _ _ _ hd' (g (β x)))
    rw [← hyx]
    exact congrArg γ hy.symm
  have h1 : HasDerivAt ((φ ∘ γ) ∘ u) (deriv (φ ∘ γ) s * deriv u t) t := by
    have h2 : HasDerivAt (φ ∘ γ) (deriv (φ ∘ γ) s) (u t) := by
      rw [hu0]
      exact hφγ.hasDerivAt
    exact h2.comp t hu.hasDerivAt
  rw [hder.unique (h1.congr_of_eventuallyEq (hβu.fun_comp φ)), h0, zero_mul]
end Published2.TransverseTangle
