/-
Critical points of the time on a link cobordism, and their index.
-/
import Canon.Lemmas.Checks.RibbonConcordance
import Canon.Lemmas.Links3.Knot.TimeHessian
import Canon.Lemmas.Links3.Proofs.Knot.RegularSlice
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Published3.LinkCobordism.CriticalPoint

/-!
# Critical points of the time on a link cobordism

Two descriptions of the critical points of the time on a link cobordism agree.  The proofs take the
cobordism to be a surface in the slab `ℝ³ × [0, 1]` (`Knot.LinkCobordism.toSlab`) and use its
tangent directions and arbitrary parametrizations; the official critical points and their index are
read off in positive parametrizations of the prolonged surface.

## Main results

* `Published3.Links.TimeIndex.isCriticalPoint_toSlab_iff`: critical points.
* `Published3.Links.TimeIndex.isNondegenerateCriticalPoint_toSlab_iff`: non-degenerate ones.
* `Published3.Links.TimeIndex.hasMorseIndex_spec`: the index is `0` at a minimum and `2` at a
  maximum.
-/

noncomputable section

open Filter Knot Set
open scoped Manifold ContDiff Topology

namespace Published3.Links.TimeIndex

/-- The index of a non-degenerate critical point in the plane is `0` at a minimum and `2` at a
maximum. -/
theorem morseIndex_plane {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ g y)
    (hc : Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) g q) :
    Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) g q ≤ 2 ∧
      (Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) g q = 0 ↔ IsLocalMin g q) ∧
      (Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) g q = 2 ↔ IsLocalMax g q) := by
  obtain ⟨f, hf, hfg⟩ := Manifold.exists_contMDiff_eventuallyEq (I := 𝓘(ℝ, ℝ × ℝ))
    (hg.mono fun y hy => hy.contMDiffAt)
  have hf : ContDiff ℝ ∞ f := hf.contDiff
  have h1 : fderiv ℝ f q = fderiv ℝ g q := hfg.fderiv_eq
  have h2 : fderiv ℝ (fderiv ℝ f) q = fderiv ℝ (fderiv ℝ g) q := hfg.fderiv.fderiv_eq
  obtain ⟨⟨-, h0⟩, hnd⟩ := Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 hc
  rw [← h1] at h0
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ f) q) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    obtain ⟨v, hv⟩ := hnd u hne
    exact hv (by rw [← h2, hu, zero_apply])
  have hmin : IsLocalMin g q ↔ IsLocalMin f q := hfg.isLocalMin_iff.symm
  have hmax : IsLocalMax g q ↔ IsLocalMax f q := hfg.isLocalMax_iff.symm
  obtain ⟨hMin, hMax⟩ := Checks.RibbonConcordance.isMinAt_iff_and_isMaxAt_iff hf h0 hinj
  rw [Manifold.morseIndex_eq_sigNeg_fderiv, ← h2, hmin, hmax, ← hMin, ← hMax]
  rcases isMinAt_or_isMaxAt_or_isSaddleAt hf h0 hinj with h | h | h <;> rw [h.sigNeg_eq]
  · exact ⟨by norm_num, iff_of_true rfl h, iff_of_false (by norm_num) h.not_isMaxAt⟩
  · exact ⟨le_rfl, iff_of_false (by norm_num) fun h' => h'.not_isMaxAt h, iff_of_true rfl h⟩
  · exact ⟨by norm_num, iff_of_false (by norm_num) h.not_isMinAt,
      iff_of_false (by norm_num) h.not_isMaxAt⟩

/-- A positive parametrization of a piece of a surface maps the neighbourhoods of a point to those
in the surface. -/
theorem map_nhds_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} {q : ℝ × ℝ}
    (h : IsPositiveChart S c V φ) (hq : q ∈ V) : map φ (𝓝 q) = 𝓝[S] φ q := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨(h.differentiableAt hq).continuousAt, ?_⟩) ?_
  · exact eventually_of_mem (h.isOpen.mem_nhds hq) fun r hr => h.mapsTo hr
  · intro A hA
    obtain ⟨W, hWA, hW, hqW⟩ := mem_nhds_iff.1 (inter_mem hA (h.isOpen.mem_nhds hq))
    obtain ⟨U, hU, hWU⟩ := h.exists_isOpen_image (fun r hr => (hWA hr).2) hW
    refine mem_nhdsWithin.2 ⟨U, hU, (hWU.subset ⟨q, hqW, rfl⟩).2, ?_⟩
    rintro _ ⟨hxU, hxS⟩
    obtain ⟨r, hr, rfl⟩ := hWU.superset ⟨hxS, hxU⟩
    exact (hWA hr).1

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : Knot.LinkCobordism L₀ L₁}
  {p : EuclideanSpace ℝ (Fin 3) × ℝ} {k : ℕ}

/-- The index of a critical point of the time on a cobordism is at most `2`.  It is `0` at a minimum
of the time and `2` at a maximum. -/
theorem hasMorseIndex_spec (h : LinkCobordism.HasMorseIndex S p k) :
    k ≤ 2 ∧ (k = 0 ↔ IsLocalMinOn Prod.snd S.carrier p) ∧
      (k = 2 ↔ IsLocalMaxOn Prod.snd S.carrier p) := by
  obtain ⟨V, φ, hφ, q, hq, rfl, hc, rfl⟩ := h
  have hg : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ (fun r => (φ r).2) y :=
    eventually_of_mem (hφ.isOpen.mem_nhds hq) fun y hy => hφ.contDiffAt_time hy
  have hmap := map_nhds_eq hφ hq
  obtain ⟨h1, h2, h3⟩ := morseIndex_plane hg hc
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
  · rw [IsLocalMinOn, ← hmap]
    rfl
  · rw [IsLocalMaxOn, ← hmap]
    rfl

/-- The time is critical along a parametrization where the tangent plane is horizontal. -/
theorem isCriticalPoint_time_iff {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    {q : ℝ × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ) (hq : q ∈ V)
    (hp : (φ q).2 ∈ Icc (0 : ℝ) 1) :
    Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q ↔ S.toSlab.IsCriticalPoint (φ q) := by
  have hd := hφ.differentiableAt hq
  have hpS : φ q ∈ S.surface := ⟨hφ.mapsTo hq, hp⟩
  rw [Manifold.isCriticalPoint_iff_fderiv, and_iff_right hd.snd, fderiv.snd hd,
    Canon.LinkCobordism.IsCriticalPoint, S.carrier_toSlab, and_iff_right hpS,
    S.tangentSpan_surface hφ hq hpS]
  constructor
  · rintro h _ ⟨v, rfl⟩
    exact DFunLike.congr_fun h v
  · exact fun h => ContinuousLinearMap.ext fun v => h _ ⟨v, rfl⟩

/-- The critical points of the time lie in the slab: beyond it the surface is a cylinder. -/
theorem mem_Icc_of_isCriticalPoint (h : LinkCobordism.IsCriticalPoint S p) :
    p.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨V, φ, hφ, q, hq, rfl, hc⟩ := h
  by_contra hp
  have hup : ∀ᶠ t in 𝓝 (φ q).2, ((φ q).1, t) ∈ S.carrier := by
    rcases lt_or_ge (φ q).2 0 with h0 | h0
    · obtain ⟨ε, hε, hcol⟩ := S.bottom'
      filter_upwards [Iio_mem_nhds h0] with t ht
      exact ((hcol t (lt_trans ht hε)).1 _).2 (((hcol _ (h0.trans hε)).1 _).1 (hφ.mapsTo hq))
    · obtain ⟨ε, hε, hcol⟩ := S.top'
      have h1 : 1 < (φ q).2 := not_le.1 fun h1 => hp ⟨h0, h1⟩
      filter_upwards [Ioi_mem_nhds h1] with t ht
      exact ((hcol t (by linarith [mem_Ioi.1 ht])).1 _).2
        (((hcol _ (by linarith)).1 _).1 (hφ.mapsTo hq))
  have h1 := Canon.mem_tangentSpan_of_eventually (γ := fun t => ((φ q).1, t))
    ((hasDerivAt_const (φ q).2 (φ q).1).prodMk (hasDerivAt_id _)) hup
  have h2 : Canon.tangentSpan S.carrier (φ q) ≤ (fderiv ℝ φ q : ℝ × ℝ →ₗ[ℝ] _).range :=
    Submodule.span_le.2 (hφ.tangentConeAt_subset_range LinkCobordism.finrank_spaceTime hq)
  obtain ⟨v, hv⟩ := h2 h1
  have h3 := DFunLike.congr_fun (Manifold.isCriticalPoint_iff_fderiv.1 hc).2 v
  rw [fderiv.snd (hφ.differentiableAt hq)] at h3
  exact one_ne_zero ((congrArg Prod.snd hv).symm.trans h3)

/-- The critical points of the time are those on the surface in the slab. -/
theorem isCriticalPoint_toSlab_iff :
    S.toSlab.IsCriticalPoint p ↔ LinkCobordism.IsCriticalPoint S p := by
  constructor
  · intro h
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p h.1.1
    exact ⟨V, φ, hφ, q, hq, rfl, (isCriticalPoint_time_iff hφ hq h.1.2).2 h⟩
  · intro h
    have hp := mem_Icc_of_isCriticalPoint h
    obtain ⟨V, φ, hφ, q, hq, rfl, h⟩ := h
    exact (isCriticalPoint_time_iff hφ hq hp).1 h

/-- The non-degenerate critical points of the time on the surface in the slab are those that have an
index and lie inside the slab. -/
theorem isNondegenerateCriticalPoint_toSlab_iff :
    S.toSlab.IsNondegenerateCriticalPoint p ↔
      p.2 ∈ Ioo (0 : ℝ) 1 ∧ ∃ k, LinkCobordism.HasMorseIndex S p k := by
  constructor
  · rintro ⟨hc, hp, f, hf, hfp, hinj, hS, hH⟩
    obtain ⟨V, φ, hφ, q, hq, rfl, hcq⟩ := isCriticalPoint_toSlab_iff.1 hc
    refine ⟨hp, _, V, φ, hφ, q, hq, rfl, ?_, rfl⟩
    obtain ⟨ψ, hψ, rfl, hfψ⟩ := hφ.exists_eventuallyEq_comp hq hf (hS.mono fun y hy => hy.1) hfp
    have h0 := (Manifold.isCriticalPoint_iff_fderiv.1 hcq).2
    have hψinj : Function.Injective (fderiv ℝ ψ 0 : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
      have h1 : fderiv ℝ f 0 = (fderiv ℝ φ (ψ 0)).comp (fderiv ℝ ψ 0) :=
        hfψ.fderiv_eq.trans
          (fderiv_comp 0 (hφ.differentiableAt hq) (hψ.differentiableAt (by simp)))
      rw [h1] at hinj
      exact Function.Injective.of_comp hinj
    have hev : (fun y => (f y).2) =ᶠ[𝓝 0] (fun r => (φ r).2) ∘ ψ := hfψ.fun_comp Prod.snd
    rw [hev.fderiv.fderiv_eq] at hH
    refine Manifold.isNondegenerateCriticalPoint_iff_fderiv.2
      ⟨Manifold.isCriticalPoint_iff_fderiv.1 hcq, fun u hu => ?_⟩
    obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 hψinj u
    by_contra! hall
    refine hu ((congrArg _ (hH (ContinuousLinearMap.ext fun v => ?_))).trans (map_zero _))
    rw [SecondDerivative.fderiv_fderiv_comp (hψ.of_le (by norm_cast))
      ((hφ.contDiffAt_time hq).of_le (by norm_cast)) h0, map_zero, zero_apply]
    exact hall _
  · rintro ⟨hp, k, V, φ, hφ, q, hq, rfl, hc, -⟩
    have hq0 : q + 0 = q := add_zero q
    have hadd : ContDiff ℝ ∞ fun r : ℝ × ℝ => q + r := contDiff_const.add contDiff_id
    have hsm : ContDiffAt ℝ ∞ φ (q + 0) :=
      hq0.symm ▸ hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)
    obtain ⟨hcq, hnd⟩ := Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 hc
    refine ⟨isCriticalPoint_toSlab_iff.2 ⟨V, φ, hφ, q, hq, rfl,
      Manifold.isCriticalPoint_iff_fderiv.2 hcq⟩, hp, fun r => φ (q + r),
      hsm.comp 0 hadd.contDiffAt, congrArg φ hq0, ?_, ?_, ?_⟩
    · rw [fderiv_comp_add_left, hq0]
      exact hφ.injective_fderiv hq
    · have hcont : Tendsto (fun r => φ (q + r)) (𝓝 0) (𝓝 (φ q)) := by
        have := (hsm.comp 0 hadd.contDiffAt).continuousAt.tendsto
        rwa [Function.comp_apply, hq0] at this
      filter_upwards [hadd.continuous.tendsto 0 |>.eventually (hφ.isOpen.mem_nhds (by rwa [hq0])),
        hcont.eventually (continuous_snd.continuousAt.eventually (Icc_mem_nhds hp.1 hp.2))]
        with r h1 h2
      exact ⟨hφ.mapsTo h1, h2⟩
    · have h1 : (fderiv ℝ fun y => (φ (q + y)).2) = fun y => fderiv ℝ (fun r => (φ r).2) (q + y) :=
        funext fun y => fderiv_comp_add_left (f := fun r => (φ r).2) q
      rw [h1, fderiv_comp_add_left, hq0, injective_iff_map_eq_zero]
      intro u hu
      by_contra hne
      obtain ⟨v, hv⟩ := hnd u hne
      exact hv (by rw [hu, zero_apply])

end Published3.Links.TimeIndex
